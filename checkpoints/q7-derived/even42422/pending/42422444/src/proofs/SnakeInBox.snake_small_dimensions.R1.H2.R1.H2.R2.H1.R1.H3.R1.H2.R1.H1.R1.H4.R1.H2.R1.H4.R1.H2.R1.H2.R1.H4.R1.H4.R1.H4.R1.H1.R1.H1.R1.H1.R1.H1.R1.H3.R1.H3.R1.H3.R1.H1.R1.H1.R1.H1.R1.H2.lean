import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060401163) (lf 1044919782925189146) (lf 155653)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 8412697192288196706376) (lf 5839151171) (lf 5839151171)) (node (lf 2056439) (lf 138000118366250) (lf 2056439) (lf 2056439))) (node (node (lf 109960357789828) (lf 1053936877918584839) (lf 999890383050162214) (lf 109960357789828)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007636) (lf 9150612004428334268512) (lf 136354476007636) (lf 136354476007636)) (node (lf 3219847) (lf 134704670638160) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 1117018060974129252) (lf 8560289168072744091736) (lf 10134659219)) (node (lf 1581121) (lf 1116998268757737524) (lf 1581121) (lf 1581121)) (node (lf 15101313240) (lf 1103489670241091596) (lf 15101313240) (lf 15101313240)) (node (lf 3457325) (lf 747672309632122888) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 1117002666804314136) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 8265123229802647207990) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 134701180551200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 738671708118220820) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 119852807421963) (lf 104465953177632) (lf 1204359)) (node (lf 59926672416805) (lf 125357748158536) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974708232082422267924) (lf 1035944469373567060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2040053) (lf 1103500667773452336) (lf 2040053) (lf 2040053))) (node (node (lf 1206988890464952324) (lf 125351036878859) (lf 972881985465417790) (lf 1206988890464952324)) (node (lf 105015777091751) (lf 8043681230626878980140) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1103458883646619656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 5534689829625983565832) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 15033171992) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 136347495612468) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 134702523645972) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 855758701360300040) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293657) (lf 1026940568519524376) (lf 53330676293657) (lf 53330676293657)) (node (lf 128106595131529) (lf 9150485886046581620800) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 138003608223776) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 972858889278636052) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 1138740) (lf 999917870841004064) (lf 2483134469)) (node (lf 846771849111306380) (lf 15435874390) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641372183) (lf 9150639019429028773972) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 138003608961118) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 954873081225707592) (lf 999917876880851032) (lf 1187975)) (node (lf 136352328261814) (lf 8486484153190006341676) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701855) (lf 1130500272620437512) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 6493929528659879837704) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768341) (lf 109955995041816) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377182403) (lf 128651317035060) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099005867797004452) (lf 1130500273559961622) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227973) (lf 999873890375827464) (lf 3227973) (lf 3227973))) (node (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 15772246211) (lf 8412697187890150195264) (lf 15772246211) (lf 15772246211)) (node (lf 7315693613) (lf 1103492970386636836) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 999881586956828694) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 15301927012) (lf 1044925280483409956) (lf 73735)) (node (lf 1369121227842879504) (lf 128658162139236) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769429) (lf 126452293746774) (lf 66526963769429) (lf 66526963769429)) (node (lf 958557) (lf 1103512763743715396) (lf 958557) (lf 958557))) (node (node (lf 5435957257) (lf 123154362794070) (lf 1044942872669372484) (lf 5435957257)) (node (lf 4362592311) (lf 864791188308672564) (lf 4362592311) (lf 4362592311)) (node (lf 122610177917086) (lf 1103503963624030216) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293473) (lf 882780298318970888) (lf 3293473) (lf 3293473))) (node (node (lf 10671579283) (lf 100064014286872) (lf 10671579283) (lf 10671579283)) (node (lf 56630687899719) (lf 9150485880549023481910) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 1130534358420930582) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 1044912086343794700) (lf 3244369) (lf 3244369))) (node (node (lf 125355399856260) (lf 14630469684) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 1116998269160849472) (lf 6375989319) (lf 6375989319)) (node (lf 15973810352) (lf 137999849930790) (lf 15973810352) (lf 15973810352)) (node (lf 3375485) (lf 882787995705966614) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548871) (lf 1105944) (lf 90165322481696) (lf 548871)) (node (lf 90068884478223274941366282) (lf 12885606464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 8412724213885960978504) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 1130525563669954602) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 105562176487476) (lf 8191327237512327004198) (lf 221195)) (node (lf 11363716796102272647188) (lf 8633895976193365557292) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 9150639026026098540640) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 138004279394384) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 1117021358502264843) (lf 10403111059) (lf 10403111059)) (node (lf 175926222913568) (lf 1008916274136809524) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 134699570298892) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 765686708812726280) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 1008922871206674456) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1008906380545622070) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608659657) (lf 138000520839200) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178845) (lf 747678907372978196) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1335435) (lf 125353386082328) (lf 122058139484192) (lf 1335435)) (node (lf 11068532859376786243596) (lf 13422805064) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 8265123246295321624660) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 134702926594110) (lf 8523817079) (lf 8523817079))) (node (node (lf 11611021453) (lf 8456142859) (lf 107764488208452) (lf 11611021453)) (node (lf 105015642841255) (lf 954857684774584364) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020317460381850) (lf 1103464381204840456) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260685) (lf 6493920521460625080328) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 16643981336) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971973) (lf 1130514567077117972) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473723) (lf 882780299124572168) (lf 3473723) (lf 3473723))) (node (node (lf 87046201075363972919787536) (lf 1035951066443415576) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127556839309448) (lf 8265096213702441074752) (lf 127556839309448) (lf 127556839309448)) (node (lf 13355938164705535475754) (lf 1130494776941264932) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359079) (lf 909808493958610964) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 7969759141945038684196) (lf 4630814725)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1026940568519524438) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 1130511271360757822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 882809985267433534) (lf 1695883)) (node (lf 4228276267) (lf 8486511174787770613804) (lf 4228276267) (lf 4228276267)) (node (lf 69825364418639) (lf 1130507969201946632) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 675614716265152520) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233367) (lf 125351036878872) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377215173) (lf 864791189785149494) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 1103489670912180246) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 8560289124092278980616) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 1654980) (lf 8412724209487914467392) (lf 1654980) (lf 1654980)) (node (lf 69826438324271) (lf 1103500666968145956) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473779) (lf 7010510428015306260502) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122439) (lf 15704580202) (lf 855785095410728998) (lf 1122439)) (node (lf 106114751766673) (lf 15436071014) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 9150593986731289870426) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007229) (lf 16844980294) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 9060728918) (lf 8560262135479863541828) (lf 9731940489)) (node (lf 35738356211759) (lf 1008906378532012084) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690051105) (lf 1103512759717183496) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227941) (lf 972852292208558088) (lf 3227941) (lf 3227941))) (node (node (lf 10403094669) (lf 981890277923356696) (lf 10403094669) (lf 10403094669)) (node (lf 98531217821732469624815622) (lf 8265096208204882935862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1130496975293464602) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391829) (lf 675621312663830548) (lf 3391829) (lf 3391829))) (node (node (lf 56628540137507) (lf 15704342580) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 8412670170690432434248) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 1130522264866586662) (lf 974947) (lf 974947)) (node (lf 3473789) (lf 1044917583901933590) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 9060122648) (lf 91264163037216) (lf 548899)) (node (lf 1053936882281627786) (lf 126456722931776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 1026930674659786824) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 138001058758704) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 109955995041803) (lf 8560262121186212380714) (lf 1269899)) (node (lf 30239992635415) (lf 8043645201829859950636) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 9150639028225121796196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1130534362850115672) (lf 3514795) (lf 3514795))) (node (node (lf 29138736029715) (lf 11543085080) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115557171377) (lf 981901273039798324) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 1103509461450686476) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 101164197134344) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 116556688949272) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 1035927978309894198) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016101) (lf 134703328296992) (lf 16712016101) (lf 16712016101)) (node (lf 3375457) (lf 101165002440724) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597603) (lf 136348770959384) (lf 107757508788256) (lf 1597603)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109332) (lf 8486511196778003169364) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800679) (lf 16845832262) (lf 8523800679) (lf 8523800679))) (node (node (lf 253969) (lf 100064618528822) (lf 122058139484230) (lf 253969)) (node (lf 9076653869361651925158) (lf 954857687458938924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 134699301470216) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7453151213295266594824) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 954857684640038936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613893) (lf 1035951066443415604) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1103509461987557396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 909801896486158344) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 1035953265466703896) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 954868682575216704) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962059) (lf 1130500274499485732) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359083) (lf 8191327227616722354196) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 1106006) (lf 972878685588357156) (lf 13221568645)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 1026943867054456918) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 1103500668712976446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 927828394321723526) (lf 1117002666804314123) (lf 972881979022819390) (lf 927828394321723526)) (node (lf 172627486720042) (lf 9150611975841031946284) (lf 172627486720042) (lf 172627486720042)) (node (lf 105785658223678075989245982) (lf 137997836664840) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195163) (lf 828747002958528520) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 900819985864507416) (lf 48929945329673) (lf 48929945329673)) (node (lf 14295801989) (lf 8486367065097252634678) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365607) (lf 1130514567211335702) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457353) (lf 76970511826956) (lf 3457353) (lf 3457353))) (node (node (lf 55528894341157) (lf 128654404042796) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 1008911878103760960) (lf 1695823) (lf 1695823)) (node (lf 13503584176538181550126) (lf 1130534359360454692) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408249) (lf 101165136740374) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852209157) (lf 1106046) (lf 101166210482214) (lf 40133852209157)) (node (lf 105564995944592) (lf 864785690750517292) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426767385) (lf 8634112174264247173210) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826438225983) (lf 134705744511046) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 1035947770123173978) (lf 122052099571782) (lf 1543675923)) (node (lf 8523341871) (lf 100064014286900) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800609) (lf 134699569905676) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260711) (lf 6272631650169745866760) (lf 3260711) (lf 3260711))) (node (node (lf 10335977612) (lf 105561572507672) (lf 10335977612) (lf 10335977612)) (node (lf 44535120453701) (lf 9150539923744552026166) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 1130507970409906202) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539285) (lf 8559964871516177481748) (lf 3539285) (lf 3539285))) (node (node (lf 10847144912193109417990) (lf 109963377180726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1513254010252492816) (lf 981894675970048072) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811059) (lf 1130531060959739942) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 8560289131788860375062) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 109960223064088) (lf 93463186325536) (lf 1204357)) (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1117002667207360584) (lf 48933972254741) (lf 48933972254741)) (node (lf 991349) (lf 1103492971191943216) (lf 991349) (lf 991349))) (node (node (lf 9887652990688889487364) (lf 5771788299) (lf 8560262124484747264048) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287955624935450) (lf 137999045009434) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211529) (lf 5460866824533992112136) (lf 3211529) (lf 3211529))) (node (node (lf 10182981044251920580612) (lf 13422362648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 116556688949300) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 137998641659924) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 999900281473581064) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 128649974693912) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527523827993837576) (lf 900825484362317888) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1117020816129425608) (lf 16442327072) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3514795) (lf 882786895523250196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 127550328717344) (lf 1409359877)) (node (lf 103915728511117) (lf 14228111444) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 16845832272) (lf 7986798647) (lf 7986798647))) (node (node (lf 385055) (lf 105562176667712) (lf 972888582535184458) (lf 385055)) (node (lf 9076653868811560468630) (lf 1116987273641639980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034767) (lf 1130494775062216712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 8559955857719852957704) (lf 3326223) (lf 3326223))) (node (node (lf 86871553228934) (lf 1026915279751708696) (lf 86871553228934) (lf 86871553228934)) (node (lf 117111478853827) (lf 125352782102580) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076773038304034852) (lf 137998775877654) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506497) (lf 1044909887320539144) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 1117021358502264856) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 1035933474257289280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 1130507971080994852) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162479) (lf 101165136347158) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 14630871130) (lf 90165322760228) (lf 11074183301)) (node (lf 1450033) (lf 128657893703776) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 123153758814294) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521802424) (lf 1130534361105285182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 8560262132181328658494) (lf 3288473613)) (node (lf 12953559213) (lf 1035922480751755308) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 134699301863432) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 738665108095631368) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 1008906378532012056) (lf 1269787) (lf 1269787)) (node (lf 47833655337027) (lf 8043681236124437119030) (lf 47833655337027) (lf 47833655337027)) (node (lf 65427854647335) (lf 1130522263792844822) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293515) (lf 7969759128750899150860) (lf 3293515) (lf 3293515))) (node (node (lf 125905692565637) (lf 12885426228) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 9150620994035402981440) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 138001058676774) (lf 131407411994831) (lf 131407411994831)) (node (lf 3506553) (lf 1071957876451164182) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205143286557491204) (lf 94563771711499) (lf 1071957877524906022) (lf 9740205143286557491204)) (node (lf 3557187603) (lf 1116987273641361452) (lf 3557187603) (lf 3557187603)) (node (lf 136903762026697) (lf 1053962168028708954) (lf 136903762026697) (lf 136903762026697)) (node (lf 1720444884026638398) (lf 138002265931850) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3422740499) (lf 1117012562409111563) (lf 1044957166320730182) (lf 3422740499)) (node (lf 12886466742) (lf 1008911876090232884) (lf 12886466742) (lf 12886466742)) (node (lf 12986944728738600517664) (lf 1130494775330652172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195179) (lf 738665111048454152) (lf 3195179) (lf 3195179))) (node (node (lf 12617678988) (lf 1008916274136809496) (lf 12617678988) (lf 12617678988)) (node (lf 48933703852103) (lf 1035927976699150390) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846502) (lf 137999044706330) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490135) (lf 972858889278324756) (lf 3490135) (lf 3490135))) (node (node (lf 126455045701766) (lf 123157516910646) (lf 126455045701766) (lf 126455045701766)) (node (lf 1728595) (lf 1053952271081717832) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 138001058709546) (lf 2056437) (lf 2056437)) (node (lf 3506559) (lf 101165405093914) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 286725) (lf 123154362793995) (lf 1044919782925271066) (lf 286725)) (node (lf 58827026571307) (lf 12214845494) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839151123) (lf 8486484168583169130568) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 1130514568553513002) (lf 2023651) (lf 2023651))) (node (node (lf 109960827576454) (lf 1116987273641295879) (lf 1044926379994955814) (lf 109960827576454)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 136354006204616) (lf 1026943868799320160) (lf 136354006204616) (lf 136354006204616)) (node (lf 3252619) (lf 134705073340496) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 35738356162593) (lf 105561572507700) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313240) (lf 137998105100300) (lf 15101313240) (lf 15101313240)) (node (lf 3178801) (lf 747672310303211528) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 109959619084312) (lf 6375612447) (lf 6375612447)) (node (lf 57729259986953) (lf 8486484158687564480566) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 137999715434528) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 8560027921910960783380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 123154362794008) (lf 12348604448) (lf 1335431)) (node (lf 59926403915789) (lf 126457259802696) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726246480931749908) (lf 1053958868151484500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007269) (lf 1103503966308384816) (lf 2007269) (lf 2007269))) (node (node (lf 9731940485) (lf 136348502523956) (lf 999903583229689918) (lf 9731940485)) (node (lf 105015777091735) (lf 8486403088396713525292) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868874) (lf 1130480481410842632) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178765) (lf 666607513789169672) (lf 3178765) (lf 3178765))) (node (node (lf 30238247673875) (lf 15301640216) (lf 30238247673875) (lf 30238247673875)) (node (lf 5570617411) (lf 8456421428) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 138001058529300) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7969849198544423469064) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808763408) (lf 1117012562409111576) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 128107668906121) (lf 900825487046672448) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076604459) (lf 134705744511008) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457381) (lf 999880487445512212) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 12885426183) (lf 1044957166320730144) (lf 4630618117)) (node (lf 846773498580074636) (lf 15704342614) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 65426780905495) (lf 1053958869493825620) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 134705745166440) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 109960223178824) (lf 1044953873154637912) (lf 1302673)) (node (lf 16644513974) (lf 8634058105779951190060) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451415) (lf 134702523547656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 828744803935240200) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 116553870114840) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295834821) (lf 136347898544180) (lf 14295834821) (lf 14295834821)) (node (lf 1099004218327990436) (lf 134702523662358) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260741) (lf 1044909887320621064) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (node (lf 15772377291) (lf 8486484164185122619456) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 1130514568150859812) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 1044917583901622294) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 15301640203) (lf 8560262117887677497380) (lf 188423)) (node (lf 11215908654132681342992) (lf 136354743648356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 136347898544214) (lf 53332287332377) (lf 53332287332377)) (node (lf 893021) (lf 1130534361507938372) (lf 893021) (lf 893021))) (node (node (lf 3288604689) (lf 123151745466379) (lf 972885277557784644) (lf 3288604689)) (node (lf 4362592303) (lf 900819985864507444) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130525561388253192) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 74771488571400) (lf 3326241) (lf 3326241))) (node (node (lf 14698143899) (lf 900825483422728216) (lf 14698143899) (lf 14698143899)) (node (lf 56630687883331) (lf 900819989488533558) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608643239) (lf 137999044313114) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260753) (lf 1044912086343876620) (lf 3260753) (lf 3260753))) (node (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 954873077937373256) (lf 7449731143) (lf 7449731143)) (node (lf 1949872) (lf 1103492970520854566) (lf 1949872) (lf 1949872)) (node (lf 3391869) (lf 82468741365782) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 196619) (lf 972867685371379744) (lf 286731)) (node (lf 129204227498147) (lf 119859653066816) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 9150593976835685220424) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1130531061228175402) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 105557411659787) (lf 7969786166841337839658) (lf 352267)) (node (lf 1387172460461588500) (lf 9150404810258172526636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52233044189259) (lf 1053965466563592288) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 138004682096720) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 136347898544135) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421881) (lf 1117002666804314164) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 137998105182220) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 792708306576998408) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 1026937269984591896) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 8634103147273783115830) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 16443179040) (lf 16712016103) (lf 16712016103)) (node (lf 3211615) (lf 792714902975676436) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 125351036649483) (lf 130854232637472) (lf 1597579)) (node (lf 97318390292645) (lf 14227783764) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 8412697198885266473044) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 138001461477438) (lf 8121147495) (lf 8121147495))) (node (node (lf 11610988677) (lf 9329164340) (lf 111063023042630) (lf 11610988677)) (node (lf 100617327796375) (lf 8043735273822407524396) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1130485978969063432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 828743704423596040) (lf 3293453) (lf 3293453))) (node (node (lf 47832446984211) (lf 1032216) (lf 47832446984211) (lf 47832446984211)) (node (lf 15235326147) (lf 1117012562409111604) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971941) (lf 81371712847892) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506491) (lf 7969876220142187741192) (lf 3506491) (lf 3506491))) (node (node (lf 1335331) (lf 1053965465221333016) (lf 1335331) (lf 1335331)) (node (lf 127557845983368) (lf 8412670166292385923136) (lf 127557845983368) (lf 127557845983368)) (node (lf 13355938164705535279146) (lf 1103475378200330276) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3408231) (lf 972858889278717972) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 14227767303) (lf 828759099465662500) (lf 9463472261)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 1053962166686400598) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988130267224) (lf 138001460543550) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302663) (lf 1053952273028038728) (lf 882809985938522174) (lf 1302663)) (node (lf 4228276251) (lf 8634085127377715462188) (lf 4228276251) (lf 4228276251)) (node (lf 69825364418591) (lf 1103489669972656136) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408153) (lf 7969669054559328321544) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 136347495333912) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111478853765) (lf 8043645207327418089526) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 1130511268676403222) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 8781650052977196253192) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1654924) (lf 8486511185782886891584) (lf 1654924) (lf 1654924)) (node (lf 69826438291535) (lf 1103503965503078436) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506547) (lf 8191102048734865047574) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 16644104312) (lf 882806693175001126) (lf 1237127)) (node (lf 12953460909) (lf 136355146301546) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 1008926171754922074) (lf 66526963769417) (lf 66526963769417)) (node (lf 16779215036) (lf 134704670638150) (lf 16779215036) (lf 16779215036))) (node (node (lf 11879456909) (lf 8456421387) (lf 8560289157077627813956) (lf 11879456909)) (node (lf 69823350956087) (lf 1026920777309929524) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 1130534357481406472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 999873890375434248) (lf 3162407) (lf 3162407))) (node (node (lf 12684845205) (lf 1008911876090232856) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821735768226848774) (lf 8412670160794827784246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 1130500273828397082) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 675621313334919188) (lf 3424597) (lf 3424597))) (node (node (lf 10846928735012479320070) (lf 16643981364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 8486457146985404858440) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1103503965637296166) (lf 974931) (lf 974931)) (node (lf 3506557) (lf 972859988790345750) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328558104) (lf 91264834125856) (lf 77978150488493595035746308)) (node (lf 128654337392778) (lf 128655746220096) (lf 128654337392778) (lf 128654337392778)) (node (lf 51132995625029) (lf 1035937873914544200) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 1130507971886301232) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 116557292929076) (lf 972878686393663536) (lf 1400971)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1053967665586847844) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 1130531064717836382) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122323) (lf 426008) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115624304824) (lf 1008922871206674484) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772459235) (lf 1130534357749841932) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 909828288926007304) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 119852807929880) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 1053942376819408950) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 16442245152) (lf 15638241481) (lf 15638241481)) (node (lf 3408225) (lf 101165002522644) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 9060728856) (lf 5369282592) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 126458065109076) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098995421161226388) (lf 9150593983432754987092) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800663) (lf 134703731900490) (lf 8523800663) (lf 8523800663))) (node (node (lf 385035) (lf 1035927978913873974) (lf 127555697705030) (lf 385035)) (node (lf 9076653869361651925142) (lf 981879282807259180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305453124927572) (lf 137997836353544) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 3244303) (lf 666607517010395144) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 94563771711512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042054213) (lf 1117015860944044084) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1130531059751780372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 74772159971336) (lf 3375425) (lf 3375425))) (node (node (lf 3422871587) (lf 1053967664244621336) (lf 3422871587) (lf 3422871587)) (node (lf 12175256455500754599946) (lf 981890277923536960) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 134702523777060) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391851) (lf 6125012669280108625942) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 704523) (lf 855774094523088932) (lf 10000375941)) (node (lf 4228243495) (lf 14630764634) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 1035951066443415638) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 1130525565012131902) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187857) (lf 109960223506504) (lf 1044939574134489150) (lf 1187857)) (node (lf 172627486720026) (lf 1026915281496997932) (lf 172627486720026) (lf 172627486720026)) (node (lf 123710025195727) (lf 1103492968507588616) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 693629114103578632) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 954863182198259736) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369543813) (lf 8633941017687197483062) (lf 15369543813) (lf 15369543813)) (node (lf 56631493189671) (lf 134700241387542) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 76971182915596) (lf 3162443) (lf 3162443))) (node (node (lf 55528894275589) (lf 136350985551916) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465227) (lf 8486529200181396406336) (lf 5436465227) (lf 5436465227)) (node (lf 16040943847) (lf 1130496976098770982) (lf 16040943847) (lf 16040943847)) (node (lf 3424633) (lf 972878684648833046) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9739988966106397196292) (lf 1032203) (lf 972878685722574886) (lf 9739988966106397196292)) (node (lf 1466419) (lf 954857684640104492) (lf 1466419) (lf 1466419)) (node (lf 103971162662587912732344344) (lf 9150621008329054142554) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1720444884563640414) (lf 138004279394374) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 127550328799302) (lf 1812111379)) (node (lf 96114251527134608588390430) (lf 954868679756480564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332555735073) (lf 137998104789004) (lf 53332555735073) (lf 53332555735073)) (node (lf 3309863) (lf 828752500516749320) (lf 3309863) (lf 3309863))) (node (node (lf 12617728148) (lf 954873077803057176) (lf 12617728148) (lf 12617728148)) (node (lf 48933166964805) (lf 981884780365398070) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166999206) (lf 1130511268944838682) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359063) (lf 101165002129428) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120685952352403462) (lf 116560447045686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513262256791076880) (lf 1008916274136924232) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 679987) (lf 1130534359494672422) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 747682203089240090) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 116557292929048) (lf 101166881308704) (lf 1335429)) (node (lf 24741897609229) (lf 13422477384) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 981901273039814740) (lf 51132995510293) (lf 51132995510293)) (node (lf 958565) (lf 1130514568956166192) (lf 958565) (lf 958565))) (node (node (lf 1206973497100812292) (lf 9328836660) (lf 882809992917844030) (lf 1206973497100812292)) (node (lf 11437512780695877238806) (lf 864785694911365164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765561280206010400794) (lf 138000118751274) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227913) (lf 630578716770140168) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 14227767320) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 119852807929908) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1103472078591655956) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 1044936277747367944) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 136347495612440) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485861384) (lf 8043681241621995257920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 16844980256) (lf 1925227) (lf 1925227)) (node (lf 3539297) (lf 882786896194338836) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 11543863340) (lf 111056043720736) (lf 2483101701)) (node (lf 103915460010125) (lf 14630469718) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1026937271729553492) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 134704671424600) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 1116998269764829248) (lf 118759604551760) (lf 647199)) (node (lf 136902151184567) (lf 94566456410156) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701915) (lf 1103475376321282056) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 8781316786604770230280) (lf 3195157) (lf 3195157))) (node (node (lf 100065692762246) (lf 1035922479140667416) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907571876035) (lf 1117019159478976564) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108474425541) (lf 1103472078725873686) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 909801896888844296) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 136347898544152) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 1116998268757917760) (lf 14698537163) (lf 14698537163)) (node (lf 1126029114627145898) (lf 1130511269615927332) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3285391) (lf 82468069965846) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 15033171975) (lf 972867685371658276) (lf 13221666949)) (node (lf 35737416622125) (lf 136354475212896) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106505241) (lf 1035953265466703958) (lf 48934106505241) (lf 48934106505241)) (node (lf 1121530463204868280) (lf 134703328313412) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5435957261) (lf 116557293273172) (lf 107757508804676) (lf 5435957261)) (node (lf 1581245) (lf 9150638997438796218412) (lf 1581245) (lf 1581245)) (node (lf 123160269373598) (lf 137997836746760) (lf 123160269373598) (lf 123160269373598)) (node (lf 3211553) (lf 747672307484590088) (lf 3211553) (lf 3211553))) (node (node (lf 6107160603) (lf 1026920777309929496) (lf 6107160603) (lf 6107160603)) (node (lf 56629748359235) (lf 8265042165009354391606) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798918) (lf 1130525562327777302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 7969786150348663422988) (lf 3342667) (lf 3342667))) (node (node (lf 94569074278532) (lf 13422362676) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 1035933475868033088) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877774) (lf 1130507971215212582) (lf 131407344877774) (lf 131407344877774)) (node (lf 3539321) (lf 855766397270605846) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205143287027277830) (lf 981879282806915079) (lf 7969849215037097885734) (lf 9740205143287027277830)) (node (lf 450611) (lf 94566456131628) (lf 450611) (lf 450611)) (node (lf 136904298930377) (lf 1117012562812010586) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162371) (lf 1130525565817438282) (lf 3162371) (lf 3162371))) (node (node (lf 5570224147) (lf 119855828156506) (lf 999917870841004112) (lf 5570224147)) (node (lf 12886466718) (lf 1026926274868150324) (lf 12886466718) (lf 12886466718)) (node (lf 12986944728738600452128) (lf 1130496974353940492) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244331) (lf 7969732104954111623176) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 1026930672914726936) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1053942375477067830) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130525562596212762) (lf 1908841) (lf 1908841)) (node (lf 3277145) (lf 999880487445200916) (lf 3277145) (lf 3277145))) (node (node (lf 1035927981061849222) (lf 125356540198966) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839167571) (lf 1117002666804428872) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1130507971483648042) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 101165405175834) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 9060728843) (lf 101166075904032) (lf 548869)) (node (lf 7181017131) (lf 109964048269376) (lf 7181017131) (lf 7181017131)) (node (lf 14698586323) (lf 9150566955237920948296) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 134701583564842) (lf 2023635) (lf 2023635))) (node (node (lf 109960827576452) (lf 1116987273641295883) (lf 972868784883367974) (lf 109960827576452)) (node (lf 1387172460461703204) (lf 8264961094718503436332) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136354476007624) (lf 9150621011627589025888) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260675) (lf 138003608223824) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 126452897923174) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 109956934729780) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843422) (lf 1103492968776024076) (lf 1843422) (lf 1843422)) (node (lf 3211569) (lf 8560036922513145774088) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 116554004594712) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 981884782781349942) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257893) (lf 137999849668640) (lf 15638257893) (lf 15638257893)) (node (lf 3490139) (lf 828753600833699860) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 123154631229464) (lf 12348686368) (lf 1597575)) (node (lf 11068532859376786292772) (lf 128656283091016) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400518164) (lf 1117009263874195540) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007253) (lf 1130525564072607792) (lf 2007253) (lf 2007253))) (node (node (lf 11611021453) (lf 136347495333899) (lf 1044939579503476798) (lf 11611021453)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868826) (lf 666607519493423112) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195149) (lf 6051198663690790535176) (lf 3195149) (lf 3195149))) (node (node (lf 47830433718291) (lf 15435874328) (lf 47830433718291) (lf 47830433718291)) (node (lf 6644359235) (lf 1008926169741606964) (lf 6644359235) (lf 6644359235)) (node (lf 57731139264549) (lf 1130507970007253012) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391803) (lf 8560145008904202862600) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884619280) (lf 119855223881752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127557845983428) (lf 954868679890862144) (lf 127557845983428) (lf 127557845983428)) (node (lf 58830516477995) (lf 138004279394336) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506533) (lf 1044916484390305812) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 828753601907441700) (lf 2483200005)) (node (lf 3288719403) (lf 16643981398) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1117009264277127252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 138004280049768) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 1071975470918910040) (lf 1695889)) (node (lf 136352328261814) (lf 9150566939844758159404) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451407) (lf 138001058430984) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 7231799291609604079624) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 5771788312) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369576645) (lf 7379562420672666271798) (lf 15369576645) (lf 15369576645)) (node (lf 1099005867796758692) (lf 138001058545686) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162439) (lf 8191327221019652587528) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 134701180911652) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 7969732112650693017622) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 15436144742) (lf 828755801064947750) (lf 319495)) (node (lf 1369129474381430800) (lf 15301853284) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426865737) (lf 8412724223781565628506) (lf 66526426865737) (lf 66526426865737)) (node (lf 208914994790492) (lf 138002265882694) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 5436088337) (lf 126452897726550) (lf 999906875724660804) (lf 5436088337)) (node (lf 4362592287) (lf 100061329932340) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051161) (lf 1103509461182251016) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178789) (lf 909801896485847048) (lf 3178789) (lf 3178789))) (node (node (lf 14698111123) (lf 954868679756480536) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 954863182332723254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726957799) (lf 1130493676758532122) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 8560262104693537964044) (lf 3342673) (lf 3342673))) (node (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 8043735289215570313288) (lf 7449862223) (lf 7449862223)) (node (lf 15973810352) (lf 1130514568285077542) (lf 15973810352) (lf 15973810352)) (node (lf 3416479) (lf 972859988790263830) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 1138712) (lf 999889283538255904) (lf 286739)) (node (lf 94569476931722) (lf 123158187999296) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698569875) (lf 1008916276150272072) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1130534359763107882) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 105562444922932) (lf 972878685991010346) (lf 614411)) (node (lf 1499191) (lf 819749698637578284) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1117015861346893920) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 1103503968992739416) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 136348502573176) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421873) (lf 109959619084340) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 1103503963892465676) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 855785093397463048) (lf 3326257) (lf 3326257))) (node (node (lf 6375596055) (lf 1053958868151468056) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 1026920779055136822) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 16845832224) (lf 15638257865) (lf 15638257865)) (node (lf 3277151) (lf 792714903646765076) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 126452897726488) (lf 104458973855776) (lf 1335443)) (node (lf 103915728511147) (lf 119860995244116) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307415701) (lf 981901275455766612) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 134703329247300) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155205) (lf 864791188308672523) (lf 12348686406) (lf 1155205)) (node (lf 105015642742935) (lf 8265096202707324796972) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 1103466580228128776) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 7231790284410349322248) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 94561490010136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 119855223881780) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 137998642053140) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8191237149027105013768) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 1117015860944044056) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 8634031095177303195712) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 1130496975964553252) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424615) (lf 1044916484390387732) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 792723699739787300) (lf 10000343173)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 1117012562409111638) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456473) (lf 1130514569895690302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695879) (lf 1117002666804314119) (lf 7969876249829001691198) (lf 1695879)) (node (lf 4228210715) (lf 9150593961442522431532) (lf 4228210715) (lf 4228210715)) (node (lf 105784551419033653416149022) (lf 1130511267736879112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424537) (lf 8191029983444245594120) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 8456142872) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907571875973) (lf 8265006136212335362102) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 134700241305622) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 666609715362562060) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 13557596300) (lf 8634085138372831739968) (lf 13557596300) (lf 13557596300)) (node (lf 69826438291503) (lf 1130525563267301412) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 16643981323) (lf 101166210400294) (lf 1368199)) (node (lf 11879686289) (lf 15704506474) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 8634103167064992415834) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975227967) (lf 134705073340486) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456905) (lf 1008926172627337306) (lf 1044946171204288582) (lf 11879456905)) (node (lf 4228309039) (lf 1035927976698888244) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018337) (lf 1130485979237498892) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 1044909887320227848) (lf 3211559) (lf 3211559))) (node (node (lf 12684845197) (lf 1026926274868150296) (lf 12684845197) (lf 12684845197)) (node (lf 98531217821735768159698950) (lf 8486457137089800208438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 134702523695130) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473749) (lf 7969669061156398088212) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794593103878) (lf 1032244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412361) (lf 9150539933640156676168) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899)) (node (lf 3539325) (lf 1044917583902015510) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 100064618266648) (lf 999890383049900064) (lf 1106053)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 9150639012831959007304) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 134701986136112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 116553870114827) (lf 972874282441424944) (lf 1663115)) (node (lf 65424633159703) (lf 8486367059599694495788) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955625001034) (lf 1117019159881777254) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3383707) (lf 1130534363252768862) (lf 3383707) (lf 3383707))) (node (node (lf 46732801155093) (lf 12214255640) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624304816) (lf 1026937269984591924) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789635) (lf 1103464382010146836) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 101164197216264) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 123151745466392) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 1116992771602710582) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 16844898336) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 972878684514615316) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 11543085063) (lf 118753161953312) (lf 1089541)) (node (lf 103915728511141) (lf 128657088397396) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098997070629994644) (lf 1008922873220038740) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800631) (lf 138002266783818) (lf 8523800631) (lf 8523800631))) (node (node (lf 647179) (lf 100064618856502) (lf 130854232637510) (lf 647179)) (node (lf 9076626847213796245654) (lf 1008900880974135340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1103472077786349576) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7969660047360073564168) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 981879282806915096) (lf 100615985488019) (lf 100615985488019)) (node (lf 11953868501719538221060) (lf 123153758814260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 107598678058756990325784612) (lf 1130534358286712852) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408193) (lf 972852292208869384) (lf 3408193) (lf 3408193))) (node (node (lf 6644097059) (lf 1117018059967332376) (lf 6644097059) (lf 6644097059)) (node (lf 12175328513094792527882) (lf 1008911876090413120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498763978) (lf 138001058660388) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3441003) (lf 738672804677025814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 14630838362) (lf 7969849213937586257956) (lf 11074117765)) (node (lf 7449468967) (lf 125359358771296) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 1053965465221333078) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 1103509464806129726) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1140957193) (lf 116557292945492) (lf 972881979022901310) (lf 1140957193)) (node (lf 172627486654490) (lf 8634112148975479734316) (lf 172627486654490) (lf 172627486654490)) (node (lf 123710025195679) (lf 1130514566271811592) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 693629114774667272) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454856) (lf 100061329932312) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125908377182341) (lf 7822320307239519846454) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780391) (lf 137998776270870) (lf 65428391780391) (lf 65428391780391)) (node (lf 3195211) (lf 7969732107153134878732) (lf 3195211) (lf 3195211))) (node (node (lf 10773348923200854310916) (lf 11543756844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465223) (lf 8634103152771341254720) (lf 5436465223) (lf 5436465223)) (node (lf 16040943823) (lf 1130500274633703462) (lf 16040943823) (lf 16040943823)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 900814492534374444) (lf 999900283486847014) (lf 79791760533807327459983364)) (node (lf 3691421747) (lf 94563771777068) (lf 3691421747) (lf 3691421747)) (node (lf 123709622493385) (lf 1035947769519194202) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884563640382) (lf 134706147213382) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5570207763) (lf 1053962166686400523) (lf 999917870841004102) (lf 5570207763)) (node (lf 106115691372703) (lf 105558888153140) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 1103472078054785036) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326247) (lf 7010501413119470108680) (lf 3326247) (lf 3326247))) (node (node (lf 12617728140) (lf 109956934729752) (lf 12617728140) (lf 12617728140)) (node (lf 57729259987013) (lf 1008906378532274230) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108013067185963174) (lf 137999044624410) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3408215) (lf 81368558338068) (lf 3408215) (lf 3408215))) (node (node (lf 127005875298467) (lf 12214517814) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1026930672914841672) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13651122103079349665842) (lf 1130500274902138922) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3441023) (lf 828752501724708890) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 9060401176) (lf 96761721258016) (lf 1597573)) (node (lf 59926403964965) (lf 119860189937736) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632900) (lf 1008922871206690900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958549) (lf 134701986218032) (lf 958549) (lf 958549))) (node (node (lf 9887652990688889487364) (lf 119855827861556) (lf 104465953243198) (lf 9887652990688889487364)) (node (lf 105015777091763) (lf 7822320301741961707564) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 138001460928574) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 630578719991365640) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 704536) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 123151745466420) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130494775867523092) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 1071957875511640072) (lf 3408183) (lf 3408183))) (node (node (lf 999903581552459926) (lf 8456421400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084363) (lf 134704670638112) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 909808493555925012) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 1105972) (lf 118753162035232) (lf 4630585349)) (node (lf 846773498580123812) (lf 15033172054) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470487) (lf 9150621005030519259220) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 138003206307928) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 105562176995392) (lf 122058139484240) (lf 81605370723245044590002182)) (node (lf 12886417590) (lf 8265123224305089069100) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701911) (lf 1130496974085505032) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 6051207670890045292552) (lf 3227925) (lf 3227925))) (node (node (lf 100066162565254) (lf 1053936877918584856) (lf 100066162565254) (lf 100066162565254)) (node (lf 14295802051) (lf 126452293746740) (lf 14295802051) (lf 14295802051)) (node (lf 128108474179749) (lf 1130494776001740822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560199052099731406856) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 11543150636) (lf 12013838499) (lf 12013838499)) (node (lf 15772278987) (lf 105561572687936) (lf 15772278987) (lf 15772278987)) (node (lf 7315742821) (lf 134701180829732) (lf 7315742821) (lf 7315742821)) (node (lf 3309935) (lf 82468741054486) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 972867685371740196) (lf 13221798021)) (node (lf 35737416605713) (lf 15033417824) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882073) (lf 125352782102614) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056427) (lf 134703328395332) (lf 2056427) (lf 2056427))) (node (node (lf 2214731785) (lf 119855827861590) (lf 972885277557702724) (lf 2214731785)) (node (lf 1548461) (lf 1053936879261270060) (lf 1548461) (lf 1548461)) (node (lf 1008928926708908190) (lf 1103500665089097736) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 792708304429383688) (lf 3244321) (lf 3244321))) (node (node (lf 6107127827) (lf 1053942375476805656) (lf 6107127827) (lf 6107127827)) (node (lf 47834058006599) (lf 8412616117599299239990) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798886) (lf 1103509462121775126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 972878683977744396) (lf 3178833) (lf 3178833))) (node (node (lf 125355869642914) (lf 14227767348) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 9150639008433912496192) (lf 6375989323) (lf 6375989323)) (node (lf 16040927409) (lf 1130511269750145062) (lf 16040927409) (lf 16040927409)) (node (lf 3187075) (lf 8560145016600784257046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 981879282806915083) (lf 91264834388006) (lf 79174032212100)) (node (lf 417827) (lf 7084369473998944649260) (lf 417827) (lf 417827)) (node (lf 1117015867454554312) (lf 8486529217773582450784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 1130531063375659082) (lf 3187075) (lf 3187075))) (node (node (lf 3422773267) (lf 1117015860944044039) (lf 1044953867785797712) (lf 3422773267)) (node (lf 105565935550622) (lf 1035933474257109044) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738332016672) (lf 134702523580428) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326251) (lf 6272640657369000624136) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 1035937872303685656) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 1116992771199778870) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 1130531060154433562) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 1044916484389994516) (lf 3359067) (lf 3359067))) (node (node (lf 126456052375686) (lf 126456051843126) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107603027) (lf 109959619199048) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1130511270018580522) (lf 2007251) (lf 2007251)) (node (lf 9059893259) (lf 972878684917268506) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 155655) (lf 196615) (lf 90164651393056) (lf 155655)) (node (lf 7181033515) (lf 116561118134336) (lf 7181033515) (lf 7181033515)) (node (lf 14295916739) (lf 981894678385999944) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 138000118448170) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 100059182432267) (lf 1044926379995037734) (lf 106507)) (node (lf 1387172460461703188) (lf 8412535047308448284716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1117015867454554312) (lf 1035951068054077536) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3285391) (lf 134705744511056) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 126452293746699) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028256) (lf 981894675969933364) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843416) (lf 1130514566540247052) (lf 1843416) (lf 1843416)) (node (lf 3244337) (lf 6494019600652427411464) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 981901273039798296) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874309) (lf 8412724203990356328502) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 138000118136864) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 747678906701889556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 125351036649479) (lf 118759604551712) (lf 1204363)) (node (lf 11068532857727317475340) (lf 136352864600136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 116556688965716) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 9060728884) (lf 107764488126532) (lf 1187981)) (node (lf 135802102669479) (lf 900814491930394668) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331803290) (lf 1130484879457419272) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244301) (lf 6124985639985762959368) (lf 3244301) (lf 3244301))) (node (node (lf 30238650343447) (lf 15704342552) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624713411) (lf 1026940568519524404) (lf 13624713411) (lf 13624713411)) (node (lf 55531981545509) (lf 137998641971220) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 882780298453483528) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516225552) (lf 1026943867054456856) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 118760746287240) (lf 8043735284817523802176) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535475786) (lf 138004682096672) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539301) (lf 1071938082557181972) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 12885426187) (lf 828755800930730020) (lf 4630683653)) (node (lf 3288719399) (lf 1032278) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 1008926169741606998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583272) (lf 138004682702958) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 1026930675263766600) (lf 1044957171689521246) (lf 1302667)) (node (lf 16644571321) (lf 981879285223211052) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451359) (lf 1103486371437723656) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 675614715594063880) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768329) (lf 123151745187864) (lf 18143619768329) (lf 18143619768329)) (node (lf 13490495621) (lf 7822284278442500816950) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 1130507970141470742) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 8560262102494514708488) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 11543429164) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 981890280339488832) (lf 13624713357) (lf 13624713357)) (node (lf 61030076833871) (lf 137999715794980) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424627) (lf 828753600967917590) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 15435874315) (lf 828759099599880230) (lf 581639)) (node (lf 1369129474381414416) (lf 136354877866086) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 48933972287513) (lf 8634085152666482901082) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056381) (lf 16442327110) (lf 2056381) (lf 2056381))) (node (node (lf 5436219409) (lf 136348502523990) (lf 1044942872669454404) (lf 5436219409)) (node (lf 8523358271) (lf 981884780365135924) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 1130531058946473992) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195173) (lf 74772159660040) (lf 3195173) (lf 3195173))) (node (node (lf 981871590588432522) (lf 105558888153112) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 8043735279319965663286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1130494776270176282) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375445) (lf 828744804740546580) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 8265096218100487585864) (lf 14966972619) (lf 14966972619)) (node (lf 1900720) (lf 137999850012710) (lf 1900720) (lf 1900720)) (node (lf 3441021) (lf 999881586957139990) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 94560952975371) (lf 101166210138144) (lf 548883)) (node (lf 128654404575370) (lf 125357211287616) (lf 128654404575370) (lf 128654404575370)) (node (lf 981901281160872082) (lf 9150611991234194735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859795) (lf 134702523875376) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 109960223064116) (lf 93463857643562) (lf 1155211)) (node (lf 34638307680295) (lf 7379562415175108132908) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905995) (lf 1035953267077333092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 1130525566756962392) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 136347898544139) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 116554004594740) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130525561656688652) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 882806691161735176) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 1117009263874179096) (lf 6375858207) (lf 6375858207)) (node (lf 57730333810761) (lf 8634112154473037873206) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 138001460477984) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 855785094202769428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 107756837699616) (lf 1597587)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070630109380) (lf 8412724220483030745172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147447) (lf 16443179078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1417357) (lf 900819990092513334) (lf 118759604551750) (lf 1417357)) (node (lf 7010591510958326464662) (lf 9150539918246993887276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 1130488177992351752) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 666607516339306504) (lf 3162383) (lf 3162383))) (node (node (lf 84023517438318590189256710) (lf 900814488306286616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 1026943867054456884) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 1130525562193559572) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277119) (lf 8560172030501967134728) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 123153758814232) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 9150539929242110165056) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 1103478676735262756) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457383) (lf 1071938082557263892) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 7969786163542802956324) (lf 11074084997)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 119855223881814) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 138001460625470) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695903) (lf 1117002667811340360) (lf 104458973921342) (lf 1695903)) (node (lf 3422904347) (lf 1008900882987483180) (lf 3422904347) (lf 3422904347)) (node (lf 105785658228184424664121374) (lf 134699301781512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490073) (lf 8559964864919107715080) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233365) (lf 864791188308672536) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369674949) (lf 8412580088802280210486) (lf 15369674949) (lf 15369674949)) (node (lf 61029808365639) (lf 137998776188950) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 666609716033650700) (lf 3342663) (lf 3342663))) (node (node (lf 55528894275619) (lf 126455380754476) (lf 55528894275619) (lf 55528894275619)) (node (lf 1605772) (lf 9150593972437638709312) (lf 1605772) (lf 1605772)) (node (lf 13503516619794991923246) (lf 1103509463061299236) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 101165136658454) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 1032199) (lf 909828290939273254) (lf 1122313)) (node (lf 12953460881) (lf 16644030584) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 1026940570264436826) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826975096895) (lf 138003608223814) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1204243) (lf 1026940568519524363) (lf 118753162035270) (lf 1204243)) (node (lf 8523341879) (lf 1116992771199516724) (lf 8523341879) (lf 8523341879)) (node (lf 53332689952801) (lf 1130488178260787212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 6125057697579801018376) (lf 3227943) (lf 3227943))) (node (node (lf 12684796045) (lf 1116998268757737496) (lf 12684796045) (lf 12684796045)) (node (lf 1646665) (lf 8634031089679745056822) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996386) (lf 138001058578458) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3490133) (lf 8191029990041315360788) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396644407632502259728) (lf 954873080621727816) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 1103509463195516966) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 8191327228716233981974) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 105562176487448) (lf 101166478606368) (lf 1138821)) (node (lf 26941055131685) (lf 12885934144) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 1053952272424058952) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 138000521019440) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 9060401204) (lf 972874282441506864) (lf 1155085)) (node (lf 11437512784544503578662) (lf 8633941012189639344172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287955625000986) (lf 137997837049864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122309) (lf 12885426200) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115490054320) (lf 1117009263874179124) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789603) (lf 1130485979774369812) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 972878683709308936) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 125351037157400) (lf 12819095703) (lf 12819095703)) (node (lf 99135754527527676485877828) (lf 7822320312737077985344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016073) (lf 138002265882656) (lf 16712016073) (lf 16712016073)) (node (lf 3490145) (lf 855765298430066708) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 11543830572) (lf 122052099489824) (lf 872488965)) (node (lf 97318390243469) (lf 136353669906516) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 8634103163766457532500) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 16443179088) (lf 7986798679) (lf 7986798679))) (node (node (lf 253959) (lf 900825487650652224) (lf 111063023091786) (lf 253959)) (node (lf 9076653869361651826838) (lf 1053936877918928940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1130493675550572552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 8191020976244990836744) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 1008900880973791256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13490495683) (lf 1117018059967332404) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076771388835266596) (lf 1130488178931875862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 999873890375745544) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 125352782102552) (lf 3422904355) (lf 3422904355)) (node (lf 12175328519692063694858) (lf 1026926274868330560) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126030764498763946) (lf 1103486373316771876) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3457387) (lf 747680004065984534) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 14630469643) (lf 882795692287361060) (lf 13221601413)) (node (lf 7449600047) (lf 126458870415456) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348761) (lf 1117015860944044118) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933496) (lf 1130531062570352702) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214731789) (lf 981901273039798283) (lf 1044939574134571070) (lf 2214731789)) (node (lf 172626681348122) (lf 9150620983040286703660) (lf 172626681348122) (lf 172626681348122)) (node (lf 123160269373646) (lf 74774643081224) (lf 123160269373646) (lf 123160269373646)) (node (lf 3293467) (lf 8559982879317617229832) (lf 3293467) (lf 3293467))) (node (node (lf 10330573015638421438472) (lf 981884780365135896) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8412670170696942895236) (lf 900819986804178998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 1103500666028621846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 828753600296828940) (lf 3260747) (lf 3260747))) (node (node (lf 125905692565667) (lf 12214255668) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 1026926276613275712) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 134702523793446) (lf 16040911055) (lf 16040911055)) (node (lf 3473785) (lf 1044936278686892054) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205138888510980100) (lf 954857684640038919) (lf 1044936279760633894) (lf 9740205138888510980100)) (node (lf 434227) (lf 1026915279751774252) (lf 434227) (lf 434227)) (node (lf 136904298930389) (lf 9150639022727563657306) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563509310) (lf 138004682096710) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 1053962168901124186) (lf 1044953867785797702) (lf 1812127763)) (node (lf 105565935550622) (lf 981890277923356724) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 1130493675819008012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 738665110377365512) (lf 3162411) (lf 3162411))) (node (node (lf 103364428988556) (lf 981894675969933336) (lf 103364428988556) (lf 103364428988556)) (node (lf 40136939708425) (lf 1026920777310191670) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365787996326) (lf 1130514567479771162) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3424599) (lf 81369229426708) (lf 3424599) (lf 3424599))) (node (node (lf 100066766635142) (lf 119858981978166) (lf 100066766635142) (lf 100066766635142)) (node (lf 1513262256791027728) (lf 1035937872303800392) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2023669) (lf 134702523826218) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 828753601236353050) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 119855827861528) (lf 96762392346656) (lf 1138823)) (node (lf 26941055082509) (lf 123158724870216) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1026937269984608340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958517) (lf 138000521101360) (lf 958517) (lf 958517))) (node (node (lf 1206988890464952330) (lf 119852807651339) (lf 104465953325118) (lf 1206988890464952330)) (node (lf 101717107957927) (lf 900814489246040108) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 138003608412254) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 8559919828922833928200) (lf 3293449) (lf 3293449))) (node (node (lf 116558232961156) (lf 14630469656) (lf 116558232961156) (lf 116558232961156)) (node (lf 5570601027) (lf 125351037157428) (lf 5570601027) (lf 5570601027)) (node (lf 15772442819) (lf 1130496974890811412) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 855758700689211400) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293663) (lf 1008926169741606936) (lf 53330676293663) (lf 53330676293663)) (node (lf 119310502109321) (lf 8486403099391829803072) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564976683) (lf 138003205521440) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 81369229738004) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 425995) (lf 127550328799264) (lf 1409392645)) (node (lf 846773498580123788) (lf 15301640278) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 47834326425623) (lf 1035944470984310868) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 134705074077790) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 105561572507659) (lf 127555697705040) (lf 1187979)) (node (lf 136352328261814) (lf 8412697176895033917484) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701903) (lf 1103478674856214536) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 6124994647185017716744) (lf 3277077) (lf 3277077))) (node (node (lf 819742003734659206) (lf 1116987273641295896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15369543875) (lf 1117021358502264884) (lf 15369543875) (lf 15369543875)) (node (lf 1099005867797004484) (lf 1130496975025029142) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195205) (lf 972852292208951304) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 14698504387) (lf 8265123235300205346880) (lf 14698504387) (lf 14698504387)) (node (lf 7315742765) (lf 137999715713060) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 972859988789952534) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 15033171979) (lf 999889283538616356) (lf 1105927)) (node (lf 11215908654132681342992) (lf 126459138850916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 1117019159478976598) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 1130525565414785092) (lf 2056411) (lf 2056411))) (node (node (lf 3288473609) (lf 119852807929867) (lf 999906875724578884) (lf 3288473609)) (node (lf 1564735) (lf 1116987274044571692) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1130522262853320712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277089) (lf 101164196823048) (lf 3277089) (lf 3277089))) (node (node (lf 10404368998033136959498) (lf 1116992771199516696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630151028807) (lf 8486403093894271664182) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 1130531059885998102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211601) (lf 76971183226892) (lf 3211601) (lf 3211601))) (node (node (lf 1026915284114751620) (lf 704564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1053947874377547840) (lf 7449731147) (lf 7449731147)) (node (lf 1949928) (lf 134701315047462) (lf 1949928) (lf 1949928)) (node (lf 3219847) (lf 882787995034877974) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900799099506311300) (lf 981879286095626284) (lf 972868784883286054) (lf 900799099506311300)) (node (lf 417811) (lf 7379517379178834346028) (lf 417811) (lf 417811)) (node (lf 123159866671304) (lf 8634103170363527299168) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195139) (lf 1130534361910591562) (lf 3195139) (lf 3195139))) (node (node (lf 5570256915) (lf 123154363039840) (lf 1044957166320730192) (lf 5570256915)) (node (lf 12819284126) (lf 1053947873035026484) (lf 12819284126) (lf 12819284126)) (node (lf 12986944727638820388896) (lf 1130507969470382092) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3440941) (lf 828753600028393480) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 1053952271081603096) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 100064014549046) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 1130534358689366042) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 828752501322055700) (lf 3391835) (lf 3391835))) (node (node (lf 1035927981061849222) (lf 128655075131446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 8265123239698251857992) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 134701583482922) (lf 2007219) (lf 2007219)) (node (lf 1105931) (lf 84667764621338) (lf 1105931) (lf 1105931)))))))
set_option maxRecDepth 524288 in
private def p36532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c914520180c64802914c06d00f9489e031803b01ba051c912c073244302f48e6d1cd0d2d484e2208132a34b01b415081f68dab1eec36a4dbb9b7632dc1bb8dbe9077199c32e883b2426023c8d280bf244208f4911c1c10425488605f81e51c8d487e18081a283cb0c3c15082f8817f079405f521d851a0c0490b51e9a292097a05fd1a51ba237cc0d680652426023c05f883b243a389c1178e0d0116093490f91e905fe0bec146830f03d61bbc3e691c70d6603441e880bca3d320ec909822f1c1a0934045806503363a548e480bd0d661a0c37791d5051a47a290fd2131b4e02fc06e8ceb009644c28f4d1e905f148768d28dd11be606b4909808f10760854333865d04b208f4109802d23f235fc044921d23b2038c6d3521d8cba484c0478213004602fc1e891c901a2066c74a51d9848e019405e91d10d660c0434182f90dde0a340f551a5a42620ec10a8231046e3834713808b048a47640bd819b032e3a546b08da72392018c07180bd0d661a0c37791a51be647448ea921b86020a3417c51eda3da1baa8d2c06d037246940fb5219830a04b28ecd1d91b4d485e12f914903d548563ee86eaa3b3484c41d82371c4e08c47068055017e199c17d831723b244c467552138cce484c0c98174a42720ec90791e905f548463ef86d0a41f199c32e920b847e090c904c093241502fe41d86670cba02fc06182fb04d2482411f920d8486482e0dd8212a41302a441d4e638cbe0f1c73b8e631d160c6c1b886871d2a481e1f384e08eaf1f743a2468787aa019c0c480bd0d5e1acc33e86830eba1d241f784b706c91a063ef86b08013057c36886d50d021a1c3588757017a00241d9483b9076391a902c6d9034947fe07b806323fd46de33391b6a4070bec068830107a2068c05e91cd0db1471e306860100d601b415a91c69077479c706883b00d2032c67582fb061e369c8ec8e26907720ec713830f23fb0bec8fbc0c304e120ee8f38e0d1076085c6e882191a26369c8fe8ceb23b3018407191d9048a022c8fb819b032e064c74a8d611afe47240a3920181ee02f48ffc6af0d621acc33e86810d061b6436886c3034a057c25b812ea3ef091417f82fb05460c046b0814723ed47f602a91fb81d201f28fcc193235147de07191d903461b7c343870904c947d60328147025a07ac8f9c6c523e31eec37851ef825a01cc36091ed8fba1a5a35dc7df0d7547ae3f887c2a3d30c3c72351e78cba4796049820ea27b025489e51c38d161bca41dc65f13aa272441d819b23863a5241dc83b05f5478e025807ca3971fcc3d9c7e50f6520ee72383010cba274441d91dd1c1a081c41a883903ca0c3c6d38e2701c647441e891caa3c30a8c09b51df8de602f434586b6a3a7197c8e951dd8cba083a0f2d1d91b4d07760ee801b03c9476e1cf91bca3b305ec32f817d02fe35fc6b091d78122474a05bc0b9016e47560d881eaa3a704240b351d184be473e05e8703239b1f7435751cb8cbe038c12f87030e1219f434386af0dbe02f48e48e9509ba138c0d351c987c239da8e3c0cb05fd47164ea89c92387130c4e351c181860bfa8dfc1b903ed46f60348080a37710b408f51b9896a14128dbc0ed236b0c5c17d51b38c5219d48d8d1130c8946be00e803103b546b631886750d2b1fbc34a91ab8fc219928d4c65f234f02440b351178c52445a8d2c2a11c8d468e32e85db019e0bea390c625068610ba349c6930e4145e68bc8722838b070c0e28614a343107c3b786490d231a443ec519f85b64676312866aa337029c1e751998c56160432251978c5219da8b6d16d0e4546563e887118fca1c42347c7d30d1e1cdc18251938cfa1d741f851918c6e463e1b08444a2fb066c17d44fb8cca13ec8be87e2a31b18fc31082bb0cb1462e3cb86910e720c1a8b5c62122d546260df80328e671a5439951878c6a19da8c2c1a1060d1c6e3f8871aa307165c2ef518189ee45fe3b4917d8fca1e4a389c713060e1a3c39b517b8fde45e63f8870ea2ef0a1c8a0c66522821c4a8bac6190c9145ce310866aa2e304a414c47c78f8e17d23b5c7d50ed51b3e34886ce8efb1d9c3f8877ca2df1df48b6c7f10f9d45ae2c58654a2d318842cb86548e3f1a3c38f8298a2cf11148b2c7670ee71fc43b951638faa1c4a8b0c26f01a1457e31d84570252111a8aec6090bf644828adc34f079145661e183c88a7f188c29f51578c6a0bac14b51558c3a11341fd841ca2a701a48a8c0ed00f9453e03483a3010145368a68f3f06f63cd28a6c38f1e860dfc799514b84c2452637587dd0e050e3e1c783791e71451e3a591458f761b128a1c6650f4245063ea87e6837f06f40df8614a27f025432e8ce3227b0f9c1e2513b8bbe44e61f580d0a26f041c20751359f623dbc21d8fa2a2670f4c1f9513180d201f232dc47b0cb544be310865aa25b01a4076807ea25701a41d0807ea2531f743ae44db99aa124467144d789b6033c26b51278cca0c143f187e50e69449616e866aa247182c2fe912185b619aa88fc7f10fc144760e0820ca2371864323853322331f443cfc7e50f3d445e32391158cea444e3e791118fe21fba887c6190c5a1174324510d8c3218bc324510b880e102401951098c3219242f68284a20f09ec17082d0a20b12b425b83ff0929440e8818b5708d62dd2881c45508b22d6a322c6190c89) (ReplayFast.packedGroup 6 0x1b48df531783260bea98ac0af04814b7630c92dca627175c2ef53118cce09c406180eb261f46a40818178a61b199c985c05900aa05e2984c2e706094c1e333865d04260902911c65d24454c163c786b7260702f4980c3d707c239a297fc7f325fb1f9439252fb80c203740bf81a3025a4be692086dca55346a408191d32552345c97bc14d1a714bd6034804d22a14bce3b287310d594bc6075823704e14bbe3e987368d1b1a343b252ed89c6135a344c78f0d114bae32392e98cca1f443f287e2a39b02f48e68074a5cf012c0bc4d9f9b3e34e40a98caa9b3f052c0a48cb29ab335646cf814719bd4b9632982c2a5c7030c0659244a5c301ac080813aa34318641fe8469095e4682348c6910edd4b7e18782f8a5bb18a432352d98122197c0b38667005a006408181db046e05e23bfc7e50efd4b5612c857b1487170c2f047d38faa1f4a434c6b7017919266b891d31a8d17e632e8a6d0cce290c16f82e705de284c4ff831506260aec53589e9124e1864314827725ba4b542fc82870e321cf43ed8649089211bc2838a588bf3197449388690cce17e4305810f022a053451a843302e605e402b91d301d601f465552d5857629ac30c892713d24b548ca92d8a5bb19745368a4305de27fc33382df05ce284c18989e904ee0aec53586290c32197c5278d6323a634e496f8d19050e040c38c91a90e7a06543ed8da10c9212ec22492dca5bf197449386670bf2182c0878115028628d4659843302f2014432e8869124e47ec0a18cb2a5bb140c52c52dba3a635ba94cc7790f321fe2521c65d0cbe293c5368a430c66130c33b87f30fca1c9494c47698fca1da296cc61f02820a1a96bc61f04ee0a1a96ac2bb14d6249c31481490c914b4e1e28e4ca5a3084c6fd4b5386022d4a967c65d15ba0b9c54b4b93861e35ba5a9c65d16a60b841778bde96a719745c982e716a51cce18287238e661c8a966c633097a19da965c2770509477604891dca593064c17f52c78afa446a8e9c19123a54b1601b803919fe05a469252c384f60bbc16952a9828e050c68c529985a609dc4f451c58fe21fbc8cb51b79ad2168c6bb51b5818646da040c04f0101136e26d8cae816f471405b866704b246d2263c15b098e35ea927c5670bcd471605b865f033647147205213848a091c6e951e980c63824700924f031a484a41cc321002513161f08de0816f096405b85e31222131441c819323f20bfc8e980190542020469e8d85028e32e241cc66702e513163338835098a014c0ba4835820647e2262c2590bc60204916810f106a20e432f89c913aa170c16f89bd0c3e09dc14387190e1e1cf43f887fb0e460b44169824502b6473c2628678a3c3187c94c40b7816e4aec12c92a9010301a432e807d010203142ed858d0bcd02de8f480b723b301ac0cb91e0816f479c8f491f9245e4aec91680b722964762960c65d249349242ed51d9997a361c69f81471221452e12380650cba06c48ec83d10bb6151c8a5925ea3d34aec91680b723ce197496080cf0bb6151c013802f0cbe197406783c5048e079c0328161245e27244e891cf075e47a2960c02f004e4aec91680b7048e079c03291e70cbe197417d83011392274441c91d107a20ebc2ed83c50a8e47a693e8e02816f091c8f3817b01624af417f82fb051a0c048f480b6a57f365c0bf8d50a53309dc94c528da51a34dc0be8d38a57b05ec6c3817d02fe35a48e98d3ea57709642f15237a46e4ae603286b50de202f42e581f2a53f082405e86810df11bde3ee86f6a29f013c8a74683828e01ca33ec065049602f435986830dde1abc33e8703253d4ade049865d041e084c10a81ab23b14a7e94f91d4a56b00dc04d52b3a4764752958c7cd0ddd4abe69f8d1f197a4ab60a1812ca557087c10c8daca553199c00c804b23f205d2953c197054604f2952c6dd25471f3434d413d80d604f2944c06525114a862d18de4a53f0a3417c830104c94a760a381a2a537018c05e923d02654a4e07780f725254a66142917905a54a5e3f88722a52b0c9c1e75293a3f2359a948c0cf05fd4a3e30f8285232a191a923d2470d494a360bf81851ac54a2e37c9247a48e0982944c03900e54a1e6f285571cc94a163ef86a4a39f473c1305283851a4752940cd6724ff155c6ba511f8bea199488f87c28d2b1a5433b51eb8a6617d48f5879ca47748ec377527d9bca335492f80df229549ee0be9279817a026c93bc6af0fba1a8a93ac667009601340bb5273806e1a2c03b81ed0d2e004433e874506cd49c61ef83e31cc91d363a7868d817a1a3435c468b8dd61bcc33e868b0d2e1d34918526f8d0649b635980bca4d702f435786b30cfa1a0c34b8749246348c403b5269817a0d9c35992678f9a1d22932c231041d498e03280671bc149860d58212a4bf06c40f6525d864211041b6525b8cbe138292cc55706cd495e0168212a4ab019432e81eb23aa06ac1098df4a4a7168c19084910771474e04891d2a4a31b0c096524f81de03dc8fc8d68a49b03dc91c524b80e60004096524987a24742923c7df0e094916026807ca48748f405e5239a47202f2920c7cd0d8548fe2208d44a47b1b0c91dc7cd0d6548e635a9237a28a04b2385c68b0e1548d69198d7b031a34da919c1850312356a918c00506cd48be044808b1ad148b607380df19b548ae3ee86c0a453)) (q (ReplayFast.packedGroup 6 0x2e140bd80610cbe1abc35986b50fba1f343dd86d90d8604b409880f11a324d940d284bd1349346667981691a31080e99a81590bf205ec030809701aa1a0c10a8203043602f435787dd0db2487c352c1b9261a076a341c0d503fe04ac5c2819302f6018404c86a70d4a1f343ef86c30d6204c405e844106d3093c72541ffa66a04ac5c28195032605ec06180611ca6368470480dd028e022c12781ff017a1abc35987dd0f9a1a8c36c86c326aa04b41808303000203c47128d2f04e205a410a80991a1d07fe0ca8e6f07aa3a12095cb85016606540c9817b019e032c06380610cbe197414686831bda394c6d0933501ba051c704808b049e4dbc6e6803b035e489c03986970fba1d1433d92251cf60f14737803106320c9c0ff80131cbe151c095837706d148961ed8e6e8d072e14059819302f6033c06380610cbe197434193391bb636140a384c51b5a36ec6e991dd0426085401883c51bca023491287df0d4a026467c93411baa0c0c12491d0a44b1ac436d80bd05d2068a6ddc0b31b5a13145c28d85028e064c6ed933902f60184045824f244936b601b803919f205a468e4683a6022e140c980611b761d143ee86971b5a00ec9b886831b1d4dc66d6803b1b761d143ee8697266a2e1403093711b0e1a0e06e8682a6e7095c70653719b761d243e686b302f60184045824f26db02f49b0c0dd237f03846cd4dad9b761d243e686b3051a064c0bd806126de36b46dc8d830116093c06e80bc9b7f0c0c1324dbb851a2e14065936d26c246fc06780c700c201bc32f865d1b860f146df8319064e11046dd83649b5b4cd49b78daca6c34db499a828d170a064c0bd80cf0196031c32f865d03ee00c41e28d971c9a380c0459360a6db4cd41468b8502b217e40c9817b011a4db42d18dfb1b0e095c9b792271b594dbe06591bea6db0a345c280cb00c24db49b7854724ba46fc6df536f819e032c32e81ff0bb606e46e8536d811a4cd45c2819302f6033c32e936d0bb6023499a80610a8e49747258d9526c238029b6ce591b4e38349b0c24f244d48c61bb8366970b474c0ca8d5b26b2064c6a380b31a7a4cd469f824f1a7203740bd8061011602f435b878f0f7a1acc3e687490d5e1f7434b81590bf2033c06580c70cbe19749188d610b4635441e28031170a4d762a381f8a463033c030865d0bb622b42a38d4f1abe0e0c918526189de0fd25c2c6710ba122b6067865d0ace176a059c1950326474c0bd806101662e1469c8d471ab603741299359115a4d7405e86b30f9a1bbc925c0c70cba47540f592611a7d22b68e98193170a351c1298d3901ba02cc306860103ce0ae40308667062a350418188ad26c12e16037924b170a4c1606e922d1b112e16059819523a605ec0308b8504a647bc97b81471a3236840b48cf3010e4dac98286f2a6d7031c32e91d503d64d8e9308d86a3df018434f878f0de607ac006800323dd492e059819502f6031c030865d170a094c9b593631b42051c34f878f0de647540f592611c111a7e030869f0d8e492a9b5cb8504a602cc0bd806101ba03546798169268234646c3814301e247548f9812ca6d30f948e453638166474c0c9860d0c02079c15c936326d2280a91dd23b03e14da605991d30326183430081e70572065426184bb0a0a2dd29b1c0b323a6064c306860103ce0ae432f89f6970b02cc8e981930c1a18040f382b9032a05ec030865f258a363c72980dd028e01cc34b869b0d3a1f743e687bb0d821b749b28131170a12f40d24da5a6c636929b3c65f05ce2e129b2c6df0d8a05ec0308147026212dc0d253638bba369a9aac17b2539345e9aa87bb0dbe068a059c0b30326474c03086671a72351c06e82531a2e0c549ab830326c20bbc45f5361a3a634e40c98d47060606546ad935902f64d7e05e92b58d5e1f7438182649a2f474c0ca8d5b26b2064c6a382531a7203740bd806126ba02f435787dd0d46345c95a8cec9a2f474c0ca8d5b26b2064c6a382531a7203740bd806126ba02f435787dd0d2e05a468b8039029a01ca9aec08b010e34fc9a08ceca6b30f846a740b38326018414992c51b1e03740a380730d2e1a643ee87df0d5e1b0435293590166091c1268e131bf647749a08215013233fa9acc1931b1e051c0ca8e5302f601849ac8d2501e204bc9adc4411c954d660c98d8f01ba0654729817b00c205a467f808726054d5e70982931a81487e0bd80c30cce09046c1921f04e14d5612681b10116197435a86f1017a07cc2a385c70bb6472474a5353a4821b4a340c013017a1a0433f53518c1a18040a681471a463514080806b027204ec0cb82b09b6319746d892091be94d3e15192dea69b04049a45347a68e35fa997c1bb265d4d2e035813aa69301ac0cc8138a68f0b3470647418f9a1d029a2c1dd03c206ec11f51d9820247623a7c7310e9d4d0e15c82c2a683023c32e822f041d49de93b80bca67f0154118933d8376076a99dc6b1017944a605e83f522521aba99cc0dd1b094cde07980f11ace474c69e53358126488a999d2ef06114cc60758270a65f1974049822b04214bde0a192f6a65b4a940d151a584d608fa6cfc1b9234935666cf8d58a65703dc994c14725f54c9e32182c2a647018406a9322a64b190c1635323813201d4990d2a30d4d4c7e07b812ca63b12b41ff84b7092d4c6e25b8c82a633) (q (ReplayFast.packedGroup 6 0x180406786090cba1aac1818d4119da1b1c0598d370112094c06e817b00c21bac379878f0d6e02f41ec870987c639a2375c25305c207aa355c12b033234f4363819b1a8e094c06780610cba1aac0f685470bb635842ab8d4e8d8f031c32e81ab0362084c69f46ab80c204ac0cc819b1a8e02cc69b8d3d1a72037436382530dd61f7438186ab04ca4d5a355c199025602cc69b819b1a8e1bcc3c786ab0e1234661668d3e99db358492185da8e1302cc0cc8d37011234e406e80c70cba083c9a082150d3e33b2363c08904a605ec06780c70cbe197492586f30f1e1adc05e82cd1a7e084c01883c51aa20f4c6aa412b82561c243638d1905be0484059819c9a33346494e41f19b0607c294ec0b31ac51b1e363812b1b1d4a4e067925f8cba176c3048601248717742ba514984aa018406f935e9b5b091c067865d0bb6151c0f68d83a2920992363c12b1b6a368436387090166358c6d68d83048e09346c48d87244b09ac8f34d838166358c044817b019e031c030865d1b1a0c3c6c480df1b06369c2ed854704ca1c1c3e686ef03da497c9b151ff8426361a6c1cd8907ca4adc33e8d868d8f04ac0598d831b6a1b1c6b14db58336363a363c1210256360c6d083010e12033c063865f0cba36b436391ff048e09346da9356a3ff1bc4044817b019e018432e8e4f01c20f5c05e86b30f9a1bbc0f685470bb639642ab8e4aa3e31f943e285f48d8f1bc407b817b00c247c40f586f30f1e1b1c9ad8132a3e3033c063865f0cba091c1268e131b6b37ec109934100620f141e54dad81ee1c24095806105f20a346d68db5048e09346c48d871b774d041e54db580c203dc6d68d97092202240bd936b0de61e3c36b815e9b5b05ec06780c70cbe19741e28d950062110410981331b0e1b1412691f123a9360e38481210c1a180416f829305720b9c5014d1984a602246ca8d9b02f6018432f80e106fa0f5468bc0bd0d5e2d4e3ee84d70eba138c1fa47098256361212fc2e126cd07be32f8b4b05de2f1a095c12b04be07bc3848b53051a4b7c6ec4b538256097c0f7929326511c2612f819b025607bc067865d0bc6176c2f38ded0b1a379c2828de109de11041be8bf283df066c0a380dd00c207bc5a986dd0dbe1f343dd869b0d861c24039814702f60184000812f1a2e38942208e169a2f0374123826496a705ec06e929c83df07bc146819b028e03740bd92df1c822d4c6da86a50d361f3436e81a909de38e25a9c0b31ade02240a380dd02f601849978df923fe093498141ef8336051c06e80b302f6033c03083af265617e40f78d6b1aca4cbc68b8d688d4b018401d807284bf04ac0a380b304be2d4c3528d7096a705ec12f8b53028e037412991ee970b09ac18a4b5384be02cc09581471ace1a9607b92fa84bf04ac352825f1bb50bb6951870684bf2d4c67c80b31ace04ac0a380dd02f6031c32e81a30dbe0bb416687bb1ba61c241079341042a097c6ea4b538166359c044812b028e03740bd80c70cba068c36f82cd0f76374c3548763841e1b4e10a869e8d4b0484059819d028e03740bd80610cce197c1498d71011203dc0ba86d303460c5436e86df26821f343dd8dfb0d361b0c35a8763049a04bc05e84d709c61a9403a835d1c951a9601e8e49078e393c8998e4c82570c0409586d30d49238e0598d7101ee02240a380dd019e031c030865f0cba01d434b87dd0cf6004c18c83c51c9a0c8472546f1818e19740d581b125a11b4e14682f90526051c06e817b0de2069436e87cd0d361b4c727837d1c951bc6059828d05f204840ce865f25d91b4e0a380dd00f7018403d46c1a5da0692352c30102560a3417c82e11bb51a7e01b809883df051c06e80b302f6033c030865d035a47bc34f82550f1e35fc37981ee875f051c06e824723dd07be0f782038a8e176a098ce0d265e3742095c12b0cce02cc0ba8061028e05ec098931f0d821f7434b86c50f761bc40a380dd02f6033c030865d23de01cc123824d04aa000c01d8db103de4d042a385db1c1904c60a380dd016605ec8f78247049a35ac9a08d688257199c0598175028e0374090817b00c2359c04480f7263e1b0436286c30fba1eec3e686970d6a1b4c0af812b1bca0f1c6f08de71bba0df401e8074825702240bd860d0c0212446f6819b0572376c5a982e3075e02f2059c17b019e031c32f860d0c0219748e98193032a02cc5c2812b02620ae499c8ddb1bda36146d68dbb1ba64774109821500620f146f2808d04060c0c9b38dd526ca4d043dd8cf90d520262101c1471b5a4ce40d192fb0dbe4cdc3dd8d1d0d5205a40ffc09919f104c65c28195266a07fc10193010261080e0458d871c0211042828e0709de238a098c1ff266a04ac5c28195032605ec03082031bf6361c06e81470d4a02f435981310f9a000492846a5a66a361c2828e071c0213bc22082f118b104c65c293351b0e051c06e81931bf607fc06186af0fba1a8c36c935506020c0c6fa827102621a0e10a809884072e140c991d302f601849b0820325ee051c6c78d19049e00dc05e86af0fba1a8c04c821504361a946c14203a6c204ac5c2819302f601841018001258a04b41279242840701bc10193050326080c90f81ff02b217e40bd8061017a04c41028682a43f093c1228e12840707fc0ac85f902f6018410193610262081c05e41318256) (ReplayFast.packedGroup 6 0x48bc0bd87490f9a1acc05e824f07e2381a5e3c061018e033c0bd812b266a02cc917865d0bb6151c4718383228e197c928926b07ea138c5e387490f9a1acc05e824f09ae38225e3c0610cbe0d9c19084d7178d49ae47180b302564cd470382cd1af1494603080c7019e05ec0959335016648bc32e85db0a8e238c1c1914724c2381c1278e90a28f197c32e87610eca1f3439887490d720d9c05e83190642093c894c3c51c05369e9178d691af2093c5a9c4ef2251238e262812b0166238c6b881e51add238e26280cf0cba176c2a3812b115a170c12c817b11c6395c744819703360df46d38d5f228e3a4a471c8e316a6363a8efd1930e892d4e262812b03ca3632471c383019e19742ed854700c2197c8ef84b503361b1c72788e306ce2d4c3a25231a5da0fd2471c0050022238a8efc4c50256477c72991ff83ca39028efc383019e19742ed854702f601848ff819723be451e07b9146a3ff033c063865f0cba393c27783f50ec21f343a4836706320c8496951df898a04ac059819d1a8b07946a251c9a5461d828a3c061028e1104097914706d546fe1c18e9180c249aa5e3c0cf018e018432f865d1cf60f147378319064e2f1a6f8c011076936b6220929a9b0b1f3492844c5898a178a45fc147263d1bc69388e7707b639fa363ce530332351a262c4c502551aae35780bc898b22b42f3413ba43e09246fd412b816605ec03086ab0d8e065c45f812b1ace36146ed8ded098a022406e80bd0d5e1f74381813b1b7e375209dc12b1b0a03740598d67011222fc0bd80610d5637b426280bd0d5e1f743ae813b0bba37c46f384ef07260fd2095c65d02761aac063806102561bc46d080dd252638941818dad035606c41098e088de322fc067865d0276176c2a380b302f6031c030865f0de2358c06e8e912292084c01881ab078a1bac0468d76a29348bc6b48e9783621baa748c3e11ae91bc645f80cf0cba04ec2ed854702f6018404486f11d2246fc37583e11b293a46063865d035606c48ff46f1819e197409d85db0c121804378857b0ae9391e2ee8e888de30374044812b117e04ec0bd80612526391c3788e5f817a0c0c95a4e478cba031c1f08e17060636b40d581b104263802378c0b30276391c04485c31b4e22fc0bd80610d1a1bc2723cd6b1afb17746be4da79b4a3622378c13b2526385c8ef8e1e825722fc067865d0276176c2a386c7032e1aac095817b00c219246c786f11ca6022406e93010dd5366e2ee8e56917f1b1c0cb80b30cce22fc1298247049a37ec92c8e12917f1b1c0cb80b30cce376c12782491ba649646ea413b8d8e065c09d86e58dca095412b8dda8dcb37cc1298e5882774d8436381970d5602cc0bd80c700c2197409d8df31afe369c72c8e952392022405e86af0d661f743e686970dca1bbc45f8e0d0426083c0d581bb042a374401d86a50dd607ac03b81d502a60a342bf8e471d224b9474b48bf81660b346bf413ba6c21b1c0cb86ab016604ec6f68e531af622fc676c2cd1c112f1e9188e5e917f02cc6bd808902f6033c06380610cbe1974109803103560f1473d83df0dd6155c737413ba6c21b1c0cb817b00c2199c32f83e502760c5467688bf011202f435987cd0e92366c8a48d851bb637946ea8671178d45268a48667032e0c54063865f0cba06ac0d686f1042636c43388d871c062f1e1818491178d45261f2817b00c2022405e86b30f9a1bbc3338197062a1bac0f58557051a392c338927f2292365c248825ea4ff19c48a4830324fe097a8a4c08907ca197c5e3914924ff124470d48bf8cce1b1c0cb831507ca02cc0bd8d671ae2358c6b58671060622fc8a44ced8d8e065c09d83e5016605ec0458ced1ace35c46b18d6b0606452209dc3e526c202cc0bd80cf018e018432f865d027617e46b3927f245e46dc05e83c50d664a046ba8319064e1f346b98749246149fe059817b018e018432e8213268206ac677808724fe1baa09dc3e526c21b1c0bd80cb018e018432e8089017a1acc3e686ef19da4a746c28d87042600b49b5828d02754a761f2936102f6018404480bd0d661f343a48ced1b361ad43dd878d0d5e1f7435186c7032e031c32e92d10ce24a742488e03041e4d0410a869f1a0d4b4604480c70cba37ec1079341042a1a7c67f529d82f6133c2778e070166199c92cd34102e9492e10981ab03d933de34f8cf6a487197c6fd8e030ce2124463a4d9b819e031c030865f0cba0f140188319064e084c6fe8dd31b363802676d36119d9366e2ab923099db031c067865f0cba1b1c0cb83e502f6018404480bd0d621f7c3aa8ced078a0c6435987cd0e92490c6c28d9b1b2a0df492c52438d8e065c1f2817b00c2022405e86af0fba1d741668e4f1c96477e277837d07dd33b604483e5059a393424885a3076d1b1e09580b31a6e1aac6ad80c7019e197c32e86c71a7e084c01883c51aa2124469c8d550a0a13bc52446eba3be07b2363c12b0d56356c9ac8d3d0d8e02cc69b808902f6033c030865d049a33b46b085db0a8e07b4379878f0d6e1baa676c12b1a7a09343558d5b26b202cc69b808902f601846768d510922168c69c80dd017a1ac43ef8755076d33b60598d37011205ec06780c700c2197c32e83c51a9e0c6419385571a960ddc1b387490f9a1acc375c0bd01ba34e2355c12b033234f40cd8d471a72)))) (q (q (ReplayFast.packedGroup 6 0x2240c4809d265639641288061017a1acc3e686ef0d5e1f743ae936f098a02240c4825100c202f4731936a898b02cc26293719c960bec1878e30a6df4dbc7344e638d5e1f7436c80b31cc64d969b28d9589de36529b5c0b31bb64dac17d4e638d6e1e3c3de82511cc54dbe12880b300c2379c72781b10aae0bfc14681f2a6cb392c17d8301034e3652995c2cd013949be07583ce898b0df425d83ee813b02cc04e84c5266a37ec17f82fb051a0ab41808d3f2656361a262d26f003e027472c84c501664d749b286e50496095417d8dd526d70c3c6ec53658cba0254107821526d206240448061017a1abc3ee86a326c9396641d8e58a4df027400f9369031202240308e0d1ba637ec12a935d24de1b0c05982ff051a47a469f92a71bf1027600f935d013a4cd47009367a66a381c1be936901120624030927f23254d7606f80d501c2381c70f93411a15027600f82df0dca1974262809526d206240448061017a1abc3ee86a3013a4d74107821526cb178c9a0869f1a1633e4681837d26c7155c748535d8ce2007c9b4808903120b7c3728061017a1adc3c787bd1c02374c731c5570ba1027604a808901661974706820f042608540dd8dd11cc600ec04e8d12a6b702f435b878f0f7a1742262c4911cf2038400f8e7f26d2062404480b300c24d6c7018251017a1acc3e686c30dde4d741668e4d05fe0a3415684c5117e365a9aec251016637941668e4d05fe0a349ac535b80c219740499223042637940d58255250e1baa9acc06123a94d5e95186faa37f037c1ed91bea6ab05f46d0533987a601841909338a68f018499cc37d06cd4cde99b92329b07360c8ea52e5861e390295ac24f232702f48c986aea4ef018432e9223042637b40dd8253243637328fac0b305fe0a342f38e1b0ace09146f281b123ea365a894d161061e471a41cc3d701c20576030837d07ea12dc1b5401f82b6057495a801f1ab602cc41c8e5305fe0bec146830126523682343d2770131007e32e801f012a197c1f483c5064e0f3c01292e4816f085c05b401f803e124495a815d0166131472682ff05f60a3418093291b2d007e248865f0cba0b343438023003e0094066821322514ad60ae815b256a20e47299337a54e390241cc0890cba0b3470480932446494c1098ded1cf606ac0dd82531b9a00ec742806101c20f4c05e86b10fbe19fc41c8e6ea56b01ac343865d09224ad404a865f07d20f1419383cf00d64b9605980a701a14ad672692a71c691a1e24882cd0d0e380473292538126197410980310cbe0fa41e24687859a056c1f08491011202cc32f865d1b8602541f483c500620c6419383cf24a61a1c938c2131c0d1a1e04480e106fa1a1a929c65d0492034410980eb1be9370e030865d1b2e380c73c80dd0126488c109837d1bca06ec1298dc3243702f401d86b3254601da6dad3351c0d352e74a84411ac1172632f8dfb1a7e382470684410ce2313a095c3c7075102ce9b080b30b9204ac6ba4d4583ca37e25e3d3351bf11ae635c80bc898b356c2488d50825713140cd85c9025622b699a86c086d30da499a8e008d831b0470046c7a4fe352a262c6c7098a04ac059819d03ca172471846c78256172499a8e01032e1b061668e4a8b9302cc0959335245e05ec03088ad178e17246bf8d6925ca094405e45c9a4a64ad45e388ad016604ac99a922f02f6018436086c7017a36d432f865d033a172441d46c7a4a64ad426280b302564cd4917817b0d621f7c368815f01ee35146a346c1a4a64ad45e388ad016604ac99a922f02f601840ae86c1017a1b1c6dac19b1a9737ec1288e588d8f04ac99a80b302f6033c06380610cbe19740ce883b04a2361c69f8e090882124497d8e030d8a0f143dd8319064e1d2c1b283771bf91b0695a817b0cbe1abc3ee86d91a9612d40cd8db50d8e051c3604d4b8d661f3436186af0fba1b6492984c5025602cc0bd8061033a07946c68d4b028e068c90d931e9a97494c5e3812b019e032c063865f0cba356c2488d51078a49c41938d4aa4a74ad45e388ad016604ac99a922f02f6018409081970d8e37ec72c8251017a1ac43ef8755266e494c7265337816604ac99a922f178e05ec03092b5115a39646fd8251017a033c06580c70cbe1974724c3c524e20c9c72445c984a234fc70484411896172462752b5978e22b4059812b266a48bc0bd806124fe02f495a92e489a34d1c1668d3f1c1219c422084d0a61b10b423f52e5978e22b409580b3019e032c063865f0cba4b941e29271064e35ca95ac2cd25694c162168486a56b02cc0959335245e2f1c0bd8061115a49fc05e86b30f9a1b0c35787dd0eba1b647038d8706fa4ad49308e08a607050c09752fb80c2051c09752f7860209c2976c4411aa14b96095933501664b4e2fc91b71afd4b462d183b8a56b02cc09593351ad205ec03081991a7e051c98f929d85c2068a93fc24f26e549c635987cd0e920c64018806106ee4d741b3526b8cce05d2928c28d03ed2f1e456812b266a02cc1f18d7f1c1a20ec1668e58915b04ac99a80b3115a0f841ea8e851c0e35e40cd88e3859a393a456c0cf0cba176c2a3812b115a02cc99a922f02f6031c03088e3178e3a241be914707e12f1e47180cf0cba176c2a380b302564cd4917817b018e018432f8383228e2f1c928836706320c841e28d96a4a3) (ReplayFast.packedGroup 6 0x2f435787dd0eba04c42628de0826302240c38061017a1ac43ef87550d5e1f7435183e70192007c32e813106fa377473283b70766168c0028682826302240c38061017a1ac43ef87550d5e1f7434b83eb07ce007c0988e651a7a0eca098c2cd0112061c03080bd26c604c2268c4d11a06392a9b8c3d71cdd340e68184d1003e02cc92f93658cbe39bc73b867111f60b349378e00a6bb018405e86af0fba1a5c03b80030dd549be32e8093041e3a4e13680d09a07134472584d1003e0184681801f0cbe39bc73b867114a5340e0c383d10192022432e83e91cca378412980bd0d5e1ac43ee87df0d461d541d98005059a1a0e7009341041e1a0c6814d3d80c2001403b44d1803e0224030865f0c1218041ea837d09a2497c37285791d26394c6ed8e590312155c05e8c750d5e1acc3ee87cd0eba1d241fa84bd1a793a4e268925f0dca0f540448061030e4daa67ccdd3268233e26cdc67118e9352e16681309a7b0d941b58319064233cc9438e7e89a30df41ea801f0112018432f86090c0213447298ddb031234f472c86e50af2155c05e8c750d5e1acc3ee87cd0eba1d241fa84bd06d534f61ea801f01120fa472683210e8e4ce42a68d9a8e8f1d1c2aac7df0eaa0eca268c37d07aa022403081871d261b9405e86b10fbe1b449ae84d1019a007c059926e89a302240c38061017a1ad43dd878d0192007c0ac865d09a2352c93b8213088206ac2aa8d3ca6bb1acc3e687490d621f7c368818706fa0f5400f808900c20d94007815ea66f018435987cd0e9249941b24e9387d2061c1ea808900c23a4c05e824f04a636ec6e94e9387d203341be83d5003e02cc03086b10d661f7c3e686d10e9249941b293470bba49bc6afcd5f0a9a37b42208d3c9abf3a4c2208d5ea5cb0334937c139030e0224077815ea4cb061c0448321059a370a00fd361003d07c605e923d025d04de05980610cba0bec17f85db06020a342a38e1703e2378200fc01f0cbe02cc09b84e0a49705640be928d1b1e351615682fe99e7197c32e81ff812a0f1209bc01f07d6178c059813726e2007c1f585e3016604dc0ff8e4f05f60c3c71c41ff87a2022409b801f07d639640ff825100c2056c05e86af0fba1d7426241ff803e0fac0ff85e2993f092c12a8dd483ff04dc0ff93351a8a37ea0ffc137003e0fac72c83e707a2032404480b300c2492c92781ff2682374c12a8c9f257a1d320ffc1ff02fa33ca927c0970795492e32e8e031c9a083c13582fa83ff04dc00f83eb1cb20f4467d8cf904aa07fa09bd361026d48c603680d09a17342c9a08e06a3ff025432f865d1d230f14193802524de0342739c0b30cbe37742704de99cd217741fa83931ce502760c38089013937761f58e76826f0b3409b4dd1a49e176a689c3eb1d15131632f8d12826f007c262813699ef0f5470344c58cbe02cc9034137803e1314378813704ae061c00f808900c202f435787dd0eba33dc99a8e011a3b4cd432f8d1c9b9b02cc92d4d1d9c0e344e1be923099ef04dc12b81871a1e07fc67b81870112095c03080bd0126197410782150d5e1f74381825704c2385a67bc09304ae02240c38061017a1acc3e686ef0cba33dc6f29287249533de0448061017a0c8467b80930d621f7c33f86af0fba1a5c04480610cba084c00d802d035606ec6d4803b002601dc079838106ee34746f491bb1bb933de04980610cba155c10981ab0dd507fe049808900c202f432e932f2682083c1098215035607fc35787dd0d46022434f8d0283ff022403080bd0d5e1f743518cf7007607fc2aac0610aa933de35787dd0d46022467b4d0f84ae02240c38061017a1acc3e687491c06374c7008c9f8aae4ce47034137803e13143788e0d0126488c16f86e5030e022403080bd0d5e1f7434b8e77026e0df474541378126018432e8077006e00ec68992651ba104c635987cd0dde383404992231be60b7c37280b300c2197409881ad042607ac011802d051a0a4c09b8d608da70a4c8f746b78d6e39941e98e688d6f0f6c1ea8e788cfb09241298dd4898f018432e8de11c02024c92544c58cbe02cc147c3eb09c1027607b82932535007e00f809d1cde0a3c26384c51ca64cdc2a8ce950aa209441f1808900c206c42aac5570dd513162638089030e155474a8e6f07c6094403080bd0d5e1f743ae83f11d090a3e00f809d1d2a0a3c73783e3012a022470492231bda09542ab935d098a394c0c385551d2239ba2aace6f06fa3a12147c09d051e131e0708e84851f007c04e8e951cf60f7c1478e53098a38242d184c70aa337b48ff85e2898f007c04e8e95098a382404481590cba15447128a6d098e19f22a8c0b325ca0bea262c0890166018432e8093244637b410982ff04aa06ac14681eb0de61e3c35b935501790a3e04e828f266a33b2147c09d19da02746f6801f1d2a0f7c044818700c2095c05e848d09261314712809304ae02f435987cd0dde327c32e91cf042a08440d581bb0dd607ac6e685550aa20a3c110911e898b024c35787dd0d460274044865d2682083c3698d0e813b4d8400f85e3003e4da404e84c5059a3964044818904a24d94727937383ca38e29b2c061017a1abc3ee86d901664d949b7c06126d702f435787dd0eba4cae1be83f09cc7018441cc0bd0d661f343a486af0fba1d7441c44c5a6c2007c2f1801f26d2)) (q (ReplayFast.packedGroup 6 0x1974109820f0356085490b426787d6004404480b300c2154417f828d04ce37b47128247017a4acc5e342678022099c100869b0e8b484c1268dd48d37099c059855105fe0a3417d830107d20df4008808900c202f435987cd0e921bbc34d870726b23792383c08900c202f435987cd0e921ac43ef8755003e0c8499c83b90a8e0814960469b80c2386c19083651c2211049538d4084cf02cc2a882fb06020fa4064837d00220224030865d10fe084c107802d037608545e38745048e36a401d80770d361f3438382668e8b033400880b300c2386c6d88321007601dc34b87dd0e8a0d9422081391a812f1e32e80c901660bec180887f041e085403080bd0d661f3437791d101660bfc14680c924aa375243fc0611bea374c123935e8aa30fac064837d01121544729927719d915461f480c906fa004404480610cba21fc2a8821303762f0c6ed8e131b72091c90d4bc38022007c04480610cfa370c47bc0bd0642133a43fc37d0022022403086c1a43e464a2a8c3e90022007c04480b300c237d46fd8249017a1ac499b87df08821b449728d3e802302cc00881e51cd207941e883db23fe39e20f2c3d107aa0f4c8ff8e648023079400893730aa115561f58e848aa3079472782cd03ca36d400844cf8aaa1ac20f2c011016607940c3924a86d3138447841e586d22f1c05982fb03ca007c32f865d225209ac47b820510fd0da60f2855106d202cc32f84e11cdd0da60448061002215441b480bd0d5e1f743ae86c1099e392a360cd951bd115460f2855100224cd46e68ced1ca515460f28011266a01b400f808900c2197c32e85510d8e02f435887df0eaa133c6fd8e5918f2393404a8e48899f1ad43dd878d00224cd400f8d4b0ce2133c16684ef1b0d15461be8011266a007c04480610aa21b046c748ed81a21c26047809507951b0625a88bf16a5154600881e50cba176c2a39335096a0df400f808900c214142a882cd1b0d154632f84ef24c223b48a341e580221b040f28e310d82004405982ff055a0bec18082df2496079499a801f0112018432f8bc310761c242a883e7178e094405e86af0d621f743ef86d90eaa135c2718c791b2e35440a381a898f30c84968413386ca003c19081331aa12f1e00881e5178d15462a88e088e130df400f808900c212d43848251017a1acc3e68749247e197c32e8d0e97871b0400881e507d63904360801101660bfc15683eb0a0a0b7c9259335003e0224030865f0cba1c245e180bd040e31e463384bd18952f0e1f486c1002202cc17f82ad05be492c03086b30f9a1b0c5e18d971aa2051c07b8441025d2f0e35887df0eaa007c0448d3c8e13141432f8d871a7e13bc2208c468d831b047258011266a2f0c360c01101661b040c381850e12351a360c011266a1b04363801f0112018405e8d030d621f7c3aa8d1d1ca60f9c7268d3d86420eca68ec011266a1b04363808900c202f468182cd266a382435787dd0eba3472681c37d0d82004400f80890166018405e86b30f9a1d246818e591a7a1c263848e2a9a7b197c32e8d470882343e625836b0b8a313a681c2cd26ce0042384c06d054a07dc016813e8d83004499a83eb11e21c243604bc3859a3802478c1870312394a45fc4ef0a0a22fa384c70900224cd46fc82cd1c551c261f483eb00224cd4036801f0112018438480bd0bae07f415288f10cbe340c1278bc31a8d340e32f8d3f1787110451d47098e1200441be806d0262151c0fe82a51b1e368469c8441266d1c260089335003e022403085050e1202f445f84ef11e3394c1278e08917f197c32e8c6b18ce081c1788dfa8e1300441be806d00c21abc35987dd0f9a1d7436181310a8e07f414682a524c222fc6ad41318d661f343a49339268e49947264011816604c400883d111e2497c384883a91e30f441ea925b26e121662d18df88023004409880b305f6007c32f885922511d1e05982fb061e3632008c13101660bec187801102fa3632008c011026220ec05982fb061e3764059813105f60c3c180808900c2095405e86af0fba363436c935103450046059813105f60c3c0088e388d0748ec05e401182620fac34180b305f60c3c0088e308d0706249aa4011826202cc17d830f1bb20fac09880b305f60c3c720813107d2032405982fb061e0224008824d0e8e38d4190868326711d1e32e854d0bba09ac1078e0a8d07007c044874680230df405982ff051a018405e86af0d661f743e6875d0e921bbc3419347002207ca341c5c30a9a49846d241318262393c00f80b30cbe1a0c1e884e107a223c49b48e9507c64d92478c3d124bd1a0e34181311b9a007c32f86090c02197406483eb07ce344c7348de71cf215e42ab8c7118ea168c1738d0f17861d8e135820e8d0704c46f3818701120184341925f0dca02f400f80b30cbe1824300857926ca352c2ab88f118ea0b34338926f1c111a0e0c381310112018432e80c90d061b9405e86af0fba1a8c1668e070ec6342a341c1870262022403083e91cf2379c734832104a602f435987cd0e9213441b383831c8d13462a68e468263134409883d11b9904c60988ddb09a202cc32f84e1003e02241f583e71c963964726855706421d1c99c44c58fbe1d52098c13107a20f541ec925f1ced04c626880b30cbe04c427043b781260342098c18709a2022403083eb0dca) (q (ReplayFast.packedGroup 6 0x4c42178c3d506fa497c6e6800304ca4cd4036936101660184918916104da4c446bd8da71ac507960f29361000602cc32f80c907a20fa41f582650d920ec46bc85551cf2474c0b3808d1aaa03bc2208c4f05e21b12364c00307d609941e880cd01924d8405980610cbe1c1c6ba808b049e474c0b380bd1a9e03bc08186b31a4e1f340a186c3025a1d1c1498de08763000c1f5826507d20f4406481e526c202cc32f83b10aa235dc73d808b049e474c0b38d5101de110462786c585de4a6a1d8c3b1266a000c1f5826507a2033406493610166018432f86c923a6059c01680ef020607e42a3933900221d2c12787bb1c1234fc68f86c508824c0a364c3b1266a000c1f5826507a24d846b4824f04bd0ec600183eb04ca0fa41e880c926c202cc32f83b11bca15446bb8e7b04a6022c36443b180060fac13283d1019202cc32f865d0762474c0b3802d042621fc1278c0184a6374a43fc321011a0df49b08061002202f435987cd0bba1d246af83648763000c1f5826507a24d846b38253002215346be41e5a6c2000c05986670cbe07946b88e4f0122059c010810311c6000c3248d710cbe02440598167020634940a192c50bf201841e883e907d63934729887f1c9507969b080030166199c32f83b103ca2f1e6bc8bc38122059c010810311c7238c06841e5a6c20ec400180b30cce197c0f28bc31aea02440b392310206238a5e1d3610762497a0f2d36107620794127808b000601841ea837d1b9a134613291928763000c1f5826507d20f4406680c903ca093c04580b300c2197c05e86b30f9a1b0c1d8874709a235e42aa91d302ce35540778103115b11049818d2c8e8f000c05980610cbe35d48e981671a9e00b407781031a4e050c928812c89a3000c05980610cbe097c6bb8e7b23a6059c6a880ef020611049818d2887630794045824f00060fac13283d100c202f435887df0cfe0fa406483b10e8e379c2688e788763022c00185f90166018432f8d751bc239940b381b1076203bc08180130072349a3a3c00307d609941f483d1019202cc32f825f1aee39ec6f286c9a3a6059c6a880ef052636b20f2c0030166199c32f87470d924cd47038d6903ca02440b38103115a48c4471c0eb02f122b60018d6923a634fc32f80910166059c0818d1f028600e42fc806107d20fac2a88e090e0e21fe1d8874f86fa110403a83650e9b1d5c34b4369800602cc32f865d1ae237ec04883688d93497c3a3800301920fa41f586c90e0e1544132825309a11d1e06a80e11a15134604683d10006018405e86b30f9a1d2412f8d790aaa13448e9925d1aa91c1e00180b30cbe19746ba83691c011b2600180b30cbe19746b383691ba5154600180b30cbe19746bb8e0306d3495c0b342658316063c6ad91d31af5097e046936e80230184046874d2671000e00180df01c2387c008800301ba1d1a00fcddb1cb2197c30486010cba15e4725855718e1004600180e101aa037c70f8e4f059a342a001c3690022000c132825f0aa219741e880bb003e022432f8e1f0262379c8a58205149d15462a88e1e84bf09941e880b30cbe097c980869b89c2394a12fc2cd0d3507be12f81ee8d370da4132826719ee3802133d2530d6d099600885e304ca099c001801101660bfc34d82450d920a340448de7055a04c46aa8e690aaa03dc0c28dac8d93099c34d824501660994360c2ff051a0bec18080611b051a6e13282670006154605982ff051a0bec18080610cba381c049922323ce084c6f382150356091c90b4265800609944718db4898f4a846f943698022178a132c2650006238a132c267000619746f38e071c9e094c0498213041e061c0d5821504c9099e00180111c3d000e00183d507b239cc9b840038022000c2f142658112018405e86b30f9a1bbc00f91d103d60a3412f4003800602cc13282ff04ce0a8471842678022385c1338137048e3782133c0b305fe0a34044806107d63784737824703124adc05e92b31c01099600188ad0006099c059865f04ca0da40018e4b059a0224030800304ce092405e86b30f9a1bbc132865d0bb6151c2634265803e0224030865d01920fac4788de11c96094c05e86af0d661f743e687030dde473c132821504be083c14691d51c01099e0088e168007004400185e2826719c42ab8c74800704cc1be8011003e197c32e85c300060b7c2ed85e70b1a16142c5857b180e3004602861b222d000e0088133026202cc32f8369000504c632e8dd0800704cc1be801101121974001921f059a376c101935c8007004413380030cfa091c6ed400384ce04cc1be808900c2197405e800324a6080c09840038112018405e86b30f9a1bbc35787dd0e061a5c6e98dfb00ee000c0f582e104c9099e0088e131bea494c5e141338022178c13380b307d604cc4788d45246504ce1f483eb04ce4cd41be8011003e02cc030865f0cba154417d82ff06020a3415082ad0d3604cc12286c1040e312a099c37d0022022403080bd0d661f343a486c302661b04720870725d91b0671284411a811a6e7048e031a7e0c848f484410d921d3c1b2455186fa004404480610d820fa413393350022007c04480611bf637d4701824911ed099e00882670bc502fe3728c9f017d099e00880b300c20fac13380b9031223c46f68e2505f60bfc180828d0aa2360c70445518192) (ReplayFast.packedGroup 6 0x4c2005c65f0022000c059800b240e0992005c15d0cfa197c0088095000602cc0058e171aea378406f91d302ce040c245400b82ba004433e848f0cba197c04a80b30c1a180400591d302ce0ae401783c5098e0f9c6aa8de71d163a14149867108822dfa005c67d091e000c0308d7f1ad6359c94083e301be45240f28cf3064e35cc1bb935d0d16002c0f641e5800635fc1f192811ace197c30086090af20f9c0f28d7905e223ca247c003016601841f4925319e600bc19391a91ae635ac6ba922f007a0ddc06f80770d2e1f7435780bd07aa35e21d8ce1b1bea168c7134011802205742f141e58126000c030865d042606ac37581ed04ca1a2c1be86c4802305740f2813102ba079400883b10122474c05984d10cbe059c081867d1bc21544245cd4f0b92349a12fc48f0916447a008c1e502ba04c40f2825f23a605743068601057200422e4c293028647ba2a8c0030166197c270826489a3037406f8d888023197c04880b302ce008401691d30cba176c06882130a8e034c270867d000609940088de51aa239ec220829313e90046030808d07b600447038e971bcd097e0f280031aee05740018d6b0166197c270800307b6023412480df00c2099405e86af0fba1d749958d7883cb057400180b300c2197c32e80c9019a0f441f5936104ca07948e98167005a03bc08182130276097c7328d4f1a4e02340a180bd0d5e1acc3ee87cd0d2e1b0c944812d24a2378212fc15d0cba032432f80b303ca059c01682130276040c8e9800307d60994066825f03f2151c2b384d08277487c09d8df489a313447448e071cf2387c04591be84bf1974064865f016605740f28167005a084c08180ef23a6000c1f5826526c20f44030867d0aa2022c05e86af0fba1a5c372825f1bca35442e48d288dcb4d846f38d551a5a17260a1928884bf0f440ae867d00060fac132936104bd079600183eb04ca4d841e88d6b1aee35e46ba824904bd057600185f90166018432f865d03ca05746b886491cb202440b392c5005e040c69281430b92022c12885a31c9a0f1472583d107ce4d847278e5306fa06348e645c986d205760f280b30cbe19740ae86e5266a1d3c2e480951d211b96372815d01661d3c1d846e582ba02cc32f84e10c02079430485790dca057400180b300c2197c32e82650de202541e2802f06320c9c8d48d731afe35ec940837707c619c41b389070e921f34359936c8de3057405986f10e9e1c1a378c1e500060994372815d01661d3c07086f1000635fc6b38d770aae00423a7c6670cbe2f0a2e4c00325a505760f2800302ba1b1413285c9266a49fc73480cd266a1c1c8e9865f019202cc0b3802d01de1b141e881f7051a4d847428d551c0e1104045929a8e8f34fc9948d868e0f000c6bc45c982ba1b142e48e688d8b032400185f90166197c32e8d1307ce35e473c81670b4600b493845c98c020794304857902ba000c7458d791bce3a142ab91d30ce235542208c6082bb0f4406680c903ca000c05980610cbe03840ae86c504ca172499a927f0762474c0b3802d01de040c7008d4f1a4e022c0a180bd0d9307dc359828d1b091726001815d0d8a09940f286e50b911b1606480030bf237741f387070b4639922e4c0e107a2032405980610cbe19741d891d302ce00b40778103042638046f08d4f1a4e022c1498143247115461e880c900c201bc2a88dd31a7e023414980bd247a4aba1d8c0031ae9057606680c903ca000c2fc80b30cbe19741d891d302ce00b4081821324fe131c0fc854702ba0f9c36284d186fa03841e880c900c200442a88d511a52022c01c8143239905760f283b123a6131c066865f019202cc0b3802d03f207dc14685470cba084c93f837d01c20f44001806104ca172400182650cba032432f80b30762059c016821324fe040c07791d301c20f4403084d1011602f435786b30fba1f343ae87490d8605746ad92ad1a5d134632e80c90cbe02cc1d88167005a084c93f80e107a2000c13291d31c1a382469f8671088223ac73144c78cba032432f80b302ce00b4109810301de474c00185f90c1a180415c84d107ce131c362c18b1ac235442d18d3e898f49fc07083d1000617e403086c50aaa022c05e86b30f9a1b0c26380610aae358469a829325591b1630086090af203841e880c900c2004473f8de50aa2354469481b101161b12268d1d30c1a180415c865d0192197c0598167005a084c93f810301de0df407083d10006018413286c909a217262e4808b23251b2600182650c0218242bc927f00c23a547048ded1ab634bc045855703621b161498143246e2e42268d27f01c20184268855501164daa2aace0d0aae374a268c6010c1215e493f80e100c21344045883889a338346e98d3f0ce20a4c5c843b186fa03841e880030bf201846bf825707624cd491791b707ce13421d8c0031afe095c1be80e107a217e432f86090c0215e46b38557076246dc1f38d7b05e2366a1d8c00300c24d049398cee85e3000c6bf8d670aae1804304857904ae03841e8806104ca35ec33889071071079600180b30cce197c9b081e51ae2393c04881670042040c47180030c9235c432f80910166059c0818d2502864b1403083d107d20fac7268e531c960c843a741e5800602cc333865f03ca2f1c0f2870905e2497c00180b300da48c48b08d7504da))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4c9698d7f265e4d0410783df1aca33bc10a80410d0e036c6bc4207809e454a0aec0d724f5056e0018667059a496465e4133a3c60f2a008c00b0022000c664866725c605ca008c6010016033c92f86090af2031c306865d0022379473f928702660ae46a8829317220b341738e030ec62d42099ce790332365c2828e7b09de19c464340118016033c92f86010c1a004415c83cb012e4d04099815b059a33e20adc2931a3104ce166825e803f0e841e440118016033c92f80c70cba066400f82cd0022081c7044011842603b4008401f8c0218242bc80030cbe32e46758cd109b604cc671400b9b76002a008c023003601f2005c00b00224b4c0c38e4d1bf639642d1815b003d00460088d7102ba0992008c15d11e1002e001800b199201a4076848e8017004400582cd25a5002e00892d30c1a180400582b91bf6380c6e98d3f0526097e7068c9b0cbe1824300865d1c0215e42aa8b8317222e3c1658493091a19b42d0859d223d0046306860100160ae40088d711aee35a46b38d37052617e42d2859f1932197c0ae8d751af611045bf8b73026f19bc164825e8023002c008865f02ba0b347268e4b1ca6351c2208491147500463068601057237ec7018dd31a7e0a4c69f865f02ba3804704844109222dca005c1370016004496944cf9ca6363c32f865d0a0a393c2778c6680230044076806b091f49d403e401180060b34664400b80d60044001848f195e35e46b180ed01ca002c476448fa4be04dc008800b059a0f12245ce7901ca365a1e2ce4f01ca363a156c0031966039466d42079c1a18243008e010af215549214137826e48bc6c38e031c1a0f7c6e980650022081c05e80e51c0d081e70683df1ba601940018cbd01da1acc3e687491c020c842aa8e0706ce0dbc1b88dfd010b01440424137800632f4076806b026e03440138138826f380c70383d31ba601940018cbd002248bc1f58137017a036c67d81e5809647ea09bce031c020c846b48e0909220f4c91784ce80230044127824d1bb500466008dfa8017498c1f583d1245e02f435787dd0eba002c0088d791ac635ec059c4ef07e502c62488e4080230f4493180bd0d5e1f743ae83eb0bba0b347278d8f1ca6392c72b837b24c1002e35887df0da237ec7018d691c12124497240038166002c09b801105f60bfc180828d055a000c0f2928d01620f9c3a741e58006079400840038016004405982ff05420bec3338317040e002c00880b305fe0ab414682fb06024cd43a7800301620fac41d420780161344008c00b0166197c32e8207012a00440b3802f078a0f9c17d82ff06020a3405842078166197c32e80110122059c01682130022474c0058207000620ea1b4c7bb0d7d000e09b80030bf24af42d192be840f002c059865f05f60bfc180828d051e02c632f80910166059c07791d3026e02c4994818d1b4102c669c81831ab500460088137016202e400580030166018432e8d671ad6081c04991e70426085417d82ff03564872103c003026e02c405c800b01661b046b4415d87d6497a09bc13726c2081c0f2800b026e4d8410380b305fe0ab414682fb06024cd404a865f02ba059c245874f01de0fa43a3825110750576059800b26c20574103c137012a02cc32f865d0022081c0b3802f078a0f441f480bf06d1081e09b80110016000c03086090c02359c6ba8d6b048e123c41d857907c6155c8a48867256d04de9b0800b026e02cc17f82ad266a154432f85c7012202cc0b380ef00160bfc14682fb0602000c2fc82070e8d171e00185f9040e35a22a8c00b026e02cc17f82a105f6199c2a883170917197c04880b302ce03bc016800b05fe0ab414682fb06024cd403680610e9e4aa43a380c507a2022c90180bd091634e22a8c00b026e1346059815d85fe0a840018d6e826f002c3068601026e05748e984d107634c5c964830f0569057606e80031ac504de00580b30cbe1834300865d026e0bec17f8301051a057404891d302ce0ad401680ef061e084c3a2874682bb002c05982fb0006359c1238b931ad504de059865f0cba05740488167005a084c2a880110016000c2fc806100de04dc41d83b107c60f7c2e38e01040a49f209bc55107a2197c0ae80910166059c077800b23a6004432e85db05f60bfc180828d0e8e04dc1ed91f51aa115460ae83698cbe0244059816701de00b48e9800b00c2197417d82ff04260c0414692a90e8e022c05e86af0d661f743e686d90d86068c0968d3882bb00440018d6b1aee359c0ae82f187a635e20aec0031aee023400580b300c202f495b86b31ad21f34377928305fd004600580030166183430082fb05fe0c3c96d82b48017000c05980610cbe19740ae800b1ae2192404891d302ce1344016802f01de040c0088e4d078a392c1e883e907ce0da410986c71ca6022c0c682f101790046001800b0c9235c432f80910166059c0818d25028603bc010802d02ba13442fc808d0022376c99a8dfb0276168c72c84c70aa2063472983eb02611546030848b0179131e1ed8e4a8917018436440118006002c324801102fe363a008c15d0016384c00186491ae2197c04880b302ce040c692814309a24a2434b87dd0d5e091c0468061017a0f441ee869a80170574008800b03cb07942f142f180c21abc35987dd0f9a1d74361932b1aaa22b474241e587d2) (ReplayFast.packedGroup 6 0x17d2342c7c30be9004e34280128cff19fc009467b8cf6004a179c0dd00c20bca34dc06102fa037c0a6803905e51a2e07b806324311a2630f92ca8a83188c2a041f780da07da2dbc65d0b6d07ee03681fa83f301b40fc41fd80da07f2109c09304250836049820c8cfb024c88e42118126084232ac6210ca910c63128430894b197c25245bb8cba16ea253c65f094d12a632f84a88947197c251413f80d604fa041c069010504e603581388a8b188c2a245438c46150a21ac625086910be312842e8867189421945b98cba16e22dac65d0b6901fe034807e8caf188432b46598c421962255c65f095500461d6801084cf024c133466f8c7a45aa336c04f225919260018cea8b93000c67145c78006337a2d2c00319b516860018cd48b3f000c6684555800633322a8c003198113460018cbc899f000c65c44c7800632da259c0031965124e0018caa891f000c653448d8006328a245c003195d0f160018cc88763000c67342f3a65a01ca178c51f00650b3e3e08700841f037c94441e585b208f20b3c18700ca0a4c98f413b8eba0fca03ec653090900d60c591ee8023002c30686010022474c1d840118016004417c9225027600d409d85f90016004403e413b8016004496f813b00164a4c17f413b90b220ea058c4bd156501f617f819b25be02c2008c07d0022199c0ba800b238e0792099c7310eb501f6050801180160c3c17d80c3019604cc146801100160c3c17d819b0006136c01ac65f0cba293a008cdbb00160c3c17d80c3269e4a34063801104e2032c8f18667040e0902008c003197232f412685a3002233aa005c035014204c4034807d0016024432f816702060b3a09bc08701b2087c0208098817b004c34486f2806b002c00183c50016000c179803505e24cd409d8667062a002c107808d23a6000c660922d195632cc031818b060604dc65380f10282122c0ca8ce307ba02f435786b30fba1f3436c86c3035204b4097828d096e07ba245c00323a632ac031808d0cbe068c36f87bb0d6a02f41e883dd09c2338a09bc003197a330464b86670cbe05a40818ca3047e46a410c92cf1522065454d859f0b4a04dc67143c5841e3322179c20f19a90bc600591d30c1a180415c8667006a0c5415e420f841e0b3e09880690cce47ec0bc420f82064b8c8d4408181e205040964035806a02040018cc9026201b48a84081801600d4036808103ee00b48d481590bf2083c00d807d818601f2107c035266a002c0018cd5197a083c2d18cea810300d403682cf01da0202167c0350016000c66a820f19d6000c99a8cbd0b460f7c12791d31956018c6598181011a0ab405e86b10fbe1be43aa82cf262208546f88208859f1ad43dd872f0d621f7c33f824f0006474c655806319660604046828d0122197c18082f30ce2338c0ca816725b233440778103196e0c8465381af008a004a107c00319660604046933500da024432f865d0bba083c2a385db03f2033c016816684cf197410940a18006331201ac03500060284664425f89ea0fba098c04d0cce4b9a01ac00b006a028607680690103199c03e91e3009a05e201ac1590bf2474c0488003197233546598cab00ca094c04681810526004467583df0b4632f48ee932f2682085465b8ca301ae01043434011811a0194001865d19b60ab41e980bd0d661f34377801103e606ac0d882131979004600185dd19ce1534668400b80164cd400892d3006a35c46b18d6b0606199c18a8003195e02046b593351ad2199c6b2823d042e270201ac0110016000c657806d01da04ca008c0111c9a002c99a922f006a178c2638d8f02fa384c07193350276392c03380bd0d621f7c3aa832102620fac72984910765004601a80110bc5007e06180c509c100460058035002201b409880c524d6012c00f85e6806b00d400580a100063324076806d0796177c025801f803e01fa008d33500210286050865d07d6176c2ee854704ce39342638e4f078a392c12f8e5684cf002c05085dd266a48bc32f818704ce380c73c848b1cca39f4127806707aa0dec68b42678016197405083eb0bba176c2a382cd04cd0b2607691e284cf4cd46c38e070d6e382c70080e504bf0dec033832123be0d9a107c003197a0ab466d8cd119ce093c1e980670642056e1bd92688143002c99a922f11e200d47268e530922394c1ee8d8f266a393c1e28e4b117e019c47b40358016056c333817501da48a2005c0351aee002c6b8867d1ad6358c6b88d6705e20234071818100ca397a01ac267001639342f18ddb05920fac7098d8f01c605f46ed824700ca000c664806901121974727825f0d5e1f74351925b0186176c2f3848f091a33fc01a804f0142083c95542c99b1e05f40448e1301c601941238e5307ba02f435a87bb0f1a1abc3ee87890922170c64e865f1c9e141426784ef18d6133431986750fde1fcc3f887e50fc21c943e282c905a209dc59242c98b3e169416786650bea0fec259420f8126199c32e920d041d099e00585e30cce002c32e82c90126083c10981bb0486008c00d867d030e02241339263092647ec32e8093041e085491691ce8927000c8fd8cc0891f012c246c58d00fd0b2e35a80bc859300441e58265809601a48fd425f87a602f407380e51b11004600182cd1979002e32e800b018e05ec0088d711aee359c046806504a6)) (q (ReplayFast.packedGroup 6 0x389e28685329c4b08142d44e1f88c6386e1fe841e9c0f02540488e069c2f18ec8b84e1387f6114420f4e11883e38361438e0b8e321dc2704c08f012205d2703c4050951380e00b802903b515862b086149c031bcc3944dfd8d661b9c2984dfb8de616a26fcc241002e00a40f04df5811e024c8d24df38c5e37ca38fc71f0fe937c66f882989bc31c646f04df3853245d46f8c6930fb537b613b91769bd300dc03a93210d3d379e3a387f499bf337c3584de59a6a10726f0c7db0c8d37760e081f89bb70e342968a209bab17a42f784449ba716fc2e291ac9ba316fc10291ab252e0b420e3c1c7039218526e6c1b903f119ee03281ad0cf5370e04683dd0d5536fe129818f24d936ee06f80e1209936e63188674845708ac0dd820c9b6b47143e74db1a232191a6d6c50d0a6d36a630c92e922191d363a683649b4f0af432c4da589220eca6d0c059023d366e2d183b49b2f47241f84d958e4a1ada3e3c0470f8d363e33f869883e3018c0f84d8d80ba00ca6c4c51b1b0f190430a4d85848a06bc10b82089b070f8c2a483668f0b087c3c24d7d8322042409f4d7b896213dc3c987950ed21f4c212841f06ea17ac3224d79a2c61cda6b9c2ef221a444c33b4d71815e05e26b7c50b0a6535ae1fd844b083d1b7e36f879c9acb142c8f54d638e4a1fe26b0c76b0fe9357e1a184349ab70cc420e4d55885e183c29f4d51880a1c826a7c405085d352e23b8d2c9a8f10bc305866a9a8b197c3354d418b22195269fc2890be214da69ec621224934e62c88cb89a6f09d438c82849a6b1be435b4d2f897612b427c4d2d880a10c2651c5bd194534a620284329a4f0b9c16a4d258cba19aa68fc5930a7d34761a784328b5716fc8d586e50b5534661a484349a2f09d417582989a270f0c2544d0f8a12342e1a785429a071c9c8b192d699ff144c2da4cf98786128a67bc331085d33be1a4853e99db145c0194ceb8c5245d43e7911119cf19cc671c5c30bbd126625d849899bf1dac20f4cdb8b7e16b266ac62922e933463e89174999b068427f4cc9823a10ca662c5170a2a00ca660c4050945126e257849a997b4bbc183449d87fe127265cc5130a8132de9748644996709ac2f14caf84ee0b5a655c47922d1329e0dd8210994702340458c98993f4ba48ba4c9da63a1e0464dc7d322e9326628685ac89370ff424d4c978032076a004c17d01ee124400446af8de21aba63cd29503fd31d602c81e098e348ac3514c678a3216d2627c03d06ee0d9c3a6c74d00e9312e028912a9803062c149812c978f1a5c03b4bc3832e04e2178c52105e12e4e132817080f30e0c2a6807923da07b25c7c2dd04e12e0e1fe8494920f06b435291ed03d523de1eb86aa91e701ac0cb80d091e30c44335487f806e0e2443f48ed872201d435086c907e9238e00c9130917f144c29f48ad895a1ac243fc78900e921662858536907708e4335430d861a19aa41cc19b22711ba60d782090dd207523f8c31b06c91fbe2ea80d0859301a416447ed81364a1436d47eb8f520d5a3f4c5130b751af635e86a68fcf1a9c04d47e58f1201ca3f1c27705a11f86344917905a11f7e14287110e6a0c123eec4f503491f568f981f2847708ec33543f7a3920fda3e6c65309051f2e2768439034a4be409747c98d5648123e3c41902311f16097935302bd004e1b480128f87008c0ed47c1a54601da3dfc6850e1d1ef616d81728f77450c29b47b9868a457429f47b78a7a0d5a3d8c19702791ebe9ab80768f5b199439783068f530cac19486148f47062435547a18e361c3a37dc245042e06bc94582088dd31ba437d4799809a44c23cbc6b70e4a13da3c7c10125c604e23c6c10102711e2634c928501351e1692380988ef705bc33542b786de1212157c2af0c0e0ada3bcc1892401002604680088d0f021c34346eb80ca1baa341c0650d051dde12a92b88edf05fc913476587ae49823b1c2491b7d0276129809c8eb7021c99147558af64532040c17f01011d4e0bf92fa875f05fc1d7469f810e1a7a26dc00309b51d4602c81da871f0e441c7474f8cbe44fa32dc6210cb501de030807680e70184039407980c201e203ac06100e914d630d85348a6f186c29b41eb80ca07aa104c08b0411057e044815e86cf019c1b34099810e02621dac08d07690d96033836486db019c1b6436b80ce0daa0f9c06503e507b603281ec825f018c097412d80c604b21d9c08d0765026e043809a813f021c04f42898c3e0a22143c61f050d0a2e30f828a8843187421044258c3a1092211c61d0845107e30e841e850b187c14243b9811a0ee2323c6190c8d192e30c864a883b187420e45398c3614e2298c61b0a6114ce30d85328e9301ac92247478faa1f1a3a2c7d50f591cfe3ea87768d9b1f54366473d8faa1e8235ac7e50d691ba63e686e88d7b1f3435e46ab8fba1aaa33dc7dd0cf51cee3ee87b88e631f743a9472f8e7a1cea396c73d0e591c6639e87188e4b1e643cb47078f321e12380c7990ef11be63cc876e8de71f043db46f18f821eba377c7c10ea11b9e3e087a28d0b1fc434246e58fe21ec236fc7f10f511b4639887be8d931cc43b246c78f1e1ef2362c7bb0ef51b0e3dd86de8cff1f7c33f46c18fbe1cfa35fc7df0dcd19963f686648d6f1fac33246b58fc61992359c7e90cc91ac63f386648beb1f2c2fa46af8f92) (q (ReplayFast.packedGroup 6 0x14442a040b5862203045c74049875e487c79680690092498c79f404980d2487c7a08f1519b20dbc92b8f2d08924c14794831b00920dd442a80b51e16224e3358311058d02d603580691d9205fc0368f03035a335c07180b5024d2156034808701123a740b48ed4824f091c02f933b10d246fc33f91c30ab2154c07c80fb03d61a1409387cf0c8a20ba05ac06d00d23c0c123806b1d92032c02f8021016a0d7c1ed81ed1e761bb433f80f71daa12848d3415d811205722bbc66b05b60b1a1d7d2471f4615ec2bb921f004621541c0927f1af6192c3e887d90fb61c44392872f09fa13dc25683af039a49f4145889d1a9e224a906c50b0a610ebe06e806d00d63fac842905d028e05fc01d82f306020ebc18286d384a61b4a1d7c06d210a01ac7f583af051a483281ec06b1fd6051c81e527f9e5a21aa93ec53d18e9215679688549f4715dc90f8f2d1f4649f493f8855a4c6215293fc3812402440293ecfa306de3cb49829277a1e60ddc8734fa386de3cb41ca8383090a215606680cb09be43d22bbd21f10aa15dc1c18fac9f2f1c441454577819a032c26f8fa28ae715dc301857290ab487c7968f9724c615ec435864b0fae1f643778725072e13dc19884b1095a213469488549f2f487c1bb83811f3649dc1a78f97238e3e027cbc06d1f1201ac7b5857b1e5a3e5c7c687ff10d6192c2ee87d91f5e1c941f182550ede13f27cbc03b00d63dac7968f97060221ac32587d90e4a13f48ef817f05e53e5e0368f89048e037c0358f6b01963ddc8ef817f075e1b4c14682fd1f2d49de1c08f2d24ed3fce0bf8ff2a4f73cb493150a986ee42a23dbc025002a1eda93bc86b1af6213293ac53d238d49869518072a44b1284911c3c702e1487e90f926107120e4c1c8922506de3cb406680cb00d612149118fe51f4213640a18d2d105e207440d864b09621a448aa521f821e49841c98391244a0dbc7968485243e20bc40e862d0c961f443e787110ee6204414385f3088949ce0a3902ea4e301ac7dd81431ee949be8a6864aa4d718a43395269878616d2932c23904e14986796926124c711ac22988e6a4c3489403492471e69497e05783cea4bb0b9c8cb525986420eca912c379248e489292bc0cd019601a432f84dd0b9149563e892518e220a1273bce770c95492e0e885c10a71491e1b78f2d09091af604d86bd023149169178f10a48701a475c837b1d5d48fe3b48793247b12c427c523b80d601a4767837b1d8d48de0348eed06f63b8a7ccc2d904d60c5a756cead06fa0e247cc4ead80d23abc1b88eaca3c701ac03491e2a46712b434a52318c424482093c12702461a02917c37d0712429a914c63f0576195a913c11508494896900922380d23d141be90f4a43f01ac1be8fe5028e40d290ec3fb0839486e258841c8fbf09d43ef4c4f8636313a90cc06d00d20de41c88f008f7f1efc14252179ca60a12176c2ed04c14836065806b1fd60a4c17e90d49e5b48047965207a40e4834470846d1185483622b845b1189481e411881908a62072902c2db1a893cb6796920500d63fbc4288ecd2082051c404520590a2202422b885c9d9b01ac0348f451d9a10ec79b5201819a032c26f51ff9e2e05247614f2d819a032c26f8f2ca3c73dcc8f18eab00d601a48fdc1411d85478e0358f7300d23b7a7b9cf73028e05347b34f739ee6050c7dc50439d9205047594ff18042005408f4f2d901247ec90091ff1e5a01a42e491729e5b194c0348ff11e6e3d247758eb7085a3cb41ba82db23c53fc68218ff0a3ff202403591ff1faa480e0a39028a40347ec23f51ff80d23c62821c147208647fc81b4eb780d601a47668eb71dd53fc60358ff11fce47fe1c18848a3f7202406680cb08f2137c8ff80cb019a137c0108015023e01ac03491fb1d9a3ade0a08eb6a3f701ac8fd814d1edd47fe03580691dd647ec7e05165896245928fdc021002a050c0a3811f1ef547d631f8656a3e70bac8c3830523df1cbc3fd51ed85ba02bc12151eb85ba35c28f4c711050d478e4628819034222da8efc147029a3daa8e6d1cd06ad476e8e68828a3ab382c96b51d3905a20641b0881ca39b01b48e4c5110ae9471e00a802303c145961fd91c522ca457a8e2c1151ad5001634e874b06fa0d940028074a37f091c37551b7832204e28a8c3ef0f821d82025c04b22a146b602891daa34b03142ed4759876a173c3638758a2e30cbc30a516b849a07ca3e2c18501ee05043e2515181d201fa368c2090dfa1b442e746e58dca1c3a8a6c7d10f3e14c28a5c04d2379452623c87209a7f0ccc69f84210bde17cc29b8e53050d34fe3b687710dce1c6469f51478666384628685308bd717ac2f68e10a27f18a4322512b87860f322c4c5110b1144a625684bb09290d3616e80af047d0cee19d834d006544761758306a09b187c71c4e979dfe41ac1bb906c9d2b1ac48b182849d231d9c745c773088d16262c4853e9d13025404884a69d0b18f432b4e7f8b2e195a73ec10f02e136566ca84f88beb17d473dc6f9083939e62e186749cef1f44739c71125ad39be08a8e69850e399638c87db22e9398e0478017012600a40f082409cbf11d42174e578a66394e37387149beb0b646fa4e4f84ea0a1a726c2db1c11392e1ef935a9c93458c3444e478c320bbc88b4e39a2821a2271ac6230cd538c63e887110d11) (ReplayFast.packedGroup 6 0xa3417b8f1e8d7b00fc06b86bc80e301c402442b78c1e10ca093c34f052101c6034806b1d8e0dbc9038f35090a3cb47998ee3028213bc4114049824e01c4034882d00e2049c02482b6913b01a47708ee706e23b8a15bc069016a3c9c79983871e7102d63b78f2f06e23d0a024c0b500920ada42ac0691dcd20b67888f0f06e23c521cac2470729200e03580691d8a0dc4764476f86f62152024d1b900911a1e25a80cd019601ac03480250042197c2498cf32352110426d88dc872b0934783436da24610ca093c36d0712049c0358fe31012051c819436d824e01c405a8049214e46e486d839321c20ade32982b686bf15ec2c08583105a20a4148c5110a7d07a63eb864a824f0df41bb804900e201ac7538fe080e7110440e4071816a008400a91bb05221dbc024806b00e211047b54071852201a424780490ede0f841ca836f0ab202d4224806d00d6200c1c18fad0ca63dac7c48d2b031a0d7c7a783c71f520c840608f8d011a091c06f838300be01cc936807124ce049c1b6800d03d24a6a060c0c111e220ec138435f80d2123c1b78559006e03541af8f8d11e201b47c480c100be09c42ee82151f5e0954343435f81aa00dc0368f8900be0054011824706be1a1c7c082150a7a077a401c0691d65200616e8e3485231dbc1be837b00920f8440080691d720a440358ea1031a017c75180e507e61d746e186ab1d62021c1e38e9890031dbc034837d009213bc751476f80921dbc7cf880109de3dd2400c0691d5e0e4c7d2880300d63da40c683d701c2017c400813a90d31b241f9480380da3e1c12382551f1617747d34801810e02347a683c71f391dbe43480b48aef081488344eb8e320a2a1cac0b5072a21a47c94395872a01a405a837d10d23aaa1cac0b510d23e4214ac62d22e902d602484b5016a15dc14a839509d6140474e44eb896a0dbc2809206872b01a425a806b1e663cd476384eb08721404470429580d6200414a8391113a3f8a14ac1a9072a12d4035802321de42547f2838907ae091c86e927d052a140481a84ef10061dba400c06d00d60e041be90851fd6425c81e88008617191c8ca828685ef0c2c17b480187c2017c0c68441100201ce06f82470d5607c434b800100e5227621c88508da7167c33545778aee1b4c7d083911f3d1b4e1c0837d1f5515de034889d1d5d02d62bb80b50da53a9e22088508da71b4c75383811d530df485d4ea7a15e3a961c890ac9ccb4c84352457786de39942ac85771d4a0df41bb838121c53a967338e5b8712396a732ce650cd537561c08dd49d3b01ac0348ee91e7e3b2c277844111c137561be838321f91bae0d886ea9af717040e8828b01f3394c29c404981f2141c0244ccb9b6a4b72369c0691e223c5c1bc8f1486bf091c0d6821f0d0e02641af86a7256207b22bbc06919ba333c1b98cca8ab3009400a86250c460d5a07cc0f90ab21b4c6bd8dd506e215da09dc6ab027515de034857710d23c3a2bbc021002a46ec2bb40b7816e13422bbce9d00d215542bb8f2e9d3b008400a8625023d3996066806d00d200946798011802216826eac0f90ab21b4c6bd80690b4a336478a8f430aef194c2bb4d7b80d20dec1ba88691e511b4e2ac80f900d23ccc369838710d23c9a66bc4af1c351b4e03485591e223ce432980691e2201a4667859f0aed1566224804901f201b4035855907120e341bb8ff108ee41f47f1903301ba051c0bf882f103a18b432287cf222220cc36986768ab303e4024855908923fc423b881d105e18b44088ca59cca4b5a480d02f06fa40c2434c42d1fe115660108015237601ac2ac837d24e63f7a2accfe1028e40c22a9c5ed050d0ebe3e887111c9d0e56036907f243241f214ad05b072241620d4c1a907220e4c87b41a9a1de0e5487940f981f201a47578f9f07260e441c480e11d5a0dbc0348eaf00d63da47d08f75028e3e947c8865300da3e1c41781a9090506d63e88769084906a63fe805f069e2074414862d0c8a1f443e7879f0ee6375422285350802100c01d81ad1b1e1a92024c04910b903e607c837d07063eb407c838107060df4024806b1f263eac3298f7701ba477c695806d1f123e4c0358f6b00be20743fe882f06c210fc221835d0c8a1f3c07d81a904aa094c8d9883281f30124034806d1d4e01ac7508eab00be3a8c0bf8cd71d6a3acc756924307aa0dec1b880e50ca603e41b0843f088606d414881a9010e023474c83c71d610a46034806d1d4e09541238ebb0bba3aa20d4c17f059621a436191c3035106d60348eb51d56194c0368ea7194a06b40da80fb1d4a1e743e7853d0a6a191448041a982fe07cc1468129058a0c040d440fb836a06cc34240f980d201b4753806b1d42329402f880111ce0a4414a8253052649b494d9267001e03e407d836d0ab2154c6bd429580d232941d742918aae0954936926706da003c192832325360a541488d7b8c8a1a143e74cd782922e3e21d881c913b3ad41bc8eb2875f445c474404980d2138c1d78f2d113a012415b8eb48093138c92b8f2d075e01a40248ccf0aee3c4244ec4e324f521561ba8f288093012492b8f2d1fe218942bb4049875e012492b8069002a008c6618ef30cd60b740ed47958a1a16f429946cd905e45d48cc864b0c4e20b42bd858323b501261d7921f1e5a012493184fd0f2a1b340ab88088623)))) (q (q (ReplayFast.packedGroup 6 0x2c0c1fe91290c523e327d3c41d088a0dc427b438f89de04ea0d4c1a9071d1df61fe877d09353e8e88892cc8efb1df420e4fa181ce464a7cec01d03c13e368b786469f1717dc3354f8987d2178a7c3c02304253e0665791790d113dd66da91749ed716442a045af8a1e17142d74f69866645527a9c5970bcd3d461a285429e9f01741e74347868e0f3a1d7c3af22191fde37987f70ce93d3665e910c9e8f07642a14f0b8b260d141d44f078fa64b72780c6190c3a2c5a77ec1cd05153bc635a87d125b93b962a685589dc30b9c8f04edd88be11846074edb884a3b16705828a9d8300944604ebf8382084a75dc45f08c2112c5fd4eb188be112c4ba4ead88aa2612753d2ff0ce93a8e20f85f3050d3a863148c9e9d3b4ba43254af18c5218bc5784e9b857e38ea74cc455193d397623084631295387e34391209bab03848a8475987be1d626b9c6351ae51f2e0c187ca816b15f405a400581c200126dfc0651b7d370e25891c48edf0e0c3b74dad895e387a6c7c5bd228d35fe06d809a893312b424c487f81b621fa3b2c0e50ec91d8e07187628eb700dc3ad48698c32445a0e1c1c310d10d7e0ca835e9aef16f46d64d75821246da6b5c2eb230d35a62588d6a8103018c040469f81aa1a7a3a7c0030e9d359e044808d1aee35d40458d69266a359c9298d7f0c1218046c74687819601a42cf865f019a1a1c27085c8841f158c1074d938112022c6574d8f8aae15e44334d2b88961072113c1d1044d24063e9864691c30454709465988ee196246cc02d0032078244ec0eb24c921a614f81fa90ab190415a88038c2215d23e6c3eb033613723e1c1b122d51e1631b862d0c6632523aac37d0d7506a60d48754871f06a47a1838f1e8d06a66ea81a883d706b412981ea8ddb06ec0ef46d3880a1292367c6150f521b3628e80328ab318a48d8867287370704108435f87ce128426e420f8c0617ec304860f03db07140fc41af88a2115c22e8c32816b18ac285914d0c8d01c603888d908aa2352038c461089e2382024c275223d00960358071004a012405a838106fa3faa05ac06b00d23b2c1bc8ec8809300940d7806b00d23b2491d8071016a012493a8ebc809301ac0128069035e3b241b787c3092601c405a85592476194c02488931d82039c1bd83d500da3afc224805f008a06b4404886b0ffe2144123836106b218b48df81ed0c8a1bb43e787d90cfe1dcc36780f502aa060c22341af80e200940358049021e0df47de91df101102d6035880306ee0df47f0402580e2009405a8377035e240205ac025009202d40a0889c816b009436987c300e201a4107882f0ca602d2107c0250da611240388049021e0dbc036864306be20748e984830882110c21986450c0a183c3e785792222170c3c24025804a06be0d7804880fb0dbc24140258da61f0c0128653009201f43e6857b06621124107839b0dde1f5c366420f809201c43e1807d0f9a083a411c4af07fa1072012c07d0092208c01287cd82862152039c4a503fd009636980710f9a009423b8072804b1f0c36987cd0ca20dbc0388025002a21a2414c30f0bcd208e369836f1046138c242882309c601240a0807100e701cc79648238092050436987c300e20dbc0128015104620a4328847710d347348e94829809205043e6c36f0da620bc24186d3089201c41b7806d103a0d3c8e98441088620a42b985830b8619143e791110f0b19cc41943f38ce6444c8ba407d809201f40d7c141101103060d691be80fb01c41be836f0da61f0c060807d246d03063c280710da61f0c024837d00d248dc06080451a550306034837d1d360f1c772832106de156491b865307aa03c4060915b0905030604680690966030476e80e709c60fcc335875f238e06ba3c2d24f0da6012403887c30f9a036c01f837d06de1564066806d00d20094679834f1db648dc3298893238e3b7476c82470f091f361b787cd06fa48da371c1a510d21b8a695d2751db106be036806900be131433f83b50b3634ac6c781b1035e3bba6c7c06d00d23bf40d68ef09a57008c119821083e305fc07181f0971f076c2a1420f86de0ddc1be8b8f070600e4078806d00be2404809903f041e3d4c04380d524ea40240d68d2b0d4a0d646c7420f841e49d4804420f80da404c01c800300be06b41e380c12076407c04683211b1e083a695c1ad010e035435286972456485433d812f06b602e40f64b8f8ab23972416cf2d105d1b4e369804902862022369c0490da601c40a28b8e8da720b40348ee91e7e1b4c28388228e731c9439c482d809201a40a08ee88fcf028433547c39012012408791e28f6f1b740d246bf8306069235dc6bb07120e3487946bba1b60e4c87041d5846a1f0a038c071009220b481181d5203a1aec6c980690b3e030235dc0391ea203543f38f5101aa043c938803924c10756024882d00e201ac7dd80f1021e49c40369011041e1a6435f86bb00720464208903300da40441b78025002a008c1c48393120240e43db8357200e148c0d681d5042a085c10690188da7138c3694c0185ce332a416c0710092053440447c3802a1f0a369c4ef243d0bde01f80d7013501c6034804900d63b1c03881411dc501c60348f3300e2138c78880491dc6039417b8069199e1b4a17bc06900d63b1c0bf80f100da3c04065805f034a1b7492080811802) (q (ReplayFast.packedGroup 6 0x12c455540b1897602c29e6cd6b279745ec93853c9897612f44c9536789764d9a3fbc7f7278d2a562e28a94a78f14342d453c584ea46129e1c60522d14f0625884ad18552c4625884ad16214efe0e892171c4d37ee359850d1bf546168c28d79050d4ef6016811ea2e30fa48b881fe9d2b074474a53bb8afe35ba9dcc5e7040e0ea2706c1151c194ede0b98175276b014c08f53b38a7e01740ed4e9187f63a429d4d3a717c6115c4b94979a7522fcc2288978a22b44548ba53b188da2fb264ec62d193924d60d08934a75f04349a55357a6ae44129d6c14109f13a8630c8ea099cf1fcc67353ab875a0cc41e44c3d8b0a30f26cac1a11b294ea6226846713294e9e229846d13094e9623f912ea7471e043b5882299cf18cc25e8ce6a2bf0ffc25b915ea7434de42544bf78c622fda921c11524854e7e12e825b05954e7606284dea7371fcc3395399821e05ca9cbc1a106114e56553858115b1361e31185111b0d327e3328719050a17b464f53939466160450c5391a706118c2338c0aa71f30d42358beea71b30d42378990a71709d43178296a71312c42578c68a70f12c42578bbea70726b44c0845f131d4e061dd83c89033009440c477d895e1df275dd3811d764dbc4c781af18494e069c1928b27014e1625e9164a7073074619845917cd00d67e990731e2e424c7ca90a104a60a4c0a180df00694e06605844d18ad4dfe09c82ae971f00c400e8515171d4df622a8b04a6f71214217537987ce137a9bbd377165a12dc5915377897a12ec58d5375a6ea251c22e8b1ca6eb11bc22a89449d3b186474e5373927e115c55c53719346115c626536f88de11542358974a6db4db422e847117e54db64bc8459132945de30f9176a6d318a4734524d80c6493287bc3f90be643da9b3c4bd17654d9630284270ca93bf60878efca6c712f422a8558a1ef43dc21953618c5e487a9afc6b50e6a0c229aec4bd09ed35a62258d68a6b302d456a53578e7e1e029aad2dd24a3446c3e885f124a14d4e2f69216a6a3043c2248f979f2e192a62acc5508ba26aa9a7c45508d62fe29a3c5c1016934de2e08d36a5f7074497d516f897645ba9a0c5db0bbd4ce60e889ca9a6f074469b53378c82147430a533583a2274a999c4c30976315a598cb31095a2ca2997c0ad06a20f3a996c619193d4cae2c18a04a64707444e453218c5618b46304cb78c3232da97dc6b10513458c39e828925f614da98fc7450ab54c5e88c8644920316044809254a623043c72753038a22161429f5301a52635da549c5bd15254bee198810f0865395e72b828aa5f30fa42f252ed85d644348a687cf09d244448c346cf8c821b3a69bc61f1a6d4ba61759126a397171492a91cb1b714b9e5b384ad16d12aae55584ad155930c60e88a308d1f1a3c3234c21984230c2972c5c3257536c62de8db11c21308622a8c20a5b749548e592c69cf7170435a4d8f8666363c73d87a4a5b307444e051c5a38a19128a1d1431c214b4e0fb8578a5a3045420f52cf8fe64b1a965c62b243d4b1e2e286310ce54b161fe8de499a309d48f88cd0a583170c93d52bf895e12c45924c6b895e12c463552bd889e316295cc597225d4ade22483aa952716fc54952b39c1a1092957c4bd0ce54ab62418500a55718742d387b50de6458c3a386b3082a0a1a954c1d12543142c31592c68c7309d431c8684a53716f42df8a7699db15142a0835319d94a562e1927ca527394c1454fa788aa2c3a380c7250e021be431983fb097a3e9a945c44f08ca2fca6f2c61d1bc94a1e30e92870d6d4a260e891cda39a4432943c6f911c1490e70688e09607490c58152838b06363a940c47b22d148de3159236a4fb09642f2527b8b1a177a93ac461243d49ce0e8927184ea0a128b8c32d22e113ae2758664a4cb16442ef5263839a48ea930c1d105153a8e018801d1d45495e0629246a4ab143c2e285a69a6f34dc332525384b2179a927c3f9083d491e1388f889d470cbc1938b8e8bd717ac75152438b8a2bf291fc58d0ae546568ca8644a47714442c28540a46f15f43234fbb8b163eea90fc61f193d35a625e923f1ad1486625e8d94a42b279c4f689e90b8a36e2903c3a500a20eaa8edc3e90bb5474e8a18532a39b09d492a51c788b225ea8e2c7d10efe44128e1c58114bd46fe7cb9174a3770254885842f08620c9c8dbc11b006546c68ca864aa33318cc2618694a2f311c44d3516f897a31228b5c3511991326e3148c9a99ef112467b4b378c32186c59b515b85c23d328aac02511a5233e01288cea2a3009445b514d85d63d32465c0251195451e30c861f11453a663168e98a25300b41094ff1819e3fc239cc7390611445e0ac8caea1ef043c1435097868a497a84ac115050d42169999174a0ff04548d04c998b7a326283ec10f23d540f61638db2a07718d41758674a06300bc00e811ea05f043c0ac81769fc3143c31591f11fc1407e8bc87e29bdb187c6f6501d85ce4b7480cd16d0fc5404e96b919525b940461f48ff1842600c40ff4f079e0e1fd27f5d17b0ce916261a285889d4745d43e887110ed23a8a7f2c5f3083d3f863e88646920318a448087b48aa71ad435887d122c6154c32342918b0e0a4269acd3508453f7e3298ede9f7718f42b74faf897612f460d4eb188c63ac27cbcf970fa13ea61fe91289f1b2bdc5798af91602) (ReplayFast.packedGroup 6 0x2d0c76d8c448eeb300410a8775231f4cc42f34c1397de305c6098c0d161a12c42df92cb18311dd6600821526621dd2465c4830a0d1dd61e388cb0bc6170c29d857b0a0a141c25a83eb08921dd42ac936d231d51461778a00a6db300410a8507089214141f584b52346170c198808f0c464db4011802d00620d3c05380d109aa103c0e386270ce61fcc3b494308eeb232c2f1850507d61dd48c7c7e90bb5325650182e1142d1dd68aa8c01042a188c28384490a0a0fac25a91a30a7615ec047936d005a00c41a780a701a2135420781c70c4e51443ba87d10c8a31146318c19192a0fec8c754518ed24554198808f014e034426a936aa85f2c644118b2c91970f1c465536f85de0b9c4f74b47a85e2d1a9b6d4210421232e1a788ca9d834dbc9b648cb98020854760867d0a7a11f475d88caa89f3794a26c5bf14d5486e1738bae986b192c3e8876910d20fcc61a8a2f10460b9c5df4c358976486c1738ba6985b30b461a544b856a511e0868614a86329444118a36a6d750c451c514781860bea760cc0108fa3aec053853d0a7608549b5944711970b1ca2248c59d8245548a38025116e232446288cb096251261738dd2a88f08548f2536b8096023c67f85d52842008c9b580d0a88b424c828821721193006057933118015106a2089d2a8870dec1c98f10980330042f354418b02273a9cad39515bd508610685baa81f144c2dd933d0a8130061e38c00952b2a541f9536785025102705c06d281d300670585e295772ac4a1083fb15752a566008a95152d382e705853d0a76188c68593670a0a50f61f585daa6cf176c06783eb05f6002c335816d094e3aec23e82c7287a50b49b390c0a8432b7c56e8a7b15b209dc30c8fe09c1714f429d857b015e023c311865d19fe16ec2ea820d0046342c05380d1006200b46ee82010b86012c9b585050a0e12d426a8449081e071c313942115be2ac45538abb15b219141fd8e0b23214dae0bd847d1d760b1c78b90b9212642bc83990bb00c2037c04683db048e4daa619ca9d1865508672b9420959f2b3c56384b71575508654c8a7904ee5082a20c28300654ec60128848a347468c00551158c5244529c8d37716114e0e33986790c620b9c5ec43f38c520fca7d7c66b058e0282614cfaf185130ce9c89383276230caa1fc2e70cee4bfc16a4b03832e0bea57fcb0315fd23fe1fd8c4691f723fc47d84b711d12eee46d844b11d125964b28bbaa87b29bc51c8a6914a627b449581150c564682a1dc3ff098646424fbc9f7097627e2a1cd10b0066046c218543394de4e4c88494319046294a884c7710df21c643ec910913d906d68ba81b527254e3e25a8e56990b50cca18938e98e719e46dc8c7309763212a1bc2e7214150d605783ca9d4f0b9c75382d4a8673064622845f191950c62328461181950be17391b2968f2d1c89f87d10ed2208c7238b4aa85b42848498303204d50ae17382d0985330742618c28a7934f244cf84c313294ea675893a8a8532694a13c4b71339504625e84bb14754d9e9b39410a84b016c08f4b479c8e2d1a212c64b0fa21c443b4842525ae2c62a11c1630951508617382d125fe19e2a0fcbc509762f3aa0ec63f2835041608281070c2935a608a8d68a8370a0c1585419832a137a80fc68905ce407aa0bce3125b94f2e9e5903aa82b45ec339541385ce36e2a08cb9d177e2f2c5da84c306c242c2a07c06b01960bec157540d881a12929bfc2c726fd4c8632392dd26413c1e16e8d249caf3c1c9354bbb97762eba4b2c965089e25942348966974b074472b498d931a113c234899892cb2e9422e8964a8175034a05846708a22fea5ddcbbb08a225ba4c2c46508e226123dfc62f0f7d24cea07844f08d224caa07caa908ba24c24c6cc2308ba263254eca9d08ca113c54f4a9d9552116454e540d984a263c22d8beca8172604226899aa8132abc55c8451127d03e607c8284a80f0eac9039130a6ab07449aa4875804a21d29f6c201280d317e3188c5e95df2c045908aef12962cac5a184c307fe4fb2a03c3ad0b59501606182fc8b4f14342d3540385d60c12a00c2bd0cad4ffe0e889c4a7fb0e4c65a53fb8c7e4a029f5c63327d619ca9fcc63d08f64fde2c78654a7eb11ec283536184ea4fd49b04e998c323a629fac44927ea10c297dc61b25f53a5630d8e94a7eb043c8bb5353a6a614ca366c51b0d994fce1a183c8a7e311744d753ef867a10ca9f6c633025235ac9f5d299088d4fa623784551265327e30d8c9ea7a74f4c98e4f758c523dd29f3c1e90a654f962588a2c99374b3464d87f499ef3a2c3e747bf83a2170430d87bf07f207443178275050a1c5438c86e70fb614dc67b9174a42f485c6bb53d18e7a458c1458285021e17c49e88432a7c70cc421a53d78b7a4f5a64ec45519394bb622a846f13254b9e25692e725da2e9a9f0c3ad07914f7e2e085bd15b54f7697983ee993f074464f41e98dce07a2713ce270c954f6e073824b239d4f662be8a5699a318bc668539982b24e629ebc6451c4f446471353d588d2113c4ca4e0b8ee61f3a635c63d0b16195a211ce0b08451efe13a87be986b31ac61a509584ea42523a3c1d113a918ee13a863b0e8d30b625884ad18594f4e0ac81729fcb11e432a476b88c6045435891770ed63f92275c4b1022a13aa9e8c3310a6d4b9e25892e6a79f))) (q (ReplayFast.packedGroup 6 0x16ae19883ce843b50bc73e92d6836b0f0c1d6877f0ed24bf438881590f960f3c198942f0d1232bc10e86b4827f0f0c2bd80790ab202942f185c307e60f3c1988c3515de30a425784b111fd01e62ac8751036a0294311813f260648ec2c28511067e0d4c0e685a30cda06f40ed8023005206e41e58cf300f2514c367847d03524b2a0d5cb3d168229ec287820519b504fe09f8559036a20a42ef413f8ab21d440da8829027e47dc12c857b03562aec51c8a5d14da291c25885bf1d3106ae32587db0e5e0c1426f847d058e516a09fc559036a1864052915118264c0c91d858506a6076c0dc85730b860f2c1d6807917a22f7c5d88a9b096208142d54079a4764c0c1a981db037206ac0148585037a19b42d1833f0a2247943a891f70c4607fc67985730b860fcc33584b528a612943678c9702d60afc09f847d20e63d74857908d1f2a3c5c0d3824d007e01e264bc6cf057e11f48614a8f951e284c50882050b5d304e2ac81b51052325c2ef4581a72a304c2c08a68992f15642ee8a170ea247f48fb847d09be0b1ca2e4b4782ca5032212c66b261e05d2115c4df094d06d605285590a260f3c19883cb078647dc11581b5185a10942a081cd0b4650cc88491a7285e05c40878f96884b47dc2bd85dd0b6e083401691a71cfa10920dac1b504b233543ed89ef8e5e4c220dac22b036a0f0c67f85dd178508ae289923b0ba608ac2db41b58ab2285c2ac89ef036a283425892e693df144c4f78541039a19b4115847d0b6e06a42e1939093df15648fe851323ee17742db867d041a00b49bf41b58ab233543e892fd0c52144c8fb80a513de150429f85a304560cc48d385b702e2170c08781b5168d27be289857b0bba16dc67f8201075a3e343f182ef13dd31de10282d0989b01448de4bc38a261504a07805d0a7d2bbe66a83f30fa230a43b48823083a0fec51d4ac7a72611849454829a34a09c23e5cab109362b1a3a8c0c504e11b867c48ea303fd010e0218d7e8ab30b6c05286230ab219ac370870b84d6483a370c2db02ea05e43c28750837b18440de93b28db7064c8d345a3805a325a2acc2db014a188c33586090a86122e343817502f202443c28103106a016c005838f864e00ca18bd2910bb5069e0d38f791d6a051c7b6426381e204ba101c26b0485069e0d38ecb029a3efa0d3c14102863ba2052c55905b6188c052866b0c12342c2ac862305b60294335804b0b46098c18b804b0ab2188c16d866b0966138c99f84d1011619743058301061e367c2a884cf242648b403281b1071e05a48ec82c3251a0a3495d81a70dba1b6495886ab03e60f44101438f886614f42f34317a67e134404580550cbe19742598f99062e076c01881b90f0a133c008848b00ca09340ff874f02fa169415683d1071d168e2ac862305b60294335865f00960284131830f0aa212cc91685a3091605cc24291d90b8e4aec2498d590f9a03dc3e585c88b47182c0b48d1c84c7188c16d866b267e134404583c50016093c2cf85a5015e0d3c03383d51d4615543a78371031e02fe1569192814b15642d1923b05b60c04025808f0c4619ac30486870142131c2a183c700160c3c2a884b3245a20a40b9848b23b205f424980f715de138c0d386db0dc24844385815f09b602dc10a80a5047a098c41c8ddd017d02de32e91e5016d2bbe9828bc290530f1c005865d0f0a02bc10880b68b47156416d83010096188c02a933f0cd620a4259865d09a24c0c577808b02d2122c0be8da1005a04040ed8493042a09ac0318551048a48b492492ba8413168c10448298a7a0f1c16d86230cd60284414800a97873aec2e34aef80aa0b6c311866b15de02bc0ed4aef85b605cc3c2c031005a197c8d391f9019e1dd6679800a8d370ad45e182b08ab31a6c3ba804b0c461e1421985590c1e150a3c2c16f1f5d156699f8055039a188c626869b0eea4c0c21984350c0a182c3078613080a101c2048449047614fc16381db0af606e428284b526920ad478085b70b861564a3287190fb64c8453745598ab21e1457794150d11313631187750d3631342428d4698d310149bd4c4d8d361dd40b7848508692cae9998c4d097a31a2562cb2b158a407c63b47138e260a12465c4490a0d1a6e465869aa48f2b0c2e28ac09e030f2489e850498bf187c78047858f0a317a34dd2470d3602bc3ba9303014e0f241dd8271118b176c2f14875918a21d2923c69b015e1dd428985430786518a547d441151d2e3e0b081728d371a6c5c780af0eea029c923518fa31e2aba68bc6351a2d491e1e4924703fd2e561708b948d371dd498186230a26150c34d853e990b0b9c183469b8af6073432e804b267e16dc2e185dd0cd605b40b7869b05be32128bdd17b0d113216642886918e731cc3f987110d1227aa642cc8528ce192c53754678fa21c44a32c68913d91a6e23e82c71d761a6aa31c5130b7606eca104b8f815e1dd45c75461877e0f22480c5bf1201517e2df8a6ca8bb4284a2dd0c10ce243123d0d2710f42345aa1bc2f9057e50daa16c16309491a6e7ca8ffd1e2e424c813942d0d3551665aa8b5b08c22d82a2bc7f30fea1da43e98cd528615156a2089c29be318a46f88cd4a31f2ebc6208b17203f081480f4775815e1dd42c2918ea8a718142ba539187e633547189390a6db19049b38614a5972c348e68b629803) (q (ReplayFast.packedGroup 6 0x20cc25e881c9d6b12f44384ea3918612f44694e898bee387a73ec3491a3d39ee45884bd1169392e036906d088241d271cc14302823bb2712c2770d093846388827721ee1a125e3c03b0cf62f1a0aac0e101ca0552706c27b05c20a5a6e9c26b0bc137460348f0a9b6b1f443b4921c9b0f01b4035864115de184415c42b7856e150a6bfc19b05fd358e0e382129ab306b405e81ea84c705041314d47815e0f322d3c5bd0b4d34762de93c699ff16cc8084ced8b7a384259bc61f166d012630f804899b70234725477980c648e2004c3dd00111d4e044877884c705fc131474d871200f403a4005828e00141be91450ea6003c000874c997b013c8c44c978c3639ea63cc4f71ac619da639c8e104ee383261ec4831c7530d6026807e985332f43234c138af6177a600cf951e2e050c7e94bdf9b6a44fa5eec4bb230d2f6602b805b02e12f162db867d0af12e56047809507992d0688090f507063d1259fc27705ce1c4a1a0c515068214fa59dc4af258915b62b6861495df19042ba4801880a10248d347e78a2e075c2a045599d7e15c4052c5d3042501e603c82dd0ab2029416387e703b246f405088008fcf188c121826d01061f9a56dc17902ea040c6d04ad7972a2f823cbc4bd0f2d2b169d18fa88a07143c712441d85ce3fac34441ab840a349a03cc1ab119601e2112c20504490e3e25a85028357029420e81aa84334dcc56641ab9d7601e62ac80a500f206ac10c930324761614288833100ba07341a783cb0bbe495c2e18c790a0a076c25a84a1037215d40b88627021e0e3c537946722e90e3e1f9918f27361c443b4868908420fec590421d9ee63b7c8fd8eaa835701e42ac80a5071e0f3c1e5834f075a4ab425a8ad70af608745378c5f0c961f443d981ab04ee2b1256bcac10bbd2b165348a3914da291c1fd8fe0843b08744e9944d14ce4b6c535421d8c5245d41f987cf0b8644442ef91970af60b9c10e4ac19052179a372c6e50b512aee13b86e0871f029420e8559071e01e405283cf07960cc41e183bd158215ec55d8a6e958323fc2f34abb8c961f443b4936a871f029420e838e920308040ac82d4871f02941e780790a261564052833107960f0c48089eb142a0b9c5339457286236e43b385c3252e0e3a480ca951202178a54ac5c323720fca480c3cb077a0f0c47fd1f709c2141243ac21706091f2e1a793028cf3174c2db466d842e1f8a2c0c5c3096a19e203cc079014a10761a783ce871f16dc10087e28433144c2c285d30b6e19f42b9407980f229bc03c82190ab2317c05286230b0219b4981923b0a220cc41a981cd037a076c8c781b9071e1074480865f28a64cdc23e9436871f2b3454c8a7905ce4784258838f1db519b62c080790432156405289d30f9615141e681cd075a19b23e5cc5f0662296c50a8a37096221d42f9944e8b0302942c083ce8cdb317c8c7866d0f9612c447f8b3b28922cfa47fca6b0b7e38e22c0c58500f208642ac83310b02296c47f8a8f896228da480cbdd16022f3c2df86890962450247fca1518be21d42f9944f243631046e98c3c90eb29ac1738dd08f972ccc80f8c888cdb2f745808bd90b7e09dc318850f0b8a4aaa2c0cc5f155e2b3453c8ad715b612c413b86310a1e17d41fd8ab8883b463c9c4944f07fa2b145e2421980f2156428982191786150429f83c3039a0cc402e933d0b6e174c20e8b43188a30b46008115137510762e1841d05ce31ca20ecb01283e45ec9c1438f82b239f210cc0a50796086429e83ce8433144c2a1835300f215640528219071e178c2d98c4d090e0b1ca2290af21763c5c1be8aa4871f17742db8171277a083210cc3c3075a144c2a1833102b228dc3be8a50842302541c7413f87f62fc203cc0790ab2029409f866d042208641e5923b26060d4c0ed81b9005206f42d181cd0a2245543118ac10cbe514c6c38c97057e4b2c23e90af06f642ea10cc2110cda04fc03c80a50b02086455d42118cda04fc03c8559014a084491d8ca7079648ec981835303b606e40148023037a168c2888623158215cc32f94530b86325c6c383f3222a0afc23e818f211a41cc85790931eba42ec045824f00ca0f541bd80d9232508463368079042212d452183f2842323fca2a93930f96156466a87d10ed21c44336813f00f2029443a84a3079a11f41fc8331042210740e684b112020b9c3448af8920333543e791110fa21c444804875827e19b43e58b471d1223fc2ac887519aa1f3c88887d10f661c441d68ea3151e33b40e682e7120123fe2ac866d08fa0b1c86147cb8cda04fc03c80a515820f3419887cb19aa1f443b4939310465154388847d0422073447f841d0be60fec1428b1a91ff1a2495f4211842215023e5c079027e19b456080a5079a0cc42ac87cb043311f484c8f65043e08648318ca721211f2e66a87d10ed22a5447f87cb15212b0675192f903fd23162588a388423145c10888c521163d6c10d904e8cdb029433683ca92031a2490a48c5918a085c10f8f58918b3d5410c90488cdb19b41dd8585027e01e4462466d814a19b41e548ff8c961f3c88887d10ed22a543e58ac1248e504a3e5c82309762ab2370c2e705a519b609f80790dc1087654a8a131422240450241b58aa2002c05b84c6827f01e42f380a5079615ec32587d10ed21c4430c80a5078604fc61681b5043a) (ReplayFast.packedGroup 6 0x298c99a89ea978f00ec03a42a7a3fe054c0a38fd281f70a9c0a980fa854f3bec0a48ebc838b07f40fc82a7038906fe0df8c74977703dc0af4b8585b605d2556c1c70419068e0bf8147034524ce01b807492630eb425142d384f60b4a486c19902791f7607287dc920b14442c38540838307040fb48e9809a047a12fc37904bd0a6e03180650535239e08a91e891cb23942f4935291cb494432342ed81be0bb403b48dd8c3e33420f1c05d03c5236e0fa81da91ab115464d48bd8c56171433948b99bce19da45ac7710e5e494c18448a7914e24dc230893091672abc5668463127d229e237846915591e2e4999408899b13340af92110f15228e32e91728d5f1abc2ad45718a3215c244bd10b085d222638c868890a34c7c3fa483385b22e12416c47b0ca9207e30d8dfa8f4318d43d04805845a19aa386c0e704c20fc4364870c8fab0f6c19083648393479410681c90b691a1e18d837308320cd22a7c2f718e202021b5c5130b6d069e7cc873481f7051c7e2407190ba1a1c07d844906d6190c0d382950f9e444403888a7259a120431282e722422222066c2df1b0d01c6066807101f60dac0d387d50892217414a87cf2222190c036806b058621c425e92cd07e60b7c2e182b90c2215e443240cd900a01c407d836b034e1f5442e8643019a032c26f82c310e2112414a87cf0ee644443e887110c5a1864036806b097a4b341f982df0b86095c2e582b904e6153c2ab8f4b1fce11140c5840321e2038440f8143050d207e3fe8778900b01c407d836b034e20143ea454f80da01ac8408fcb0a9e10fc342480586d60a3499347d58892217414a87cf2222009432180cd0196137c03588050faa234c240883302523f5446e840511b52016224885d004a18b432180cd0196137c036806b100a22d44698481056a184c7b28ca4900b0a543e79111004a01b403584bd259a0fcc858907505be170c77282af116648fc45747d580da12f440f92cc834f0dac07d8449112e069c087880511d1069e07d836b019a032c26f87d5034e20723eac0251186190c46e84810e4310147ad436b86d6214238fc68724610dae390886a834f01ac75b81a71ef6051c7b741a7828605347e041258c661c7c96640fb824a033406584df10ba01b403581a7105a186431488a319aa1f3c888836b097a4b3476690f521123fbc89a8fe104a610fc77280f10316050c09680fb0fa90dae41681a7114618a409280cd0196137c44b836b11ba34b446a881d11630454652436b804a01b4035806921ea42247f78f451f620fcc7ba8ee507c60dac078818b02861d2c8a2812e914722f4416c85d034e228c45884bd08ae20b2458c02500e2230c8b488e69147069c09280cd0196137c03888a311ce00948b488c29147217403584bd1e5a3b347f79135028620ba0d3c12511d2217403580691066115c0d3472190ba3ad4796412580e2043c09288a711d200944698721114645a448648a391d2205e3168ca48e43217422b8832824b008400a811f10ba049446e8f2d0e42225c40b88e6903f3d6483a48178c52043c7b98ca48e43049446e80cd0196137c93f863310ba1154036908900d63fbc87a843f19ee3b34390814701ba05fc40f84550c663dd412988168e43217422a9040824b217406680cb09be049479688b11d9a1c84451845500d63fbc47288108e43101442e88b90e4123960a390408e433cb439088ce917318cc22a810f194922c6796810f112e239c45e880584ee4da2092c85d080a00943908ea280e321747448125089201c43218f2d0c7e22c446e8e7b117234b4765810f08ae23a444b8805278922e60388f2d11ba181490084a502b2217431f8e7b024a13b4744864311622eec96192fd0e6a3212038c85d024a01c445c48bd9ef2217245cc1251172239a45dd1ef190922e642e8457105d049674481251172033406584df1e5a22c442e882f03420b1c81448b99d120494458885d019601b445c88e70c7e18f417e8e7b11ca23a417580251d4622ec85090d120f6193c2a690d891772174010801508f2194408f91e31d9522e645c812510d522e67448125116218fc42e84bd116a01ac76581a102523ee43288fbe9163217445d8f2d117a12f445c41259d12049448288b8824b049446e81251162181425a84a502b2217431391750fa24bf475a8f6d05ce23a2482c85d1d6a0492458c12510ba3d5444b4817a2ea1f6439287cf0ee61f443bf84ad07fe327488284f7088e02241e9924c900b22e417588b0824b3a2440280cb0c860334035806909be04941608fd524063c62092c12501963a24321806d00423dd416f937e900b0494744881706c70b9c7ba412591d23a24065885d0c4e0334036806b00d23fac3208905117a137c4538805106606840128fc1202a40dc7759085024a15341b1814301be2f1c7cb4feb9d12032c321885d019a0b0445e84df106606848144fe180da01ac84482931fdd3ebe1a184849f530b7c7ba4f99a5fa3db27a5c0691e6e155c7a54f8d85860c4a038c455004a230c30280709ef311547b9c46f10393db613b82d291b7115414a87d10ed21c446e188db25ae3d960878f5b868610ca038c4490e4201c2772c5571dc933de7ba829319ee0a527acc06b05263f527aac4bd114d068e06e81a311f74a9403a48dd90ba23ec25e84bb11b93c060128ea29d97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c33987f30ed2208c09f8420817b096422481670c4223c405e86730fe61fec3b4872f10462fc45cd83fb06124fac0a0842082cf2fac5f18be50c6e0ffc33993eb0ff604a43978b5524524c245cb40f78466135a05ec6310c6a2fac6018b5f104648a43b889ef173d02763398d611045026646085e680a3179c0f188c10bbe179c0b3805103c6026404e838306f60fb40cd81951e423b5405e8477084e135c25485b3059a3c2205ec5df0ba6059c1f6819b013202741c1837b1e42179c02881e3032a3b540e18f030a9a0a4c3418359088610fc07b808901860cc422480670b8612d43458b9116da094c33987f30e221da457681ad0842045c05e81f28d17179c32e92291a7a09c2341cb7918c248a41738bb887db177c2ea85e702ce01440f1801703aa0fb204cc68302ce02641c1837b1d910266341816701320df476746838bce177c0b3805103c6005c2ea81d503320fb635d80d0813b07542ef85d50bce059c02881e3002e02641be8eed013a3c9441c819b04da09bc07594050f6e3a7c146877900b6153c75c409d8bbe174c0b3809906fa078c2f38051013a0a4c78283ed1e3502760b3809906fa3c6c2f385df0ba6059c02881d50baa078c00b809906fa3bb40bf80e507aa019c1f68f0504a6027476b81950f6e034474980eb1d3e1de4043805b24da3ae49208080813b094c044809d06c21a0a04cc1d50bbe179c2e9816700a2078c00b86211e8640fc06e90bf0fca44ec41c817b0332065486b8fed2006051c3f4868b228a1a7404c8f631cca4bc43529060813303dc0a380dd006e1aa404c821525ee4ca23f4c28d052607f484346a98d4e1aa492086c3253a1a2a3f2c5e70bbe059c02885d503c640fc06e80c304da03ac3db8f630ef200dc02d8fad029a1f9235dc01f116e137a0f1c167118e1dbc0d490e706ee3d0a0d4c37d06e23cba028c1a901da01fc02881e306fe0dd41bd90e283c7078c873837321f9078e1b8837921d1059e0f181d50bbe17542f388c703523ce435d801702ce3a4c8b087b7002e03440758f612072096425a87790032016c9a48fa51fd238e448b892b23e6153a3dbc47709bd1de626c8bc30786007a26cc357064e0f2a00bc01700561fa426c835682cf078c87988c71e721aec0d485df0ba606640cd81951fd2400485983ed02ce420a1f6c65d0c42070c21381c482cf03840bd90d32072051c07b808904a60a4c0b3877924820fb43db4e658cba23c2463c85d0bcd078e2f3885d03c52306076808490bb03b404141e38bbe17542f387090cba18840d481e31e660e1c793885d09c23c444788d3d23ed217642e88b78bce075426a913b01d6223e1e183ca90bb177c2ea941904670f0c254936508fd078e32e86210cd6177c2ea83930d7621740f1842709be135c0cd8195219e12a47ff85b3059a423a0f1c5e72066223c0f1905911820d5c1958327079600c42dd8233116d230606e805b00ae3e7c7af814d1cca0bda45bc35706560c9ca1041e380ba08d41ab803103c5223e2f38cb9046a2f0c1e184d6838719740e1485d8726217481941c39b9a32e40e181fb003600c41ab41c38c4218fc32b81f90386006c3f5485d88ee0e4c35d84490bbe174c2e184b510ba05340a38f9f1fc6016c080811e90bb249448d891d125618c41fd8673253246420eac0250cba45cc46985e71e02217432e81d508ee22da0eac5df0ba623242f3888f0a16231c0ea8cb8911f230478088d311860fec30e86330bbe170c33987f323e209dc44748b784b2188432a912f0c7e23c445791f3116d3c068dc885d9e5a3c0442e504f83a2407a824d10d22da441a820c4750a0d40de1a78b94993711d468c422b993635aa063c0c9018e0254048822aa05312b48cc5021a042051c7e64f8f82863e3a80ac57b07061aea26cc0c9018e381c23b84d89007181c401501185de1a527f7c095012616ea0adc06701b6056a7c3c4791abd3a262c88e890bcd0ade1a782b6848309047c383b69fd74c5c6764dfb8b0637ea1e6c33d077e0f32269c3bb09a6128a3f4c093012a1fa27a3c3551e8d3f2e28b81d71a15083e6ee820f0b6d3a1e3118fca9aa733946a98e869fcf0df46de4e71877a16d270ec6210c4a120a6a9c37d1ce135361be8e6a9a93354c6a68d4901c2313a0d9c0e101be38720d6c1ad03660a127f0c3d507e137863178de124e13f5699c8a549f9708dc0ee4fc58be20a12618cc310c4a2712618c6230c4a30c27e0c625145d3b362e08ecc9f7f4a1417b474d81c21d327d8c5bd228530a63178c289dbb30e476e8c809f2f11947cb4f9998123b745f44f9788d630ba7bdc0cf2275252e4a581d113693de6230846913513dce23489969edf1884312891d145611a45224687808e1a1a7b2d3c9285226ba7acc277040a0b5a7aad0771fae0a4c85247e18c4a449224fc2770fc10cb6196849f03fd3d2e08280329dcb043c7724eeb85620ad40cb944b02713b9696b844923613b360e888e49d970d3c2174ebd8cce08f40da4eb78c5217049aa4eb58c4a3512751c4bb24d53a261a28f0b040e151273dc775064e002a6fdd28308ca4c5a6f3c05b085d361e90e83fb22cd33de177827b05a119e628c867899a3174c6334ca58cd205ca5edd09d0a9a41a25a8cbdb05de2d4235cc18101ca1ae2399d10705c21cca64dd1ef223931d623b865498e3) (ReplayFast.packedGroup 6 0xcc491b87d11c221f3a732c1d11add39868108f0c9cb740ac7ec81471e3938b62de85c1152d38060c1818117bd2fa630d861d17d1309e2898079183b0d1468f4989984e11a44ce498592e611644c2497392e611742348be292e725cc227897492f34ea44bc8be71312116c60e4df9885a300a6f8c08b253d37a61ec8fa09bb7403c7e381471dfd375623b912e99bf187466f4da58c5e366e30c92ea9b3309ec8f84d918b8207443cf87111f8a14ca6c6c5090bd239e42db496192c2183c6894d6185ce3a8466a8f750fb613a46a44d4d88de33526a4c72f190913ae30f84ea9a1b38c466a4d09896249d23b5c4b10c3e1daa680c455052933f617392cc99e33064606845517f93296400817091db45844764c4f88ba230a002c3d5000930f60bf81a481f309dc07c4c25868a1512610c57d0c564a3a5bcc3e716f122ce1ef88b29807016c81883568fd7016c3f54c0185c20bbc5d14bf787ba3692168c5a91c020b425f5c2d91d692d261738b4897cb2cac6464bc789aa50b2106c03104192ef62308cb6809f013c8de4bb98c3e449a5cfc26b0bcd2e6e2e9927a96f30c9c0ff41af835e2de4234846f18392e5e7bc8c2096f306bc62b81af08c630924c7cb79135a263c225899a972330045c88f6702a23b0a5c8c14b028a3aaa5bccb7927aa26225bcc4611d592db6302861305652d7e16d83128e771bec1c48f348dd701b439d4627849a1baa153c2a70c4d2d4e0ac82cd09520eb48e54b518c1e347a1b5c5c306d52bb607191ce95af0bbc13d812908ba37c253ec20519ed27be2e1927d060925f6242843092e3066c26f4961878616ea47bc6110c060ac231dd12104e104fe09f82ef0c7523b616d8314916f039447b48b3863a366a453c3bd18cd1cee0dc873a8e7300f41c4873887730ee4244801e8b6316c4039456d8ad615b23dbc1830f6d1fc601e8dd48fd30f4c1f747e581ba054c03a420984a208223e0c3710fe1103e1be8738821b01b415586150f520434885840e84c30914130410b8216511a3dbc3d716a51de60c082490d551d6e045824f24d91cee3d48d8c8e73038403b4261842e0982368c2510da10cb61f3832c8dd7022c37545659a063db22b0c5650ac11bee37d8f2b06fa438a37dc37106ee3cfa35dc46908de30ba354c2e714711a9e5a882e117211a965c682e117ad1a7e17382ef169d1a2e1738b508d071a0c53e82ef15351a0e17382e1151918ee09f82e112e104fe09f89608c4f409c76f814b1f7116aea288ad689b344345c6444385de2d3221fc8a711650c0e181904a87ef038c37d402787ee009c13583b703850fde1358621058e10fc71d43b784ca097e8d683ce835b0f5412f40278c4209ac163802680fb353474040278886141c3128027076e4ed413586211b1613740d6844309c638dc03e814d01ba0fdc5e34443846638ec310862509010ede26c81ad007609ac10a83b701aa110a26cc62104d61364310836f0c4a09ac1c882c7187913661638e36876f18841638cfc876b18841638e3284db0fc43af84c5076906b613581ad01ba03546c092f119e106b613681ad046e0eda0d6c1ad076f3f9c6e241ad86de06b41e7426d804e09ac10a826d1b8a366497884d91bd23422136c5ab004e09ac10a86270ba209b46c88d0109b21d6a136c62104d60edc311805d03c2008c013826b09b219a410a81750eb609b43b083d1a54601ea136c76507e234341e8819504d916ae2d5862784d608dc2e8c62120791366312814d1b4213721dbc2c71b1509b6311866904da3a4c1db808f1bf1110e34f87c10d4d07ce50c810988c2287a077c1471b15009e01381030cd202e60578174804f0084013866904da136408485d103e609ac31082c70c4623646d984431c6e0384077802f003200b4312862706ae02e47168ddb1c8504260848ca48ba307cc1358621058e13740a68d8a81730f4431186210bba166431d80b90d2e1a9205cc6210c4616642bd83d124561cec34185470bf617dc969828d025a02e40c6818b0ba22f7c345837d1cb51a2e3108a268d07151c7308c4f1ce918ee2a38d488c4f07cc01d83d106de365c03a45718c423a6a26ec621058e348226ccb8f01a1110e224843f8a0e08ca1f6c0e111d908ce1198f6e83e70064136826b03e508ce31082331f82113c52d42338c4218942258455146d07ce89881c283c74bcc1f841d587aa4ad20e1c621058e330a0d6c6230c4a017426c41678ba615c209fc2e7129d03de26e80c701a102765bf82e1177901464ec92d9141d005e2ef85d5002e1954302850709ae137c0ca8d12802f01442ef85d30b86179c25a865d0892005c45f80f708ee45cc514809d0ce61fcc3fd872f02ce04fc91482592612281209fc4b50ce61fd409f897d12e625ec4a8861d07f6142c31d894082cf2f8c5fa8167192e2a7c11c83ce82cf12bc8ac8bf0827f12d433987f314321da41fd93eb025204fc4708ae2827f12bc8ac8b5881ef005c8ac84d6817b4b5c584409d8c662fda04cc1a10e7213e200bc5df0baa179c0ea80170132065406880eb013a0d7c1e5409d8132065400b85df0baa22dc27040998132177c2ea85e7002e0cc422480510ba6170c25a80f708ee22dc2708199017a25f44b9898312ea25dc31b809c817b197405e8bef180e2ff42578c73161902f6224825902ce02f432b821d0c4e)) (q (ReplayFast.packedGroup 6 0xd32089c5191789042e16d88a281ff113c5ab40cb8afa288a038ce7522b101b600a82f080d7423c844406984020daa02fd18b09fd009619e842e8047042c09c4015802a1c7c012402186360cd200ac07127620054820884c802b008c01080150822047a011c80923c6008c012806d00d60c3c02f80cb0bfe4d0a02fc5f70195008e41e886b276200941538b9f2762164c2bd8069276221ac3ff8025054e186402f8015004621840f081131966079431592370a16170c10087d10fae1f3c38892fd0de2156c2ae8277195e1a243f1868501fe074c1918d5885d309dc61042a7906e37444308ecd052715ec2f34069a76221ac31780690fa20a4c3888015004621840f0927323da20da149cdd1276101a6034864722ea15ec95b41a587f617d2065ce1f004900d69fa82c6804b00944248071006a032c23d886a819b068427e40cb81960334089c8650b1a4ec2066c0cb034a21c406580250226233c40c88c9189e01b42b985c3004a21147a59115019a22ba0d2c0250cde044c46440cb90e2032c0d282930caa18fc17e8025108a01b40358113103222bc46182eb02523f247ed854d1fb90a4e01a886a834b00d443585972761045e13a9242822701a41d540bb85c221d48834035a64a4ec41538035103641040384035806a0a9c4084081895e125a01ac2a72762195c422881700e2044c08b810f06de01b403584e3006a1124417881d0c5a0a541fd87db0e5e020425a82e9088a02ec7258fc6817701d434e86c30ffa01ac19280bb07c206947e78293060d111606e80df21090c9603a869d25461b0c6df86bf060d0ba603580691d861104788408188920a543ed872f0f9e1dcc31687fd09c601b40348445088e0ba4183830502fe038c0d286dd0db24a8c920807501023bfc8e688dd064a19ea174c7fd09c601b4035806900be0b7c0c58293055e3bfc40a82e9201e41c406e83d50f9100d6271836f105e00d440e429380da01ac16f8293055e205201ac06b00d218b422782951fa63c5c3ed872f006a05fc06e88fb034900d6036806b00d24214183825905be00d240bc411054e195c0108015102e3a2c40e811f089e3e52745c657054e20ba40bc449105e205c40e42a7a76201ac0348e8b054e11d40384e8b80d601a40108015023e0872705c3fb02523a2a469c42d2849195e70593b10b2e430c06582fd108a01b401288af11a60bac7aa86570c7a2f6c46450c38cb601c27aac06d00d63d527f1d2690c1e33e23aaca2714c615fc53341a9835249dc7a141a98eaa06a479c4d359fc60a1c2f98d349fcb16547f2509982521e82849c6631db533be3018cee8a2f145c0dc85409fab3f544f14b25a6ee424c592504b8c5a412a7f9d10b0865263e0d7898e9f6f197c30a840b881a102c0194fb387b20fd2290c42b226d0616290817d030a3eda290cff31f65082e290820b0b6d3e3e7c78f0c8127024c89c47a381121e8a849cb3509862c72848c4bb096e2ff27a5d10d222640ea5bec4b707fe4c742238159024206725b8c069009a3d2a4afc74713d9254e4a98b7112be113c4aa4b7188a211a45be495392a62d9422e8b70866f0cdca30508f9d82302c22b8980a11711844f9507b8b2641ec3f3833aa1133b044cd8bfb08da315a648c19507ce46a40178cf295a34f7c56885bf1921421e91d8585046a179a633c3c318cd3b2e765860f1a15420e10082d49f63186c7d847c5a32a4b5a2a9c6190aa512e6173908284c712ec1b141a7834e0c1a078c2e104f644347a68df30fa21f6c0a0818301e2098c97e872f2482441c16983050dba022c12287c501c607c425c81a4a1070c1c97792dca0f741ec29f5081a656283a83dccc503b215127e1d1d519ad3df617082d29d3f3df471c8fc29ac73a7c66a46a584a6093c832469f839a3b82303c69f0d49156630385ff0c1a184c6b141c78c22181c3068613038e1562831c3ff0986111282cc2ef2599412e317862916fd31ee5958c7a8e7705f439d4701889a1c026a6c1a11a9906b607281aca07b18cc95741a986f606a2112c5bf044940ae06f807aa043183ca29501187b649623e0c3d50f81400e32e8d3c9267035449941e584d607927ffc19123ad3fa62e092fa997b01a465e45f58c3a17d23fbc5bd0fed3f9e1ec93da9fc718748a0448b8cce122a7ecc5bf277d089e2e082269f8b4bb49b8420385b2080a4c2c98528153f0623093d49f73138c9e74fa188be4e9a7bcc281266d3d9e2c191c297ff028c1a34bf197e2301c25e8bfe80b301648c4473b81ae0692338c18f0ce24d6a37dc73b0df60e041bc83731e511cee39d8f6707160e147994f67a1b60e44793473b8e7643727b1d24521593d8623b85009ebf047408d86cc9a9b32149778d4c892b4f8424a4c79897a31e2521c63314864aba70bc2e11c2d3cfe8a4860519553cd61a783410a7e183c28b843322d646da796d18308fd3cae0fc8dcd0a2e1502792c4bd20213c060948f009e3b12ec63c4f0984d64d1410143118c7a472498c83109e0b11e46a84f0385b63ad2780c2ef04f60492380c4b10e013bc60d084632479072e0fa81ca9c2f09ec70b4ec98c660b9c98491ef0ced386e23b8430892f0ff470d9399092d3ab630c8ef09d3f4bbc6424e9b8b2601e239dc73b21dd3a4e2c981db983a30941a2851703b601541e74e7586ae015c1e54e11816a) (q (ReplayFast.packedGroup 6 0xa342bd907309563bac0e3908d0f861bd43648765204d12ae86086410c1e184428d88f7056a35d40cb8ffd00e604e485c84ab020212445928f651f2a045451640a584ca0ea2011c36b182623442eb85c309c60dbc32086430af60b1c47d81f50ad6141425a850708920fcc52380a522fa1a34011860d05060aac149866b113a250c12f83a9284a08724a1c991136e14944a6468d9b1638a47178e371bee060403380e507aa0fd4045824f0d19234631488d091f7190c16388fb050614148be82af03324dfa47dc643058e19041588b03056923463168a4691871164238891c86d70dac308861311f623443218709058e12149bd833d11850dae4a188cd0b8623ec1b584b51d820fca4b1c4d709be0654254494391f623443208643090a1c242bd856f125f183c367843086d723ec46886250c861c2416384851d8224bc71e88ed168e10146a788b106d524be32182c7090a3b0486048fb8a0e304c46684491529129e7e881471e29008e16382b30332496c01140a3894e058c05180d091db233421c858311bb45bc52a40a38796128c051840a91a3234460985c3119a4454173908091a3225c4b948cd919a28a2467c02723ed23362c18a6491934a6c4f448c38c4a10c4458914b0142195a458cde7086107ce44b81f2915f494c18248978b0622262328a3080b30164219487188e22ff2435c86b12861174587486b889e11a44a248659312113c22e89908ae7175c2b94845908a3164237899c908b11549f8481d88d6160c8bc452587f6113c30c82950fa21c4413b86890a4a47c2296c3fb022a18b414a87d10ed2108429691be9037184c222834b19911fbe22e844f13151f7e23a8d508f7f1a246bc93088f43046c00a4753897a11541f9449f839a1ff2091c123017a303c30d8b6118320bbc31a82db0ea6302c24f86251a4a30542de886b1d6a301224fcc0f16162fb4258849f154a1fbc2e0904c893f09ac60c82ef069a47b410081cd093d1d4e0918627858603fa211c4af07fa108c96b44cd8cba1f82091c0bd1832303c5b082ef05f213345858ba1024626041608e2b0fc21fbc84c8bfa899b16f42e08c15154a0b0432e81e59c524492091c0bd161630645d082f916c209ec1778c0f119a23443138c050cbe0b04714909f224a2a943f7881d0fbe4f2c389817d04b637a2084c3e5239d03fe5af82ff0336141205ec0bd0212048c07f8cf12206287c22a8bf505b61894692934f0a1a16f4177846f0c5218644a087bf10d624bc5f5897681ff0b6c2668cd50f9e44443a982ef03ca287c5ee82d305de33543e892fd160e343494487e3039a03fc550475396ba3ad45ad8cd50f9e44443e88b59108a3a8c64b85c3196629fa266c2db0c4a349430c8c1116c6303460b862f0b7a14348ba87d11b320fe4586928926c22a9c2568beb180d048e08481f30212048c5148cd50f9e444450f90591435079666a87cf2222302482c8bf48247042405e8b6316ba2d54a2c8b5b19aa12c43e8812305be325c4198a7e824721945b1410993e228a4465888881ff08040f240bd90c203fc2668109024601ac05e443997e212ec2618bf2817b09ec8868d630ea637cc3e881411a9a1c4405e410981fe218408484cd05f210e44b18ad7173110e64388889058238ac3f0881b112e24bc4ba81d10f4210e49e6489784f62b5c54f81d1115d21c64bd8ad717e913365d18983099a11745fe44cd84f618bc6f9915b028239a4586410981fe218443888970212048e5ce88d5173104260848be711aa2f8a084c10904f618bc8868d731e96358c6f987530fa20f940c181411a9a2b5c09192fd23421334370489781fe225c43848af8f420524389475384f644346b98f4b1ac637cc3e887db07ca4bf43978cf70dc24c241228752912f2614444d1b91ae521c64388bee90eb0b7405c4871961a18bc4c1883d88d222c207fcb5d05f221845b180ff0c4a0b047159125107903fe3148ae316aa03fc458895090cb2d6c46a8b5685a70bbc888929705a6461a092c12902490b4e25a886505a521ae25d923290cb0564369475381c61d4a0e0c1c10ae5189e60c82ef04f618d46078bed17d20ff4257911f0d6a46ac28687f3252e305467b82011b190a5e177827b0c523d2c886915b0fa21f3c3ed8d7303064bf438d872f07ca33dc14b930901c6189a07fc0ff16a921864308c011689218617082e716c5213630d8dfc9093142c31586191c2121165ad84ad16b120f65718a7f107a0744718483d96c225448878b569073081464c48378c4a18548b884270791052e07d88372016052c7da483781f63b62417c2771fb1202640489da903b1fbc8f044fb896e13ea40dcb0b128211745824819981e25ec22e8bf4902f41f472748158662204687b88dc901307444e147ff9c4e27a23f7c7ef16151ff616e93148fdf074455247a7832605ca348cdc30d22340200ac0151fe5024e00a80928e3f00547db440b802a102a02cc01500b11b7600a907a8d9f00547af46cd802a3cd2361c0150d991afe00a88ec8cf700543f74657802a4db227fc015198903de00a80f689fb00547bd4497802a225a108c0150421111e00a9438888b00549b3436b802a1b3a19dc01523750c9600a833a8647005441c431b802a4582068c01501a100ce00a803285fb005488542f19d8a2382153c8890f4d047e182820104b2) (ReplayFast.packedGroup 6 0x15ec2a781270a81153e2a784490a0e20722a7c54f11991aee31486748d23280c8e689ec8d1b517c4ea460da6de44522a0c2370a8102f632180bc8a8318342a08a208cdb2f5c6498ad30c23081482445418c1a008c82585411245183601186430b0602f22b9d10d0fb61cbc7a583e5229a500c0c18aec8adf18bc13a811508d239a2278ce4f1a2e05048a6422b89ca13c4115456d804627ea2b5c3af171915062c188970a82279451882751cdd153e0118643017a160c2a089e514c227341778205203233522a0c02313e2160c4fd45259f722aac2578abc86ab0cfc29f40a981520f2a1a5d255096a24c2083c10728490d0652b84b11465008e011857b046a008c2bd834b0bbe179c1a082710b1246942898c1c868315ec01187b9069508de321807880b300641aa85250af60d0431187090a7e183c304860300b108d631185df0bce08dc2a083e9268232e411a8d248a8309ac1e591a3107508de2f3826b0bbe188c981923b0bae421c19f866b046e1dd2296d19b22611496384857b0a8a15041aa84fe837b18440de451b809e31342a244ab869e3552211d1db0bbd06f60de8540877f12dc64343a58af62e7a1b5d38109bd0d2e3218079004508de67982fb0bce0f2c11b91f6867333543ed872f0fa24bf41738d0d0cda4c22155c7ef1ee6307a0eac5c10b7a2b52011c023055607544918a5f0c56032c283847505eb28c441e89e483ab008c15580cb0afa141c23a81d5146618b429289e6838f032c2bd82f50c52283c1738675038e1fea17ac57d124a2844173911508d2410451942b1924611bc52a42ad806200740ef41f383e62992155c0231826170c15593d903e61d4c0ea42ab94ca28fc3a98a54839307241558a3f1246279452a869114610aae2be81d51466279c296892483e715f453441d58afa29020e4cb970afa059e35d892281973d9c0658f671441028e0e485b8804707542bd86410046059c0f980a3021e141428384b508920aac26a90310bbe44f42e183c907e60cc451c8a53084627b20eac57b0c82008c0b380a3173e0aac97191e503a90aae01187090af6177c2f385d7063507ce011857b173e028c320816723ca177c2eb85e704de07cc97181d50b86190c4c782ab069623320eac57b0bbe175c2f3826f03e60bd40bd870905620f3c0b4919f078a16942aa859f09a2359c156838700ce0752158c6250c82016c215833d1cf61114478856d056107ce38480d08147008c384857b0bce177c13785d701a2028c28281950f79028e011857b0bce09bc38485df0bae03442e180a3067223340f9834b87e612d4476912328590ce6011857b0bce09bc0518643055715ec240940682cf19e42e981671ba619f2154d32313c108be061939c814719042bd80a31a5210d421985df0c16183c309824f106d081e16c8f0882b7116451f40a38c4a008c384857b173e093c0ad80a316f2179c2ef826f0646081a051c15b0146313401186250af608bc28088ed1d82172486088f10bcd08be0ad857b0046093c5cf80a3119a18a4312844919aa1f3c888833d0bce177c13785c30bae19d40ff82df040f002c31d415b8af6028c4668d2d0892056c25a8cea82b7141432184848147357c0ad80a3004615ec5cf81dd0c4a190410382f50c4a1c242bd83390696109c8d68657262633cc8f3831b1d79056e6af80a30c4a19040ad82079a524fcc219927b0c16184c2e9917082b7189432087090af60ce41a58427088a18549898e7a8147183c7ad402386d6008c60985d70146056c0cd80231826190c1b580a30bae056c82084d703320b1c32082b30e1215ec40d872106724b8c1d4415b89c21f7c26f40a38c860dac0118c13058e1894384857b0146056c0fa82a905f6064c10382fd069608bc90342078e1215ec2f3856d23ee02841328207260d056e32180a3058e15ec58188548147008c0ad8405285a0dac60983bf02b61c242eb81f50145056e384836b0046190c16383bf03ea15ec0ad82fd16da0d2c9038d75045f0ea42148b9282b719041b580230c86304c2eb9041077e0b1c2b588d10b860aac159860d074a11248ba815b0fa21f3c3bf8773045e29742558b7d14a512ae38480d10686466a1d2c6250e1215ec1d292070672195a155c625055615b473d80a10f1e10ca1dfc643058e19042bd880305610c6602684328613189417e865681472d1c06880a317fe0efc019422f845e0fca127c5d30bbd08be26184bd1491071e39788ae821b3f045158455145d008e1b586410c8615ec011810d0bae15cc2b784810a350436086802306d6190c2bd848109be030ca03410d80460dac32086430af6120408685d70d1a15ca0adca4714120b9c88a410d91a2008c3218481131e0dac32085470af60b1c71d91751c7a1f6c397815b0cf2174c0b385e5218a043430982ab05522ab47e990a1045e018c12b8f5d010e0c220adc0230c86263c24082c7218242ec1eb8e3b06d6151c384857b095604340e382ab055242347e990a10116093c0c583ab240e42bc13284451eba0c640ad4309a142430485d83d70af61794862945d04b219c450b80e5061104362bd851b03ea38f471d8641051a1c241d583a5240e09943d4871f021a3d745b88fd3204e153c7ca468d8ade146e2b583ab240e454c2f244ab8046190c24082c7131e42ec71e8e3b21820dac1b786410a8e)))) (q (q (ReplayFast.packedGroup 6 0x18bc32387d10e221e7c2248e4f021e10d4760883b06920ac209fc1db027e075a14cc62f0c8e1f3c38d827b05c20a640a48c2883af11a422e8a2a827f076c238845d0c5e016409f86470f9e1c6c3e887110892204440a81d710c230a40a4827b0531075e64d81d7021e393c44d41d78692326c72f811d0c1e125c0eb8542902b11bc238845d17e6112468c931126e920460ed847100b2190c408904102452046237845d0c5e191c3e887110f3e11249ba8c511c9e043c41d413f8c86076c3d089650c860b04312912505f204fc71547a183b6190c4b2875583b611bc22e86430eaa2ed482080788eab09ec0ed847108ba18bc02c864302461d540ed846f08ba2ed23aacbb70c8e1f4430c850d1b6247c419887a083b7076c4ff88110eaa016431786450fb61cbc3e892fd0e22076c4f4927101762742408c1db13d2016440847559426076e0ed8915102a076c02c875513ae23ec4f9475580b223b402c864b0fa21c444eb92d70eaa1a22476c9fb137e3b344eb4815902a190c40bd09700f1205602c81db0c961f443d9879f13f616f428693e711aa33b23d0c3f91cbd1b76025914b02f118462428eca8ae3164c61241db83b618bc32182c500b219143e8871125fa15c430881cd24e220544ec461183b6190c02c82c50ae218bc32287d125fa1c4436e87a10c22205484a8577138920562bb89bc8ae3188c2b8912511ee01e23f3c11d023613fa308c61112211e8602c862f0c8a1f4438886dd140e245c84a89d88dbb076c15b8d0b023a046c81b84fe83b301e42c9842b0dba0d243f381d90f41076e0ed894300b218bc32287cf0e36205c40a8b1e902f250c0ed8059102218bc32287d125fa15dc4e648118c5e1914293c7d10e22205a0edc94300b218bc32287cf0e361f4497e85271022076c476894c91ef02841d18e4483b716f40ed48118c5e19143e887111c9e49cc47b810f23d62712293c059128618bc32287d10f3e33b438885270f9e1c6c97e89311022253670b88969287016431786450fa21e7c4a1894c8ae315c471e9124929b283c02887949287016431786450f9e1c6c4a18bb715f625b409482750c0e0a624a1c05911d924c631788ed8c8a1f443d988ec925b08142e28d1c91f7045473b48f78b7a44343e7862f04ea206c90f48ed8b7a4f5c2868feb11ab0734198885483b71ecc97e805927ae14347f581cd066221540ed48d18aee2aa240ace171291204602c881503b504f69a58b8f02791d560e6810f056d149e8e683310a4e2042336c61f1c49032e06587548b2b039c7d945218c66418a197c60f065d001606e80048857164c33641078856041a28ac59519dd0ca619485208193031406443558a2a0d52466c40727dd125625684948d63186c35848c580ca356245bc4b117791de61258de88623161c18846cd81c61de22d8c183116d0cbe19785b08c73187c31c44fda06e1b32064c0c909f922761a1925e912f15dc49648558ffa4fb46a348158c961f44388879f0a1a2054676483ba7c633b241bc47108b2266240fd0a5103b181c2e08682903718642868db108261a12401cc8b0962310a3f7cc3b0962320a3efcb6b09622e1a3e1c4490a0e263a3ded3c1185d1ea62588a548d4f4d2c97084090861071e84581c68d23278c2308fa68d1b26dc4ad82eb12d91a2e1a180a5079d19b61a4854483cb0d0c1e7405980b215ec0118b9f05f21a4432182bf1c560792306d38d08c24af2211c0270cd50c9634586a683b727a457a8a750aee2b920e4cbc909622eaa0e3c95908d22da207fc3251a3d016607f80590af6076a07fc1c701fe01642bd8422838f03fc0f981c90c1a03fc2bd8ce3038d18360e480230a0a141c25a84490c860b0c7d48b5e839303fc0e44583941e15f4508442388464fca07fc0ff00b20d0c8cd932f0af644c41d4454f8c46448207fc0ff0892141c08680ff81fe008c2bd85df0b86141482584b522ea0fcc3e78a39148e153c705892a824f2f442588bb081ff03fc2b681270d2215ec88a8cd50fa21f6c97e872f13de008c50488d513962d3453e8bcc8adb231452e41278e1203fc02c857b24f6179c89185c30bae0c6c16d80230c86049ca1689711f19049e011904b22ea1f3c8888c2d222a0bbc2b640ff80b2162409388cb01fd153e0118a0281ff049c0118643058615ec2ef85c30a0a12d407f83f30cda285a2a0c0c3018a0bfc35f412780b2162493d85c3024e150452e8a3908c21a346d4454180b2162493d85c3021a1834093c023024e15042a787a9103e160a336c0230af619b43d4904b265919b6317932d221a1f443e791110f7a09642f285c3207619b464b85bd15b91ef688687db0e5e1f44a0183050cda325c341467187ca19c23d4c7a9150e16f454447a98b7e17045c5476f9c5a2a4c5ea469180461a4464a454f824e08142a7469180464dba306c2ef2229160e5c68b8708c23a822b6c023140627dc935454f804626fa2a0c02313e5049e01189fe80b3016411b80ca80b315ec2a0812700b2008c05e43a5a35644446b582eb09da1eb214bc01f0a0901662a080230c861c242bd854f052e4c0c91d87e700b2073417e82c3074a177c2e1860d085a230c17c90a126de1a4214bc54f0a8e0e942c1856d119a42040ad82968c1b10c4224860d0d211c8680a876f1e4e0e1c79946f5a8863c541c190ac8a9f) (ReplayFast.packedGroup 6 0x349416184811c763aec5cd8b96814b0bfc18940098a46002405280af05b609ac101834d037625cc0f040a58c86189c05240b7816e1542052ca8d0012189416d8d250c860b6c00482f3021e0ba482582190c8a1f443cf86bf233a33b4891883506624dec0ba858d01490bce0b987a70f8a20041a1897c85d3002431282db1a4a412c7268643043219143e8879f05d2073417947c58f8a05ca10cc64308de086441793748f8b200421946bf8f8a27a216cc1032849093696e864b0c8e18bc16c4009849a00222a0c39d24bd09360578b85259220ca0cbc6011f15002632186bf22460b6c161831323ca4a4417f87a70336064c0cb903125c601cc9db80a1005a19ac0fb8d8b1bee38fc6b68d43198638cc6eb824d01ba0022174c79513d23b3417442f38a820b6c18082c306264a4417f88f302f61e9c97180a10cd6362c6d98d431986051c01d82f2953f0f0c05383ca827f02c409f4a9582024eda35fca8922ba2a546bf8fef0a82448c35f81951a26135a54ac5231512077416d8d25264e38fc6c58db31faa13bc71b4a9389de3f5235fd15d1fde19ec73886be951b0b6c3218f8c9513190c3134a8580623e7211dc23b15b50b665c4845516fd02a616c80a88deb46cc37a8bde86d7354423a836a94ff40ec37a8d6a900b19742e986790bc6009c40249ef8c5218bc4f78af094eb174c28c8cd10bc649a44ffc3bd11fd27de2e1841681530f0c6a285fd0bf6128c2549269032a02a433d413f95922a1455a813f157927be7668a8c937f186c35a436b878610141a18cc11a2606541b54999880a265e9348cf90b864e3a232c33308c917a628c86568a3b0804a1541d98c3207642f48dfc827f142c09f4407946639944e242f1822a0bc20e5c51d03950fa63128d24865f0fa41974025880e009228ac5151fc926463198f248ce3095c33847b781ca1eda269c63318f10ba61748ad481a3393426980d083b7076c591446f98aa115423789989313470418a494992922b5c58f498580464b7464b87d0930727342be89ce930334944f4497f93aa299493989ec92f71664721497783a2273a4bac65f1c0e101432b487190e2117422c898290e321c44ce47e78c1e1f9c219496188d625824b9c11d02f1072e14081ca92cb506c9a482ae92c3116462c443989ae430485790bb1e2e0df421c495d873a141a45bc9e3116e27724acc65f0a9d090e076824292ab2554235937c8dd309343744955963a116458449539ea201e2354c6a9140d1196232882292a315ec65c8058929b164c2a24931939612c44e24219926208624a2c2650b320e841e7494389fe24a4522845714b5250628c857892634fa449b845d156913fe27f846f08aa247227fca3d08ba248207fc4ff01fd22fe2bd88bf00b11eee30d87ba91f7477c821440f8076103a106c06d041a00ca40cc64302b6206247bc3a1085d23b6316862b18b523567be88c3220d2346100896091370e748ac42e184f60b846f9444391360b9c221405f8342017a461c20102b2258237ac4b50b863f8a068cbc701a11ac637a86b11d712056285855b0dbe14ca28fc51f041b083440a489b97a20b845c4409d813a0bbc5a448979f323e5c76e486b8c36474a41dd31b18dd20561e085ba90274e84252481196562f9463d84b718c51f1e7c78fcc8f7b39ec1e747a189223cf2390d03f06fa40e237ace9f029a051c7b84357805e0d5a358ce391d9d07062e981c10cf1044e2e981128b0f161c390454b8dea3bfa035c54b00d518e646186b08a973b0431c45498a92152c2a690b48a9341b42a490788ea7274c4e589c70ea627523aac929122a391c4954721a15e3aa478b46f5a0da0df483846c380b60d5a21cc43917e2424460641a98e4206a2358c92908b62912353c5a50aaa0dc42cf45438dea150a24bcf63092e42a478a46398c7211b4229899a8c7326b422d8c568b0f161c78a83791e21161e1c08ea48a873c6c85f837d2165149e2c38e84892f48bc1b88f0e88d33bb47ef8ee8882f1e7c3d98ced2756169a18fcd890d86195a160c16500650a666968faf1a51076e3168455196d076632387d30d61075e2868db111aa1e520a2c7bd278212bc632413f87fe18e2009c1db002604fc4ae845d16f504fe009813f03b626644c6883708aa25fc82089aa827f076c234847108ba004c317844900b2190c6118bf90d4e191c3e8871108920b044f48e4f021e051421a8b9107423f5a009c1db0c86004c4a9813f0026076c4aa845512b211648208950827f076c009864312a6076c009845d08e211bc5ba904116ad004e31780590c8e1f443888013027e076c321878b0b7e36940eb84171c9e21aa0ebc013123604fc00981db00b21e84234845d0c5e191c3e892fd11a1004e0ed82990026016414d844903b237840e68eca80270c7c14c813f03b601640eb90410026471c4cb40138c5e016432387d125fa004c44b431f922e0a660ed875500b20a6214dc44906922d4421740138c5e191c3e887111c9e37843e7871b04ea0a6c00941d9928211644a2413f83b604fc0ec886b00b2125a009c0450c8e1f443d986190a1a328c6d881cf23e203d418f80130f8d125e31785270c8d076631780590c8e1f4438884490c86125c409854303b225222a1c0590c8e1f443d985bd0a1a36c446a911a892f1894727810f0862182c89241d7a6ea)) (q (ReplayFast.packedGroup 6 0x16fc10286e525ad0426173857d09724074766886919961a3c071818304a204221a3c0231d6d0c2628c8fba85fb0af431f82c6857f1c84776420b897a3b220bcc63f22d1040e0bc8175020623a20facfd5034201420f4c3a1189902b600e80ad07961d441a3932f079e189c0ff85230d860eb45ec922502b2141419885df0b8607a44f487a70c36082c0fa85f1050a1c6433284e714b1082e2e089d083eb14dc3dd879d1006139c94b8abb179907a630d85bd0b4e1ed4379873d1aee13cc35940ab95da02ac0da8641017d077e47287fe836b002400940bf8156189405f865f080a3c0c703916b002606d432b833d28c106d605f8e070cbe18940558f030026213420285090d9e10cc1989125036902fe05f860f0a121c2449786cf08660cc48f581b5889202ac0da85c124dd06d622481e919da274205fc2bf22d602ac291813f03ea082c17e80bf0b1a002ca1a91bd03be02840da82a10021082e38482bf22d604fc3128657067a23343bd83ce817f45ac2a3820b1d7e0bf42c68567237a13442d280a10b3e192404582a1054a019c1f18251078a124c0c583090d4e02fa184c59f00ce2de41e385c9091a036c33842fd8762454c2f3420b8a462bbc2bc858d19fe175c2ee81ff069a0cf446682ad2296131c353880883eb18940188f7903ea082c0ff85d70af1082ea1a91e704150afe05586250a46182c309932f0e1204fc17e81f5057e45c42bc42bfa65e1c2417e943523ca082e0ee81ca815704fc28c8fef0ba6334433c83c1015619f44a0862522d60afa055c5190cba082c16e80ab06112506302894095db008c09f4ae99e263c642488ed091bb2044004883b9076237462e4ae580b23ab2571c455238914762f8851d1b192b561a280788ff3112c25e84b107f640f49f587f30ff21da439293ad1c2527de2f385e30af627da42cc1d110b12b3e0e88277242d2b0623a8d5e955b0dc47f0483b91ba20ea228c45108ae28ba555d36f1929111e532844714710d5e00c83569003200450749838c36260a553c9f9025228f2121c2650486020a552cac124c9050e7bb8ee702863ef2550c06100ce3c4247bc3a311ed252e4a5893e8d7f181435f432988520ca41d343e1a0da0f8483a4a93804621a2547c5b30bb50c6603f8c4b06312a362c685748fcf0d243f3853e903b0b743f08eb510392a263078f4705f927fe25d918119ad236e697917f19ad13863a884e08cb318fc32c45858cba44821aac5930c4615c460e83550b46183c3048603197a3c2a02ec6412606161491d91c900ba236a24ac331092927f6316862b18a527be65284328f0b1e149db49bf8c3e279205bc0b7098d0cfe19f83530889260e30e861f162925fe33d85de92fb1fec9664973866244aa4b0cc41096232224a3ca8f14b5251692f943506620eb456244eb83a213aa47fc86b145e12bc524486b895a4f92426c4051ef20092223ca4714d2111c53648339bca17bc426481f8c6218cc520481d89ae1722203ca07096228321b6c663080e278c5178a3d06da295a203c663096228e451589dd080e1aa47d1879c9003281c1998a0489e7148c7ea84b1100224c21b6c27706d9139e27984e909ce4022279d00d09e6417a400c1d113b91f1625985a5098e2a4c2e447a793d207444e843bd877a24423aacc8d0962311235fc60f0c263baa223c57f0b050096012844706a2047421a4683966612c458b45e9975e12c45e745438b82150a2f2c7f31cf1160e1fd844d1b1d0db61fd836c8a870744435445f88be18c41b084bd1b0d13fe5998e5d162d10e6202881286db18dc1b640f7a4d2344c67c85d502c608bc07b43bd83a2244a1b6c61b1ac9028e1de80a285ff4e1c17f42f3966a12c458c42e9975a12c45e642bf8cba17a2055c0ab12e5093606785da83e70bec5b6413f801202f4009865d0a4604fc05782dd23da189c9a2413f804e449205ec0090026148c05e857b0afa04fc283824f13ce11244c1928913f904fe05e8009002615ec127857d0a464f640f985831a9a249205ec6430012004c09f82bf0a46093405e86bf05d2174c66889ff0bc50ba629185990bce21742a1424d827e232c09f800900262e6c291864313de0afc32287d10f3e1c44179824d05d2177c2f385d511fd0ba632e866b17360afc4a282e90b86141c282839d121a1d541e7816f04390ba62f1875111fd093617c85231c524dbc4bf8a02827f190c00482c5002609343e88523027e02f435f836d05d24cbc8de848508710ba629180bd06da002417c8643090e0ba440e90a0827f190c00482c5002609343e8879f0bca13fc179813e8bcb190c00482c50026174c2c686830bca4cc40f2413f827e093235fc3c30796334402585990a851a0e004824d0fa2004c28c85d30b1a49a435f42f385f2148c8ac833105e64294192881d24190bce29181dd05f2226c850905126de257a09fc00905f21f3c26b813f05e6428a1b6c47108d625844a38eb7126d04fe5928ecd027e2b3a179c0090a462074341836d1d3a3b3417946bf8012148c17c881f05d1189e0568f4e868f02b41a34071878601c21b6ce9d2542239459842ff974e12b45d442f38fb61cbc3e892fd05e612b457380bb15ed0bce3ed872f0fa24bf457c80bb15d10ba64df85251d9a086695f8b11162506ee1a1836c80132a2400480590cba15f416d8643233a) (q (ReplayFast.packedGroup 6 0x6ac35686c907aa034c059415d8b66156419685612349010602086f7010e41c406282451b0a05742d8859b1fee41d425081fe835704dc0b3d14f2089058e6ed814d269a3e1207bc9331bb6053407b40fd81a6026a07bc78d1f09031e0be817f016b3fdc6ba8fc6815b34cc698866a80cb02b407b80b502c615dc06382050e66019439687fb02ce09642c885e10b8640ec17940f7818e03da032c0ad051a019407e8013128d059e05680b502c6081439982590aee1ca437987270e7a031c33181670a1a34742e185e10af613cc2994163818e03f44f440c781fa058c0d580ad04f6019407e80b5018e072410281d124e63f6438a857b059e1bcc11292951a39058e0b181ab015a02d42bb872722c613cc34441ab80ca101c05a80fd11fe058c2b682d1203e498c1a040fd91fe02b42b683c305de145c2e18fe30b7212d4100918725fe33da056c0ad0c11031e03282e8815b23fc2b680c7035603f431f8269016a085403280ad067e2a92056c1ab01fa18fc13480b500ca13cc05682410392407c0b340ad835603f431f865506da3cb403280fd016a08548fb81ab03ba031c31f826923ca20a413881cb014e02b48cd83cb081615f4108436d9ea611fa134c655016a085403283c308fe3d4c99883ca81fb03f40118946835709a42bd80fd816a1224032856d128e101c17392dd0972103454987d10fb612d427483e50306170c97e872f10be216c7f1930914b24e7c10281ab0daa50ac07e815e84d315ec2c5859109e609a405a821500ca0db210ccd452256025c0b688d1044d03de2eb80658432190c47f82db016a085407b85030046108c6a281dd09e6373c2c68065090e3722279c0b5042a13cc7ea84b11461140e10c800901ee23fc05a86430cbe0b6c71a87df0fde143c2e18c6700b2090453e929724f61f3c44b913e81ef23fc063915d224603dc1e18a9f24d2508c33d40f791fe086407b865f0a9e02d433183410c5614e428188b70b8a3b345324503816a198c31586470fa21ecc2818539816a198c12092a913d1143e47f80b505de086435d85170fe6090497e8a7c81ef448c07b80588847256447f42198432108c341421991fe197c2a782190bd2108e47f82ff8cbe48c2134c7a91461090663f84b1186d086605a81d1043103de8ae80f6843323fc891915d01ee0b6c47f865f22e6351405a821512c208148f281dd1b55058e52c84b1146902e61128e490dfd02d647f8219016a24c405782db241602bc16d826901722b6c0b194350776090210cc0b51262031c0544167965e12c458a4145815e1c2a093c1770402445a05ac219016a143c49840b5816a08644988167015e051416e82ff024e07348f680271a8a23fa093c66311ca049c58842ff90d60b7432f84230cc6239434841278c96446429c40b58432296c10c893102ce02bc0a286630c920bfc093862925ba1f443cf87b303ae2f341e1912b19a20cc405a8bca8847073421191ec8c93086432489308a73198c29c897303bd19260a2834d0c1a195c59a434d85ba4b7417387d10fb64bf439780b9069a0c120b3c5ab028a17a43248167165d0d3612c815921060d320b3c5ab02ce195e83e8e768c9312c432445e9987212c46404145828a143e2f482dd0d0614643aa42d7a5ae1c3c94b827705ba1ff410082d702b202e20a2c059028a0bfc057888e828b008c28785ab027e0512287c059004616ac09f87df0fde29fc3f992fd11a910360118cca85a309dc17386630cc218c42e2850f1b720b443f992fd23e22aec1fc8b5282cb05942068d128c9316ac16e81c90fde146458a460993e612c44fc45ed8a1a198c3fb85ed05a114968f692090699086631086090a4a34f432f82191a7a197c61682ff0c4f0b9c08f45259a8a1492304c2dd1261145e31a82ef0cea1fcc97e8cf711864b0a288c1cd12a10d2e331834b11790d4e0a68906867f18fc310865f052214441a9833f0c2a1c7c28b90208baf2bcc2588af88b57205c2c882348b4f3fc48d4457d82ca204a2bcc61f1772199412c871923d63bf48f64551858e1afa08fd1eb021e4b5c3878711252e1cd408f87e2897f12fc368451985ce02bc28c87350e224bf496b902f1ed914669848259017247b40ac869e899f187469a43ed895a3c721cac5930fcd0c5e12287b6857f18942c24293895a1adc38393d284070b6c101930b040d08ee30f86b483c32364985823b0f0a0782133c115212634fa11dc23b03b9084e2d5813f0c0d08262b38dcc83ef00e41f641b188b64642099c2bf02660e0c1bd8ee6826740cc1c98ee28247122426b407f87d61412032c69102ce3b3421f4011803a00bc01580310cba197c001807f024607dc267806504ce002c2d0801105f2470494882130db602342a8830109a20e5475e81b1150a46bc10a8133064623cc2e49235245a0f748e84133842a134432485e1041214f437e8555026622ca133c01d005e00c410886a68247007403f80a1003a01fc01881230af607dc26786090c020a4c96f8267078a13442cf8861059a15d42a6826b0bf2081455142938526048e00e807f0a32048c1d8858b13e2007403f8a230cba289451485c505de396418b83c480ff012c03f80c523821ef228cc0790b22146c1d844e784ea0bac8c2412585de0492246c1a11ad10f06388876907810f8e45d8cfc87830a1c2f992d084a3) (ReplayFast.packedGroup 6 0x356312836f0cd60f3c02586a6818f08142f640b3a4fa4c2204dd3b90ae101ee2618bc080eb343466a81cd0fa2015e97e82dd015e049c3fe404f81be361401d87ae8087013c12140418c06500201fc2bb007b18fc73f403985ce2a4a010c62b0211003e6be890d275e1292003cdb51a0100165ed90a48003403c000907109de039406a906f07ba060c02b86e280030354837800107a641c2000c021000e41d40029079000200e48348043007e00f4352809303323f1c010907300ae41c427a800f20d900fe033906c807b00e4834802120e6060406a906f011a1aac36c80570fba41c2002c09b00420014003c0b320e10016002906b007241a412b802120e641b4033907101aa41bc04680e509ea1ae43648040800b00e483482570302008483980d520de02340028f8500ae106401e8eff007e001c35e8f5700ea0354837831d000a3e140238057066a1d0c1b48118807f0354837808d004241cc01c90690302095c01e8eff000a3e1401f80751eae035c7df933a80eb0dbc025403f804241cc01c9069007e010e0729070807f0354837808d0302095c18e80051f0a1064023926d0e820cd201ec06107160374910803c8073008483980051f0a015c83884f5007207dc77f4039804241cc83880051f0a41b401c906b00f61a1a01cc02120e641c40009075007e3d5c047832320f202cc83680d520de0c8401c90770742031a01ccd8324ce010a010d075004200e401f80750a9502163b186cd0e0501d60258f56807341d4838906d00ae00147c280851dfe00e406e80750d421b2406a906f07b60fc2042c0f3004200040424021804203ce06a83c880430dbc06a906f20da0c841ed8067011a00147c2805700020e7c1ce90711dfe41dc072803900ea1c2401086970eae48ac1b38549064641a40c086cd0eb64194049819503323fdc7e380f303461ccc09640d5a0e241b402b80d520d603dc77f874d0d421b2407080d5155a41aa07bc03f01ed03561e3809b807e3d5a03dc74100871d840d6403f808641cc83880051f0a00fc836837901f9010e8369071000a3e1401f83d5008641ac1b8809a8087010c000839f0109010e0028f85007e015c77f854b00f500f601e87e4800b00147ab816f020101061e38156800b00147fb816b0201001680780411dfe00dc06a800509c6015c3f6873a8083403c8388005008641ac0b18001008241cc271805720da0de41ea800f0e923f1a007c17f187a10ec00786d88087010c0b1c0d7201d010e00284e30002058c61a907120da0dbc1ea804282c7015c77f887f20e104be34884fe80f724cc06a8788800b0014839907102c601ea007c75724560d94007812e82af1fa4837407b80ae2482010ceff00ae0f42002d0710002055c02b800520d600846ec887f1eae05bc8b98480800b403c00280db1f8d00160b3906d073e3bfc072836f00ae00142209075030a1a7403d418589ae12240bf80210daa2eec16c8ff682cf059c010897920e5059e010847e82bb1644932801707d6149c9a04021a0da0084839907106f2059c0ae8a1a82cf0084839906d02ba41b41a1906b06de008483990710822015c3e0874b0d8a11cc0b1c4f5201d057621b843b20ea4d347e34021a0e21044000842d20d600840abc7991dfd00860ab8057007a1d3434c86c1004241b20abc37120d904de408813f107504066eb8dd90cd503f61ea809a81b70404469409b81b6078c04d405780ae403a05ac6cb02ad015e00080571dfe02d47e381410f323e1205ac0571dfe000405a8f85029e41cc47191ad20d64d2483a80c706de41c41f080e509de010c07bc2651ead031e0008082816b015c77f80010e91015e037815320e605347c28ddb020201bc469906b1d2e015c9da83ce80af1044836803d01ba015c34c807680af1b040104043a7ba010a020c39f2295000605a8f5720da015c807907107aa0104069822f003e138c24483ef0ebe4844262928501fa404417b800120de3e14250934d1fee06140af40b580ae010407480eb1dfe419c05a902b20e241b41ea804101a6365a05ad00f02c63bfa04fc097079d015e838907500ae13bc8074057a0ea41b402b8f57201e021c033907100821edc05a907107ae01040638eff01da419c122906502ba1d843af9267098a4a1404f906f06421f545fb83b308823fdc2448fff1f8d027e06985b3026e41146538215013d031e83883d70082034c063876107dd031e03780410186031a05ad079016a419c0768eff201e010483880c30eca1d84063d2a301ed02d6043806720e20f5c02080d3049616543ae86ab0f46063405a4057a0da41d40b380e91dfe41c483a8041018e015c83540c787ae1fc202bd06f011a403c075906700ce41c40208057062e419202bc05701d241c406381ab0462329c376853d178506ae77f840f2089059e0b380c78d421b24020907107ae031a0b3c0e91dfe41c41e3873920d505760209071018f034c1f74041a0e20104059d07306f241b2020d07101a6152c83680ed01d2019c1ea837106f6419c7ab900f20d641dc04381ab250a010483c824b018e4cea020c0ed20ce019c83883d5201e03a47ab808703561a8c36690690d5a1b2439880d3016641d4020906f202212243e684e3226501060769067201e03a47ab8dd71bb20c9c0ae90650082059a059c0ed20ce03a47ab9071201e))))) (q (q (q (ReplayFast.packedGroup 6 0x248c489813f004600842a941c98892357c31c80788043005c49185bd124e244c09f80231d9a24444058807100a2494010892a821b188400b8923021a17042de89111e0e249a086c92b00ae245c00b891305ce41342bc811880af244c00b8923021a042c494813f0046015c766891080af005c491810b125204fc01189131256015c96e410d9226005c49189270b7a043408c904c821b080c00bc15d021a0c2400b8065123604344908591123a19541fd844b0c0624ac673853f0ed2356a00bc91d124224ac0e4810d0a2a01e425e832d0c7a2494184831d0b22249c28d8016865b04341848d408393043428a80791242114c48e410d928624a408681c9039a24a40868913067e1f44388832c83930724765433fa2ea192c317802312290cb6145810f069e10d40e4c1c9090904364958929021a246c490833f065a01e219fccd50fb21c0448e433580f208e42c3432d901a16ac1aa431d8b220c2432a892b0c064b1c29f87f306621da42558921123601941fd8d2a86233cfc11c80790b160c440d443179242247449584bd12261894256891f240a207448b89110232407a188c66f08ee2484495891d0f96162c1538927066210b4188879f19cd0c464918d7723d60462153cf3f122606b449280790cba34f40d589110232248c2e082a727750bc694982d8833f01944c182f1146228bc51c84bd033e1124188847f1236165c9298098833f18fc8c6866f22d219545038a3300f215ec7d08361033d0bc6032863f0c420c748c6866f22d201e41968317066a24ac532844713da197417891250e8d0cd619a8923091a279219ac4bd1ed20ccc3b4845f0f263bc4492431d863a0194196c92118e6278a18ec065062211fc2cb831d03420cb44f688b511c10cb63fc85c323050c762cb892b097a179c12c8ec8833f142c425884f0c6612f418086a91d9233f41f184d30d2a1fd40cf85c10e8a3f9c2ad431780f2281c4008a1108be285a188c47f007e245c03289d918e6281a184ce89035611fa17bc1a107c50bce32f85a685d318b457142d98b822162054cdf501510b467b58952852718b46fd427b895e2e0a0b3c62b02cd07062ec88a6824b18944ba4017802e2d0203cca1b0382287c48c89db04ee01e413d8a0505b61b74514812513e20aec050917284f724640e08a1f143606841f18a28838328a428381c113b6246403c8621089211dc50c81151f86351450e41c1a3720b6c50282e705ba286c31989db0cee1fcc0ae87111442202434440bd821e01d203cc2931452289c03c85ab144204fc01180af05ba18a41e783311b6228944028d25058e25ea03cc079143e289c4e1815d144202f41a389da80f3138c4ed8a27038201e416887cb069e288c31586470fa21f3c38890f704f50b4650f82d108aa286a168c1c105a101e651381c1143e2864230807905a328847668657138507062bd802300b227c409f81c105a22882149ca2713b60a4c2bd802300b227c400481c114420574168c8bf12a20d3c0e68ac723990a4e514829300f22882149ca2713b64b743e88ecd138609ac14941d78b7a075a149c5230bce27dc2f185990ba6289213dc6890cda0734687426980464b72101c0af0405015ea0b90130fa207340878056848709ac7a942259d361ee403c41879d361f9c03c40d9984e27a2023c1d10a1a16fc13b82050d123e0490b87150e1e011c16786f3252e089c11285a90b5a1f8c06c825707be061c93c42419a9e4d446944239809631341e742358c7e32aa118cf930ca63eaa116c6670dba167a0fbd35722bd072e23c81c910620e544da81cb0b82227449f41cb839211e4489899b08ea26b40e589bb097a189c4b787e1103a182c47b8b9e8397072423c8831072a244c23a89ad1296072c4d184ad2099072e23a8479039226b44cd8831072a26d40e5896f1226252c20293d10fea33f44dd41cb927e244c4d6862505b634944dc81cb1e06268a0e5c50d04ee12b430f829308523fa20e4c1cb0392248c57681cb83c6072c49141e38b2610ac1a493b883970d0c0e584490c961f44055925f1226364449e893b0b7a21220e5c1cb0892192c3e8877f03c64fcc1d683c3133a44144d241e3857e072c224864b27e60dac1d681e312ce098c4c941e38f9e44443e8877f220a33f44b441cb88ea072c0f189a715da112423a8995052a1f440e581e3134e079405789371b22244a0f1c5131cf9072e23a81cb134e20941ca41cb88ea2654316844900b219143e889ab039626a49608416839711d44d58059132a18b422486450fa21e7c3ca8ced0a5e212448941c9869222fa0d6c5d3061106ae2c884fc83474a042cb82fd0cb5061689584051a5205a4689418182823b1a0bfc5bf15c9059614785e282bb141c282870902ca188c04d859127ea49940ae83eb0ca2176c8e4890505220c446cf829f0b56168c73d86ea81373a6c03c8ad50135059e318863718c505960b286231a4a19740b3823901d618ea0b3c1650c4619740b3818104e223c40bf41818c4634942898235045a17742db417f8a0a144c1e7834f183a141c0ae848282cf0f2c1e1829682cb179c0b1c5911d35055e56f82e7153104f65338a4506c2289a096c95f14c9049e6388db282330ef44914101a5c24ebc21940fda5c204f207bce9111c103ce025810281bf0b9c37a40d7880a05944cc916b00d9) (ReplayFast.packedGroup 6 0x4ee043813a86ab021c8c9434b810e19fa165c08705950c8e043933a85ff021c35542f3810e49b2174c0870eed0b8604391ce8577087400b42918cf232e4065426b82ba1662134c5050646178a03dc07b17ad031606291b50f7903ce07987e284cf2a4449a8abc844f116c51d41f78afe29320efc1311b4d076e2338266836304541e040b3a18e15348584047810e011a046c61f04ee19b42fa911f0e1e14bc344408b84d6349429240898396357a043c87303621f4404392dd0af60224045808d010e18a475385c303621cd405941b183624bf46c941b1a5fa0234044808b1a4e22a2046c84703b602340d8808683b705740ed80870112215c42f8c9d10a5076e32f8847010e153c04681b18012218a046c08d010e09a4439408d908e1f4404681db25fa077c043800925fa1ecc65181b1004648142fe85fb1b26021c4cb88a883b71f443d992fd03b6077c65182bf0361077e6c988a083b71dfc97e8d9303b50236311815d0fa24bf46c989e30efe022404688a90932481444f41db8112023444a849b113d06c66c989e881531c8c984408790da02a404381b083b3045427341b1908e217c43981b10fe633f442941b18112022c97e8d2682170df403c40f38e5a25f2043c0f3200634f404680870116359c0578cfb0362341a079c0a927ea20fc0ec80f30216213c0ef8089011a21e46c981db0e56043c3838d4b10fa0e3c24e41df8112022c7c081d102ba218a0ecc44908ee213c044808d0116076444588911132057445083330efa227c45486331a4e50fc7538729096a170c3798fe3194627a20ecc0f3021704540ed40f3810e022c4078d930e520b3c113815d105502a6054886d026211ec23b82db01e6042c046808b200634f46b384d10b4206c689482f2821745cc0458d6723ba1342054c85f0152042c47c8089011a229448781df0931042e0ec810b0362023404481df220a126447541b1826202240468913112a11e444c889107fe12dc98e81f70f02221c39f82bb036231ac433410b82621124044808d0116126c3be878306621bcc170810b13d2328c45488a10b5e0a4443342e1811a022424d81df8f0e1cb46c941d983b2237a0edcd031b250766410889f0112022c0e388d71b263e043938729039a458c37992d7021e0b6c45182b711ea328c47741c7896231ca054c2ff0cbe229405489091b261ca43798ca30a9e240a054c95912062294043808b1b261ca41678227015222120c2c45d02520b82092c455227e12f43e7877326c62f7c12b852105d250ec1ac8758804b071c1a585c1042a04fc0118ecd13c6009419881db095a2cb46a781850892257c0ef4025827e008c76688ab042a18942e0934703b22cf42568b2d0cbe10148b58f79004a112432587d10f3e14c4676850913d2147c092434b8696002401186290b82366c1aa834b00120d1c0e389e305b609a43e887b30c4a2604256892d01562ca21aac34b1e06071a1a5c1c706aa04fc011834704d21f443e787b322220d944f1888d095a2bdc06b840513d20d2c0558afc86cb261409f435595da18a432387cf222217046cd8eb70693278c6b084e524b9071e03285c1038e183464f81c700ca17044f18e991645071e03285c10c86071c0978ea0838f01942e083471a6e071c75041db9d5a076a1a0d2d713c5050e47d814280673824019432d9a42348c335422d84ca040a098c017045a04c4196850708a10cb611680170262116c03c832d278610c2196c22d002e04c422d8079065a0d048c682db01fa124c8cf4341845a005c0988457231a141c5534131a46218042e381310caa07a4296433f9ca64832196d2f51ea50c76626914b086908b6918822d0c0245a2116c2db246208e418b8a1b045a0de42d243178dba171a188c463161d0c2646c8da08563115c26942ab85fa31d2153c61b137d0046008877485370a9c155830905620a6c7604309854e0c5c18442a7854e20dc188846f062f410415542a78b7a0a9c18b8ae510890c5e2de82ab054e0164756904110e10aae1538059131a0c5c15585bd1d5a219218bc64302ba263a188c01708ba286a185c45918b90c260ae8818854f232c321806b00ca0a9c2248059061211741a18d5f24be043c4f18ab51d9a09dc158830b0b1227f2184c06500b2265431686470fa2357c388810f25ae244a153c4490c8612b42358455143635447e242678666099a10cc115099d080e4f480590f290726285854282ef18f49fb410d8046191a05ec62f22c61f4c93885110c8d008615d80a0802f24ac02b8021002e248c05e82a71e7e0c44493823900f224942bf83170b8a11dc2808417096a4b3a05ec01700ae008448d8621095e247c32f912502322444489892304ee198c14287150e1e1b9c1679111252e02f4493810b0432245c19882e70a3a14da05ec9130042246c00b892300ae188413b84af123e197c8928119050a1c3c94b87150dce24443ca901f14fa15ec48b92291229015e4958057002e244c49180210cc624a449580bd1092249202bc057123502f649480171246015c055891a80af24a44898017124604fc0118347123a404c488844f01790086489801712460434494813f00463b344888657021a24a400b8923122604fc0118ecd122202bc16e8021021e07240bb891b02b210642278fb11ede17e4335402180ae245c0868929002e)) (q (ReplayFast.packedGroup 6 0x17ec2fb809f151a018c2dd80ada87a009c2f1409f80fa0dbc03184b5004e19a42f385e30af6163410485c303fa377411e807f196a37146d78dbd1b7636ac6d9806107aa091415282a11a7636dc0c5835480ff188c310807f18e1020601385e680ff395c096407d80fa01e403f83810722399a03fc07d00f233641bc8cce80c7009c04f81b300c2018c04086230c4217f40568e211c7614047408e8d1aae4a9c1eb8d751ca212940c78249102201fc41d40ad8c4218942828480813f009c04f836f00c602043108625197e33646708ca919ba02b41eb8ccf00ce12046ba8cc309c632b495383f50312331c3ae824905fd027e040807d8c42189404f80790c421894241807c80c7020406881cd00c6188452289df1a1a291a031c0270bce178c31180d103ba085410480631d0633847118e6d1bd6091c1be83d50e19018e031818d0882009c7338e151bbe02b41eb824705c1034604080d10242009c2f185c30bce15ec31080dd01ca039c533850b0c42048406e8a67004e179c31185990bc619a40778e8d1b960e7463883c9060e08f2077c6370c4a188451b83fb13d6009c2f185c30bce15ec30b844104ee1aba073c0270bce15ec09080dd0bc6170c07280270bc6170c3108505004a47b43a940e58c4618843128a631462279452f88ed0c8a29943e887d707e61bc4220855b002e17c447340dd804e178c2e185e70af6188c31085d30b1a159c03c80dd14c629949b1850514a90376310862501ba28dc53585830a0a019206ec5f70bfe18940da82b905be445451c829314d9034631080270bce15ec3118a3f148a277c5238eb723da271a056c0270366039c65f408188921404119407f804a0b82013c0ad010201fc31186210c4a009c0ee80d1196a31c454e809e81a301fc42e409f89063372040c623042a077403f885d042a0204056809f00fe188c31085dd0af601e43128ca119b232d46748c7107b204b46618ccf00ce0de49988cdd061e32c423e8cc701ca38042718257027502b6056807f00f218843128e670702120c74040ad80fe01e4310862506fa0e442418e6a813f01fc03c809f1a22012c6a9409f80fe01e43118621013e0a4402c8c7119ea371402593fc810302b410a8081013e01fc31186210c4a141c0328ebb1b92088c74e8c70815b01fc70e409f80fe188c2fd85f70c4215ec065824f073615d2040c07f013e020403c88c1015a0df4702821b1b8902b665d821b196902066de821b1bfd01fe38486690c4a08b406e80ad00fe32d400b8d8106120fc203fc07f0c42188c18d80dd0c4202b416380170586188c08180ef0102034409641038c4218942248507035d034631486230c4a0bd2040c623025a18a4040883d1861020604387d10efe1da433486250bfa27744de802512ba14148cd84b5010203444f040ef8a8247ac6ce8cdd01de051c6ab40ad8c4602b46d980270231037633486251d0e2b6a056c0dd015903be33486251aea2a5206eccc31b1619a431280ef029a064454a832c815b362c3348cc301de05343c6832c80ff040c03f826f015a390c4bf8058815b040c03f86210586008c6d181350c420b1c1878e5505860a343118669054a04e43c68def00322364056825322a6373c67280dd06a5040e03f88cf0206188416180231b4619a43128127276e064409acd5d07be005a093c6210586008c6d1862311b2058409a88751b9e35741ef8118820719a472183130046066c28283e080ff01fc31080170c4619a4312802703ba049c6388309196a0b2408143099b02188416186690c4a0c240c88135276d01fe310862300fe0c6e0138c7080ff009c31086230c4a07742e8831b0f86177c03f84811b9109be13783ee87e30c240a6878d1a350fbe07680c3002e18841638d8b03860534077878d09b90f8633485fd0626066c0c98e3f094a188c31088dc8613188c312814d028e34541848d3a81df03bc6a143df8cd2051c0a08ce525ea02b2093c6230c42077409340ef81de330a1eec2131c5100863108239004244820f8c5bd1b2903d62e084ea81831ad433287f30181012630d86650e321ad43f9871d0c62142c024903b1c9e0bac68b8d6b0f5a4ba407a85cd0b96050421e81f087a30b6c8cf86dd098d0aae1558dd4878f09dc40d429ba06e3f2c14d43c1a0fa4b5a084c629010e1f3c88887d10e22008c344925d203a00e408481cf097d0ef61fe84bb092a208a1d9c62902110e8623f813087171e9c344434f85ba0d5ca128d708177412405d86e91c190d160718364837b3f541d940419d1201020d5c06518e628ba020c1ab00820e2c0984133802e01760998078808301042d58591037a017479541bd808216ac02e8591008218fc2d581bd077a47dc1a285a3027247f415c4345877a16ac3a883c0808316441a280410a7d0d162c8815d068a0d3c1d043c18b2234e49a043bd8b22179a1d9c68913c50a6e544829a860f3e2454740c1a07635ac1f282eb04ea1cbc38c8693060a0c1c938915701c6060c06043a1857a4e921c5c15d08fd010e16e8042830345dc2f98cde8267050c358813307260dec0c08eae85370d3c9bd410d963212bc52940878046192c086862b0c5a4b7414d8c61173621c2042c08701090426043810886db021c2b9436b810e1f221b4c0870ef10d9e04388c486cb021c34040c1810e03020f8c08703e1) (q (ReplayFast.packedGroup 6 0x1e44448afb00b3039c3e7871b0fa21c44081862900b20854031883d16d613c4503406381ce1f6c39787cf0e3644444ad88270d1a25b46b5938b2806091c1b64059820618a407387d10e221f6c39787cf222201644ad88270d1a262c49c896d1ad649c418291151e9a060c110825d04b60f94684836a80b318a407387db0e5e1f3c38d87d10e2220f45038b6b1a2e44740a08e4e807f01e401f806301ee002402c8103971a26dc2b78c3a80b3009c00482db020624e46928059015a26ca081c62900122224060800d20fe2dac1d7810f00122dac16d80e70fa24bf408140f7801201e40ad80f700c600fc013800915a6039c2b587d105b6448408792fd02e619740ac8f59192503de01f806319aa1f4407b83af021e4bf416d810382e6056496140f780122a1c16d83e900b202b45c540e799aa1362060c65f016f009c89040b188b22dda031c0270c860b0c11c80a1224900fe00489e4802325c40c984a4801b018c50580b1001a04c423b80108043125c03c4011804e00fc006804102620b6c01092310dba028432983b101824c4c00892df0116078405b40c1801a010401f807903ee292a058c03f01620e8400640b1801a0104918860b016245ac0578206816300fc0ee82db001a1b748b983d114a6135c1548fd522de1722010c00d007e00840318a0a807f02c4006803f08f64ae401f800d08f604c49fd82bc807f294c01f80c11636278c4898f0115cd030600680e7026211e401f80c114a603dc5c08b7312ae2d9c3fc80f50b8632cc54140f7801a039c09884790182294c07b8993188e306c07a8243156503de07b93c9097a06aa07bc63500ca00340988449020628bc4cf812901ed040e0819385002d040e780898681cf00fc529806317662efc5a58f0112d100fe031800d01ce00fc4b440e780c60034073803f1765039e031800d01ce2efc57b81c7046a281a073c03f00190306031800d17823124098847b08f22684615806518e62c9a03ec175120208fa031c06313c1012630f804880c701f400b80630182068452981d1167d03060318a49002e01f40e8800d018228b40ed93f500f1030600684770a0d01f606080e705ba294c00684d702060464093807d2822051a03ec00d08f201f20a3cd3d0dba172209ac27505d61c4a093c11901ce0b745298017024e046400b81a107c6294a08cc0c11491040e0608a4914a6030426b80e705ba005c0818119024f2dcc273810f1ae1046616e800d08ae12f4747917282070304006807d01ce003400b863f05ba45cc655831701df11b403c40e78182294c1808abd04ce0f8c55940c193920034058830105ba018c073807901821b748b9858b05560d3c2aa83331459030600b806300f2003416e9173018207dc05083b10ca6089c18b40e7801a4fec073830103460032073c02705ba0c0489281ef05f21b741e240c1852e020a058c0410019018e00680411495003652980c114a200340098063184e292a031ca51027e003652880630162003404387d10f3e008c67683310f66034e9f08838816300340318a51007602c40ae816309fa0192058c063001a0814528802301822f0480e8b2680c7018c52880870fa21c441e080b100c616ac59340b180c6003452880870fa21ecc3cf80230c52075a031c0c11522294404387cf222249740588a51001a166c55e815d00c62afa006ca51010e1f6c39787cf22221f5c37887d125fa008c14686290182034c0778a9110f612e4984803924ba060c12580e307ca039c1918df1242200340db815f0dc103be5288087149e309c07787cf22220304012834715ee46e492e40ef8fa21c440608bc1164e0396344827700fd034e07280d281cf0b9ca1582d50be209fc13e815f0dae1b5436382e90596173c033855e81cb294404387d101bb1c441e040d394a2008c060834d15ed030601382db1a4a034c52880c10012021c3e887b30f3e008c529862903ae293a069c02714a203040048a5305b63494031c0870fa21e7c011852305521e54031820281a3073416840c1844a292a05cc0270b0902b696e87d125fa404c9cc8f588117009c16d808a813f14340e88047105e02e496a8250812741f416b40858b823a52040c33300f101fe3ed872f0fa24bf4642930907ee50aa03ec041033e28ea024c049018101de4a88ecb1dca0ada031cac3068e31b2030c1b10f2500ee2cd817e806f31f40128ac8804f18940138669045900d61c28078804f00dc03180270bfa178c01a84a90076066c147403b806a009c3108669062a0ed40e182c700c238dc7078e291b160f4c0424035806a009c2f1807d0bf617dc04f8a8d00c60f0ca1e4035812a018c01385e3003e135c147819900fa027c01386230bee17fc334862104d20c5401a82b907b900de0318037094206540138164806f034404080dd013e01f42fd85f7151a018c01385e307d6176c013807d0bc6170c056857b013e0dbc03184b5006e38546ef8dbd048e00ec176821500fd00de013859b00c6065406885e3012602b40d980a700fa0dbc03180d3006e0c8403b4037806e00ec67a407787b601dc34b87310771034e04f807d06de009c70c8de31b823414123803b043e0bb2056c063032a024403e836f0bf6333c66983db064202b42cd85b50cf6034c1368cd8815b027c03e85fb0bee2a34056806281bb4cfc1e540d180fa) (ReplayFast.packedGroup 6 0x144c06886888027001c009803f13c629544e589f914ba09dc17780bd0e4e1fd463b8cf70d7601a452c403f82ba001c321803e8027022c009403f807e27944fd800f146215bc02b40138156004c2898c1d00b102ae0038643141e27ec02b8185147d00e6694800c801305143f04007827e021c3e8800701ba002201bc0870fb61cbc98492e5007100260038027027e008c04387d10f3e27a46768331040607343d985bd000e143442a4007806e001c00480870fa21c44055838b13d102ae05c800680ff03040064037800e002404387d10f3e008c2918795025a001c0048023010e1f443cf8ced06621ecc0698037001a001c00480870fa216f438887d30a46186407880070012008c04387d10f3e33b419882db032e00ac01b859b0a0a0f2420b913d192217140b989cf017e40c201bc0c1000d0096251800c803f1b4c00640078a46049c388813f0046021c3e78007003e009401b807f0b7a23240728adc80ff007c09380250c32001c35a8065027e008c04387cf006e1c443cf80d702124b5c56e8ab1083633b201bc6191c5a2a6c5388a97140e1ad431483c6804b049c09f80231b22001c3d9879f13d233b419880d2803f001c09f8023024e1e7c32180ab001e01e400f80251b2227a49978ced13ee0cc4896826b0351007e00780790156001c09f8023024e1e7c01b80d701be007c03f8331079e0f2406a816f0a0a233489e40d781ae29ea01bc0ab000e04fc04387cf22221f4c01181270a4600dc5388a7b11920d2408c40378a46186406f807f001a22b4424803681bf148c2de81d50ede2b7444083b280ff1e7c00f83311a9e3b94694407182de0f3a00fcced26b1001e00f8007004a2752003c523003e04fc093877f0ed21c44038800f037a0194012859b0046001c2308104800f001c0068263077a281a003d15901be28241988007140d01c600f8025027e008c03889e314e2255413180df001901c6291859b027e021c093871100fd007e2cd813f010e049c3888523003e01c406b807f84ee1a2403f805081af04fc0848a7080e3275400fc13f003e01e401181271b2201c4055891308e227b438480870f9e1dcc01180d7001a042457e943b14110426011810880e3049c09f80231b22325c28f801f00f21da42918071001a04342328a0702130b9c084401f824e1dfc3b4800f0a0e112428284b5003e04a426a800d023a208c9d5827a823b049c503836316320474558401f953e007a094c7090cf625fc2f1889b09c1049e3e88087027d047638881d10d11046630c86b4821346e46654105940e29cc43b81091561040e2268078815302a455d4101895a1f443e7877f0d6a4444882859d207903fe2b18569005103de1fd8a4681cf1bec1d38078819b074417840bb801a197c02a4027804e3c1a053c02703d902960138d44811f009c3f54089804e06fa03dc02703890156013912480a7009c2124031804e0412017c0271ef100ae013866a8053009c30a400f9e7e003a008c2771685003e82081e3001e00a400884d7026e06ec0174029801e00ac0188029023a00440f293f3072a029c0b78137233a44c43a7402f85f2014a015c1e5015e047408d808f041a00bc007816f02d200441a181010055014e1628213214500ae8ce84d7033a00ac1628013017500be008800f09ae0be48cf802f102204fc41d804f82c613f2017c2650b9100ae16180a4801f07943458011068634a46a881cb0746164c0b486d30586003c6bf8e611e06084a00eca45027e28fa008c34324be004200ac0271a49004602780270686253400a8e07066e34a40f28053088a4fcc1dd82651aa2072c224915920823c14202865f06de05a403984b5269a10e4008822f02f6479431d811b1e060c7c163868b049a2a8472d8e610af600746388ff5059a411a00ec0870fa21f643ed87110e4a1cbc0de801d00a24e5c1b480cc803b0904802830315fd005682080891e7e01540f28f0b03ba03dc013801503ca4fcc00e81ff019e023c1a1807b01ce3cfc04484330c0a182c01585e3061a224c159402b858e07ca00ec8cd03ca0074017802b0062015479f8089208203fc15680f781ee009c2f184d70f8a224a07bc0a102de4672044c68b002a0222078c8ad037902269f985dd0b1a3e242ed405584ca079200ac0f703ca099402a81bb002901567c38329229100560f28015004e0d0c0788432809f3a4c0ee401583ca0994194802703ca0d0c5ca865d009e015400a81b90aa1013e081859b0c1e3d440448ac103ca09941a1836f233609c4163804f03ea3dfc0a68ef2809f405c8028edf009e406a081c0f7004e0d0c2198f87079216cc32e867d0d7e224c2f140f783ca009c078c16f1a49039e309844500a610ca05dc8111c8102c6023825080f71e3409c84090865016611b805880c74c2410b942a80b304fc01fc03f00c6016403c8b4f0c0e2edc5eb8459052a3dd43e782d300f5018e01f801300f202c40318b39061618bc2cd80e7239a0ebc3e887cf0fb6011497e871b0e5e02ea031c0b100c601e40788949002e11c419c40f194ee24e413a847115ae4da407883628163018c03c8b8d150e2bac058833880c7016401f84cd0025016601f80791112016459c803f00f2222402c8913007e01e4444805915d600fc03c888900b2039c3e7911100c645346b581a1096a14144f14063807e)))) (q (q (ReplayFast.packedGroup 6 0x4fc1e8402f83820092004c075002a002403c87cb000e17040178641022600fc04b805913c6049c04f402f802a01d43e58079000e170459b802f00b20412017c02f0209016600a84ad00b101e600a80090155009601b816912c605a40124075811601e403a8e0302ca005203cc07502ba00542158610804b00dc0124075802a0afc00a8009026e00fc09f814502ce001c03a80cb020204f42e2881480eb003c00a406981ca12f405e401580d2005403a809a802b02340328c5f00f2030408489e30d6e1c1c097801507fa12ec24a8b3a802b01fc00a409b98be01e4046806501361adc37c89e30212005416d80171b5a029204dc08d00ca01e46f6408d82ba005404581dd027e0b6c015822d098d01c630e83fb0c661a12031c27906cd00560438077011a01c400a8c5f00f201948d5929704761cd413b904d0136034403180f08137019403c904d18be1adc37c91ab252e08ec39a827701364874225843f00c6034a04dc0d500c602f2038c079002a023403280710432005a038c07100ed0236034808700ee005462f8079011a1c5438787190e221b9c88887350cca12bc074805501360b9c98482590a0a16042f1409b82ba001c06c8acf24960b6401f857b049e0512046d2d700eb045400b401580ee005403440718c4e034200ac087002a0cc492f4015866201e404d808d015a001c0ee8017058e04547bf8015051600fc38a850d00ea1b9c29980d90af6494c3df401580e20052056c15d0209026e2588331209a02360e6813f02c6151203cc13500f2023404d80070b7a00fc2e0866301e2036461980e5010202b466881450a1618c40eb81a5017902b61d68ac502d101e6046809b000e170409a80f101b201e408180bc80f3001c27185bd007e17043318007010204a405e921d0ece4a5c03c81130cf219041008cf7017d01e60038081243a1db437886ef0c660514065850b02ea361c2af855b035e01e426484cb04aa038409d408d8136001c2e08135017a036431985bd007e2e6c0a2850b0b8203c405e83fb0cc602b43c5808c826b026c00385bd0269075e13b80ac825b04b409190f483ab04441b241cb88d23b9c0cd8ee2836f06dc574810b21623fe424890aa8393290426183be838f071c787810b214d071e0cf81931e2107167f68df91f5a050481f41c39d663eb40c78f9e837f3cec2488f40812b02540b940cd822a03320dbc1b7216d0476285811d039106f67a487a11dad06ee0dd9033207e063c77341bb8376042c0ce8eec83773b8c0c8903883733f440a09024836f42f42488ffa836b167c0ce85a4836700dc218412d825a034c25b80d480f30e6403c41af872e01e20d5c35b00f106a61ac807883470d7403c419f86e201e20cec37b00f1066e1bc8078832f0ddc03c4195870201e20c9c38900f106461c98078831f0e0c03c418d86fe01e20c5c38700f106261ba8078830f0e3403c418588ce01e20c1c37300f105fe1c8807882f7116c03c417586c201e2006c4a5001905ce254800c82d30f0c00640e98cbe0032062c0e901890596020818682c312b427d415f84560e920adc4af13fd055e47b8318826b009c01f40ad815a04d401f40ad8b7e16f405685ab000d04d632e8c27000e170402a80ac814b0294006411d8cc62e9208cc0832296030c4f7410d810e01044f240dda046194c81a4097827e4134043407d885a04ca03ac1d10b7a4c0493083310e2a0f3c37382cf012e1e54114857b24a500be03a8101132202e200ec01d05ba398c01f8007166e00bc05782dd012603044f1811d05ce082c67e82590fe64bf403e4093801e0b742de851904ee024c06981cd209a485c06bc4ad066231a4006402f801214342de80d7021a04645048633097a055c09a80dd0fe64b1c0a283c1015e0b7438791630cda22b41fc800d22d6197c1e68175005e0b020abc277097a18cc96680f311721fd410083f9093e0a22003c00714c500460038010828f001c0ab413d800e04f20a2c00714cd04fe0038c70826f001c5684135800e5142096c007266504a60038882824f001c47e4125800e242a08ec007164104660038bce821b001c5804109800e2c5a082c00714b504060038a6e81e3001c55740e5800e2b3206fc007153103660038ade81af001c5f040d5800e318a069c007191903460038c448183001c5a140bf800e2a2a05ec007157102e60038a44815b001c53c40ab800e274a043c00713d501de0038a1480eb001c5004069800e28da02ccf030019015e2bf8078807f001c535403b968e003201bc4050019008e09a84ed27990076007829a8027003c51a40078026138c0038037007600740328a3114ca11842f58cd5021e1f443b4877f00ea0ef44e6800d0672197c05b8a0e803b00ec0038a650026003c03c803f004600dc003803b003a1f4438892d7021e138c3218619147e0a640068101024900fe003803b003a1f3c888801313f6416451f401d8026190c0438d01003900ee2d58e93046d00de3218037007621040c3403b800e279201bc00713ca27b400984e300ca190c2d589bd00760362009c013000e00fc02b8a0f000e00dc5324057800e00fc4f2801300460b6c0458a65139a02e40568a60807f05740038a550b5600fc52c8a5d000e295400989e3010e1f4438889cb0d1200ec0e6807700c900fe0038a550026278c04387d10e22) (q (ReplayFast.packedGroup 6 0x28bc9fd803d0c7e148c055801702f6010c9ff81dd0d52371c82e90530ca60a7415188c70122023c0a14043800e4fec02a80430b49010600582bc8047002c0558a070c3e138c032805f004601043cb807f00922d92020c00b00be008c2718065140e010431a82eb07da134c03f85c101762aa2020c00700822dac2e085bd1502009c5b7402380be02ac0058a070c3e27cc0af8023002a28c42de93ff004e28d202fc0170016281c2718065015e0b9c02f40af802e001c224863f22d203ba055c0ab122602bc05b800b015602d405780bd140e0b9c86a40bd8016244c50381a109c601942248ccd1a921e6a057c913016a02ac271806508c602bc05cc2e7014902d616f80ab09c6019448982b10016244c271806514122c3c231805e801b244c00580ab016a0b7c271806505620c440878a09161e33340ad879300561da4927800c816b02ac48980b508c602de22b8b0e816b244c08780ab09c6019405780b50016138c03284bd09ee1e4c3b48e1305ee281a05ac2e70163002c50440af8016134c81681a1141100ae074816b005502ae4f18007014618fc94089dd015615ec4898185014a231c2d28007008215ec4f2808100ae279c0d680ad93d2001c02089e50b7a277c1fd8055137a37941738ce3018d02ae00380a3014a18fc0038913007a01044f2808105ce02ac32985068157001c01e865521ae439c95381c48153170441940a580162762051c00b057a00f2006c00d02e60f9c4b8409f800e002c141802d0c7e07e415a8b032839026e4ef8a3f03a2271a01ec03d002d01be0b6802a809b234c6fc80070c9a14ec018403da04a00f40268f1502a6053425390bb1f26036c010403d800e013478a803d00dd0136812804d217605240a78fd10f1e3e4a026d1ad013606e47c9804d0a59026e132878f1aea05c2037d02500de053425392e11f25021695c80068023001c02089ed14ca005c0088a39022a027c04d92d70e2e021437c8081030a03dc2104085800e004451c811508f6021407484af1bd9026e04d8a468023003c008409b94720194943408580aa002c0038277142e257c142870f0e361c5437389d5148e385c501863f0caa15ec7ec8d6f14da044c53440118016001c00882ab0af611dc18e8a4702f6171c291809f00aa07744af8efb01f2065c82d4011800e297404f8085013612b40748d3d0022275413b8a6d159e062c7ec409f800e17042de89d5200629b204dcded209a043c8f5895e810b002c50b81a1148e187c0b080e9006e021451c8007010201544ea80cd159e29a40d68a6c810b002c003808508ee0aac2178e1b0af60cc40878d7b00aa2752042c00714ba21bc69e89d512be09dc04285c1050a1c4c9e884ad0e2a0b8c17287370f6a0044373939714da1e5412e850d016220e402b8cda807331348a58038812f001c1758d6b0ff61cbc2cb88ae812b077c003407f800e01045184077802e27e408b8a3c80eb06f403a819d00fd01d679b8f3109223b4a005c00700160b6c0988075016d002e00392310b2e002a03ac0770015014e755810b1f21002e3338075045a001c91480950cce03f4074813108f6048c03a85c9092600fc2598141091e40c4029800b106a136a029c66719e6033c0958052812b001c333922900d621744c48082812731ac0034091a0c23be40c39056810f061c0c48f3280f301e40c8818b010d01e603c8f2f033e3ce2046d0f3032e3d0a043c19d1e4d01fe0df8ed480f3064c08590e080eb001c16d813108f245cc03a80778ca61b740504075800e0b6c8b9813108f21b74035c1b5076101a608a81b1016901662948eda809f00c4a124005800e165c002403f807e509c4d7403f898600fa022c58b000d00fe25d8994805f19bc00340138b7a004a012c597000d007687890fb032a3d0200ac041000d00260488094800f005402780870116001c03a80150012004601285d50145002600a800f00ea0024242806b0259001e008807500ee0054007803f003a001c2de861b05ce00bc82780bd20520392017c2e704ee143430d8015006e4dec1988acf025202f40728069242e18cc03f83e301e622e40e781d301c6100c200834b0e0a0982008c07500ee005400780070022034c017803f0126016406c402f80ea004401380d3002a003c00380d900f217040428689095a1c5401786e7008901d600a800f000e022c04680d900f2170434487150dce011403a80d9024a001c04f803e811b022c03b8015000e0b9c04680bd0c6601fc12c8097007e178c4fb85e4812f005403b808b011a02f403f82590c660b9c0078009000e01d42f181450196170c28588510ce9023600a800f000e17040e8901f0d1200fc38a86e700ea0112045c0af079e02bc2458054808b02340034009808a0b7400a800f001208e416380a1233901160808087000e01140e886890e1e444400a808b00ed02360a280cb1add01de004807681170b9c7708159017218cc33b84b50986007a022c009010e001c00a814701be02f406c8017001e01fc3198067034606a402286770cea12d426184cb0496007c0ac8ee1034e15940e781d301c6075203fcec9015212d42618159003d01163f987fb0e224bf4397868925ae1f8c7b68c85039e0114088824502fa0d1203cc0d9000e07440604075801229d202cc08501ae2b3a004c08b0012057400a904103ba) (ReplayFast.packedGroup 6 0x1e015801e800300040778016800300840698001019e0c742e380d70022005c0048037036610bc08780890f1a002c0a58007034200543f080508013138c091800880030c742e384e30002048c01a400989760072000c31d01a6035c2718037001206cc21788b1021e002c00384ef009e25c44b1934d064e111415c800100e500d600e84bb0021008e0118506804f009c671806d00be0252013c017004e021403d801503ba05ec04d803502a60654803403599c6009c01a807b010a00540bd809b0b86151c0ee8053041e020a042c02519c501ee6718025004e00540ee8ce300be0214173805100f6416a042c5c300a6021407285e2810b017c02d4053804a21742f14027804e00d6671802500a617144f48ce300be15ec0438017010a00d400a81dd14c227443d3811d1dea054482a40878b8a27a4042811f016d02162e282e7016d00d602f8c4d0069014e67185c500a5020e77785571ded014e02982df13d2017c01280b7002e005453080e30106047c4f481dd0f4e03ec59f40618342118c030923c80f705d405840798cc61054209833f050d01de14680208053207c339400180520002039c07b000101b606a800080bf017c000405385460002026c0db0097034c010404381fa00cc00e40418752001201ec043007a06740c88eae807b3ae40858fa4807706740c78f40806301d403b90ff031e43c2010c0410001006606c80d1145d001600080e700be01e4018400180da001406c809300320084000800500da03640498019002a37e4029803c8003001403680d9002a0004089803b06ae005c0878093003214149a4821c807701b400280d901260064010400581260012016c04b235a046200dc4c1099628f2002c00101a60424000801900da11fc069803b000a00b4140869b0042109c0534005807a006400d8005038d006e000801b00da11fc00c809f1aea4d2400f8021042206da00dc06d08fe00641a88020800b01b400285231bf20aec00cc001010646f4061801b003207e409c80c1055d00ee000860b014203140ab8110800b005400080d302120044036847f0002034c002812301d200dc05380df12c90016002803b147e12f452a403ba16205d451f4005948231f405a8c8f05ee26c2000c06d00e601349a5890d01b2024c0008005039200ea002c001009a1ec4486809301f2428a000c06d00e601349a5802d012607ec00080850f62243401280d9000a02cc01d84b702090216039804d01264d2c01681fb0f62290404e800480ef01d4085819121da43e42489000809b0134036807301a201940428077010e02c406380a5011a459400b408d815631cc0514087809a01cc042807700da03440328449002e068427c87930ed2021c4eb89f511c227ca043c06d0892005c0d084f90f2244446b58010810b0134039808500ef01b40688a2f13c6019403b408580da01cc0688011097a02c400b89f5145607644ef4073810a02fc01e811700e502161db806c80e742740858f0c809b01b406c804d0096097a026c03d017e01b400b80a101b2045c78687c70322064c852804d213501b6042833480b701b402d817f03363c7a036cf21219e065486a405b9e46042c8684035806a434486a819f219900d601a90cf0306432a01ac03503364322003c57b025605fc0858006803b0074027c04f1e6e066c7a2404f82fe042c87a4033896e130c52e400b801603ac0174029853e03fa006c00d011a11fc0144031810e0372014c02f0017003402180eb0016452c073400b8086016c01e800d0016023407580d722961694083804f00520cac384919d023601540b7816b00da0f2c01885e31f12093426f832e806303cc07884df00e500a6006803d001603ac06b80432296169402781070082016c018802905020cec19e805b006605bc1e540eb811a010c006803d2296017c043930d01b90236006804301d6141a043c087011903ae01e805f2296169400a80550bce37e41e780eb0249037679490e7031e436a027cc030a76013a044c53d0111001e06e80068257072c003412982ee001a093c1ad000d002e00582fc824b002c138411780162aaa089c659000d04468fa8006821339fc00341058016110a04ec00b013904069fd800681fb3d8400340f980160c92028c00b00a103de416800681e7002c3a840f1801647da072c00b23f9038e005914681c34fe400340df801645f206dd169000d036623d800681af195400340d58c9e001a069c63f000d034623c8006819b002c50740cb8016210a063c00b140d030600582fa817f002c17c40bd801625aa05bc00b142502d60058bd2815f163c00340ab8016253a051c00b15c102460058a0c811f002c508405f8ca6001a024c00b1381008e23b8006801b001c01280a30c7e20b4021804908f2019401e8449002e0044006802300be02ac470404982f2001a021c0070086165c008800b000e023c0248043007a008c1fd809100ca0bf48b48449083e02ae3b887690e321e4c9ae83408123001c0058043007a0bf441640598a560162047c049008600f400880ab00bf002c0038a091456005c15e82fd27f645a40328a3d089201846664049800e3e1c021c00700863eb411880491f3e06540f48eb28093001c0218fad04623e6c0c18f9e808715ec7cf81c3031a06247d591ad1f35008e03f8a2b007a010400580070046))) (q (ReplayFast.packedGroup 5 0x600093fe805b0004517402b80020192014c001183d009e0008a2a80470004611401f8002031a00ec0011469006e0008a32801f00044e2400d800230fa005c0011461002606680050016049c00880b70196143413b8009021e011c8f58048801300040638009050d002e04780078022001c0028631004e002c00b8115001a19d473987f2801b005417380cc8017000403f80078002002c0138631000e031c002862727fe1072005c007000228e2004c0b100e21c3a003c001000a005c0258021022a002c004866300ca040402b8081241a1e9437c80070be61082005c44901b60612004c005002e0454010804b002201dc00480db0892060402c8001002e045400680250bce036c224801101ee009c318850b0a8e06c40c087ab0fe6156c2ae80290cea019c1ea801b00160cc4297804127724bd47c1400b84a60b7c0f381b10d96045476d92b303d609cc95882b905e604840aa4009822a009c318850b00ae02040c292270eda1d9c37386f1222214d42ad855d03a606ac95980630ce9001e040842100f24aca002c001000a002c4ee818512250016000800500be002c4ee810d0102141c032800f00022774002857b015226f2002c001002a002c4ee89e5002202044ef81030c660024003921d0ece44442ef85c3000a19d2004c00113ba277c00886330016040c052801513ca02044de85c11676002407489e7024e02b2007c00113ba002c4f18eb10022251405d400b802a00044c180a513ca004400589e7004e003c06c810113ae0e3c04b400f800200444ef89dd13c61fe400b400b8002029400889df01c2049c017806513c627a42248017097a07c2004c50b00ae009c0ba85310dbe156a003c00113ba12bc05d400581720042000c00f000200840698009006e00e40118a5d000e035c002842d001612d400f805d132a007405e401f9aea06649bc8172803b18cc06980d713c600dc17386770fe64bf455d8159003a05ca005c0d301ae00e400540078002008c52e80090072017c00380df00b60b9c048400780be001c0d940098046048c0008a3d0066007c004805f063a039a00fc023000228f40918c4d003e017c021401f8002008c00f80331479007e6268123003e00ec87881911e6d007e87f8f49021643e2004c00921fe43940c490f0801300240c5819d21bd0026875819f21f10006000802d00be0104216806b0376007c2718009007a00ac03783ca8057048c0188075029a00fa00fc001005a017c020842d003a35d4099401d885a488a004c00100be00e4004800b803e35d403e80408013000401c805f09c60104216800906be488a004c00100be138c01b80c912c5) (q (ReplayFast.packedGroup 4 0x2bc09380e1005604a422481a10026008c2de925326bd00160008015001600240088005000e000c09380e1005604a422480170ed600640d0811501ea16f446d80bb156d002e0008005000e000c09380e1005604a4224802d002e04540c085bd0b82022c5654007802a000400180af01c2001400480071906002c4db8c5d1b86068445a40078006005c00a800101c200ac003800d003228fa006c001002a038452a40078002005400480e1005604a422480af005a004c0144003801a001c001802b002e29040078a570033005425e800500c20022007c01f05ee00b2006c0190001000e0038001000a006c0078003001a321c00cc0d90031003600684b100aa2b642e081d12099006e00a8c8e801f003c2248019800200941d54013834212f427c80990f2209648888a42801f003c00a8001003a036400282a7000e00ac00b8011005e0064013801b001606840938013243100be00a802b00d204540d0818114aa295c2de812714b1007600a8008801f0134000c015002200bc00080450012001400b811525ae1c4439a925326110006008800b001200bc0938005003a189c000901f001d00be003801b002e00bc0408005000e061408a8031017609dc96b92b30e2a1c5c33186e70df210842f789770a6d00c60028115030a3f0a017c00714bd) (ReplayFast.packedGroup 1 0x210002000c069802501b60e7c2f380ed24be0492001c01700020054002800b00120044003861b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36532 : (runProg 6 (evenMask 217) (s36532,get4 s36532 0) p36532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h76 h78 h80 h84 h87 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s36532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3939 u107 107),(R Z7381 u99 99),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5100 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u57 Z2097 57),Z5681,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2954 121),(R Z6468 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4237,(R Z7615 u99 99),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5841,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3320,(R Z6674 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z415 65),Z4686,Z7849,(R u65 Z415 65)⟩,⟨Z1606,(R Z5350 u90 90),Z1606,Z1606⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6070,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3531,(R Z6811 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),(R Z4847 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z5481,Z1827,Z1827⟩,⟨Z2674,(R Z6294 u80 80),Z2674,Z2674⟩,⟨Z3737,(R Z7090 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4019 u76 76),(R (R Z7444 u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z1089,(R (R Z5132 u20 20) u84 84),Z1089,Z1089⟩,⟨Z2160,(R Z5756 u107 107),Z2160,Z2160⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6518,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4291 u90 90),(R Z7737 u28 28),(R (R Z273 u14 14) u38 38)⟩,⟨Z1372,Z5250,Z1372,Z1372⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R (R Z4761 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨(R u1 Z1672 1),(R (R Z5388 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z6130 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,(R Z6851 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z777,(R Z4877 u76 76),Z777,Z777⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨Z2731,(R Z6340 u80 80),Z2731,Z2731⟩,⟨Z3778,(R Z7154 u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7483 u80 80),(R u1 Z41 1)⟩,⟨(R Z1127 u118 118),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2207,Z5784,Z2207,Z2207⟩,⟨(R u121 Z3059 121),(R Z6560 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4474,(R Z7763 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5287,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2411,Z5988,Z2411,Z2411⟩,⟨Z3422,Z6753,Z3422,Z3422⟩⟩,⟨⟨Z547,(R (R Z4787 u76 76) u90 90),Z547,Z547⟩,⟨Z1746,(R (R Z5414 u90 90) u127 127),Z1746,Z1746⟩,⟨(R Z2608 u118 118),Z6192,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3635,(R Z6875 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5060 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1903 102),Z5626,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u62 Z2790 62),Z6378,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7199 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4166 u20 20) u84 84),(R Z7559 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5179 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2254,(R (R Z5810 u107 107) u127 127),Z2254,Z2254⟩,⟨(R u62 Z3189 62),Z6626,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4594 u107 107),(R Z7801 u99 99),(R u7 Z341 7)⟩,⟨(R u29 Z1554 29),(R Z5314 u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6018,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3473,(R Z6785 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4812 u76 76) u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨Z2640,Z6232,Z2640,Z2640⟩,⟨Z3691,(R Z7020 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5080 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z5652 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6424 u99 99),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3873,(R Z7267 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R Z7406 u80 80) u104 104),(R u1 Z11 1)⟩,⟨Z1046,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z5687,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2958 121),Z6484,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4262 u90 90),Z7627,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1312 u28 28),Z5218,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨Z3325,(R Z6684 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),Z4715,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6082 u104 104),Z2507,Z2507⟩,⟨Z3548,(R Z6824 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),(R Z4861 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z5493 u127 127),Z1831,Z1831⟩,⟨Z2695,(R Z6308 u80 80),Z2695,Z2695⟩,⟨Z3742,(R Z7102 u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4026 u76 76),(R (R Z7450 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,Z5761,Z2166,Z2166⟩,⟨(R u57 Z3019 57),(R Z6534 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4311 u90 90) u127 127),(R (R Z7743 u28 28) u104 104),(R u102 Z289 102)⟩,⟨Z1378,(R Z5268 u107 107),Z1378,Z1378⟩,⟨(R Z2346 u110 110),Z5962,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3376,Z6737,Z3376,Z3376⟩⟩,⟨⟨Z503,(R (R (R Z4766 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2572,Z6148,Z2572,Z2572⟩,⟨Z3594,(R Z6858 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z783,(R Z4884 u76 76),Z783,Z783⟩,⟨(R (R Z1867 u99 99) u104 104),Z5610,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2741 u61 61),Z6352,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3784,(R Z7158 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4142 u20 20) u84 84),Z7508,(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R Z5790 u107 107),Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),Z6572,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,(R Z7769 u99 99),(R u71 Z326 71)⟩,⟨(R u29 Z1458 29),Z5293,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2418,Z5996,Z2418,Z2418⟩,⟨Z3430,(R Z6759 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z553,(R (R Z4793 u76 76) u90 90),Z553,Z553⟩,⟨Z1752,(R Z5434 u107 107),Z1752,Z1752⟩,⟨Z2619,Z6202,Z2619,Z2619⟩,⟨Z3645,Z6881,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5065 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z5632,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨Z2840,Z6386,Z2840,Z2840⟩,⟨Z3839,Z7218,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4174 u20 20) u84 84),(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1222,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1222,Z1222⟩,⟨Z2258,Z5821,Z2258,Z2258⟩,⟨(R u126 Z3206 126),(R (R Z6636 u99 99) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4618 u107 107) u127 127),Z7813,(R u71 Z361 71)⟩,⟨Z1558,(R Z5320 u90 90),Z1558,Z1558⟩,⟨Z2458,Z6026,Z2458,Z2458⟩,⟨Z3491,(R Z6789 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z683 78),(R Z4830 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1789,Z5466,Z1789,Z1789⟩,⟨Z2648,Z6248,Z2648,Z2648⟩,⟨Z3708,(R Z7046 u99 99),Z3708,Z3708⟩⟩,⟨⟨Z932,(R (R (R Z5084 u20 20) u84 84) u90 90),Z932,Z932⟩,⟨(R u71 Z2019 71),Z5666,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6436,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3877,(R Z7276 u99 99),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3986 u76 76) u90 90),(R (R Z7416 u80 80) u99 99),(R u1 Z17 1)⟩,⟨(R Z1074 u93 93),(R (R Z5122 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2136,(R Z5697 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R Z6496 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4267 u90 90),Z7683,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1355,Z5239,Z1355,Z1355⟩,⟨Z2310,Z5858,Z2310,Z2310⟩,⟨Z3337,Z6700,Z3337,Z3337⟩⟩,⟨⟨Z443,(R (R (R Z4751 u20 20) u76 76) u84 84),Z443,Z443⟩,⟨Z1643,(R Z5374 u90 90),Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6094,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R (R Z6841 u28 28) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4867 u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R Z5502 u127 127),Z1836,Z1836⟩,⟨(R u120 Z2703 120),(R Z6318 u80 80),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3758,(R (R Z7130 u28 28) u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4044 u76 76),(R (R Z7463 u80 80) u104 104),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z5151 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z2185 u110 110),Z5769,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3029 57),(R (R Z6544 u28 28) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4334 u107 107),(R (R Z7751 u28 28) u99 99),(R u7 Z304 7)⟩,⟨Z1389,(R Z5276 u127 127),Z1389,Z1389⟩,⟨(R u62 Z2360 62),(R Z5970 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z6742,Z3384,Z3384⟩⟩,⟨⟨Z518,(R Z4774 u76 76),Z518,Z518⟩,⟨Z1712,(R Z5398 u90 90),Z1712,Z1712⟩,⟨Z2581,Z6162,Z2581,Z2581⟩,⟨Z3613,(R Z6863 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z4889 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5616 u127 127),Z1888,Z1888⟩,⟨Z2757,Z6360,Z2757,Z2757⟩,⟨Z3801,Z7167,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7527 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,(R Z5796 u107 107),Z2246,Z2246⟩,⟨Z3107,Z6586,Z3107,Z3107⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4507,(R Z7778 u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5301,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2427,(R Z6004 u99 99),Z2427,Z2427⟩,⟨Z3443,(R Z6769 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z561,(R Z4801 u76 76),Z561,Z561⟩,⟨(R u102 Z1756 102),Z5438,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2626,Z6212,Z2626,Z2626⟩,⟨Z3656,(R (R Z6939 u80 80) u99 99),Z3656,Z3656⟩⟩,⟨⟨Z882,(R (R Z5069 u20 20) u84 84),Z882,Z882⟩,⟨Z1977,(R Z5637 u127 127),Z1977,Z1977⟩,⟨(R Z2850 u56 56),Z6400,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3859,(R (R Z7252 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R Z7592 u28 28) u104 104),Z156⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5195 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2262,Z5828,Z2262,Z2262⟩,⟨Z3231,(R Z6646 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4630,(R (R Z7824 u99 99) u104 104),(R u1 Z389 1)⟩,⟨(R u29 Z1568 29),(R (R Z5326 u90 90) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2467,(R Z6042 u80 80),Z2467,Z2467⟩,⟨Z3503,Z6794,Z3503,Z3503⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z4837 u76 76) u127 127),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1819,Z5471,Z1819,Z1819⟩,⟨Z2661,Z6260,Z2661,Z2661⟩,⟨Z3715,Z7051,Z3715,Z3715⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5090 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5672 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2946 57),Z6444,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,Z7290,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4002 u76 76),(R (R Z7427 u80 80) u99 99),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5128 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2151,(R Z5707 u127 127),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6510,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4279 u90 90) u107 107),Z7728,(R Z268 u14 14)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2319 u61 61),Z5890,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3352,Z6713,Z3352,Z3352⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,(R (R Z5381 u90 90) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z6112 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z6845 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4872 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1842,(R Z5589 u107 107),Z1842,Z1842⟩,⟨(R Z2716 u84 84),(R (R Z6330 u80 80) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3763,(R Z7145 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4123 u20 20) u84 84),(R (R Z7472 u80 80) u99 99),(R u1 Z37 1)⟩,⟨Z1116,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1116,Z1116⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨(R u57 Z3033 57),(R (R Z6552 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4434 u107 107),(R Z7755 u28 28),(R u7 Z314 7)⟩,⟨Z1393,(R Z5283 u107 107),Z1393,Z1393⟩,⟨Z2403,Z5980,Z2403,Z2403⟩,⟨Z3390,Z6746,Z3390,Z3390⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4778 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1740,(R (R Z5407 u90 90) u127 127),Z1740,Z1740⟩,⟨Z2586,(R Z6176 u80 80),Z2586,Z2586⟩,⟨Z3618,(R Z6867 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z5620 u107 107),Z1897,Z1897⟩,⟨(R Z2769 u118 118),Z6368,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3818,(R (R Z7192 u28 28) u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4160 u20 20) u84 84),(R (R Z7547 u99 99) u104 104),(R u65 Z69 65)⟩,⟨Z1182,(R (R Z5174 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2250,(R (R Z5801 u107 107) u127 127),Z2250,Z2250⟩,⟨(R Z3120 u128 128),Z6600,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,Z7792,(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),(R Z5306 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u107 107),(R Z6010 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3469,(R Z6779 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4806 u76 76),Z599,Z599⟩,⟨Z1767,Z5446,Z1767,Z1767⟩,⟨Z2633,Z6220,Z2633,Z2633⟩,⟨Z3668,Z6978,Z3668,Z3668⟩⟩,⟨⟨Z909,(R (R (R Z5075 u20 20) u84 84) u90 90),Z909,Z909⟩,⟨(R u7 Z1987 7),Z5645,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,(R Z6412 u28 28),Z2863,Z2863⟩,⟨Z3863,(R Z7256 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4219 u107 107),(R Z7596 u28 28),(R Z165 u20 20)⟩,⟨(R u57 Z1245 57),(R Z5206 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2282,(R Z5834 u127 127),Z2282,Z2282⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6656 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4643,(R Z7830 u99 99),(R u1 Z401 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5345 u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2477 u64 64),Z6052,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3519,(R Z6801 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4842 u76 76),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1823,(R Z5476 u107 107),Z1823,Z1823⟩,⟨(R Z2665 u99 99),(R Z6276 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3722,(R Z7078 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5095 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2083,(R Z5676 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2950 121),(R Z6456 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3885,(R (R Z7355 u28 28) u99 99),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R Z7390 u104 104),(R u1 Z6 1)⟩,⟨Z1027,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1027,Z1027⟩,⟨(R u57 Z2099 57),Z5682,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z6472,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4245,(R Z7616 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5842 u127 127),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3322,(R Z6678 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1614,(R (R Z5351 u90 90) u127 127),Z1614,Z1614⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6076 u99 99),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3545,(R Z6813 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4848 u76 76) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1828,Z5483,Z1828,Z1828⟩,⟨Z2680,(R Z6296 u80 80),Z2680,Z2680⟩,⟨Z3738,Z7093,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4022 u76 76),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u65 Z26 65)⟩,⟨Z1095,(R (R Z5133 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2161,(R Z5757 u107 107),Z2161,Z2161⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6522,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4306 u90 90),(R Z7738 u28 28),(R u102 Z286 102)⟩,⟨Z1373,Z5253,Z1373,Z1373⟩,⟨(R Z2342 u110 110),Z5956,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3372,(R Z6733 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z496,(R (R (R Z4762 u20 20) u76 76) u84 84),Z496,Z496⟩,⟨(R u1 Z1674 1),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,(R Z6132 u28 28),Z2560,Z2560⟩,⟨Z3589,Z6852,Z3589,Z3589⟩⟩,⟨⟨(R Z779 u14 14),(R Z4881 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1864,(R Z5597 u127 127),Z1864,Z1864⟩,⟨Z2735,(R Z6342 u80 80),Z2735,Z2735⟩,⟨Z3780,(R Z7155 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4137 u20 20) u84 84),(R Z7486 u80 80),(R u1 Z42 1)⟩,⟨(R Z1128 u118 118),(R (R (R Z5161 u20 20) u84 84) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2209,(R Z5785 u127 127),Z2209,Z2209⟩,⟨Z3071,(R Z6562 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R Z4478 u107 107),(R Z7764 u28 28),(R u71 Z320 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5288,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2413,(R Z5990 u28 28),Z2413,Z2413⟩,⟨Z3425,(R Z6754 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z548,(R (R Z4789 u76 76) u90 90),Z548,Z548⟩,⟨(R u102 Z1749 102),(R (R Z5417 u90 90) u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2611 u118 118),(R Z6194 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3637,(R Z6876 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5061 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1905 102),Z5627,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2825,Z6380,Z2825,Z2825⟩,⟨Z3833,(R Z7200 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),Z7562,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1206 u56 56),(R (R Z5181 u20 20) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2255,(R (R Z5816 u107 107) u127 127),Z2255,Z2255⟩,⟨(R u62 Z3191 62),Z6628,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4595 u107 107),(R Z7808 u104 104),(R u7 Z342 7)⟩,⟨(R u29 Z1555 29),(R Z5315 u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨Z3475,(R (R Z6786 u80 80) u99 99),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z629 78),(R Z4826 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1779,(R Z5453 u127 127),Z1779,Z1779⟩,⟨Z2643,(R Z6236 u80 80),Z2643,Z2643⟩,⟨Z3692,(R Z7029 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1996 7),(R Z5663 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6426,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3874,(R (R Z7273 u99 99) u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7407 u80 80),(R u1 Z13 1)⟩,⟨Z1056,(R (R Z5119 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6488,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4263 u90 90),Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5220,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2297,(R Z5849 u127 127),Z2297,Z2297⟩,⟨Z3326,(R Z6688 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R Z4729 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1633,(R Z5361 u90 90),Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z6084 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z6834 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z4862 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,Z5495,Z1833,Z1833⟩,⟨(R u120 Z2697 120),(R (R Z6310 u28 28) u80 80),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3752,(R Z7121 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4027 u76 76),(R (R Z7452 u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z1103,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1103,Z1103⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨(R u57 Z3020 57),(R Z6536 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4312 u90 90) u127 127),(R (R Z7748 u28 28) u99 99),(R u78 Z290 78)⟩,⟨Z1381,Z5269,Z1381,Z1381⟩,⟨Z2347,Z5964,Z2347,Z2347⟩,⟨Z3378,(R Z6738 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z509,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z509,Z509⟩,⟨(R u65 Z1695 65),(R Z5395 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2573,(R Z6149 u104 104),Z2573,Z2573⟩,⟨Z3595,Z6859,Z3595,Z3595⟩⟩,⟨⟨Z811,(R Z4885 u76 76),Z811,Z811⟩,⟨(R (R Z1869 u99 99) u104 104),Z5611,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2743 u61 61),Z6354,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3786,(R Z7163 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4149 u20 20) u84 84),(R Z7512 u28 28),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z5792 u107 107),Z2243,Z2243⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6576 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4498,(R Z7771 u104 104),(R u71 Z327 71)⟩,⟨(R u29 Z1459 29),Z5294,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2420,Z5998,Z2420,Z2420⟩,⟨Z3433,Z6760,Z3433,Z3433⟩⟩,⟨⟨Z555,(R (R Z4797 u76 76) u90 90),Z555,Z555⟩,⟨Z1753,Z5435,Z1753,Z1753⟩,⟨Z2620,Z6204,Z2620,Z2620⟩,⟨Z3647,Z6882,Z3647,Z3647⟩⟩,⟨⟨Z859,(R (R Z5066 u20 20) u84 84),Z859,Z859⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z5633,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨Z2842,Z6390,Z2842,Z2842⟩,⟨Z3840,Z7224,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4182 u20 20) u84 84),(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1223 120),(R (R Z5188 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2259,(R Z5822 u127 127),Z2259,Z2259⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6638 u99 99),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4619 u107 107) u127 127),Z7815,(R u71 Z363 71)⟩,⟨Z1560,(R Z5321 u90 90),Z1560,Z1560⟩,⟨Z2459,Z6028,Z2459,Z2459⟩,⟨Z3498,(R Z6790 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z684 78),(R Z4831 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1790,Z5467,Z1790,Z1790⟩,⟨Z2652,Z6252,Z2652,Z2652⟩,⟨Z3710,(R Z7048 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),Z5667,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6438,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3878,(R Z7283 u104 104),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3988 u76 76) u90 90),(R (R Z7418 u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R Z5123 u20 20) u84 84),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2141,(R Z5701 u127 127),Z2141,Z2141⟩,⟨(R u121 Z2963 121),Z6500,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4274 u90 90),(R Z7693 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨Z2313,(R Z5859 u127 127),Z2313,Z2313⟩,⟨Z3339,Z6704,Z3339,Z3339⟩⟩,⟨⟨Z450,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z450,Z450⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5375 u90 90),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2538 121),Z6100,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,(R Z6842 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4868 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,(R Z5505 u127 127),Z1837,Z1837⟩,⟨(R u120 Z2704 120),(R (R Z6322 u80 80) u99 99),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3759,(R (R Z7132 u28 28) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4046 u76 76) u127 127),(R (R (R Z7469 u80 80) u99 99) u104 104),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z5152 u20 20) u84 84),Z1110,Z1110⟩,⟨(R Z2187 u110 110),Z5772,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3030 57),(R Z6546 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,(R (R Z7752 u28 28) u99 99),(R u7 Z309 7)⟩,⟨Z1390,(R Z5277 u107 107),Z1390,Z1390⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z5972 u80 80),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨Z3385,(R Z6743 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z519,(R (R Z4775 u76 76) u107 107),Z519,Z519⟩,⟨Z1726,(R Z5401 u90 90),Z1726,Z1726⟩,⟨Z2582,Z6164,Z2582,Z2582⟩,⟨Z3614,(R (R Z6864 u99 99) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z825 1),(R Z4890 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1893 u38 38),(R Z5617 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,(R Z6362 u28 28),Z2761,Z2761⟩,⟨Z3803,Z7175,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7534 u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,(R Z5797 u107 107),Z2247,Z2247⟩,⟨Z3117,Z6592,Z3117,Z3117⟩⟩,⟨⟨Z334,(R Z4510 u127 127),(R Z7780 u99 99),Z334⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5302 u127 127),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2429,Z6006,Z2429,Z2429⟩,⟨Z3445,(R Z6772 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z564,(R Z4803 u76 76),Z564,Z564⟩,⟨(R u102 Z1757 102),Z5439,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2629,(R Z6214 u104 104),Z2629,Z2629⟩,⟨Z3661,(R (R Z6941 u80 80) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z884,(R (R Z5071 u20 20) u84 84),Z884,Z884⟩,⟨(R u7 Z1981 7),Z5638,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2852 120),Z6404,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3860,(R Z7253 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7593 u28 28),(R Z162 u20 20)⟩,⟨Z1235,(R Z5198 u90 90),Z1235,Z1235⟩,⟨Z2264,Z5830,Z2264,Z2264⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6648 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R (R Z7825 u99 99) u104 104),(R u1 Z392 1)⟩,⟨Z1578,(R Z5342 u90 90),Z1578,Z1578⟩,⟨Z2469,(R Z6044 u80 80),Z2469,Z2469⟩,⟨Z3505,(R Z6796 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4839 u76 76),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1820,(R Z5473 u107 107),Z1820,Z1820⟩,⟨(R Z2662 u99 99),Z6264,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3716,(R (R Z7072 u28 28) u80 80),Z3716,Z3716⟩⟩,⟨⟨Z943,(R (R Z5092 u20 20) u84 84),Z943,Z943⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5673 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z6448,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7294 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4010 u76 76),(R (R Z7434 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z1082,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨Z2154,(R Z5753 u107 107),Z2154,Z2154⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6512,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4280 u90 90) u107 107),(R Z7733 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1365 u28 28),(R Z5246 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2320 u61 61),Z5906,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3353,(R Z6716 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1663 1),(R (R Z5382 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6114,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z6846 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4874 u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1844,Z5590,Z1844,Z1844⟩,⟨Z2719,(R (R Z6332 u80 80) u104 104),Z2719,Z2719⟩,⟨Z3764,(R Z7147 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4124 u20 20) u84 84),(R (R Z7474 u80 80) u104 104),(R u1 Z38 1)⟩,⟨Z1119,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1119,Z1119⟩,⟨Z2198,(R Z5778 u127 127),Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z6554 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R (R Z7759 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1427,(R (R Z5284 u107 107) u127 127),Z1427,Z1427⟩,⟨Z2404,Z5982,Z2404,Z2404⟩,⟨Z3413,Z6747,Z3413,Z3413⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4779 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1741,(R Z5410 u90 90),Z1741,Z1741⟩,⟨Z2589,Z6178,Z2589,Z2589⟩,⟨Z3619,(R Z6869 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4903 u76 76) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1899 102),(R Z5623 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2770 u118 118),Z6372,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3823,(R (R Z7195 u80 80) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4161 u20 20) u84 84),(R Z7548 u99 99),(R u65 Z70 65)⟩,⟨Z1184,(R (R Z5176 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2251,(R Z5802 u107 107),Z2251,Z2251⟩,⟨(R Z3123 u128 128),(R Z6602 u99 99),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4586 u127 127),(R (R Z7798 u99 99) u104 104),(R u7 Z338 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5308,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6012 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3470,(R Z6780 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u29 Z615 29),(R Z4807 u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1768,Z5447,Z1768,Z1768⟩,⟨Z2634,Z6224,Z2634,Z2634⟩,⟨Z3670,Z6988,Z3670,Z3670⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5646 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6416,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z3864,(R Z7258 u99 99),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4221,Z7601,(R Z166 u20 20)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5207 u90 90) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2285,(R Z5837 u127 127),Z2285,Z2285⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z402 1),(R Z4646 u127 127),(R Z7843 u104 104),(R u1 Z402 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5346 u90 90),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2478 u64 64),Z6056,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3521,Z6802,Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z4843 u76 76),Z705,Z705⟩,⟨Z1824,(R Z5477 u107 107),Z1824,Z1824⟩,⟨Z2666,Z6284,Z2666,Z2666⟩,⟨Z3729,(R Z7079 u80 80),Z3729,Z3729⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5096 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5678 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6460,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3886,(R (R Z7357 u28 28) u104 104),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3971 u127 127),(R (R Z7401 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R u29 Z1032 29),(R (R Z5115 u20 20) u84 84),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u121 Z2115 121),Z5685,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R Z6474 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4247,(R Z7623 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5215,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5845,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3323,(R Z6680 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),(R Z4706 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5354 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6078,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3546,Z6816,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4859 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z5487 u127 127),Z1829,Z1829⟩,⟨(R u120 Z2693 120),(R Z6300 u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3739,(R Z7097 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4024 u76 76),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),(R (R Z5134 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2162,(R Z5759 u107 107),Z2162,Z2162⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6524,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4307 u90 90),(R Z7739 u28 28),(R u78 Z287 78)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨(R Z2344 u110 110),Z5957,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3373,Z6734,Z3373,Z3373⟩⟩,⟨⟨Z497,(R (R (R Z4763 u20 20) u76 76) u84 84),Z497,Z497⟩,⟨(R u1 Z1675 1),(R Z5390 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2564,Z6136,Z2564,Z2564⟩,⟨Z3591,Z6854,Z3591,Z3591⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4882 u76 76) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5608 u107 107),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2738,(R Z6344 u80 80),Z2738,Z2738⟩,⟨Z3782,(R Z7156 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4138 u20 20) u84 84),(R Z7491 u28 28),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5788 u127 127),Z2210,Z2210⟩,⟨(R Z3092 u64 64),(R Z6564 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R Z7765 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5290,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2415,(R Z5992 u28 28),Z2415,Z2415⟩,⟨Z3427,Z6756,Z3427,Z3427⟩⟩,⟨⟨Z550,(R (R (R Z4790 u76 76) u90 90) u107 107),Z550,Z550⟩,⟨(R u102 Z1750 102),Z5431,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2612 u118 118),(R Z6196 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3642,Z6878,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5063 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨Z2836,(R Z6382 u104 104),Z2836,Z2836⟩,⟨Z3835,Z7211,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4170 u20 20) u84 84),(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2256,Z5817,Z2256,Z2256⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6632 u99 99),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4602 u107 107),(R Z7809 u104 104),(R u7 Z343 7)⟩,⟨(R u29 Z1556 29),(R (R Z5318 u90 90) u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2455,Z6022,Z2455,Z2455⟩,⟨Z3488,(R Z6787 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z632 78),(R Z4828 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1787,(R Z5464 u107 107),Z1787,Z1787⟩,⟨Z2644,Z6240,Z2644,Z2644⟩,⟨Z3696,Z7032,Z3696,Z3696⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5664,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6428,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3875,(R Z7274 u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7408 u80 80),(R u1 Z15 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5120 u20 20) u84 84),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2128 121),(R Z5692 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6492,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4264 u90 90),(R Z7648 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,(R Z5221 u127 127),Z1341,Z1341⟩,⟨Z2304,(R Z5852 u127 127),Z2304,Z2304⟩,⟨Z3328,Z6690,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z428 65),(R Z4730 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1634,(R (R Z5362 u90 90) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2512 57),Z6090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z6839 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z723 7),(R Z4864 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R Z5498 u127 127),Z1834,Z1834⟩,⟨(R u120 Z2698 120),(R (R Z6312 u28 28) u80 80),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3754,(R Z7123 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u76 76),(R (R Z7456 u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z1104,(R (R Z5149 u20 20) u84 84),Z1104,Z1104⟩,⟨Z2177,(R Z5767 u127 127),Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z6538 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4319,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨(R u62 Z2351 62),Z5966,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6740,Z3380,Z3380⟩⟩,⟨⟨Z514,(R (R Z4768 u76 76) u90 90),Z514,Z514⟩,⟨(R u65 Z1703 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z6152 u104 104),Z2576,Z2576⟩,⟨Z3596,Z6860,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z4887 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5613,Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z6356,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3787,(R Z7165 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4150 u20 20) u84 84),(R Z7517 u104 104),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z5794 u107 107),Z2244,Z2244⟩,⟨Z3105,Z6580,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z329 71),Z4505,Z7772,(R u71 Z329 71)⟩,⟨(R u29 Z1461 29),Z5296,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2423,Z6000,Z2423,Z2423⟩,⟨Z3434,Z6761,Z3434,Z3434⟩⟩,⟨⟨Z557,(R (R (R Z4798 u76 76) u90 90) u127 127),Z557,Z557⟩,⟨Z1754,Z5436,Z1754,Z1754⟩,⟨Z2623,(R Z6206 u99 99),Z2623,Z2623⟩,⟨Z3649,(R Z6894 u99 99),Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R Z5067 u20 20) u84 84),Z864,Z864⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5634,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2843,Z6392,Z2843,Z2843⟩,⟨Z3854,(R Z7248 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4183 u20 20) u84 84),(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2260,Z5824,Z2260,Z2260⟩,⟨Z3229,(R Z6642 u99 99),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z366 71),Z4624,(R Z7821 u99 99),(R u71 Z366 71)⟩,⟨(R u29 Z1564 29),(R Z5322 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2461,Z6036,Z2461,Z2461⟩,⟨Z3500,(R Z6791 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z686 78),(R Z4832 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1791,Z5468,Z1791,Z1791⟩,⟨Z2657,(R Z6254 u28 28),Z2657,Z2657⟩,⟨Z3712,Z7049,Z3712,Z3712⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2035,Z5670,Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3879,(R Z7285 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3990 u76 76),(R Z7420 u80 80),(R u65 Z19 65)⟩,⟨Z1076,(R (R Z5125 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2143,Z5703,Z2143,Z2143⟩,⟨(R u121 Z2964 121),(R Z6506 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4275 u90 90),(R Z7714 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1361,Z5242,Z1361,Z1361⟩,⟨(R Z2316 u61 61),(R Z5868 u127 127),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3341,Z6708,Z3341,Z3341⟩⟩,⟨⟨Z456,(R (R (R Z4753 u20 20) u76 76) u84 84),Z456,Z456⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5376 u90 90),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),Z6102,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R (R Z6843 u28 28) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4869 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,(R Z5508 u127 127),Z1838,Z1838⟩,⟨Z2706,(R (R Z6324 u80 80) u99 99),Z2706,Z2706⟩,⟨Z3760,(R Z7133 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4121 u20 20) u84 84),(R (R Z7470 u80 80) u99 99),Z35⟩,⟨Z1113,(R (R Z5153 u20 20) u84 84),Z1113,Z1113⟩,⟨(R Z2188 u110 110),(R Z5773 u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3031 57),(R Z6548 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4366 u127 127),(R (R Z7753 u28 28) u99 99),(R u7 Z310 7)⟩,⟨Z1391,(R Z5278 u107 107),Z1391,Z1391⟩,⟨Z2401,Z5974,Z2401,Z2401⟩,⟨Z3386,Z6744,Z3386,Z3386⟩⟩,⟨⟨Z531,(R Z4776 u76 76),Z531,Z531⟩,⟨(R Z1734 u38 38),(R (R Z5402 u90 90) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2584,Z6168,Z2584,Z2584⟩,⟨Z3615,(R Z6865 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z827 1),(R Z4892 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u38 38),(R Z5618 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2766 u118 118),(R Z6364 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3805,(R Z7188 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4158 u20 20) u84 84),Z7535,(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R Z5798 u107 107),Z2248,Z2248⟩,⟨(R Z3118 u128 128),Z6594,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4554 u107 107),(R Z7787 u104 104),(R u7 Z335 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5303,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2431,Z6008,Z2431,Z2431⟩,⟨Z3446,(R Z6774 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4804 u76 76) u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1758,Z5444,Z1758,Z1758⟩,⟨Z2631,(R Z6216 u104 104),Z2631,Z2631⟩,⟨Z3663,Z6955,Z3663,Z3663⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1984 7),Z5639,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2854 120),Z6408,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3861,(R Z7254 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,Z4206,(R Z7594 u28 28),Z163⟩,⟨(R u57 Z1239 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2279,(R Z5831 u127 127),Z2279,Z2279⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6650 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4635,(R Z7827 u99 99),(R u1 Z396 1)⟩,⟨Z1585,(R (R Z5343 u90 90) u107 107),Z1585,Z1585⟩,⟨Z2472,Z6046,Z2472,Z2472⟩,⟨Z3506,Z6797,Z3506,Z3506⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z4840 u76 76) u107 107),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1821,(R Z5474 u107 107),Z1821,Z1821⟩,⟨(R Z2663 u99 99),(R Z6268 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3718,(R (R Z7075 u80 80) u99 99),Z3718,Z3718⟩⟩,⟨⟨Z958,(R (R (R Z5093 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨(R Z2055 u56 56),(R Z5674 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6452,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3883,(R Z7310 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u76 76) u107 107),(R (R Z7437 u80 80) u99 99),(R u65 Z23 65)⟩,⟨Z1083,(R (R Z5130 u20 20) u84 84),Z1083,Z1083⟩,⟨Z2157,(R Z5754 u107 107),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6514 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4282 u90 90),(R (R Z7734 u28 28) u99 99),(R Z270 u38 38)⟩,⟨Z1368,Z5248,Z1368,Z1368⟩,⟨(R Z2321 u61 61),Z5918,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,(R Z6726 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z484 78),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1666 1),(R (R Z5383 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6120,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z6847 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨Z2722,(R Z6334 u80 80),Z2722,Z2722⟩,⟨Z3775,(R Z7152 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R Z7479 u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2202,Z5781,Z2202,Z2202⟩,⟨(R u121 Z3046 121),(R Z6556 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4466 u127 127),(R (R Z7760 u28 28) u104 104),(R u7 Z317 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5285,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2407,Z5984,Z2407,Z2407⟩,⟨Z3415,Z6750,Z3415,Z3415⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4780 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u102 Z1743 102),(R (R Z5411 u90 90) u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2602,Z6184,Z2602,Z2602⟩,⟨Z3620,Z6872,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1900 102),(R (R Z5624 u107 107) u127 127),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u62 Z2777 62),(R Z6374 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3824,(R (R Z7197 u80 80) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4162 u20 20) u84 84),(R Z7557 u104 104),(R u65 Z71 65)⟩,⟨Z1196,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1196,Z1196⟩,⟨Z2252,(R (R Z5806 u107 107) u127 127),Z2252,Z2252⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6610 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4590 u107 107),(R Z7799 u99 99),(R u7 Z339 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5309 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2451 u127 127),Z6014,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3471,(R Z6782 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u29 Z618 29),(R Z4809 u76 76),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨Z2635,Z6226,Z2635,Z2635⟩,⟨Z3689,(R Z6997 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5078 u20 20) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z5648,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2911 120),Z6420,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3866,Z7263,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4223,(R (R Z7613 u99 99) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5209,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2289 u107 107),Z5838,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z404 1),Z4665,(R Z7844 u104 104),(R u1 Z404 1)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5347 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2479 u64 64),(R Z6062 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3525,Z6806,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),(R Z4844 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,(R Z5479 u107 107),Z1825,Z1825⟩,⟨Z2668,Z6288,Z2668,Z2668⟩,⟨Z3733,(R Z7080 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5097 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),(R (R Z5679 u107 107) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6464,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3895 u76 76),(R Z7358 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3977 u20 20) u76 76) u84 84),(R (R Z7404 u80 80) u99 99),(R u1 Z9 1)⟩,⟨(R u29 Z1038 29),(R (R Z5117 u20 20) u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u121 Z2117 121),(R Z5686 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R Z6476 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4255 u90 90),(R Z7625 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5216,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2294 u76 76),(R Z5846 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3324,(R Z6682 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z422 65),(R Z4707 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6080,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3547,Z6818,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),(R Z4860 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1830,Z5488,Z1830,Z1830⟩,⟨Z2694,(R Z6304 u80 80),Z2694,Z2694⟩,⟨Z3741,(R Z7100 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4025 u76 76),(R (R Z7449 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R Z1101 u30 30),(R (R Z5136 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,(R (R Z5760 u107 107) u127 127),Z2164,Z2164⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4310 u90 90) u127 127),(R (R Z7741 u28 28) u99 99),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1376,(R Z5257 u127 127),Z1376,Z1376⟩,⟨(R Z2345 u110 110),Z5960,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3375,Z6735,Z3375,Z3375⟩⟩,⟨⟨Z499,(R (R (R Z4764 u20 20) u76 76) u84 84),Z499,Z499⟩,⟨(R u65 Z1692 65),(R Z5391 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2570,(R Z6144 u99 99),Z2570,Z2570⟩,⟨Z3593,(R Z6856 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R Z782 u14 14),(R Z4883 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5609,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2740 u61 61),(R Z6348 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3783,(R Z7157 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4139 u20 20) u84 84),(R Z7502 u28 28),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z5789 u107 107),Z2212,Z2212⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6568 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4490,(R Z7766 u28 28),(R u71 Z324 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5291 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2417,Z5994,Z2417,Z2417⟩,⟨Z3428,(R Z6757 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z551,(R (R Z4792 u76 76) u90 90),Z551,Z551⟩,⟨(R u102 Z1751 102),Z5433,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2613,Z6200,Z2613,Z2613⟩,⟨Z3644,Z6879,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),(R Z5631 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2837,(R Z6384 u104 104),Z2837,Z2837⟩,⟨Z3837,(R Z7217 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4171 u20 20) u84 84),(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5185 u20 20) u84 84),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2257,Z5819,Z2257,Z2257⟩,⟨(R u126 Z3199 126),(R (R Z6634 u99 99) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4614 u107 107),(R Z7810 u104 104),(R u7 Z344 7)⟩,⟨(R u29 Z1557 29),(R Z5319 u90 90),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2456,Z6024,Z2456,Z2456⟩,⟨Z3489,(R (R Z6788 u80 80) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4829 u76 76) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1788,Z5465,Z1788,Z1788⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,⟨Z3707,(R Z7043 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z917,(R (R (R Z5083 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨(R u71 Z2018 71),Z5665,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6432 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3876,(R Z7275 u99 99),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3983 u76 76),(R (R Z7413 u28 28) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z1073 u87 87) u93 93),(R (R Z5121 u20 20) u84 84),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R Z2131 u107 107),Z5696,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2961 121),(R Z6494 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4266 u90 90),(R (R Z7668 u99 99) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1352,Z5235,Z1352,Z1352⟩,⟨Z2306,(R Z5856 u127 127),Z2306,Z2306⟩,⟨Z3333,Z6692,Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4731 u127 127),Z440,Z440⟩,⟨Z1637,(R (R Z5373 u90 90) u107 107),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6092,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R Z6840 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),(R Z4866 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1835,Z5499,Z1835,Z1835⟩,⟨Z2700,(R Z6316 u80 80),Z2700,Z2700⟩,⟨Z3756,(R Z7128 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R (R Z7461 u80 80) u99 99),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5150 u20 20) u84 84),Z1105,Z1105⟩,⟨(R Z2183 u110 110),Z5768,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z6542 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4322,(R (R Z7750 u28 28) u99 99),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨(R u62 Z2354 62),Z5968,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6741 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z515,(R Z4772 u76 76),Z515,Z515⟩,⟨(R u65 Z1704 65),(R Z5397 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6160,Z2579,Z2579⟩,⟨Z3610,Z6861,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4888 u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨(R Z2745 u61 61),Z6358,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3789,(R Z7166 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4151 u20 20) u84 84),Z7518,(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R (R Z5795 u107 107) u127 127),Z2245,Z2245⟩,⟨Z3106,(R Z6584 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z331 71),Z4506,(R (R Z7777 u99 99) u104 104),(R u71 Z331 71)⟩,⟨(R u29 Z1464 29),(R Z5297 u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2425,(R Z6002 u99 99),Z2425,Z2425⟩,⟨Z3437,Z6762,Z3437,Z3437⟩⟩,⟨⟨Z559,(R Z4800 u76 76),Z559,Z559⟩,⟨(R u102 Z1755 102),Z5437,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2625,(R Z6208 u99 99),Z2625,Z2625⟩,⟨Z3651,(R Z6896 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z873,(R (R Z5068 u20 20) u84 84),Z873,Z873⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z5636,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R Z2848 u56 56),Z6394,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,(R (R Z7250 u28 28) u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4185 u20 20) u84 84) u127 127),(R Z7591 u28 28),Z141⟩,⟨(R u120 Z1228 120),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2261,(R Z5827 u127 127),Z2261,Z2261⟩,⟨Z3230,(R Z6644 u99 99),Z3230,Z3230⟩⟩,⟨⟨Z387,Z4627,(R (R Z7823 u99 99) u104 104),Z387⟩,⟨(R u29 Z1566 29),(R Z5325 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2463,Z6040,Z2463,Z2463⟩,⟨Z3501,Z6793,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z695 78),(R Z4836 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨(R Z2660 u99 99),(R Z6256 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3713,Z7050,Z3713,Z3713⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5089 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2052 u38 38),(R Z5671 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2945 57),Z6442,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,Z7287,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3998 u76 76),(R (R Z7424 u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z1077,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1077,Z1077⟩,⟨Z2149,(R Z5704 u127 127),Z2149,Z2149⟩,⟨Z2965,(R Z6508 u99 99),Z2965,Z2965⟩⟩,⟨⟨Z247,(R (R Z4278 u90 90) u107 107),(R Z7723 u104 104),Z247⟩,⟨(R Z1363 u28 28),Z5243,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u61 61),Z5874,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3351,Z6712,Z3351,Z3351⟩⟩,⟨⟨Z460,(R (R (R Z4755 u20 20) u76 76) u84 84),Z460,Z460⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5380 u90 90),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),Z6104,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z6844 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4870 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1839,Z5588,Z1839,Z1839⟩,⟨(R u120 Z2709 120),(R Z6328 u80 80),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3762,(R Z7140 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4122 u20 20) u84 84),(R (R Z7471 u80 80) u99 99),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5155 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2194,Z5775,Z2194,Z2194⟩,⟨(R u57 Z3032 57),(R (R Z6550 u28 28) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4422,(R (R Z7754 u28 28) u104 104),(R u7 Z311 7)⟩,⟨Z1392,(R Z5281 u107 107),Z1392,Z1392⟩,⟨Z2402,Z5976,Z2402,Z2402⟩,⟨Z3388,Z6745,Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),(R Z4777 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u102 Z1739 102),(R Z5406 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2585,Z6172,Z2585,Z2585⟩,⟨Z3616,(R Z6866 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4893 u76 76) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1895 u38 38),(R Z5619 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2767 u118 118),Z6366,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3806,(R Z7189 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4159 u20 20) u84 84),(R Z7541 u104 104),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2249,(R Z5800 u107 107),Z2249,Z2249⟩,⟨(R Z3119 u128 128),Z6596,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4559,(R Z7789 u104 104),(R u7 Z336 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5305,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6009 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3447,Z6777,Z3447,Z3447⟩⟩,⟨⟨(R Z572 u28 28),(R Z4805 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1762,(R Z5445 u107 107),Z1762,Z1762⟩,⟨Z2632,Z6218,Z2632,Z2632⟩,⟨Z3666,(R Z6961 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z897,(R (R (R Z5073 u20 20) u84 84) u90 90),Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z5642 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2857 120),(R Z6410 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3862,(R Z7255 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4213,(R Z7595 u28 28),(R Z164 u20 20)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5202 u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2280,Z5833,Z2280,Z2280⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6652 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4636,(R Z7828 u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5344 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2475 u64 64),Z6048,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,(R Z6799 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4841 u76 76),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1822,(R Z5475 u107 107),Z1822,Z1822⟩,⟨(R Z2664 u99 99),Z6272,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3719,(R (R Z7077 u80 80) u104 104),Z3719,Z3719⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5094 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5675 u107 107),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2949 121),(R Z6454 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3884,(R Z7322 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4018 u76 76),(R (R Z7439 u80 80) u104 104),(R u65 Z24 65)⟩,⟨Z1088,(R (R Z5131 u20 20) u84 84),Z1088,Z1088⟩,⟨Z2159,(R Z5755 u107 107),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6516 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4283 u90 90),(R (R Z7736 u28 28) u104 104),(R (R Z271 u14 14) u38 38)⟩,⟨Z1369,(R Z5249 u107 107),Z1369,Z1369⟩,⟨Z2332,Z5942,Z2332,Z2332⟩,⟨Z3357,Z6729,Z3357,Z3357⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4760 u20 20) u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1668 1),(R (R Z5384 u90 90) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2550 121),Z6124,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z6849 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z768,(R Z4876 u76 76),Z768,Z768⟩,⟨Z1859,Z5593,Z1859,Z1859⟩,⟨Z2729,(R Z6336 u80 80),Z2729,Z2729⟩,⟨Z3776,(R (R Z7153 u99 99) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7481 u80 80) u104 104),(R u1 Z40 1)⟩,⟨(R Z1126 u118 118),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2204,(R Z5782 u127 127),Z2204,Z2204⟩,⟨(R u121 Z3048 121),(R Z6558 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4467 u127 127),(R (R Z7761 u28 28) u104 104),(R u71 Z318 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5286,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2409,Z5986,Z2409,Z2409⟩,⟨Z3417,Z6751,Z3417,Z3417⟩⟩,⟨⟨(R Z545 u107 107),(R Z4782 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u102 Z1744 102),(R Z5413 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2607 u118 118),Z6188,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3633,(R Z6874 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5058 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1902 102),Z5625,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u62 Z2781 62),(R Z6376 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,(R Z7198 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4163 u20 20) u84 84),(R Z7558 u104 104),Z88⟩,⟨(R Z1203 u20 20),(R (R Z5178 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,(R Z5809 u107 107),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6620,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4591 u107 107),(R Z7800 u99 99),(R u7 Z340 7)⟩,⟨Z1553,(R Z5312 u127 127),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),Z6016,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3472,(R (R Z6783 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z621 u14 14),(R Z4811 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1771,Z5449,Z1771,Z1771⟩,⟨Z2637,Z6228,Z2637,Z2637⟩,⟨Z3690,(R (R Z7017 u99 99) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5649 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6422 u99 99),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3868,(R Z7265 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4224,(R Z7614 u99 99),(R Z190 u84 84)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5210,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5839,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3319,Z6672,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z405 1),(R Z4670 u127 127),(R Z7846 u104 104),(R u1 Z405 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5348 u90 90),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2480 u64 64),Z6068,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3530,(R Z6808 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),(R Z4845 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,(R (R Z5480 u107 107) u127 127),Z1826,Z1826⟩,⟨Z2669,Z6292,Z2669,Z2669⟩,⟨Z3735,(R Z7085 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z5098 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2095 57),Z5680,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),(R Z6466 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R (R Z7378 u99 99) u104 104),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36532 ok36532)
