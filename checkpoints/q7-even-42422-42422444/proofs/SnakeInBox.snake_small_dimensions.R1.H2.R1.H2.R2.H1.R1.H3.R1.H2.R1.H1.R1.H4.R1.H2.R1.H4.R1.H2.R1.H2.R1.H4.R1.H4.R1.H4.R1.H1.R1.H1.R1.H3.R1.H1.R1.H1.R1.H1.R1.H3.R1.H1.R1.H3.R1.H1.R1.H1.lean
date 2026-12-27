import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39109 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949681804935196) (lf 1071953475720249392) (lf 90117)) (node (lf 2617548835) (lf 8633886968994110799916) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1117012562409111638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 7674584206371291693076) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 131950724382784) (lf 111057654333508) (lf 1138699)) (node (lf 96768164659336) (lf 8486457135990288580660) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058124478159274122) (lf 7969669054559328321544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194321) (lf 7969930271034297679894) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731940489) (lf 774704900767711256) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 7527172404258653405242) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 972852292208853000) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 855771897110446112) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 1080989262411497496) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 7010501415318493364236) (lf 6376087639) (lf 6376087639)) (node (lf 3195211) (lf 101166210678822) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597573) (lf 98960341893131) (lf 909835988728627270) (lf 1597573)) (node (lf 55528894275619) (lf 109962706092076) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 125358956118106) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 7674755343157132083220) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017453136196747268) (lf 13691347020) (lf 8781623065464292442182) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 8855464075059188760628) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 720650711733633032) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 972867685371379738) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 98961818288152) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1116994970223034426) (lf 1466419) (lf 1466419)) (node (lf 14295908500) (lf 8191327221019652587528) (lf 14295908500) (lf 14295908500)) (node (lf 3326231) (lf 8781587015776552484896) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752216234) (lf 136352864600136) (lf 12752216234) (lf 12752216234)) (node (lf 6308954192) (lf 7674638245168773726220) (lf 6308954192) (lf 6308954192)) (node (lf 3162479) (lf 8191291208715307974694) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630585349) (lf 100064618528822) (lf 1071978769453793374) (lf 4630585349)) (node (lf 99517413499013) (lf 125355869110316) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 9150666050922397696102) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857655943338) (lf 8191075027137100775446) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647185) (lf 704519) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 1035927976698970166) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972619) (lf 8191102041038283653128) (lf 14966972619) (lf 14966972619)) (node (lf 8121139304) (lf 1071965570347876378) (lf 8121139304) (lf 8121139304))) (node (node (lf 117110136283283) (lf 126450682822680) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 1026937269984591936) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 7453151215494289850380) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 7969786163542802956324) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 1116978477548437532) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 125358016593996) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007331) (lf 8781541968785162420236) (lf 15504007331) (lf 15504007331)) (node (lf 102263909990424) (lf 101166479114282) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 319495) (lf 1053944576715079738) (lf 909831585313407038) (lf 319495)) (node (lf 15503646887) (lf 1026919677798383668) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918090) (lf 8190984947447971807240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994799) (lf 891813891356016662) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 1053968765970890854) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1026920777310191670) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595529) (lf 909828288926007304) (lf 132505178595529) (lf 132505178595529)) (node (lf 3318163) (lf 7010555469509138186272) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 1117004865827602456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 1117021358502264896) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006204616) (lf 101164465209356) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211583) (lf 8191291207615796346916) (lf 3211583) (lf 3211583))) (node (node (lf 18143888220177) (lf 1080949679992782876) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235375299) (lf 8486529211176512684116) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 936830091722440724) (lf 61029942616135) (lf 61029942616135)) (node (lf 1105944) (lf 101166881472560) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 155655) (lf 810742500255236140) (lf 936853188446388286) (lf 155655)) (node (lf 2886000675) (lf 819749695953223724) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 1080989262411497558) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 828759098391920660) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 1138752) (lf 999917870841004100) (lf 614411)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 720650709317664776) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 8781623039076013375510) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805715081) (lf 1026906483658555416) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 9150485882748046737466) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 7453376393276635529224) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326223) (lf 972865486348386336) (lf 3326223) (lf 3326223))) (node (node (lf 396330512580509704) (lf 1117019159478976536) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 136901614297269) (lf 8412697192288196706376) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054815) (lf 7010510422517748121612) (lf 6376054815) (lf 6376054815)) (node (lf 3342667) (lf 7453340380972290916390) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 954862086377865268) (lf 108864000032838) (lf 1597575)) (node (lf 10773348927598900822020) (lf 8412670155297269645356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 136354072559706) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 8781587009179482718228) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 1080980468130512980) (lf 8191291228506517274698) (lf 112711552868493)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 8191075019440519381000) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 1071947978161569818) (lf 8121147495) (lf 8121147495))) (node (node (lf 945853788350218387) (lf 1116991671687872536) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3959873587) (lf 9150611983537613340730) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1071931485487693832) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 999887085186564128) (lf 3277083) (lf 3277083))) (node (node (lf 15944663597068) (lf 9150395794262824747036) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244535) (lf 9150539935839179931724) (lf 35738356244535) (lf 35738356244535)) (node (lf 5906235424) (lf 101164465553420) (lf 5906235424) (lf 5906235424)) (node (lf 3309935) (lf 999890383721447462) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 1116992772475125814) (lf 972881979022803006) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 9150638997438796218412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 131957099724906) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856929895) (lf 828752501456273430) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 1026940571136852058) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 7822320307239519846454) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7010528434717234380808) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 828752502127362080) (lf 16712130745) (lf 16712130745))) (node (node (lf 117110136283269) (lf 524312) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 1117009263874179136) (lf 3557064724) (lf 3557064724)) (node (lf 5973385289) (lf 666609717644263436) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 972878685588357156) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 9150485866255372320796) (lf 4228112407) (lf 4228112407)) (node (lf 4362584112) (lf 126457528238156) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 828744804740546580) (lf 1876069) (lf 1876069)) (node (lf 112159514787864) (lf 7453340383171314171946) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1368199) (lf 12483387450) (lf 8781587032269226901566) (lf 1368199)) (node (lf 11879637157) (lf 7527172400960118521908) (lf 11879637157) (lf 11879637157)) (node (lf 129206509478091) (lf 7674512142180183867400) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317913600174) (lf 999900282413105174) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7600842271574581133446) (lf 15435874315) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8855419040162426601526) (lf 4228243495) (lf 4228243495)) (node (lf 132505178546321) (lf 101164197412872) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211529) (lf 855785095008075808) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 1035944469373550616) (lf 86871553228934) (lf 86871553228934)) (node (lf 101717107859607) (lf 16643981376) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 909804095509053452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178821) (lf 7305676356389798494246) (lf 3178821) (lf 3178821))) (node (node (lf 4362346525) (lf 8486484144393913319452) (lf 4362346525) (lf 4362346525)) (node (lf 55531042054213) (lf 8634112170965712289876) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 6272613642368306118676) (lf 61029808136231) (lf 61029808136231)) (node (lf 810733704162213916) (lf 101166881767472) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 1071961177267748926) (lf 286739)) (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1080990361923141718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 891813891221798932) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 981894679258415176) (lf 8191264204709729747014) (lf 1155085)) (node (lf 58827831861283) (lf 1116991671688151092) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336164282380) (lf 891787497707880456) (lf 42336164282380) (lf 42336164282380)) (node (lf 811091) (lf 855771894291628058) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 10469212184) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 112162668904506) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 891787499989942280) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277077) (lf 7969885240535582031904) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 1117024657037197336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 9150611991234194735176) (lf 1531963) (lf 1531963)) (node (lf 14967062686) (lf 7010528436916257636364) (lf 14967062686) (lf 14967062686)) (node (lf 3293521) (lf 8781505954281794551846) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1335443) (lf 1035926879670681652) (lf 972891881070067792) (lf 1335443)) (node (lf 15369281699) (lf 116559775957036) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 9150639028225121796196) (lf 57729796874309) (lf 57729796874309)) (node (lf 60480320782378) (lf 999881586956779542) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112711552966797) (lf 119856096297046) (lf 972891875701358672) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 131953475846196) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 828752500516749320) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 114361557975066) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 1026920777309929496) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 128655343566906) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 7010510435711887654948) (lf 3211553) (lf 3211553))) (node (node (lf 10738704532) (lf 100066027552796) (lf 10738704532) (lf 10738704532)) (node (lf 34638576148527) (lf 1035940071327055948) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778806307) (lf 999900281742016524) (lf 6778806307) (lf 6778806307)) (node (lf 3219847) (lf 7305703380186586021930) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 900822189384204346) (lf 7674737351848366751806) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 136350985551916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303624) (lf 5534653800828964536328) (lf 118760746303624) (lf 118760746303624)) (node (lf 13503521126143666798638) (lf 7305658333195195957270) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 9150503894947532996662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448841) (lf 7010555456314998652936) (lf 5436448841) (lf 5436448841)) (node (lf 2031856) (lf 828753601639006240) (lf 2031856) (lf 2031856))) (node (node (lf 954862087049461892) (lf 1026930672914726936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101167217918100) (lf 136347495612480) (lf 101167217918100) (lf 101167217918100)) (node (lf 8120901705) (lf 6272568601973985820684) (lf 8120901705) (lf 8120901705)) (node (lf 3260715) (lf 855774093717782564) (lf 3260715) (lf 3260715))) (node (node (lf 12819112095) (lf 8412670146501176623132) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 136353133035596) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 8191029990041315360788) (lf 55531914428452) (lf 55531914428452)) (node (lf 119856096296984) (lf 8781505956480817807402) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 79791760533807327459983364) (lf 116557561364544) (lf 999903577860980798) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 9150485879449511854132) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 6051207670890045292552) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 7674701301061115166742) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 15704342539) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 125356540198966) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118928) (lf 7453340364479616499720) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326217) (lf 972878685319921696) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 125351037157400) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 8855355999663247949896) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033282596890) (lf 828750301761896460) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342661) (lf 8781442903887011250214) (lf 3342661) (lf 3342661))) (node (node (lf 87045020344130017658339344) (lf 8855464061865049227292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 97926681079912863791333380) (lf 9150639019429028773972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 720657308803399700) (lf 131407143526567) (lf 131407143526567)) (node (lf 85771235622940) (lf 7969930285327948841008) (lf 85771235622940) (lf 85771235622940))))) (node (node (node (node (lf 1106053) (lf 11543085067) (lf 118759604551748) (lf 1106053)) (node (lf 12013887651) (lf 1116987273641459756) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 15704342614) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 101165002719252) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217805837) (lf 13422911560) (lf 936857581124190278) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 9150566944242804670516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260748) (lf 74773770223624) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023651) (lf 972865486348091418) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1026915279751708696) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 9150539925943575281722) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 909801898499457032) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211543) (lf 7969903254934091546656) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 9150359765465805717532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32438948806682) (lf 126457259802696) (lf 32438948806682) (lf 32438948806682)) (node (lf 6376071249) (lf 765688909446594572) (lf 6376071249) (lf 6376071249)) (node (lf 3211625) (lf 8191246172719034187814) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1089541) (lf 12080734260) (lf 999917876880851032) (lf 1089541)) (node (lf 15369347237) (lf 9150566939844758159404) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 136354743648356) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 7305631311597431685142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980976582794) (lf 131948912230411) (lf 999917871512141912) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 900819985864589366) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 7010510420318724866056) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 891817184522125338) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980732527781374738436) (lf 12482723864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 13422362688) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 828743704692031500) (lf 5973401685) (lf 5973401685)) (node (lf 3195173) (lf 7969759141945038684196) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 900805692213428252) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 9150566957436944203852) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 7674701295563557027852) (lf 15369789635) (lf 15369789635)) (node (lf 94567328481304) (lf 855785095679164458) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 738671712145571973) (lf 102263910219834) (lf 8781541996272953114686) (lf 738671712145571973)) (node (lf 12282290339) (lf 100067638165556) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 6272523563778688778248) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090831) (lf 7010555464011580047382) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433739) (lf 1053967666459263076) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 8634031089679745056822) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 792708308187611144) (lf 5436416017) (lf 5436416017)) (node (lf 3227907) (lf 8781397864592202580000) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 13422362648) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307680279) (lf 1053967664244621376) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762026697) (lf 720652908340920332) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 8191210142822503530532) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 14227783764) (lf 13624729795) (lf 13624729795)) (node (lf 15369781412) (lf 855765297221812244) (lf 15369781412) (lf 15369781412)) (node (lf 128652189450264) (lf 8781559999676346351658) (lf 128652189450264) (lf 128652189450264)))) (node (node (node (lf 9731907717) (lf 125353654517824) (lf 972886377069330500) (lf 9731907717)) (node (lf 12416491657) (lf 9150503893848021368884) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 7010438362724686807048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129789796432) (lf 82470351962134) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 5435957257) (lf 16643981319) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 131953610063926) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 8781505937789120135176) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 7305766425083811184672) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 704536) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968320663) (lf 8412670170690432434248) (lf 135801968320663) (lf 135801968320663)) (node (lf 14899962058) (lf 7453205258689818394636) (lf 14899962058) (lf 14899962058)) (node (lf 3260743) (lf 909828290939273254) (lf 3260743) (lf 3260743))) (node (node (lf 88521290514576) (lf 9150638988642703196188) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687899719) (lf 136353669906516) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)) (node (lf 981870490002604060) (lf 972874283515314224) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 155653) (lf 1116978478823964700) (lf 104465953226814) (lf 155653)) (node (lf 2885984291) (lf 9150395803058917769260) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 14630469718) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 828753600833699860) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 136348770959424) (lf 972891874627551300) (lf 106507)) (node (lf 101166211170440) (lf 8634031088580233429044) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679437) (lf 8191029983444245594120) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 936831192845123606) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715085) (lf 85766202163224) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 999873890375729160) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 8781505950983259668512) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 1117018059967332376) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651826838) (lf 1053952271081717832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087631) (lf 7969732107153134878732) (lf 6376087631) (lf 6376087631)) (node (lf 3244363) (lf 1071957877524906022) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138823) (lf 98965375156276) (lf 936857586492899398) (lf 1138823)) (node (lf 55528894341157) (lf 9150503889449974857772) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 126458467762266) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196226605860044872) (lf 7969930269934786052116) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112709673787525) (lf 116557561380948) (lf 999907975907491910) (lf 112709673787525)) (node (lf 129205167038635) (lf 9150611980239078457396) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 7305631303900850290696) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 101166210138138) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1026919677798285336) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 12482953274) (lf 3691421747) (lf 3691421747)) (node (lf 14497259668) (lf 972852293282758664) (lf 14497259668) (lf 14497259668)) (node (lf 3162395) (lf 8191327234213792120864) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 8486313007608072929308) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550815914) (lf 954875276960628812) (lf 12550815914) (lf 12550815914)) (node (lf 6308954144) (lf 7969786150348663422988) (lf 6308954144) (lf 6308954144)) (node (lf 3244399) (lf 8781587019075087368230) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 1035927978913873974) (lf 130854232637544) (lf 1409392645)) (node (lf 125906229502117) (lf 8855473077860397006892) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013063) (lf 131956831289446) (lf 119311039013063) (lf 119311039013063)) (node (lf 129207784521898) (lf 720658410730946582) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 385031) (lf 1106006) (lf 385031) (lf 385031)) (node (lf 24741830492172) (lf 1080963973643763766) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714443) (lf 747672311913824264) (lf 16040714443) (lf 16040714443)) (node (lf 8121139288) (lf 972891874627551258) (lf 8121139288) (lf 8121139288))) (node (node (lf 99516339626117) (lf 128649974513688) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 1035944469373550656) (lf 3557179428) (lf 3557179428)) (node (lf 5973401625) (lf 7674512144379207122956) (lf 5973401625) (lf 5973401625)) (node (lf 3227943) (lf 792723701350400036) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 10469507100) (lf 2080595991) (lf 2080595991)) (node (lf 105015575691422) (lf 8634112166567665778764) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772442819) (lf 675621309711040532) (lf 15772442819) (lf 15772442819)) (node (lf 9328656408) (lf 1071957877793341482) (lf 9328656408) (lf 9328656408)))) (node (node (node (lf 581639) (lf 1080966174479351866) (lf 7969930293024530235454) (lf 581639)) (node (lf 127005875298467) (lf 1080962874132135988) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 666607513386516488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796814) (lf 909828289865531414) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1053942375477067830) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579145) (lf 936849886690279432) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326211) (lf 7674638256163890004000) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279781031942) (lf 13690830872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 15704342592) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644776136) (lf 855760899175301132) (lf 16644776136) (lf 16644776136)) (node (lf 3277119) (lf 8191327236412815376420) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732825) (lf 1116978477548617756) (lf 35736342732825) (lf 35736342732825)) (node (lf 1017928978064261315) (lf 8634103163766457532500) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 61029942616103) (lf 972858889278275604) (lf 61029942616103) (lf 61029942616103)) (node (lf 1138712) (lf 891813893100847152) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 548871) (lf 837764098019508268) (lf 972881985465417790) (lf 548871)) (node (lf 3615787041520735256611) (lf 8633895976193365557292) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 127007486189767) (lf 1117018059967332438) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 7674638249566820237332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 954873077803057159) (lf 118754235842628) (lf 1155211)) (node (lf 58827831877675) (lf 1026919677798563892) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 101164196773896) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 738678302235164698) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 1035913683047514136) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 109963645616186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 999887084515262496) (lf 3178773) (lf 3178773))) (node (node (lf 396334361072549896) (lf 15435874328) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 16711622839) (lf 119860189937736) (lf 16711622839) (lf 16711622839)) (node (lf 52232909938767) (lf 7305658327697637818380) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178833) (lf 7969849215037097885734) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 98965375336500) (lf 1071965575314260038) (lf 1204363)) (node (lf 10773348927599370608644) (lf 8486457131592242069548) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933166964745) (lf 8855473108646722584676) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 720658405899059222) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 95118293049477) (lf 14227767303) (lf 936859780147445834) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 9150639001836842729524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 720650714149552136) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1071950177184858138) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 12080021528) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (node (lf 52232641470535) (lf 5534689831825006821388) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293467) (lf 8781650066171335786528) (lf 3293467) (lf 3293467))) (node (node (lf 17594132365324) (lf 98966515908636) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244527) (lf 116561923440716) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683)) (node (lf 3342703) (lf 8781650069469870669862) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 999903577189679166) (lf 4630814725)) (node (lf 1368103) (lf 128654404042796) (lf 1368103) (lf 1368103)) (node (lf 118761216090310) (lf 136355146301546) (lf 118761216090310) (lf 118761216090310)) (node (lf 62129856897071) (lf 7969732112650693017622) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81605370723245044590002182) (lf 1035947770391609434) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 7305676339897124077576) (lf 1712209) (lf 1712209)) (node (lf 16711884985) (lf 7453223284083444187168) (lf 16711884985) (lf 16711884985))) (node (node (lf 810733704834072708) (lf 918844280247222296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 14227767360) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 999900283352629284) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 109961632350236) (lf 6375596055) (lf 6375596055)) (node (lf 4362584096) (lf 9150639015030982262860) (lf 4362584096) (lf 4362584096)) (node (lf 57731139018789) (lf 7010438369321756573716) (lf 57731139018789) (lf 57731139018789)) (node (lf 116557561364504) (lf 7969849217236121141290) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1630343) (lf 109960223064128) (lf 8191327250706466537534) (lf 1630343)) (node (lf 12416508069) (lf 7822320306140008218676) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 7969660047360073564168) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 101165136936982) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 15436177510) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 9150566945342316298294) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823360118984) (lf 1071957875511640072) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3227913) (lf 101165807730720) (lf 3227913) (lf 3227913))) (node (node (lf 100065692762246) (lf 1080980466318344216) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669463) (lf 8043699260418551283784) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 972854491231764492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195205) (lf 8781415882289246978086) (lf 3195205) (lf 3195205))) (node (node (lf 2214797329) (lf 8634058096983858167836) (lf 2214797329) (lf 2214797329)) (node (lf 55531042086981) (lf 8855473099850629562452) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427854647335) (lf 6493974571253223391252) (lf 65427854647335) (lf 65427854647335)) (node (lf 819740903416971292) (lf 1071957878195994672) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548883) (lf 1053936880133685292) (lf 108863999754308) (lf 548883)) (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 1117019159478976598) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 936849887495585812) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740957921293) (lf 1026930672914726923) (lf 8781560015069509140550) (lf 24740957921293)) (node (lf 90067113590792198824411146) (lf 12080300084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 936823494652674056) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 87965493887002) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 94562295316504) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 8412670162993851039802) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547348) (lf 8781541966586139164680) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293461) (lf 8191246169420499304480) (lf 3293461) (lf 3293461))) (node (node (lf 85231410240267290920763402) (lf 16107044888) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177917086) (lf 7305676342096147333132) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342673) (lf 7453376409769309945894) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 1053941278180196404) (lf 999913478834339920) (lf 1597587)) (node (lf 99517413499043) (lf 1026915279752052780) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 128658162139236) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830449360938) (lf 6051252714582900473878) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 6346382602072256233604) (lf 125353654517846) (lf 8781623070961850581072) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 136351522422836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 7969732104954111623176) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 118759604551706) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801155093) (lf 1116992771199516696) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (node (lf 4353854988144777773126) (lf 6124985642184786214924) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3244321) (lf 828755800930730020) (lf 3244321) (lf 3244321))) (node (node (lf 10738704524) (lf 7527109337371195686940) (lf 10738704524) (lf 10738704524)) (node (lf 96111964126363120197550110) (lf 1080976068271849548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 101164465848332) (lf 7181492323) (lf 7181492323)) (node (lf 85771235328007) (lf 7969786166841337839658) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 10000375941) (lf 918836587893719098) (lf 7969885257028256448574) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 7822239241346715402292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972891882211819656) (lf 630578716367486984) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503521126143398363182) (lf 8191102048734865047574) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433745) (lf 14630838362) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 112162400469046) (lf 96768634470540) (lf 96768634470540)) (node (lf 62127843418185) (lf 792708305771692040) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 7969741125347505913888) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 1035937872303685656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517749035156) (lf 704576) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973286937) (lf 6493929530858903093260) (lf 5973286937) (lf 5973286937)) (node (lf 3309867) (lf 7305766427282834440228) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 8486457122796149047324) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1026937269984608340) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 720657306387431444) (lf 57181383196708) (lf 57181383196708)) (node (lf 125353654517784) (lf 7453376411968333201450) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 9740205138888510980100) (lf 9060401216) (lf 8781650082664010203198) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 109963242962996) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 6272568599774962565128) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856913457) (lf 7969849206241004863510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 15704612970) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8634112154473037873206) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360086160) (lf 7674701293364533772296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178765) (lf 999900283084193824) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 126450683002904) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 9150503904843137646664) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 7010483400919983849484) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162439) (lf 855785095410728998) (lf 3162439) (lf 3162439))) (node (node (lf 88521290514576) (lf 9150611967044938924060) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681115941660810297348) (lf 128657088397396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631)) (node (lf 918820095219302428) (lf 8191291214212866113584) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 122058139484228) (lf 1138821)) (node (lf 15235113123) (lf 11543248940) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 16107044950) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 7674701299961603538964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 80999653353768227677749252) (lf 981896878281670732) (lf 8781587036667273412678) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 6051252706886319079432) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023635) (lf 999887084514967578) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1116987273641295896) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 116560715481146) (lf 132503030833297) (lf 132503030833297)) (node (lf 14497259730) (lf 7969930263337716285448) (lf 14497259730) (lf 14497259730)) (node (lf 3227927) (lf 8191264183819008819232) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 128656283091016) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376071201) (lf 8781415867995595816972) (lf 6376071201) (lf 6376071201)) (node (lf 3228009) (lf 8781541983078813581350) (lf 3228009) (lf 3228009)))) (node (node (node (lf 872488965) (lf 100064618348598) (lf 118759604682840) (lf 872488965)) (node (lf 12148056197) (lf 119858310889516) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 8855491124144743727206) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207851638955) (lf 7453205264187376533526) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980775231620) (lf 131950724382806) (lf 8781650096957661364312) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 954863182198341686) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 747672309497905160) (lf 14966989007) (lf 14966989007)) (node (lf 136356019617974) (lf 999903577189629978) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 83418980840614172431630340) (lf 109955995140120) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 954875276826345536) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 7010429357724455305228) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227941) (lf 765702103586127908) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 1026906483658850332) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 119860458373196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 8191210129628363997196) (lf 15369789603) (lf 15369789603)) (node (lf 98965375057944) (lf 936849888971980842) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 1105927) (lf 981886982677020730) (lf 7674755366246876266558) (lf 1105927)) (node (lf 15503515811) (lf 8412553066105004310580) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 6493884492663606050824) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 7969786155846221561878) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 8855392018564662329398) (lf 3288719403) (lf 3288719403)) (node (lf 101553901283135817486237712) (lf 855785093397463048) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3252619) (lf 7010528447911373914144) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 954875276826345496) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 1117018059967332416) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 738667307118837772) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260721) (lf 855774096133701668) (lf 3260721) (lf 3260721))) (node (node (lf 999903581619609750) (lf 116558702215196) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14161600707) (lf 8412697198885266473044) (lf 14161600707) (lf 14161600707)) (node (lf 15369781412) (lf 81368424071188) (lf 15369781412) (lf 15369781412)) (node (lf 131950724382744) (lf 8781587021274110623786) (lf 131950724382744) (lf 131950724382744)))) (node (node (node (lf 13490004101) (lf 126452897726528) (lf 108858631045188) (lf 13490004101)) (node (lf 12416589961) (lf 112162266251316) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 675614715459846152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129789796400) (lf 8191246163922941165590) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 891787497708224520) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 7674701306558673305632) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 1035947767908483096) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 8634031099575349706824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698561738) (lf 7969714092754625363980) (lf 14698561738) (lf 14698561738)) (node (lf 3293511) (lf 936849888703545382) (lf 3293511) (lf 3293511))) (node (node (lf 10805821584) (lf 128653330300956) (lf 10805821584) (lf 10805821584)) (node (lf 56630687948871) (lf 1035947767908483158) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295)) (node (lf 1026906486276390940) (lf 8781623053369664536624) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 891817192172601406) (lf 286725)) (node (lf 3422855203) (lf 98967589650476) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768159698950) (lf 1035953265466703958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 7674593213570546450452) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 1105984) (lf 999913472794427460) (lf 221195)) (node (lf 101166882275464) (lf 8855392017465150701620) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921925) (lf 675614717875765256) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 8191327228716233981974) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 900805692213133336) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8486403096093294919738) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 74773770567688) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 891800691847757856) (lf 3260687) (lf 3260687))) (node (node (lf 144128933447761928) (lf 15301640216) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 9076653868811560468630) (lf 1117002666804428872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087583) (lf 738667311682322444) (lf 6376087583) (lf 6376087583)) (node (lf 3260747) (lf 855775193229410342) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 900818890580885556) (lf 972886383511928902) (lf 1204359)) (node (lf 10773348927599370608674) (lf 112161729380396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874311) (lf 128657491050586) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860028488) (lf 8191291198819703324692) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 95118293082253) (lf 1026937272601968724) (lf 8781650087062056714310) (lf 95118293082253)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 7674566185375712411656) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 855775192826560538) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013723795) (lf 1035926877187244056) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 8634058113476532584506) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 8781623031379431981064) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 972865487422292000) (lf 3195163) (lf 3195163))) (node (node (lf 17594132414484) (lf 8633886960198017777692) (lf 17594132414484) (lf 17594132414484)) (node (lf 104466155454634) (lf 8634031101774372962380) (lf 104466155454634) (lf 104466155454634)) (node (lf 6308888608) (lf 792710507210866700) (lf 6308888608) (lf 6308888608)) (node (lf 3260783) (lf 8191327237512327004198) (lf 3260783) (lf 3260783)))) (node (node (node (lf 2483134469) (lf 1080963973643681803) (lf 891817184522174526) (lf 2483134469)) (node (lf 125905692565637) (lf 9150620983040286703660) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 136354877866086) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071985919098699946) (lf 6272631657866327261206) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 704523) (lf 385055) (lf 385055)) (node (lf 26391299260428) (lf 1116992771199598646) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966972615) (lf 6494019600652427411464) (lf 14966972615) (lf 14966972615)) (node (lf 8121024600) (lf 114356189265946) (lf 8121024600) (lf 8121024600))) (node (node (lf 117108525670533) (lf 131948912050200) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 1053958868151468096) (lf 3557179412) (lf 3557179412)) (node (lf 48934106505241) (lf 7969660049559096819724) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260711) (lf 855785095276511268) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 7822320292945868685340) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 8855473095452583051340) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 5903633724897170210836) (lf 15772442787) (lf 15772442787)) (node (lf 109960223064088) (lf 855777392252665898) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 1122439) (lf 1116994971498381370) (lf 8191291221909447508030) (lf 1122439)) (node (lf 127005875364007) (lf 1116991671687970868) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 5903624711100845686792) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796782) (lf 936849887629803542) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1080963973643943990) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 972878683709308936) (lf 114912724066449) (lf 114912724066449)) (node (lf 3350935) (lf 7969786161343779700768) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 116554004594712) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 1117024657037197376) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006204616) (lf 76970377560076) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309887) (lf 828755801064947750) (lf 3309887) (lf 3309887))) (node (node (lf 2214830105) (lf 10469687324) (lf 2214830105) (lf 2214830105)) (node (lf 46734412161093) (lf 9150611997831264501844) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1071938082556821524) (lf 57731273252903) (lf 57731273252903)) (node (lf 774704907143184412) (lf 936849889374634032) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286731) (lf 94567328645164) (lf 999903583229689918) (lf 286731)) (node (lf 11208532131) (lf 9150404810258172526636) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 15301640278) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 855785094202769428) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 954873081225707592) (lf 122052770775108) (lf 1400971)) (node (lf 32438747488291) (lf 1053941275965440052) (lf 32438747488291) (lf 32438747488291)) (node (lf 43985633099844) (lf 855758700152045576) (lf 43985633099844) (lf 43985633099844)) (node (lf 974931) (lf 765699900402040858) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 1080949679992307736) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 7822338323837052616762) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 7969885227341442498568) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 87967910101024) (lf 3195157) (lf 3195157))) (node (node (lf 396334361072533512) (lf 1117021358502264856) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16711622837) (lf 8486529204579442917448) (lf 16711622837) (lf 16711622837)) (node (lf 14967062734) (lf 8781397853597086302220) (lf 14967062734) (lf 14967062734)) (node (lf 3211601) (lf 8191210143922015158310) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 981883684142137396) (lf 936859785516154954) (lf 1335435)) (node (lf 11611185315) (lf 8634031084182186917932) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 60480320979018) (lf 101165136298006) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 112710479093893) (lf 14228185172) (lf 8191327257303536304202) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 128654940913716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 6272631650169745866760) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 12348588058) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122323) (lf 100059853537304) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 8855473085556978401338) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 666609712409772044) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326235) (lf 1071944679627227168) (lf 3326235) (lf 3326235))) (node (node (lf 88521223348365) (lf 819740898383806492) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244511) (lf 981896874993303628) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 936849886958714892) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 828759099868315690) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 12214951990) (lf 104460584517694) (lf 9463472261)) (node (lf 56628540203047) (lf 9150666019036560490540) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882211819656) (lf 136355548954736) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503521126143666995246) (lf 828753600967917590) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1187979) (lf 1053962168901124186) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 8191120055436793167880) (lf 5436465229) (lf 5436465229)) (node (lf 136905708208312) (lf 7969732118148251156512) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 954848892909928580) (lf 954873077803057176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 125351037157440) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385241) (lf 675616911664529420) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 101166076461092) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 7822338307344378200092) (lf 6375858207) (lf 6375858207)) (node (lf 35738289045536) (lf 9150666036628746534988) (lf 35738289045536) (lf 35738289045536)) (node (lf 57181383442500) (lf 7674521155976508391444) (lf 57181383442500) (lf 57181383442500)) (node (lf 9060401176) (lf 8191210146121038413866) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1122313) (lf 109960491499584) (lf 972881980096708670) (lf 1122313)) (node (lf 11208532105) (lf 900818887292551220) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 8191020976244990836744) (lf 129206375243971) (lf 129206375243971)) (node (lf 1076488969238724782) (lf 1071957876451164182) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 1080992562758418538) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (node (lf 941365585509941392) (lf 855758700554993672) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260681) (lf 891813892027105312) (lf 3260681) (lf 3260681))) (node (node (lf 100066162565254) (lf 1117009263874179096) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015642841255) (lf 8412634141893413404744) (lf 105015642841255) (lf 105015642841255)) (node (lf 51683154083914) (lf 999876089398640652) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973))) (node (node (lf 4362346521) (lf 119857237147676) (lf 4362346521) (lf 4362346521)) (node (lf 46734412128261) (lf 9150621005030519259220) (lf 46734412128261) (lf 46734412128261)) (node (lf 4353927054535982596134) (lf 828750302298767380) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 837755296490422283) (lf 972874282441408560) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 548899) (lf 1080958477897957420) (lf 111063023042628) (lf 548899)) (node (lf 11476983971) (lf 918828887084367916) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 15435874390) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642341) (lf 972878684514615316) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143965709) (lf 1117002667811340360) (lf 7969930297422576746566) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 8412697181293080428596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13960323274) (lf 972852292208508936) (lf 13960323274) (lf 13960323274)) (node (lf 679987) (lf 891800691847462938) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 954857684640038936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 8486457139288823463994) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 7674755336560062316552) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326229) (lf 891800694129475616) (lf 3326229) (lf 3326229))) (node (node (lf 85232590831888008332066826) (lf 16643981336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 8855473093253559795784) (lf 32439015923739) (lf 32439015923739)) (node (lf 14966964382) (lf 7453250294686092181516) (lf 14966964382) (lf 14966964382)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 1080962875944468532) (lf 114361558171728) (lf 1597603)) (node (lf 12148121765) (lf 1116987273641639980) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 9150666049822886068324) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962059) (lf 828750302432985110) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7526974222789667537028) (lf 126452897726550) (lf 999913473465630800) (lf 7526974222789667537028)) (node (lf 1417261) (lf 9150422830154240180278) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8191093033839028895752) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 122058139484186) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 12214255640) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 1035937872303685696) (lf 12550856883) (lf 12550856883)) (node (lf 4353854988144777773078) (lf 6272559594774731063308) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3277089) (lf 7010528450110397169700) (lf 3277089) (lf 3277089))) (node (node (lf 10537304204) (lf 9150422815860589019164) (lf 10537304204) (lf 10537304204)) (node (lf 11732412989545260630046) (lf 1117004865827684428) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 855760899578249228) (lf 15504023779) (lf 15504023779)) (node (lf 126452897726475) (lf 792726999885283370) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 11074117765) (lf 954865381221548043) (lf 8191246185913173721150) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 8633895980591412068404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118761216090248) (lf 5903588682303826657288) (lf 118761216090248) (lf 118761216090248)) (node (lf 13503516619794991923246) (lf 6494019608349008805910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 14630469643) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 8412670160794827784246) (lf 95119165653132) (lf 95119165653132)) (node (lf 7583965261) (lf 7674638242969750470664) (lf 7583965261) (lf 7583965261)) (node (lf 3187075) (lf 8191102054232423186464) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248516) (lf 1080973869248479256) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101167217803412) (lf 1117012562409111616) (lf 101167217803412) (lf 101167217803412)) (node (lf 8120901657) (lf 7969669056758351577100) (lf 8120901657) (lf 8120901657)) (node (lf 3178801) (lf 7674701308757696561188) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 8634031075386093895708) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1035944469373567060) (lf 5033730115) (lf 5033730115)) (node (lf 1876194) (lf 765693303332225044) (lf 1876194) (lf 1876194)) (node (lf 126452897726488) (lf 7674737340853250474026) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 9740205143286557491204) (lf 9328836672) (lf 1071961172301643838) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 8633995059783214399540) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 6493929528659879837704) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 8191210135125922136086) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 16107044875) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 126456051843126) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823225868432) (lf 7969849198544423469064) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3195149) (lf 101165808025632) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 131948912230424) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 112163608428616) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 720652910756888588) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211591) (lf 101166210383910) (lf 3211591) (lf 3211591))) (node (node (lf 88521290514576) (lf 125354795368476) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681115943860034904068) (lf 9150666041026793046100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941383) (lf 7453205263087864905748) (lf 135805726941383) (lf 135805726941383)) (node (lf 954848892238331932) (lf 936845486496284720) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204357) (lf 819754097556504628) (lf 12348883012) (lf 1204357)) (node (lf 8338730055520019054755) (lf 7527172396562072010796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 16643981398) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860044900) (lf 936830091722784788) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81000833945388945089052676) (lf 1053954472319729740) (lf 8191327255104513048646) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 8486529193584326639668) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758972044) (lf 828750301493461000) (lf 13758972044) (lf 13758972044)) (node (lf 2023603) (lf 765702099425329178) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 11543085080) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 981886979388653626) (lf 16174686353) (lf 16174686353)) (node (lf 118761551708308) (lf 8191291192222633558024) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 7379508363183486566428) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454634) (lf 9150666034429723279432) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376005665) (lf 828759097855049740) (lf 6376005665) (lf 6376005665)) (node (lf 3309929) (lf 8781559997477323096102) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 1071975470918910040) (lf 1409359877)) (node (lf 15369412773) (lf 8634103141776224976940) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 9150639029324633423974) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 7674566193072293806102) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 253969) (lf 136348502523990) (lf 1071975465952804952) (lf 253969)) (node (lf 26941055082509) (lf 100061330014262) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 7305658325498614562824) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 114354578554906) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 116553870213144) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 1117004865827602496) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 666609715228344332) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326245) (lf 828759099465662500) (lf 3326245) (lf 3326245))) (node (node (lf 2214846487) (lf 1035913683047809052) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192430) (lf 8634103159368411021388) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772475619) (lf 855760901994168332) (lf 15772475619) (lf 15772475619)) (node (lf 100064618266648) (lf 972878685991010346) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 73735) (lf 1026922978950807610) (lf 7969903271426765963326) (lf 73735)) (node (lf 12282355879) (lf 8633913994989921583156) (lf 12282355879) (lf 12282355879)) (node (lf 99739700883462732043010058) (lf 7010393326728413020168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 855785094336987158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302663) (lf 15301640203) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 9150539923744552026166) (lf 3288719399) (lf 3288719399)) (node (lf 114912858317001) (lf 101164197117960) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260675) (lf 7453250305681208459296) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 1026932871938015256) (lf 47832447000599) (lf 47832447000599)) (node (lf 531458844581576726) (lf 15301640256) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14564360392) (lf 765688905285713932) (lf 14564360392) (lf 14564360392)) (node (lf 3309873) (lf 8781505953182282924068) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 1026906483659030556) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8634058127770183745620) (lf 15235342531) (lf 15235342531)) (node (lf 1876132) (lf 891794094777647124) (lf 1876132) (lf 1876132)) (node (lf 136348502523928) (lf 972870984980430890) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 13490069641) (lf 126453166161984) (lf 936859778536783940) (lf 13490069641)) (node (lf 828759099600830600) (lf 954862082821095476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478226456714) (lf 7453160220494521352200) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129789599792) (lf 891795196571336726) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 5436088337) (lf 16643981323) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 900822184887844922) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 909801896486141960) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7969849211738563002400) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 14630469656) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 8855392028460266979400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 8191075021639542636556) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342663) (lf 972878685722574886) (lf 3342663) (lf 3342663))) (node (node (lf 10805805200) (lf 9150666010240467468316) (lf 10805805200) (lf 10805805200)) (node (lf 98530627489893313900199942) (lf 1053962166686400598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 720657311219318804) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1035913685531148316) (lf 999895881279586352) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 909831590682116158) (lf 548869)) (node (lf 6644080675) (lf 819749694476828716) (lf 6644080675) (lf 6644080675)) (node (lf 113812943986883) (lf 1053967664244621398) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870067985174806694) (lf 828755799856988180) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 524299) (lf 114356189265988) (lf 352267)) (node (lf 101166882259080) (lf 9150539922645040398388) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921869) (lf 8781325793804024987656) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174948529) (lf 972859989864153110) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940557) (lf 954848888546885656) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 8855337977568157040698) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1071931485487398920) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 936836688792551456) (lf 3293455) (lf 3293455))) (node (node (lf 396334361072549908) (lf 1053968763756265496) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12416639157) (lf 13422477384) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 828753600296828940) (lf 6376054863) (lf 6376054863)) (node (lf 3293515) (lf 7305766428382346068006) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 918833289358835764) (lf 999907981276201030) (lf 1335431)) (node (lf 10773348923200854310916) (lf 954857684774584364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 131956025983066) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 936830093333495828) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 1053958870366240852) (lf 7969930299621600002122) (lf 112710479126669)) (node (lf 129205167055019) (lf 9150620987438333214772) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 7969714090555602108424) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 891803990382395418) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1080962874132037656) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 119859250413626) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 999873891047030792) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 8781623044573571514400) (lf 3244315) (lf 3244315))) (node (node (lf 17594132414476) (lf 8855247889082935050268) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564735) (lf 8855392030659290234956) (lf 1564735) (lf 1564735)) (node (lf 51682952740896) (lf 855785093665898508) (lf 51682952740896) (lf 51682952740896)) (node (lf 3285391) (lf 972868785957175334) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1080963975456096310) (lf 936853181466968126) (lf 4630618117)) (node (lf 125906229436549) (lf 126455380754476) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 9150666053121420951658) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 6493992586751244533782) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 1138774) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 12214337590) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 828755799051681800) (lf 16040714439) (lf 16040714439)) (node (lf 16712130777) (lf 118754235842586) (lf 16712130777) (lf 16712130777))) (node (node (lf 117110136348821) (lf 136347495432216) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 1080980466318344256) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426882073) (lf 8191020978444014092300) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309863) (lf 936849888569327652) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 8412616103305648078876) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 9150621000632472748108) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 6272568606372032331796) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 109960491499544) (lf 7305766430581369323562) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 1237127) (lf 12482723851) (lf 936853183077679166) (lf 1237127)) (node (lf 8486322024707295297670) (lf 12080119860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 828743704423596040) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 972878684648833046) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 15436144742) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 12214517814) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 999900281473581064) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178761) (lf 8781442900588476366880) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 1026937269984591896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505339063) (lf 16107044928) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 891789696731136012) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7010528451209908797478) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 8412697168098940895260) (lf 2214830097) (lf 2214830097)) (node (lf 55530505183301) (lf 125358553464916) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 6125039689778361270292) (lf 56631493189671) (lf 56631493189671)) (node (lf 810733698323546123) (lf 972878686393663536) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 548875) (lf 981879286095626284) (lf 104465953521726) (lf 548875)) (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1053968763756265558) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642343) (lf 101165002424340) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1663115) (lf 109960223178824) (lf 7674755370644922777670) (lf 1663115)) (node (lf 58827831894059) (lf 1080962874132316212) (lf 58827831894059) (lf 58827831894059)) (node (lf 43985633099788) (lf 74771354304520) (lf 43985633099788) (lf 43985633099788)) (node (lf 974899) (lf 101165807435802) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1116978477548142616) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 8855355991966666555450) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 8191246156226359771144) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7674737335355692335136) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 15704342552) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858475188) (lf 8855464086054305038408) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610177917086) (lf 828755799320117260) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244369) (lf 855775195645329446) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 1026919680415924276) (lf 972888582535184458) (lf 1597579)) (node (lf 12148056227) (lf 9150539918246993887276) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 126459138850916) (lf 48933703852101) (lf 48933703852101)) (node (lf 60480320978986) (lf 855766396733440022) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112711552835717) (lf 14227767307) (lf 8191327260602071187536) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 9150666023434607001652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 6493992579054663139336) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 108863999754266) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004497941) (lf 100061329932312) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 126456320278586) (lf 12550840499) (lf 12550840499)) (node (lf 65427317907527) (lf 5903624713299868942348) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178785) (lf 828753601907441700) (lf 3178785) (lf 3178785))) (node (node (lf 87971467526284) (lf 8412535038512355262492) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356211759) (lf 1026932871938097228) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 972878683977744396) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 7010555475006696325162) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 102263910039610) (lf 1071961172301348926) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 131952938975276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699792520) (lf 5460866824533992112136) (lf 114362699792520) (lf 114362699792520)) (node (lf 110620845065368920025317422) (lf 7010510428015306260502) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 1080983766665396314) (lf 1187975) (lf 1187975)) (node (lf 96768634470564) (lf 7822338321638029361206) (lf 96768634470564) (lf 96768634470564)) (node (lf 7583965263) (lf 828759097586614280) (lf 7583965263) (lf 7583965263)) (node (lf 2040049) (lf 8191093047033168429088) (lf 2040049) (lf 2040049))) (node (node (lf 954862087519248530) (lf 109956934729752) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101167217918116) (lf 131948912230464) (lf 101167217918116) (lf 101167217918116)) (node (lf 66526426865689) (lf 6051207673089068548108) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 1071957877390688292) (lf 3244331) (lf 3244331))) (node (node (lf 10805829783) (lf 9150503880653881835548) (lf 10805829783) (lf 10805829783)) (node (lf 4362469408) (lf 131955086458956) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442468) (lf 7969669061156398088212) (lf 57181383442468) (lf 57181383442468)) (node (lf 9328836632) (lf 855777394668585002) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 9739988966106397196292) (lf 112159514787904) (lf 8781623061066245931070) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 8855337974269622157364) (lf 12416589991) (lf 12416589991)) (node (lf 129207314784459) (lf 675614712641273864) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 7305766419586253045782) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 15704580202) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 9150611981338590085174) (lf 11879702699) (lf 11879702699)) (node (lf 8855378520966094717072) (lf 7305766411889671651336) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293449) (lf 936849888300892192) (lf 3293449) (lf 3293449))) (node (node (lf 819742003734659206) (lf 14227767320) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 8633995070778330677320) (lf 105015642841239) (lf 105015642841239)) (node (lf 51683154083866) (lf 6272613637970259607564) (lf 51683154083866) (lf 51683154083866)) (node (lf 3260741) (lf 7305703377987562766374) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 8634103132980131954716) (lf 4362346513) (lf 4362346513)) (node (lf 97926090784102505085681668) (lf 126458065109076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 7010483405318030360596) (lf 131407143526599) (lf 131407143526599)) (node (lf 837755301926486044) (lf 8781541988576371720240) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 114361557975108) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1026915279751872556) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 1117021358502264918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227529) (lf 999900282278887444) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42333143932933) (lf 13422878792) (lf 8191291226307494019142) (lf 42333143932933)) (node (lf 90068884532267570048622602) (lf 8634058110177997701172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362968260748) (lf 999873890375385096) (lf 114362968260748) (lf 114362968260748)) (node (lf 64877763379250) (lf 909815090625380378) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1204243) (lf 94563771711512) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8855392020763685584954) (lf 11879686289) (lf 11879686289)) (node (lf 48384216432660) (lf 8191264170624869285896) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162391) (lf 8781541979780278698016) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897477251082) (lf 774704902110019612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820293674) (lf 9150620998433449492552) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610177917086) (lf 7969759128750899150860) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178857) (lf 7969885243834116915238) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7158066364012550996100) (lf 12080701492) (lf 1071971072872398928) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 11543429164) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 131956697071716) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 7010483406417541988374) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046280383705464964) (lf 131948912230407) (lf 8781650092559614853200) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 12348882970) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 1116994970222805016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 1117002666804314176) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 7305676355290286866468) (lf 3178789) (lf 3178789))) (node (node (lf 87971467526284) (lf 102265050841116) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911309487) (lf 13690912844) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 7453340366678639755276) (lf 15772459235) (lf 15772459235)) (node (lf 85771235328024) (lf 8781442906086034505770) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 11074183301) (lf 954865384912748602) (lf 891817186803892286) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 9150404814656219037748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 6051162634893771505672) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 828759098526138390) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302667) (lf 14630871130) (lf 1302667) (lf 1302667)) (node (lf 96768634421388) (lf 8486457137089800208438) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965257) (lf 7969786148149640167432) (lf 7583965257) (lf 7583965257)) (node (lf 3195139) (lf 747685506053357600) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1117002666804314136) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 14630469696) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 675616916899020812) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211569) (lf 7969849213937586257956) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 8855392004271011168284) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1117009263874195540) (lf 5033746499) (lf 5033746499)) (node (lf 15369781412) (lf 101165002080276) (lf 15369781412) (lf 15369781412)) (node (lf 126453166161944) (lf 8781541985277836836906) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 9740205143287027277830) (lf 119856096297024) (lf 936857579513495620) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 8855355988668131672116) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 828744803935240200) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454063665) (lf 855766399552307222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473609) (lf 16107266160) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 128655075131446) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8191210127429340741640) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 1071957877122252832) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 136347495612440) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 954873077937373256) (lf 135802505322647) (lf 135802505322647)) (node (lf 14899962066) (lf 7305631306099873546252) (lf 14899962066) (lf 14899962066)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975))) (node (node (lf 10805821596) (lf 126454307012636) (lf 10805821596) (lf 10805821596)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7674566191972782178324) (lf 135805726941351) (lf 135805726941351)) (node (lf 85771235803164) (lf 8191327243009885143088) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1335429) (lf 837768496066019380) (lf 130854232637508) (lf 1335429)) (node (lf 1351717) (lf 9150485875051465343020) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9150612001129799385178) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 7674737328758622568468) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017446539126980612) (lf 13690830859) (lf 972886378143219782) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 8634103146174271488052) (lf 102815948431523) (lf 102815948431523)) (node (lf 13960323212) (lf 7010483398720960593928) (lf 13960323212) (lf 13960323212)) (node (lf 1859795) (lf 792723697592205338) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 900818886352863256) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1026922976333447226) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708308) (lf 936823496263729160) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293463) (lf 936836690403262496) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 7527082315773431414812) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752216242) (lf 131954818023496) (lf 12752216242) (lf 12752216242)) (node (lf 5973352481) (lf 7010555458514021908492) (lf 5973352481) (lf 5973352481)) (node (lf 3342697) (lf 7969930279830390702118) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 954863185889493046) (lf 122058139566174) (lf 2483101701)) (node (lf 15369281669) (lf 9150611975841031946284) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 128658296356966) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139946) (lf 7969714098252183502870) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385041) (lf 136348770959446) (lf 1071978764487688286) (lf 385041)) (node (lf 26391299309604) (lf 1026920777310011446) (lf 26391299309604) (lf 26391299309604)) (node (lf 13893198023) (lf 7969741112153366380552) (lf 13893198023) (lf 13893198023)) (node (lf 66528373178456) (lf 6979878938) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117108525670547) (lf 125351036977176) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 13690830912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973401673) (lf 7305577262904345001996) (lf 5973401673) (lf 5973401673)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 1080949679992602652) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192414) (lf 9150611993433217990732) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007363) (lf 972854491232108556) (lf 15504007363) (lf 15504007363)) (node (lf 100064886702104) (lf 999900283755282474) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 188423) (lf 1035930178205564986) (lf 8191264200311683235902) (lf 188423)) (node (lf 15503581351) (lf 102266661453876) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 7969624018563054534664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 101165136642070) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 15301959780) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 116560447045686) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 891813890416492552) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293443) (lf 828759099197227040) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 1080976068271767576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 15435874368) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644776148) (lf 792710503452590092) (lf 16644776148) (lf 16644776148)) (node (lf 3326257) (lf 972867685371641892) (lf 3326257) (lf 3326257))) (node (node (lf 4362346527) (lf 1053928081825906716) (lf 4362346527) (lf 4362346527)) (node (lf 14161633475) (lf 119860995244116) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 909808493555564564) (lf 1892455) (lf 1892455)) (node (lf 136348770959384) (lf 855785096081817648) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 900799099506311300) (lf 128652189450304) (lf 972888576092618820) (lf 900799099506311300)) (node (lf 101166882275492) (lf 8412670159695316156468) (lf 101166882275492) (lf 101166882275492)) (node (lf 8634058123378647646346) (lf 7674521149379438624776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129386946608) (lf 8781541974282720559126) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 5436219409) (lf 16644137080) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1116994970222854202) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 936823494653018120) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 8191210140623480274976) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 1035953265466703896) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 9150539933640156676168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 828752500785184780) (lf 1826911) (lf 1826911)) (node (lf 3162443) (lf 999900283486847014) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1080983764853276758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 8781370836397368541204) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1053928084040663068) (lf 8781650074967428808752) (lf 1053928084040663068) (lf 1053928084040663068)))))))
set_option maxRecDepth 524288 in
private def p39109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ba03fc06500fd02d604580b48167022c05940b9811602e20b4c06702d1104e0358412882b01ac20a50ff87b243fa863c069218d483e0d6920ea4370c048cb474b8e960a5290cc6b10d2d485e0e7915580ce455290ac085023606740c952138b8600da908c11f02d7019c0b5416d80ce05b2907c10303e5059e03381cf02cd37d66fa819f033a35026facd79034237d2906c2df01f60f1c185516f80ce073c0b6474da2de1d328d0c1c500c20d6c8d0520b833607da3b1c58b0ec60ed2904c1ad03ed105e0358416a40f110c279520583a61652901d10d0b2946960e981fb01aa16523b2c7950ec91d1e8d287469cc73de41ad8e628f131d9c3c4514589c61252391c7af0e45444e8a2828b2225480604180f1057a011404d46df802e1b7c3a351ff823205c40af51fd864a1a5a8fdc1cf01d146468c88298a2830bec33640cb819619d48a0456b8ad61a5a128c06104a11c1638280caa3f301841ad9168a3ef044c25c80e8a3eb13f486c51f3822647c625d80e8a3df1ddc04f51ed862a03a2388c7a70e2147ae33a84daa3d30f1c0f851e78ee61b9a8f2c7250ee9470e1eb91c2a2d345a406551e385c645128f0c11323b9477e3ba87818f621e028eec08d05de03a223ec08f08f91bfe02e80cb0dfe1ebc3738073000a451a18dc31b01d1476e08781f4a2d7032c8b58160a3b30dcc1e24481811e12028ebc06905e203a28e9c1c5010a474a8eac35b22a5474e08e835b230d474601d809ea39f03dc25591c0a397128c02e83d72395473602e91cb884e0ffa8e4c78b09b51c2638480caa38f032c37f87af0dce01ca8e2c05d02ee05828e1c62908c5470621686db80ba1b6a8dfc6ff019545068a0830ea37b0f1c2b48b568a5714ac34b5147a28e09423b1c763019546ee0ae8b22a1f7015c87d51b780ba46da8dcc6eb0eb101de02e8076a36f00fc03751b582ee03d416e9152a36701748af51b180ba010421c8070a35f0f1c187515380ba45cc3ca8747049e00440029152a2e70174377871f22e545a68b482548ec71c143d38762a35b1c6c3935157802e032c8ab86d68ea71e543a951ab823e469a8d4c0e709e5469e03381d702d11db63d6876c8efb1d9c3be51a58f2a1caa3bbc77701951c0638080caa2b30e4c06591590325468e37586f6a34304740af429387260a4a8cfc4fd0b0215ba8cec2f30781466e0438292a3331e4c3b386fc8df71d4c3ca86fa8dbf1e5436f47078e0e032a888c32506891d2e3a591110615458e08191628e1b1c343d886e8a32f12f407451958992164a372c1010dc90efe06880d7077d464e1928342a323032c8ab874ca31f1ebc3a5518d841217a412b47438f5a1d0a8c5c7330dd71eb43755189833a07c28c3c05f019645ac0b15185822207ea8c1c74d22de0c328c0c04f22111bd63d886f4a287450c186517f8f621d328b4d1690e8545e60309178a2cb06ec0cf80cb013a1dde37f87af0de51cfe07882bd06191b96045804d01651b863be80cb0dca1c2236ac73f0e8e1b5437086e70ef64592381c70301951b6e06586ff0e061b5436d86e70eee45968b28072a2fb1eb43bb517b8e8e1e543bd517984120942596c28b165945de1eb8531080945d6074802b02d145ce037800302bd45c637a916f8f621d5a8b6c08f096e03a28b3d16701951c6e3d6871aa2d71c6c8b4c7ad0e05459e382910502bd1d76370875ca2cb001c1ff5163811606b41df47178f5e1c5a8b0c05f007e03d40bb915f80de44fe065913f0dcd1ca63d38728a227444c185514fa29e1cfa8aec1c302bd456e3d7873e8e4b1ec439247738f5e1dca8acc72522af1ec43805155823e059a38ec71d0f4e1d128a9c15f00de454638b914f8f5e1b9a8a6c7b10e1943f604790fca2971b843a351498b5e18b28a3c74701961b8438351458412093a8a1c0cb22831d5489fc7af0dfd0efe02980b2877b0efc07183bca27b03941e04e7f9cfe39442f18e7ca277029c24f513986060f2289bc32d06a144d60ec83c12267039c2ca5131842600da897c1ed079544b60f483ca86bb05741ae512b873e0e8419d82aca2531a94893c0310066171a892c21b05f60ab229ac6b30a86057429a512385f20aaa890c2f7055913d6237849489d713ac06a84f49fdb13e42884dbf9b7e0af47f642118422083c1d1511f873e0e8c046820f05f20ab2878c4c521e144761a581210295438e1ec90e2a237023c25f83d90901446608f814aa22f445c68d84251a19445e8858d1f0852342a88ac30d22271cfc888c7af0ea9443e06880d50b1d443606a80e503e9442e21d84231a21103e035840ea2130194084807ea20f1de4882c7a70e39440e197834ea203036c07080368427084410986a4a1ff01ac25f840ea1fb130424050fb869a052a87cc0650222112403f50f7899203a287ac1230a1143ce25d90f183a6163a877c6b50d9943b608481cf03e907f608f814c83ef07f406881f6a1d712ec27950e981c607e2873c10f063d439617a866aa1c7023c25f8478a1c308f42ee459183a607ca2c6c59101ca163286fc0650972111420850dd8972111420750db8aaa1b0a86cc45b0ad9435e10a82aaa1ab17e486350d38d56151c36150d18d5a1b0a867c5010a0600da866c6c30d1e0d0a865c3090cfd432619483a9072d431e10a82f704cd43162c090c389fa15b2860c309057d) (ReplayFast.packedGroup 6 0x4d4616d8203056e0a529a7c4b30bc20ffa9a6c487057a027c8b8d17106194d2e33a830ea66b12fc99a5349820a02da9a3c0b1036d4d1627c85390a254d0e2d68696a68316b42e74155846a0d3a0a7c155003a053a99fd31f0a354cf617c83c2a67713fc28d5339899219aa99bc10709e14cd61ec8410a66702c416b53318d261742997c2cb0bb94cb608380b6a6571a842ed532989fe1472993c32f07454c9627f85208583020c04382c0a60f02c49835323816206d2990c54b0d854c7e34f85d4a63b0a8c1d1531b8afe15da98cc53b0a254c5e2378574a62b1a541cc531385f20f02988c5130d1a1b0a987c1ed0b514c360a28520a61716ec2dc8036a6131aac2a086c2a60f06dc24f81dd099616a2982c4ff0ae90c6e189831aa6071aac36153018a6e1b0a97fc14706a50b0618482c0a5fb04d40d452fb847a0d3a97cc2a30c7d4bde2db85d6a5eb0a8c1ce52f3864a0e62978c20f05594bbe35386c2891f135424752ed810a020c0d3c1e9034d4bae2d78632a5d313ec2b84ebb80c21dec8be914b0e0600341284e31811212bc3d043b587260ed2717ce2f03864ba2717ce311c5e072c75d4e31839207140e68e30a5d3071c0e28e74a5cf1bd43ba4da181f203b407b8da0a5cb0f5c21692e387fe4b868f38072a5bf074c08891f0a5bb017c2989177220e058a96dc1a301350ece16f83c707654b6602080f725af10e403952d58b7a18f2969c2df078e1c1c3b283b2a5a3010421083ff259f479c03852cd809a02d2965c2f50d0a12f433352c981aa034c92792c78b7a19a2962c6710bc2193a109c6a5042600dc2dc8248a58707241ad815ea58303cc023848b013d460e15b820323054afe293816286c3110c0b5836124b94af60ea8168a57707642ca52138b8a484a854c4bb0b2942462b3858ca11f424425384b1211d424685484a521214ae601981210246105c2f7c5ef0bea1a9295bc5670b2d4ace10482e307260a643a7874325654ad608781faa5670d6c8f152b181c607ea957c417089d4ab6179831e86c30d841b592ab87ba0f6c3525159810e0b948ac5191810e0b941c99190a343453c128500786b6468438e824e9cc7398c80352a989721042953c4fb0ad94a9610091b7229e093a8bdd17b04a54a8e196834ea543111c03f529f86ae05b294ec03b0866122c03891a3a346027294dc1d702dd4a6617a8683063d4a5e2db85d4a52b1a1418f51fb80ce47ea949c10f243d4a462d685d0a51f0b9c381528d8ace0662945c39305ca1c8c8c7928900220a62944c393038a064a943c3c1250b0f0c941c33507454a0617981d923e549fe0ec90f6a4fb05340aa8121069d49ee335866924f316f4321527787a60ff293ac65901d1486e0ea8067243549ce0b48033081d49c61bb836f0d4949be2628416a4db0b742f186730c9d43de18090f6a4d7131420a52698b6e190a8bdd17b0805499e38786f6a4cb07548ff5263898a103a930c7230329497e245809ca4bb12e420746dd82c2441436e525b8af6165a92cc325072d495e06980d10781445616e85e30ce6445412852558a62058a8e4c7a12391494e09e822f006d49462878138a3df0ad48f7524f860219aa926c1d92445492e32185b70b8a0922924c1d502d9491e2ef8416a48b0e440c9524384260922920c6eb00e548fe2f2923d87a60ffa91dc4b9082d48e60ea9154a46f0c0491ac4c701d1460e16d9183052948ce18083c0a4631d0c3c7522f806204941a88248a45b0e9c1e5522b87220eea914c19b0dc91d2e04382b704061d2a913c1c70f414896037915122b9488e18083c2a4430c8c1a1521f83a207ea90ec11109d947fe08f8168a3ef05dc8ae51ef833602ca8e9c4190ac50e0e08181fa86f70dec34e8382a3a309548e7d17b07fd47360e781faa2270184889474b85b61d2a8e2c08323dd451e0309146a2d301848b4516581de45928e1c089239d1b5603186d4a2c306f48b04293810e0a4a8d7c2df235d46fe04491c2a36b0ba48e9518d80c646328bbc4ad22ed442e0de91fe8f6301ac8fb47af837a47123d6c1bd23691eae25291cc8f53020c8e847a7887a442a039c05d00e501be02e806e80eb017403a407180ba01c20c9c0850325093e030824e813f020c04f40a18106028214ac087052906560428194833302140cc440180c610021ffc06307fd026e041809a88bf022422f43fd80c60ff2202c0630809100e0318402832f02140cb425380c2094a12bc06104ad0956030825482c7017c0b1416180be05820afc05f02bd1176044845c88c30224230409d8106027214cc0870531118e0448462852f021c14b46d98f5a1b623cdc7ad0f351cee3d6873a8e1f1eb438747a18f5e46fa369c7af0da51e7e3d787a08eff1ebc3bf47678ece1eaa3cec7670f3d1e4e3b387928ee31d9c3b847958f2a1ea23b5c7950f391cd63d387348daf1ec436b47398f621daa371c7b10e71005e37180168dbb1b7400b46d98db2005a36bc6d7002d1b4e3698016a3c701848f1515d823a017c8ae521583764852892c08d224944860469120a2470234891511d80ae447286ec06b21b911e604784788177022c05d40b7811602da86ac06921a911ee047847a88ff023c23f426780d2099a159c08d05650aae04682aa855b023415642af811a0aba86bc08d21ad0ac604682b0882301ac208416f80ce)) (q (ReplayFast.packedGroup 6 0x7b40fd8e40a8df330443980dd019e07ec3e681ed02f63c8a45accc128da019c03580692072409c7348f7f0a521b3435a88b50bca40faa36c0e101ba165285fc0dd019e019c85f946d02f6060c0fd8e34a8db42fc06e80cf00ce399c0bb81fb1de142fe06e80cf03f642fc033806528d333940bc8c769983038406e8595198151967d0946518ce019c032946782e231daa32c0671f4242fe0328c9c9f433e840bb817d1b913e866f681731c6931fe63f817118d133063658cc101c2033c8198e538d9e13ca6e8c1771de533063f080e101ba033c2ac85951f4233040fd90be998303740708595004a00646e88151071233026e8c06700ca3744641817118d93746033946702fa3742660c0dd01c2165466080df00ce009400c83c310765194a33817d1ca63742a32c06700ca320c1ad8cf6a17f019c0328ca928ce39027d0d0bf0fc203740708595198201ac034806528c65194a348fa1212e1a14142546b99ce39a40b98e16a8d30374070859500ce51a285fc7e101ba03842ca8067217e1b2ca31946528d3210c9fb88b4a8cf03740678025003205cc0bb81fb1bf6394e1c6815099830374067806900ce01946608e5302ee07ec76a50bf81c2037c03580690bbe19ac7d4d0971f523e642f08faaa12f425c85185e32149425e2f285e9217d3e860358069216a425c2f28fa0a8cb038406f806b00d21ad430186050d9e4b1aa31c0df01ba01a4033837b0d6e0e0419a83c0907707b441d486b8f8a07b4435546182ee05f46e6545f80d6019c0328e6119be05dc776424384865176995834ea8b701a4033832d07015166035806928af16d430154558d5e4d0aa29c133268951463768779084e0ff40038070a89f18e431d85fc876706fc1d9544d85ba451a36ac6d504a1512e34f86a3043951261599447866a0e7aa22c3d3083a0ff2a21c20128830bac1285241a4821e3aa1fc04d020201faa1ec021005200bc01a90cf0a3d50ee3b68782a87344042085437898e1042a1ac0e501aa07ea8ecc2fd23b14dae06a80d30cd91be61c982b90df2064c001801126d51be639587290ea61be41498005013550ce2b48198a6d70b6c9b55431838604740b1542f87c21a92a16c2e304ad50ae093816ea85307240b15427898618d41f0847aa84b5094a13890902662742a13c12f026a259aa12c923134204c453f517580ce45d2a11c0990355508635486bea477114491d8454a83f156428d541d8d260d1aa0dc3e9283316bc2e6541787ce18642e6541583a24d82a09c6910a1a1742a08c46f0939503e2da85d4a81b0ccc0a08352a81719242d9862ca81302c41695279811e023493c5407996e3dd42108f76a80b022c046824305a9500e11a8354a34346840395401811e023434c8642a7ff04c49e753fd8d6216cc34b4d8f857a363a9fdc08f0af14fe62c088d6a7ef057473453f589aa16829f9c54f0fb14fc622d90c4a7df08f42eb4dd79bda375c0cf8d38a7db04cc1a253eb82564f529f4c08b011a0b4a9f3c6ad0d8122ce86988b2a7cb08e416853e386464f729f0c32306894f7e04581b4a7bb04bc1a253db895e194c3ca8706a7b3088c8c94f3f9b7a0aec7ad4d9f85760adc6cf4d819b020ae479f53d78b5e173a6eac28b1abf02346ea8d5f033e06846f44d5f9baa022c0468d35033a35ba6adc08b011a063c04c8d5b1abe0adc6ae53d58a964c429e9c5811d094f4604793c49b8b37149e887bb026a1f2a9e8c131025e20a26e2c7b70fd204cc3fa4dc39b8634ac0cf8dc486bb1acc1ae53cf89f214f428953cd836a04ac1a253cb8b5e0a2c9e4c45b0c653a7e27d854d0266144a74ec08b0365356e045808d1ab63a7415c8e9ea78f087c8c953c589fe15ea9e1c27505a54f0614583989bab022c0468d5d1d1a068c6ea53bf909a0ea444452e589564b929dec23505a94ebe0458d639ac63a469d78def034235ca6b1cd631d214eee0458e8f1ac2068c6eb53b989e6126a9dbc32906894ed601580d702dd4ece2a590d0a76313ec2894d639bb2068c6b153af833a067c69d53ad834235ea9d5c6e107f94ea68d893a7a2a2057a9d2c68b0d2214ca9d1c28b072d086610c821b0d494e862ca80d109e1477e25583d7080a477c231539f822613c29cec06104021b4a9cdc11d22d54e6604484ad0f414e5e17481cd0e054e5607880fb18a94e4e029938e9b6f12142458db6a7234e442cc859f1e154e46844859d1e113c669c890ad0b3a3c629c8c5990b3e3c6a9c7c105059202da9c6c10f271707440745389821e4e1e0e980e8a70b131c20a538385de0b1c9c0c20f05554dfe028807e972b186430a8b94971f183c309860b171d4df62d785d0a6f74d841d15379890e121469e537786120f22967d2cf07f94dd66a2817b1a554dce08881031a854dc6252842725c2100a8c1c62923054dbe2b4845ca6d70ae49b5536d80ae05429b5c09b0df6466a9b4c5f904cd4d9e314845ea6cb1ca437c809ca6c7070c08e8192a69b01149a6400b895e18a417380f3090e0274379918f0efe117c230800b002a38c40c88298a4a301249285361811a0be4074535f8c7e446a9aec0f700dd1c3621b850f0e1a01c29adc119023a34b2386c70d02714d6636b86e8a2d7017c8b551ad8386064c8d68160a6af080c15d919aa6ab16fc35c86a4a6a7035406986688e9b0b6c185874d2335) (q (ReplayFast.packedGroup 6 0x73c0b451d983aa47629cac0f7272953863049340a6d30bfc9b4510b80be442a3d4c0ed0f51449631b9124a1af0bdc86b54dfa996535c05b54dd80aa0922a6dc47d08f60f7c2bb54d984f61a22a6bc01f0042535615680e708f5534e2f486d4a9a31a442b854cf8aee533635183a2a997034c06a82ad006a11eaa64c4c905f603a2a63c5b30c65531611182c2a9870cd41be54c18c2a1b1209dc50f027520ee41d8252a97f1a8430154bd82ee39f2a5dc6a3070152e6197839ea96f041c05c54b5856e4832a16c4c305f618e433346d590761b529d6c20928593a661f5937c9ad735ac9d68e98a9671f7c3e5853b0f9d52c635786ab188952be4c0895f07d625aa5e1d3410b9e16bc5e154ad8c2e184430d8c2ca9570414166831ea8eb109c65d5117973219245cd46058c0a445a5e3c3a3058e447a3d3c6051a3e1e9c6914605a8ea18125cbcbed07d62f1a5c7c6090c2e18545cb4b8d97222e3c5c650f780ca040487b54a9889250faa53c20105d2093a966c1012599529602781fca9470a8416a54a189fe15daa4fc5c1006d52761ea848508b9526e1d183c4a2430854890520f839e483aa4cc04b0862172c1f854978b8611b431e535d807a4d72a4ac1d50785199610682668cc7198c0738664a8830a8c167539b8d521b02971c3230d2d428e2f494409d2b13ec2884d6b834606746b54d078396334e29881609987072c0af4cbd86120f3a65dd0a3086610e484c4c7b8a16157245ac1a301de027243dc043034204e23eac70f0e4d1ef602180ef0f791ed634f85208b4f4c7c290405b8832038406785a7116a3a54279805b00ca01ac9718ca31a2201a465e86811a26178c035806910f5016e20c80e1019e13cc034806700ca12c402d8cbb18f6341497181cb0a6232843da8cd30d0a4e6c68347b58bca0b7407d8ebb080a003c00a944c80b7106425880e1019e13cc034806700ca0f4c20f8c850a624b8c0e58cab19861a04035806900ca1804683805b05d617a43ea87b5080a45f40f587029d2b22d474a54939942329420d8ca29d2b01ac03294931d2a33eaa49cd291a0a106c68f4e959a1610c46884d29884a34a245ac419116a01ac74a86cb0ac552461ad87aca91f1b9c037548d857a027a851d0a320ed522e1ab9168a9130804127548785164322a42c5811185520e3678564a8ff51fc66f8437202551fe215841d19b922d6a3f88b4a90303dc16e87a122d61b9c001806ea8ff51ec0358c54916b106445a806b00ca4b42a3ec429086a33ea62acc5520f2110483d4c55886e3152a3dc421085a10ac84554798412451aa3bc223069151d6215842d084e42c28bcc2e322f11d5e3718756a8e3344420e8d04a5a33434680841f1a45428e21f907a9a4b3c142138f0698ab10e484f48e38d1e0d12302c605087a10fc84f4605a12a110484c45a7a5a2056c471841900d601942d385631a19169e0ad90a311c631542d38d25273651c42f48604a737191c03580690bc221ee30087d503da21ea692c41901c2033c0328d2509e64e6a692c41902b6158c6924d29883e33fa683cd29083e341a692c0651a361a04692547180d2019466146058c8e056c03580690c021812a36c5b50bad4e6e67f841f1a3d459604291649cfb0ba48ea48e391c6019c73e84211cf24b8c9cd8f0c9cfb01ac0338e7d25c63c549cdc1770fc1238e20c815b088210b42b180e101ba01ac2ca909c8c0b1b1447146018c0a1a6430052e381ba033c0fd52d182b6428a933ce5f02ee3baa74ace95087210848144e95a02610b480e4d778d0e0a123dec1a30f7931966328e95034235da632c1a3033a359a62acc65087e10f462a841902b601ac2b1909e8a671a543478532a3a711bc31e4c6582b63194851c5510a7e22f2632c06b18aa0194686841918c93226058849e98cb056c2b14c638402513262ac15b00ca1094213842323a6348a629c3d708b9223e0e1939a90e721cc6328c4f033e318a439c87318aa068464448738346067462947bd813a499c09c415b82b61f843de8177111e21ae29b85a28f7b428c06e80cf03f61ef4265806b00ca21cc227886a90e7038406e80670b2a390241dc015000a4b8a0adc0dd01c2019c032815b0b2a320a0adc7e102b60574439946d28e1056e06e80cf03f60384032815b0b2a32a20add0a301ba033c3f081fb111e009400c886b1076156496881510716056a851c0dd0f7a03842ca90a2a7fb0c8c9fe5473808201c4a37c3f128cb1ce437450bf8b5a17320adc06700ca51920acc15b02b2455a851c06b00ca42fc851843f1a1d42fe21384251a4d223ea3987bd111e51b403580651a42109c84e488f8f7a132ca37947301ba033c03387c5217e0e2c0fd886b107a38fc0ae888ea8e71ef426588b528df01ac0328452a5a31adc1c4945a9f330f4c96847bda8da1ef2660ce4b196605dc76648b5916a150c2a9888e916b1f1429f87cc8f7b33040348f991f4a019c742946f28e622d406f80dd019e07ec791817707161ef41ad83c320d53e66660946f1f3251cc033806b1cf610ac06e80cf03f63904435806b00ca11427ccd46f0a523304a39817b116a0e2c03580dd00d23e6406f87bd06b60f0c82a547380d6019c0328d21190614a4687546fa8de21cc3e6947181ba033c03281ed03f632a2963c603258e1812a37c87328de1f3406e80cf00ce) (ReplayFast.packedGroup 6 0xe644f589fb05122a5c59849ebaa4a23bc4f58398952f063c97949eb964a27ac5ee813522212a56a68863287335494477839914bb268415980e714b712044d7c3e10ba9268610d951e87330a2422b8a7f135e4bac1cc8a5b152a063c4d049af94ba2a5c4d2818f25d123be4d7950f0512115c4778bf717e6503ca9e48efaa265494571950f0512115ca8b88eeaa27115c4d7950f155a2ac4a079512aa77044427955378b02168aa87cae32a4a0a2422b950eaa4f130c334550faa52549ca85950f2a5b4bac4fa550f826a543c98c552791de2fca6fdd2eb0c6627cc345932095c737ec25b950d15c554768628c1aaa1316d45ed4ae38512115c24f80912a12549c571950aaa132ab45f98b6313f604d4a7ec1e9035553de2d686090b9943d68628c189bf754944d7911b0512115c240939107c237ec2ea8bdb2a7537ee55689fb17e654d460c4deb850a0b1c1414bdb8d6a17f25a2c135026624424efc54d29ed26be4ef89ae951b43145ec49e7a1ea1a924efc4c309be1e9e18c86888c0b18143d349dd985231145d08c1d07f2160484e49d59536431454948ef984a13ec47749af8632549424083e10baa549436789d5059626bc22b828903ba127c26584e313ba4bac5ed95090b5127765f994f90b5126be16584810d9e00a414d808f08ae5474074849f09c627744ef89e708ae0a249758481006600840a98be708ae0a24975808f0536120401480e92a122a341d383b9225a26ba546c29f05365124a7e49e785122d141449509151a0ee44f34a8d853e0a6c144944913cd277e4ef83b92a61277e14f829b289254c24eec4572a912756a92828908ae0b5c04889d503ba2a344ef92eb13ba2f6e5ed90c52a6d277e5f98dfb13bd2a36a9f8a8c93ab115ca92911b090200a41ef83e1006600840a986cf05ae124c047829b015203a40dc8289090655141d3839b077255244ea954325d62f9c33786a51bd6431c2fb868893ab2d8ca96912d13a9552655682892a7d551e0f485a2aa8b0a7c14d8289289254a4a98954325d62f9ca7ec38f29f9550e5a28f0713cf4bac55f90d116b527769758dfb13ce43144ee4dfb826a06aa4efc9eb218a277a546ca97218a2a326f5cf071bd626be4d789f29bd704d40f48dfb1be637c46f58de71bee129c031841b05ba550607f91c8a9fb53f44fa4b45aa822d125c1c4f9170555069758b40aa7f4bac54a90c5151554be9758b5d2a5e069c4e8552fa5fa4ba44f3552b851254a2a92d525011e11ac058952f036a15dc283953f05ae083c02b952aaa7f0bbc159801f02a154be058846708d6023c14f9323036615dc09186a3073e54bc00cc01902a154be01b938d00ae0b5aa92c5770d3e141c473952f17e611ac144808f08ae5494a85553d8c6254e63248beeaa6f4bac5e9552f91ce53fc2bb85070d3e1a6c27b846708d6023c22b95372a7254bc9c89525051217fca9dd2eb186e30bc3248630aa5f11ac04795250512115c97586cf2a5e30e45c189f4aa5f2774a978c0aaa7311ac144808f08ae5494a935537aa6e2ab2a92d5252a3e54aa477c9fb026a23baa9bcc1913f654d609a9344aa570acc06f8036a7ab04d49ea551f841e175a473c5770a0e1a8c34f869b09ee0e7c473952aa6f714ec9815319a5d630e25c1c135263123be60c93191895239e14f84670512547c9c8846b011e115c4738bf32a165494456803691cf119c235808f08ae23bc5719525006e01a403586070c6616cc4734ae3a5d62b8c9a2813513e92b8e9758c0c91df23bc01b80af13f604d457183b926f654cc28985490a722e0aa99c4e5093d2b8e9a293e115c526be86889aeaa4704d49f0551f8d9e119c047846b2a3e115ca91803726f654941dc953125d62f9c9d9cc3927662bc2a98d52d17e554be2a581350a2554b662593b315ed548e02d806b00ca548c44b552b8aee0a7c283869f051211ac0478457106e00dca929529955a549e9758aa4aa4b09142ed552389c6113aa90c6910a21547e054951d89ce127aa8dc21f0691546609a8344aa2f17542d58632aa2b04d41a45513a8162aa2a88d50b17e5543e2a59505aa0a144a412c05b1049543611c85dcaa174bac5f355098a92152c9758b90aa0f08e42eb55058d2218caa81c1e5127d223602d888caa03135c2d454ff842a0bdc15954fd826a07a46f654fb88861802a7cc5490a9614e45c254f78a9214e44a754f5826a145aa79c54112c953c618b82d694ff29fc9758a82a9df144ca76c6950689539e16f80ff22854e4617d86689e0f14dc78385990b3e4e442878dfa9e0f539c842859b1e0d0e6631986930b5e0e6452d54eba1a22962a74c5490a9629c2a73c50f29cb38942cd8df6a91b152c2a68928a8a307a42d446f985be1be2929c23b24a545660e29158a32307148c8522f823e48ba09dc04902754e6e305939a9b3f03e4a284d819b3e36029a5c0ff26954e5e0309396a74312ec9d0537181f24dc296ec1cb25b90ed617283b4a58b12cc962500785d2401a95cc4c7257151d62659474a1ef022c87b487b823621eaa3dc045291934a62168d2898ab51ec62a5433838e50ca95fc1cb257d2e563058b94a4bf03cc92f538d85e64e328d6c11d23594b6e02192daa53b03cc94e429385ca0a4a8d7c0fb235d46fe25591bea31b0b9c8c6517780c645daa4ec4a3293922d602188b4a9c7)))) (q (q (ReplayFast.packedGroup 6 0x1774350911e9bf70cd45ffc6b907011a562da868d8d7237ea318c6312a2618c434a868c953b04cc482469588ae4c82346c6cf187118c634a863108ce1fb4a1795110d1a533c2bb86a30a960e7c17c82ad003e009c5ff9415153a06c25ffc0a717fd1a563f6942f0d2a4f54a6b950504465452a82c6cf1491535e3678c308d2b50bca6b8457264204d4367934518151a3e1a483450d2a1a3c28a85cb0d81535e9ea942fa85e2ab2a6ac1dd079d47b618e91eca98f152ca75541b8c32506aa17c457154a4c869758289299d4c461118a08a5e7015405d50f586061a225d2c6a9264129fe111922094eb143c9be4a0187be50ba4e8d46d11df180413486888c63533c3f68a7525e623bc3188bf30512115c97594df011e27445a094db0366039c0ee83cb074e44aa318c8ef0fda29d4979828914fe280489082892a4a115c3184a7f88ae1fb41448a7525e623bc53f4a01945a2e94a6a8be28c634baca63863117c2191c30049a594962bdc11190f491df1fb453a92f329be4484144952508ae1b3c47789a5140227e45e58c31036a0fac2bb812b09ee1452500d2eb0c6618c42d585b30c8e280461649a591de1fb453a92f329be448414489a50d1a4fac0da4a9d82564c42346c54b0d192696a928457153a26940da85770a962f7609584f70a252a76318863325d6191c2d58a9d1403181c4fdc69b0aed23be3f688ef0d9e29d497982892a4a115c50089fb14922f2ca6a8c3093f70a24890845725d654942bb869b0d3e0f7c4fd950508f6130c3034a0197ba280497586310c662a7432385ab17b553561118a9f81320b0a477c7ed14ea4bcc9ea88ee94eb00c401994d49403280454f8a7507d6124604c8490a5e7535c4d7847b134244024f9c05501691fb636787ec93df0c8caa847ed8fda4bcc4f989db13e627bc5448b4b07460c841a1821f059e0c0cab2c1e9079d558618c82ceaa630c0c16754218c1650826fdc2610c0527ce4f789f311cf0c644734aa3826a53b24f9c7ed25e627cc5518c311bf62aaa551c54b15461a344d24aa3a7aa2ab24f9c9ef0fda4bcc22b9531154627ccab089ce95472a8c5ad956116792a8e0f48aa3026a06ac04883a105a60e9cab24aa3954629e4ab0c3eb092255849be556586060f32a98c54b0fda4bcca9893d50d1b1b0c34686c5219a14442e589f4aac71aac5a95561843e024416a55318a9629ec552952b152527be3f6953113dd554610f8342aa6354c416385d70d3e15daa98c57707be11ec25b9544aa3f0a1c6ffd2cd05ad37966f28dff033e352aa88c5070aed2a7654f94c7153953b6a76851493df0a2422b95110d9e27baa82d505298e14e460355058a7230124fdc1352a0927be47782890fda4bcc22b89ef25d627ec2a58dfb93f22f2c60b813507d613e428a49fba5d627ec09a931117960fac28b49ef91de1fb4979845713de37ec2a5951e93df30c46038b8313dd37ee1448dfb2a6254d46055531826a4c42a97c1e909a216a2a95c4f907d61442a92c3d9097e11ea9d9c6a3073d4bf625b9550a5e715dca67850707be0a7c23d80d501ca44040558a5c8fcf1f9c189c7ed0626039424083e12a0d239e11c82ce8fcf1fb422b87e711cd3c1e19189d589fa1a5a473ca8d17bd1f9e1cc83131e0e1fb407284810fce00cc010815308ae27544734f0783a20e824eac6cf13aa3c1c1d18321276616bc97984fb218a1a5caad8c1ca5e72bb48688c2894b72d5c8628b5291cf0e6447389d5866a0ee41ce48e78d9e54c242ac45713a90c4e1cc83a107460cd43f3922307860c4c3444821969644b44ed47ed8732533a3f3c4930d0e0b4a1ccd52514b60e644738289010a1f9c3f6882125e621523f6c08525e61fb2410c08501064bf23f3c7e725da2082473d50d11ce0e6404280830512115ca95952f11e1557e25b851b0a0213fc240555d8d761a92aaac4b709e5549e03f82808053528499780292aaa0a7c0589527191212dc04790cf2aba1b44a0f89eb09e5557636784e30ac5549e0479558a9a304fc01b532fa942549c14f808f00525554867932f29a1556e3568ae6a65f00cc24084b7265e127aaa4c1e92a6d549eaa486d12ab6552414f808f294200a4aaa90cf0536446c363952729a200cc19e8481073e1a94072912716620f0aaadc29f011e528401495552ab3433c28d55578d6e0e2c3665549853e023ca5080292aaa433caa45555804202bcaa9c481096e127aaa8c4c30f4d540ea8189baaa9f1544aa6c55512a15526a50851b0d9e55242b1554b81ca0f0aaa4c4e3093e0b2405794d100661204aa2c4c30d11550e60690c5184154fe2a090d0aa7b016c44b489580b62252a96c2cb059209f2a68c14b0a414f365cf8c430c1a30da983c6af0d2d2ff65fe8c2497bb534455543998732549452dcbdd14b602c414484570c661a4c9e650f586460d1a571c4e501d100a60148ae297bb296c5ee8bfd88ae43d25eecbdd17fa4c1c09594ee97fb14e45fe55298a822f4aa8fc5391815544e3678c4aaa1f0c6416b54d1a5d62a8a5ffc15103692cc61308600964b00cc010815094b7296c4774ae381c2120252dcc89096e296a54ac3e1090129760fd81b293d704440d948ef8512115ca944399aa4a23bc1448457073227ac52e92eb2a5a2a540c78b2a93d70a2422b8a5d13d52a5e27c8bfe93d74bac610439991de) (q (ReplayFast.packedGroup 6 0x58562a483e91d29584e2d7862eac0b0cbcb0255d7abae266ab08c4c10b1d583e29c8fec95c71374571523580d648d224bc48126c2029c2728496ac1b088c1a14b5982664f8251eca3d06122d62b05d2ab082d58261f58e94ac0f0faca0c5605a23e537e1c69102a9b706c40d98b7780a605424b2c96516ee150c4a654cb8af2536ca6f94cb01ca2972b01d5bd0af54fae88f93eaac03039427653eba7d60d4aaffc12702d557f608881fb2bf7039427855f9898211f2afbc4b708f957d68a68774abe707b42d149658a7e154c4b242478286091c1a955f1803e00c40a855ef89fa160429a4ba597be0c8c5d28344aa0b144ca8285a2a67b0e8c99e839eabdb1924184867aabaf007c01895d6abd71a8c283899b003e575aa9fc69b0af5294e529953f14f957a6260847aabcf096c3015599841e5662af2cadf2bb64342af1c1ed079d57860998956abbf06c40da8103016d577611f85dcabb715544b755d98a922b2aaebc1512b5d53a6a748a710a922a1aa74d4e90aa229aaaeac0d72ac5574e25d846709294ee6045808f019a036c9dc55d1804656aaae7d0b11e4a167485c55cdab3e0e72a7cd4f92b2225b42a18bd6ab97103c30055c9805a266a096c12d2289571e35686a915e957160b4837aab8716e42ea4a6989aa135c53455c1ab6a2a442a18928ab7f16cc324862eab7b13042ca55bb8c0617f412f866894db56ec48f854314d956ee2a9853f124156e62ac933eab6f2a6c2c08a92ab6b15542a08920ab6713c422755b1951e434c49355af87060e7cad6c1d1036156ae1cf83a1011a567aad4c91b0a8628d2ad3c08d0741569606680d703f63a72ad1d5a320ca167c77f55a38b36166477d55a19dfa418c2ce906aab3f0cec19e8036ab3b1b0c35686ab15790e0e0d883830369554eaa9849cab37041c279559985de0ab2acbc23f0bb156561f18036ab2713fc9e894a10af61304ab18594ab2315042a88b86ab1b15544bc558b8aa64c3aac4c5370a4555ce30185ff2adf131c207556381c60764895551daa3a309aaa1c26d0c01541609594d583ba06c2a66c09929f950761849564a6330e9ca23467d861219f2942c2bd0691307e29b86c49817014c0594bfd805253545fe4aeb8ac6146a42ac66d0d1100a63678028868f088c1a3402990aa2acca6a802908fa0394073885508ae4a14144931929aa00a423e80e508fe039c1f083df025a115c2ed821f0a4204aca0e958a934309c4300402990aa00a4a6a8a9908ae43145484029825a2154a6a802908ae4bac14494cd1342115c290812b2a0a4f8457549a188ae55cc97548e780a60414059402990aa04b44d08029299a1484095928311ce4f8457749a190aa535422b89a1183e43146055517a2420e724d7c0ad093d266e1d1839f05f20ab242ac99b29aa21524cdd4d5133626ba546c4d10b4126be23f83df2a2e04b24cdd543025a53544d7899b2ade2a34ab1911b0b5e286c11186c32b1214dc59c955f08952a3622b914925d6191c14495170d4614041ce8481074e137c54655898c32173a4cdc12d133600a4a6695169337270c22b92eb05124524323812d133614dcaaf8a8d074e562428d4a5b94b60e82ab7c0292add550ea6a812d08ae550ca07958d2b1f1aa43558c14ab1b4c7c980851aab174a1452dc2890c6526be4d794d508ae296c22b85af0c660a2489683a70741562635183a4aa2f146c29085370256238a997c6e5093d26bea6a89af08fa0394073928508ae550c14484572a2d26be0cd812d08ae26bc99788e72a8541de21d8435085241daac3c6a10739561624f86e5089d26be22b9543134326bc24080e701ca26849424347a98e0d1aac1c6190d8156062dd82310bad238e47186c2aaff43fc300557d8d7209841c2557b8a6e146a4cdd0cd0446266aabcc94921a62d4aabbc92321a62a2aa6ad4a10259531e0958520a7ab13fc02b8520a1eb0cd435b86a4934326841564a8da1ea0f22318c3c3073904b6096863117be115c5464bd58a822f52998c30329a9300627d84f918012e96099897c93a31e543bd412d8d9e04b21ccc3eb07d22dba096c12d0c620e6488d9331135e11fc24084df098627446258ba5187d4cc61898c328fcf4cc41a14313955a292cabb8c4a825b1b3c318812d062626bc240911b098611fc26f89d101ca039c047845727aa31142d9863305121f9a9eac54b08ae1b0c34586a90d5a18ccab98af4a5d31aa43614313825a18c418989af08fd1cae1f285491d2904b61cc93d50c62115ca639579025a30e4528931904460a24910928315f504b627d866f072255ec8a492eb0d1e0b9c096856d25d212d40e381930e561e549cd8652aaf7152c361868b0d5a18ccab98af0aaf330a46108a3b2aef152cabac2232199531e5528ab325d6531cab9c28925051f9e943912a873318c41cc87e6a5fb138c64447e7a5fa11f21ccc7e7073255baab8c581181955be18c9408934b2694619556d87d61452ab5ca0f146e057448e5567855a0e729ead3d50c62115cab3556984464f5aab3c6cf185254168628c1ca7ab4f54a825513826224aaa85c69d0d4217f2a82c63110a94a1694283a0a85f14c46a352198ed61dea3f6c323243118c63f6942f0c622fcc22b8631299e0a24a8554d78c8e1a2289cc3a7227118c63f693210c6150be2bb869f0d46447c2ed53218baa) (ReplayFast.packedGroup 6 0x576eaed8a50911f14c4447562b96660ea457d562988d612527fbcf2320d60f1c7fb5625a55250dc34456238a0e15dcaf4857a93bb16344ee4acb827e56ba564cac90a962b2ab0dc6b92b261a9257bc3a905162bdaaf3c3812bcb049c35255db98960a2c59955d9884a10fc66f55d78c86196c15555d58bae1a842dc85bb06a6572609e8036ab830cc41998036ab6b571c3615593866e0ce401b548180c252026dfcdbf070552161be838103aa0f02469d48511a555a68678037027e1472ab1cba107ca2fe2a94c0b109355416351837c95bb576456e54c7a0163f9c1e38ef0a9830ea449c496593be2592a4fc97d291b16044bc5321973e13445e750d38d6e434a8c8c12102461a92869c33906f93d7e0e883c09b7f074c0d8472b967a2d545a4872b166d310610491908a9313442a44a778d523052537ca7709a229ba2a4c3e50a92420a5b5c23905a92b662db950695571a8c28d4029abf200a254ccef51fd20f1c8074a9781a603441e14a8384b20e0253ec28526fe09fa52ac60d1881294e27d8a9694970c141a74a498d56306a505c3eb141528b66df8f5e944f1e043c64a0b87d22dca504c3eb07d22daa455c541068f15544b8412d868e04b49908535981a434c4c245098a9654a21a3c12d2c490a962c0961a825b04b435185352af604b41a38509054a0cd419083430446282a152c509068e0a945248a990a6914261a3812d065e0a942848aaa8a6b0d1c0968335065e575c29a854b15062b6453f8a2c8a6b04b419a95d7068e22aa284c33521a229521a3ca4b144e14d4096833506421a8c1a385091411292e29a812d066a0cbcada94ea944f292c29a812d066a0c84b068a271411292e29a812d066a0cbc1528a7d1496294a783c6772285283605b81b28a6b0a9429a85af025a0cd4a468a0d146a1accaea8f071471523629a95d7153304b419086a3068d14d6aeb812d066a0cbc152853514ca2a64a50857f2b8257cc4944a758d3e1404ab94a578b7e527a48bc5c12bcd14262aa8541122d04b652b8a750aaa1504284812d122e14dca0dc223069204ac2914a0ba1a2282a53ac50914ae55d49818a3694134c0c8688a088a13295c2848a752b691426a0d8a750ace142253ec541291a29f2513c5410a96289aa0dc12d2b26295c9f5d30918054f6e11194c70691295e1529629073d14d61528a571522160427e8535125129d60968147115f447c1a94313a19e1482182c22f047600da0f7c6b904c216fc2048602825b575c15281ef060a152c4578313283629d427d96232c1229cc53d812d29822ac2096c4e3025a12542bf8bdd88ae15b253aca3b14ea2a6a525d4eb21a229d450748afa7d60c12455d0d115ed0c1651883051512088caed90cc860b447cb1695e483df575c88f81ef0a960c144558a4b2c5a55d455648ababae07bc2a583a305124bac22b857b0af213dc2bf9504860b0e7cae4933d2ac607442bb8bdd036107be1d18289073e0e9c88f8b4b115e28c44558bf32c562b7cb168a8904464304ab492eb07960f2430581ef03be0c149ed9612ac572fcc1d182892b920d5c99e95632bd615e2b12c2a5264230e2aebc2a52c4a58acaeb8ab318523a7c4ca55d7abae575635195d4abaf58acaeb562d870e440ab15c2a5297258a61d39627932a44bc5b45625854a2fe2a3bd0d126062b8253ac22328ee29d486656238a96433474a85cb0d8958863bf86f2ac3f03fc33a82e122855876323862eac3753542d15619863a13a43444b7187d60fa45b855178712586aa61c3352a2e530aa65c0ad036d4fc61848e5aa257116c9754bbb867a266a5b1c5392a550a96a659321054a2d8c6108bc118664fc46064b63854a532c5dd912b16c658643678c48ac33116c367951c96c758645b144978b02125ab0dc14706a158665db8963250716044d2512b9776532c3678c2697770a94a65912b16c62eecb0c83092c3658745568223057e4884144928315ed5876184845b218a578c4bc561b94f6088c860922105124a0c5694bbba9960a945dd8b62a2570a94a658b63054a532c5dd912b2c33289452593f1146d44ae89594b89777300c4be8bbb03da150cb0bc4d50b5158162a185a096c72cfc5a98b5727e22d8aa93c54d29bf04cca77512b874e4dda536c1330691291e1c686cc934b07b424bc5430b450a96152832f2b4a125c095832129960d144958a930a86142224bc1b1092e0e0a284d5b714ce57cc495449781c6074489542a5854a0e7c1d393212c2d0a964cd83a304361b3c24b90f5267a0a94068831f2242007c88f94df2bae507ca934497a99616341cf95af133600d40188509028e146424b869b2c3229b41d19121148e0ee44d24a4787460a241cf933d03a206cc04894c5148e292c52786492c2529b63318a6d2b6e2ab485d9605156158664cd83a30436448401a9572892f266c018869b0746448424b80e5267a26960b4838b0701125ead794cb133600d40188509028e04ac1cf83a707460a240139321092e0ee40e881b301222694b0bcb5d225e26124d2d617134a2ab2b0bc6cf2c2e16bc97594c5141e28dc51d83230d6615ac8cf56179562299c9bb8a04ac0b192455455eb88ae4baaa65d5eb2baa1a8c27f94caabab15dc2bd95d52b79532e1d1911f2bae532c88195d507124cf2af5d6052c2e13fcaf556178af615dc23395d50b29))) (q (ReplayFast.packedGroup 6 0x67c6fc4e8f9be6067c6ee4d619ae206746b04e5b83423a3a725c3010cd132cea34818302ee399a63acc75030605dc72d4c75996631d2638cc710306392a659c17919ad31c6659817918e15b46018814aad9f04740b056cda322052ab65c11d03295b2610c82aaad8f343c2b48d08ad8b06f40bb81f0ad8719a42ff51b9a3720c2ab60c11309dd5afe1eb84ab07fd5af601d8070ad77034407284eead7314a44a756b783ae05b2065c2e101951d3610182b70e991d2e69b8d310e9634d2b5acd3b1a5634b469992b31a695ace0b88d38ad631dc437e56afad5e17947a985cb208926f648581ed13795abe79885cb1f09568e08491ccab43568cad056ad8706073c0d856ab809e4462b54c04f02a15a9e08481faad4b05b40b580d1003a01fab51c4bf07b2105ab50c5e328861d243ce861ead3f3aec1ff969d801e5a6e00a9146ad335a644a481e513855a660f681e9122127464e8864e8cab12d432a569788de15eab4ac4a309b551761c6823d28b95a4e19786a4ad231a7c2bb857b07c257a2a8bc32d2a2d5a3e2de85fead1b196431f568ba18e09fab36c5af2cda173a99bc493266d5a2603395aaad0f15a475156858bd2178c81451ef854e0a6c09651eba51247bc149429781fe47aa005c62905c212bc243800b0572001c002845f052a1d4c3c3400b890e0ae431482e101fe12bc005809f0de6463c3bf8297031e1182b41c77d002d471e02e91c68ebf03fc18684db0f261d7a74ac03d0236067407a81951d2a01c2b40c485293158d60e585272c6959fe2589444a3e3043403281d923e159f625583d707f959ee08d81bb032959e615782ab043618f2386c03d0e1959de0e18160a4ab072c92a567587a6107428783eea39f18e49c84e4b82ee392a461cf7d06b6402a456c0f700e5006600c8897a612230a41bc21f0505016e2de92f88033230c41b87e10032016c47d88970ab2514c45648d382e605f4720415b866a0e0200cc01911860374067806700ca1f842a181fb18d500664618019239e59d447d815b2676234ab3ad3031185473e2a187e08033009400c4dd19cd23744673519f896608048e7518b831e467a0f8c0f503e2462c03856738842421ab38c6a10d320e029acd35900e559be2988d9eacdb584c10f8289059d59ae35c8add0d420e12a24c2fb0432512236fc2010dbe529a9a5c2e126950ed60e283b4accb05c4b32508f8afe423ab34c0b1093943de0ec90f6a8f703c4a3d52db81de4b6ab33c11f29c5056602f8158a2cf017c8b352d3837e4b4a889c28f2225473e2f491cf214559960de9634a59f10cc02080709b3f05dc6cf8427220a1ebc0098003259d4a1694283ceacc70c6411a8286acc308e4a36565f809e01faae9c111232d565e3929362879b0c241e6553d864a4f72a2cc4fb1f7b04c42894a7785ea4e224eec5b527dd225635c94590b6a07bcacb9592904b385467281731ccd1f1607180e50cd1181e31f90d70c0d084e109823d0bae1a8412395a52a7a5752109c2130f8a02c411c950e8f8b084caee958115961f14ae185dd0baa087c34f86a10d32148409f888d006e019c06e80df0782597c412488d8116023c24e47c5abba15944ee802500ca019c06780dd02a207ec446889500b6152c3e249dd8aca084c56595dd2b02503c2ee85d50d3e1a8434c85b90b6e0ac453b89dd29f2598401b95112ba616540eb8fbd226a597a7dec38f077a406481d8fbd204a402c20f8eb307262c2ab30c08f0af52776109940f0baa16e453b89dca5a331549684a77a66a4aa424a49dd8aca53e453b89dcacbf0dfc1358384984b30642c08c24acbb09b41c056598d361a7409455d1862a196c3445485811a035c06c92872ba1084ea8682128df31ae413095728203040405b455181e21be2109d5810aa25694a9e95dd219e17742ea85210d421a6409f8212a63f09bc1c24fb38d421a641bf485584b208722a8d2972bba503c2a88fb32cb206cc06988549f6702dc9968fb28aa3175434c86a10bba2b2c18a826904ea52142ea85b90bba087caee9581252e4c7c2a84e958e4a1ba22a8c551104a3a54b118577220200dcb2dc0d70b2953ae2fb86a494ef29dc3614e959d2a4334a75565983664ac442a54e983b20f0256ec6b90c051546a7492210aa12b2e94b812c907b567c5654825904a016c910883c8aa3154456e4acb959600dab2bc1230369595632b865d0565594e06992b090ab50d490e8854ac5758ac5b454b183a206ba53bd4b114ed59460e8933cac9f0c841a854679f423274a338c66ac9b0fe460e564b856e0f22b24c5010a41591e32b863eac8b435cabf4fada4ae07ea799c08d0745363e7d68d8f1e6555167de8fe7057236ba7d9d36b0d113cd66c08faf1b220af479a4f418b263ce60ec839e9b4712046cbc4df2a89360e6c18fb31b460aec7a04d839b060adc15e8d969b07360c15c8f38ac8742a42bc564187522962b1fc2ef055d58f62ca8578aac70bbc17a863e9d2b558c74a560181a25802b1dcf491b5e0af47f34e9597f23a54614525f808e497ab1cc20f056158de19783508f8b31ac3e24dcf81ce0aaa635d6331bf231ac0bb8dceac6b04640b05563aac62f42b19d633190205f471f563382e205cc653508f895a423ab18c2f9056558be3148294a57b0f7c23c4ac987024af41be45518aa22b22b16c3010cd9) (q (ReplayFast.packedGroup 6 0x37b4076803b07164b942ef85e504ce379a463c01b0056052c3f488c70fde05649f087ea918f0e4406c80d700562bdc0b783bb118d2bde046838b0522381c1c98e0c912310b444848c791120e4c4634889811a357c6f488891b8d231e0458e911bde372c444c1770f6d213606c80d71e660f0234ac42d18b518c602e808f011602040468f671d4a36247c48e4f1f0e3cc410180ed0076047421683d726b10a3e06d80d727a2163a011c6b50d9e0a3a005c84d0d2a18c401180db01ae23fc35b838b0d9e1b342ca815911d649a4463808f111a206c06d80cd09e2036406b83c10016199c045808d15ee22245b585e105da332c7ea8fb11b263f4c136867101e64d3479b4b6b811e022c040808d1f6e3aac6cd8fd71fb23f6c16f81c501e2018c25584250cee121c8e44af7a4d2206c466c869051623ca432c85b05162332005c08f01b6036433380cd01160204046828515ee13c44758d7510ca591c005809316d6018c2f284ab1d5236347d58fa301e20ae40e38f0696d7022c0408f9b1d823704852909b00c203c415c81c7095a3c1a005c08d10ca023c6ba808b0bc617840058ea690cb21942f185e11ed122260468cc904da31b2432cfd70bca3daa426c02311fe0364066808b011a1b3c5b5831e8d2b18c434a80228c63008c3188c6f11fd18c601180cd01b22194426831f0c623164367888890cb008c045808d16d518c6045808d16d609dc13d80d9019a0c7c2eb86a10c621b3c06c80d7077600b413388491106219447283a92da918c606c80d7011a18c262dcc651bf121364268c5981b2035c1e14c5798b2318462b82b718b5318615c82bb195d2226441884901b2023401688e504ce318444483a90bca32e2426c84d004531be93480db01b25ca4a844889811a332c6898c90909b23fc444884d18dd31b6045808d1e692136934808b011a1b3c169884d11ee206c47983a9061231b2637d5a710d131b61458fae98c30e8443248c7811602349f240939ee217947f740238126231c01188fe98bb1a74a5f40238d9e008a628c2b71a6d228669885cb1a79008e01186b518a1008e6288c5d15ee0234045828f04e209b4169801b01b2035c1e18023005e56ac06d808f0b2a15e4ad2886911ae228440d8d5b100d31763668273051e3142463c8ff0d9e1adc4638c5191d623dc30488de95ef023c045849b08924ee2463c261051d1e1e18c82d08523036406b81590781024e04988eb11be182447f86cf11ed056619a8f32812b023c04686428127036406b808d0126025434e86b92935025604980d901ae02340ac828f052217f435080948523056406d80d9011e023493d428f81b6036496341598d9e23fa04ac2612935024e6848063011e022c040808d11fe5b1c9da8095012e38bc0ac8c6f18a231cc6418c7d0ad212c41eb8093237e118c64386272e55024e172856907261e1c3c287890ea61ca43849433032e024c008829282b35b1c57b93b5012a177c045802b011a05646308c97199a0e4c172828f0eea45fc392935726c632d40cd81a121f631b2147c08f1a2e0f5c25583ff083e340a0acc531118d02562ef808f011602040468c5d19e23234664809718f2025467b409781b6596a04ac1c3023a0f5c25585310ad24b748bb91df0eea1de43928781220a50cc0ca845d02c20a3c1488095012e056257bc0db005e0364011808f0116006c04686cf24f249ecad586012e5a09a41698af7199233e4668867310292bde663886911122bdc40d4cc7811a331ab96c0d9019a022c046828705aa0c7ab63c6b5071633128f2c6b9198b098430186a106f932b6046932691db45dc8f29432902b2054476828b10c5316662c8cad057a3312689c39319dd342647f8c91011a332c0478d0901b6036406b86cf24f616542bc8d130c825b1c31488ccae57036c06c97298d9e19a2b93c5590a455c9699a92a909355c8e01a8033067d5c8613083192e3f0a04b8ed43f05ad5c6e3da85daae3314142bd5717a83e1404aa95269811a023c9345715846a0b3ab89c2c90dc95c462348494ae1f0c0431f570bae162a1ab86c10926fd5c2e1f58a78ae13080412957078d260d0ab82c20105ba0942b81d1e700e95c063b98768adff5a8c24a56fd8dea0272b7dc10f05ad5be607c92ceadef2ff42ba56f58c1e26024ecc9d9026626a2553ca91026625da4c4c98902662a9ab79c105036d59d60249674819703fc06556f18d720e12b77cf811cd60d6c80756ed875243241e496eb851254c2971c5af25c55ba6223840eadcf0ea41e4566d860659b2b72d191006d5b8e1be838103aa579c0b456d7853e0e8a7cac053017529de2648a769edf1064ac84d8b88de15e2005cf951f363dbc0058d8aac8f0b9c17182db1ee1573601a802d004e007cae651b9a37246daa1dc3d508be50ec1f84101809a040272dc5bd2c8d3586b6b8e5b1ac15b86249805326595b7e0918576adbb0e1c95156db8cae4b52b6cc08d05f6574ab6bc1a31ac15b5680285e51ee5304e60989890a7a2fb2a82c69b2a095b4e2f282e923a1534e31c82aca8df12cca6954698a525992849c04107aa1224a378f9c96070a2c580845b16053e7607680729f270bec1594e9389721052747c3e70b9935d66ba8f930bc23e726bac5e50bc6424a6b2cd65034206746ba4d659aca068c7494df99d1e34fa6f1cd451bc6) (ReplayFast.packedGroup 6 0xea441f87bf0faf153c3eb47d98f0e4f443fa800b26f61fda3e8c7f11abe32b442787d124d2501443f828b10191f46656884f011a21b443e880d1cb60a2c43f47b790fe21dc4378849109d1e1e44687b70f0e206c3e8886d195a203443f887710de21e49e5884e8fa31f1c44687b70f0e206c656808f10da1f943e88a251026203c3dc888310151f463ec87d110b91f66046889b10a61f24438818f03c63a323e8c08b01321f443f987d910c2078c0c78d588fa3022c04687d110ca078c6b747f38132023c04593cb08b61f040f18d788fcb1fe43f787fb0fe61ffc9e587e490bb023c464885d0fa62364441c18f03c6116c74b48498516212243ec00b10f2182c43e486d811602349de481b811a396c44147878f6e223406d87c7001600ac00d808d029620bc3c3860b1cb620c23dbc88d01b61f1c015801b24d21edc0a587868f6f49a444687c7011e02346569405103621b43db87ef0fe61ffc3f2828b08b63b740f687f090db32b43e3808f10da289440987b91016116c0c781e51d2d21b665687c7011e022c4368871013222243e0886108b607946bc48898f8e022c0c7828b1ab207943ec487190a60a2c44e486d995a023442488530f92063c0f28e8c9093023c045808d013236546ae845b031e218240dccad011602343e887f91136203c04c886503ca35ba3c3c82d0fd2209c419845b0f0d1f5e2af868e8f9f27743fe468f9ad6378a06dc7cf06821f1c015801b01b64f44347819b02961e1c40d888d0fad206e347812f0016036c00d802b0682066c0a5958911c51f5e005808d0fa21f2422d87d924d21f5a3c3c08f011637d44368e97034635a2347c7c700161a3c74e87b70a8e1fda347c7c70016022c3478787035e4334974821f28da1ff2347c7cf0f8e022c34781af0f0f04ac424468f8016022c04687fb2aea43343f2821f0f0d036e1a0801b0056054406d87c7011606bc6e2800b103621c41a2832506461a3c42b8159107d1f5e3e98e5b0c161f5a441c00b11d6182c46f40db9036002c3e38341003600ac0a89269011606bc6e2888301b61edc2a787f491074fcc45340db90da357c93480db01b2022c3148de50692087ca36866c9037002c3e3881a90db023c0458df51bbd206e1a0801b0056054404581af1b8a238a3e7c00b1036183c3e7886d2b4a238c441812f281e1f5a441d40f0ff921d609788e290db1f3c005881b0c2a1f1c3e988e3011604ac09781af0ff51f3e00586bd10da1f3ca5948718fa6153c452486d868200ac00d95a50296562240ec4170895206e00587db103a1f1c424808b025606bc40d484991c6002a415c00b106a1854307882f1047503c418481f8016233c30a88c8903b151c45d481b8fb604bc40048038256577a2b5c01b005a15aa3f5c00b10f2185444047df8016217430a88628f9f151c2a788a28f874f44045802b003618c60d9814c8017002c47f456b86320922148c0db01ae023cb1e400b8016036c01784170016036c017840f01020a442b5808f0116036c06b802b02d203340fd85590a6e1ad406c801b011a06cc0a6838d0b2a1b3c2bc927924f644dc1a883550c621a842ff82692e2a206c3e187b70fee4fdc3f547c3919a357a318d3f9293e22c43fb9459114515ae35a8a46852300ac00d82910ab256940a58522852302042b580d7019a07ec00d802b02a2022c0d78dc5052218c419287e903d2357c1ca8dd28c63207c42c885728a61f022b5c82310ea21c43e1429181ae03340fd808b003600ac0a881af1b8a0d14415934510510206017801b2909008e1c3832d25f5002e040800b004623fa147c03b23ce3e72011c32d070e036c06c80d7019a1adc148917506fd002e0408cad10d20204011800b00da0a3c40e8882851f008c06c802d04ce020465693b5001601b406b83bb10da2074424832907521f3c2b587df100618c42f2828f1cdd200e04080d7019a022c1a681fb035e3a44401456b90921ac406c80d7010232b41dd8023005a099c9da800b00da023c1418e63047a236c2d6856b11a21a5c27b857a903b03640168267019a2072436c0d90102008c0168267001601b406688e5103b0e341418285046a1b3c18f4023810232b4005806d0bbe23fc1c6802304c21b3c93c972d046a23cc43480d901ae0f0c9df881d0516206a40ec08b011a364401d80ed011e02347e492e51f8d0206005808111fd201e77481771cb91f2e0b98e0c851f057445f4081851e1f2cad280d701b203340f983c3003600ac0a580d702de02043f1817302fa38aa040c08f011602044448d2d1bbe37646ee8dd301da00ec17281bf085a12ac8e347cf9d72179475247cb851e01b406d80d9011e023435b838b0d9e0a440ac8cc524f65cb432088f711d6182441c886911e6237c19282392782206a147d5a5051d1f1e06b80cd03f51a562168cba851f035c06681f3003600ac0a580db01b2035c06687cb1b8a45d49e8808b0f9e156414788070f6e1a543e34807811e05cc0be88d31c7638e42b488908f9f01b43f181812c651f2e00d802b02961f2c3f1880701ae022c0158de302f6060c6e18ded071605ba3e5c01b0056052c047808b118e316c6fa842d103a1f1c2ac87cf268a1f2a40ec0d7011600ac436816910563e846e1838b02ba2072436c42d15ee21b42ac887510e3514c4384af781b2022c01681e31a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5e2ca8d4696f300d406a841696d7128c2528b459a825a8c69f4b2f810e05dc0de82e3254a458473e8357094e12a469d8d47249a352a595c17711392c8e16d82b72456466a57bc77310be43548638d3f0bbe100c50dc42d1a91284e20c80eb1a864dcc08684431a5e313c6a2818300ed283e2548d4293a707644d5c63924b5268e69c826b1a6123de31382b291e720b469848eb80ca042c07448e5837e0b7c3d048e1810e0b9438148db85ba0b8c69b91e11a69236625e859491a74dcc468c4a5094e34fc2c48d46919f0f6486e48cd80de232e0208d3c919334e41b48d2a918f074cb5348bf8d9e158a45dc1bb1a5922ce16e80ff0992130c6a38d41011212940318877116645f4453870291670f5c458c3ff115317946a448a7838e34b2452c10926e6313c43b803f10fd228e01f92e4913b05bc6954891a4fe50ba423c4b1108e351a444c011049d21fe07c8072801f002c08480651122003c00a83d71a82226c43f84c3113a179469982ff01d2074c444489d821221dc03284a5080614a42928d2b1a8e073c8ba8a7724fe34b417f8d371a76071469980ff28992246448889b9a96001c4414891821221dc252887f07fe0ff42f285290a4a34cc6958d4705fe073c264917490ff002c08480650ef6452c43f84c9111316646a348839a6e220613d8d3890ff16646a381d301d20b6417d82ff1a6a34cc104887d8bca094243cc0071a9121de20d8d3c90e30bec26186390cd921be15b830c90db0da469c48658bc234f4450841f269e486430f486387ae46fc3c1917d269e107c69e4861ac1634fa42fc3631a71217687f8d3e90b7018438491470f1200542314857810e51e2429c0152145213e93f884980163522423c4ab094a35046a1808f23e1193633985e305ba193241fc357078520d633985e3073620ce0428d2c87370b7403091470e0e450c0ff82090f2a0ad469a864f2246189c1cd899a8faf178c00687d6906312fc03585e326c234d41049179222a456c15b86e71a6234f496c8c4f105b09e469c4791818e350c0038d3f105a1e42417c1c51a591e461ec84bf0ce6438c24084830c4e136c93687950f2120b66a180071a7e0f6403585e3018e06e400582dd1a5a070c0e38d2b1a8e15ccb51816902da00741ab961b04aa16f43a496910f26120c14b400d800200348d0482b8112128c37f458983a613142ca41df9a564dd48ea400790564d2c2f0842505c219d4252800703be0ffa003c67505c2178421284a5000e100c0efc77b0f2a194a003c67505c2178425280070f46194a003c015000e003c33a82e101fe20ac18682b50bc2109425280630dd61d0c3cd807304a2188c6278d3304da34c415b8d352242189c96287670e12077c2c485410b4520ae2f082e10cea12943aa879f0ca5208e69b82e101fe109ca378d33104620a61358d38904734dc6a485e1084e19d407f8d31007e01cc9b886ef0ed64c24311481f894a12cc6a18d4b24fe509c27392c8903706e40b64815a14634fa409c00b0ce219cc6a18d3705e61ec2408c0a5036d203e2cf85991d9d2036059849e90170d3c89b80570299202618c9714900335846eb47ff96be2cbc1d48af48ffb2bc45ae83a916551fee50d8a0f0752284a3fcc935298225223fbc665050d1fd67788c9d02f638d23f9c7f305760adc6a947f39a9e0ae472347f18f7e25ba3f7d26719b91fae3f58e210912350a3f5c48b090a35023f4c0f924821f623efc3d3269d1f6e5cb8c2c82a7014c0a947d9890a5a523ebc2eb0dfd15ae2b582d48fa70fac5d847d1a332136a3e7c6572d1d1f2600983fc8f87242c4e9813313451efe5a2951313551eee350863729351ee6086965e8f6f172c5bc478795be2c6c1d48b4a8c632c8c57383a916a50eee213841b1a0906a62189094834b051c9ef40db84c20a12005c00b01161f1c06d83bb0f0e49a40d28631035220b441a88330f86183c0d788310fd216d46af9507051620220d4c1a50f0e0eec3e3800b03521f0c3db88cf0c1e51b446541a98f0e5014318839124d20eec3e381a9001518c60d287c70c6232b442d8e9d0fde1efc42741a58c6206943c383bb001632b4431860f13ba217a0d2c1a50c630eec06d882a834b1f1c0d283910f0e49a41dd800b280a06a63dd860f13ba022c0d787fd11c2375440841a587761f1c04581a5035206cc40041a9834a1e1c06d87c70016022c015801b0c1e06a431847b7847a1e1a0d4c823028e1f3a0d2c12b07221e1c015801b0336063c0a59405111a06a40d287c901321ee20d2c88d0ace49a40d287b7280a20323c3c3bb00161f4465687df0f0e207c3e986150fb65694400818f0fae04ac44081a583c606923ebc3bb0f0e207c3e88cad0fbe002c3e986152b4a20040c787db0f8e1fac0f193bb07960e1c1d488468fa7002c45987d28f0f0eec3e3800b01164f443e181af0f0e1f6430a87fb0fae1f4a3ecc08b0f8606bc3ed87d710011f461dd80db001620d430a882e8f77022c0d78801102a357a3c3c00b1152185445243bb8f8e3a743e380db00161e1c1dd87e927a220a43eb87ba87771f1c3c387c3001632b43e887d907761f961c391368faf1f0c9e886bd01161f5a3dfc00b0f8e32b43e183bb27a2215c3e0813103c60e1c6f643bb8f864f4435e808b0776215c3eb87c087771f0c06c80d707764ebc9e886bd0116) (ReplayFast.packedGroup 6 0x9cc0138d3b05be313c68486ef0eba35246438d470dd60174666826b1a62344c391871718b20ecc6a58d2f0b164d6c1858d07056e34fc86a8d34804f344c38b8ccd037207546698d2b26b634fc62c81611a96009c9b4458b8372073c0e88cd11a5634b49ad8d3b075e0ea40b080850332162c3814cd3837207540ec8d2b26b6334c6a34d138dce34246484c8385c2320a684cd49196a33e696c8d3c999b20a46664cf198da01d2666cd31199a32d2668c1cf1a5645746964ccd84a6313c01f835701ee34e41b48d2b244a34b2665c1d103aa34bc3b28d2a9993217c69d4cc7887e03e4662c4a7238d321e0eb81d903a634ac1d98d2e8c3f35149ba8183039e34ba2ecc61f0bb2352230fc4b51976351c0eb93748bb306e407280d10bb234cc17585e30c3e34ac9ba81771a5e074c0e88d2d26b6351c69d808506b609548b487450e9203e488287671a8649543298d3f0cde481a30fc2eb0372073c69780f518da1f5a2ecc05d00da06e462c85d90c3e34ac69d81cf1a5a34bc04280f50f4234e43aa8c86997712cc25484af1a7e350c6a08cb9888643fa630c5310805316663081d11a5e31640bb8c9184a6313a630c2531066313c69d82ed037231840bb8d391a5e09bc13581d31a6e35246988d4701ee00fc25a8c6d238d31866278d3b05da324469781d31a5a351c25a8cb9007e34c41348c6101ee34da65cc1d31a8e12d4176805f0372457c07b8cb5991a34da648c3b31a91316612981d91a8e12d469681b9189e03d462c85d91a910ece64683b28ecb47dc69643b39922352c62780f51a7606e40718d37192e0d5c8b987650eba0ecc9068391056a435c69a8caf872634b264bcc4f1a760f1c16f80f5105234c401f91b9056a0adc69a821521aa431c1568d3f0bbe18e49728d409923313c07a8d3b191a34dc33991af0eb220a437591b71a6132361378d38990f09bc69b83c7190719cc1874c61810a06e463091b28c3f06e40e881d51a5e34ac69680f502ee31622ecc0e501a2038c06e8c4f017e0b9c17682e11a6a34ec69b8215282a07540ec8d2f1a5634b49ad8d4702ee09a4698803f00de489437386ef06ae1c5c3b582670f5e341c2ef85271a7e35142f98d3d0bb2228421c89510c3e110c3388d4298b30214448c8cb236520c602e82eb0bc6451c3d08005291d0dd6035800b01d24d8416c82fd05e634d46998d370412316412880f70e921d9c936862910623502013c2151a6a0834698802d004e0dd42fc80c5112234fa1bac2151a6a08346988035005a009c6378d3f0a62351c264927f03b20dd490288d9022931ce2fc8c6f898e105a630c03f134520ee21685e51075314608791fa918f128c1ea845e90cb34f41e9886490f309c443c8d369137003c129c2731a71003e6a481091a66226c0078d4504a634fc2238c6122124dfc69a8021007234c4450820918a1094e4638d471a7a226c6998d490016042403285e5083e0f4c25883ff0ef645f48a5878f22f234d417d82531a56073c8fd95d30986350c6a088811a6e03fc459c6770fb1094e6998d490bca34f420f83d3118e351c25883ff0ef6452c8bc8d350ef2441444d825306b634e469d827b03a222cc69b425384a6004492a400f913634cc6a4800b0212019469e8435001e350c25e8c6f1a7e0f4c6398d35282a0bec69d92df23f6351c69584b106b65b4a639cd491136003c6a1800b021201949588c7298df003c6a1844518dd31ce699820905c60a2425e95d325be47ec641400f913634cc6a4800b021201940078d3f098e318469a82e3041231cc07491fb03a6320e0e88d2b1a8e34ec69696b50a4e0d6c12b86270bbe19b2639c89b1a66352417a8d3701fe19dc416875784120b8c69e8d311142012c15b886f0eae089a637cd331136318469a82091a9204249bf807f1a622284010803918a350dc2ef91790e821b8c69c822704f6314244dcd491a66352c69e8c731136351421a882d18dd226e6a58c731a9234cc2f1889b1a622284637944308321d243ce861d18fb1af42b1489b9a920424028937f21f2111c6a1889b1a7d31ce6a48673110531be69888a12d41188e90c862298db10e469e4c6587aa5a02630c4c702120194046941505f634ec07491fb05d2074c6958d4706b64d6c630871f229652244794c61a57e35142239109004255ba459c2fb011a042403296d91a8622cc0744c59801617942f18d3f246e352a38ec3930331095e12b871d28612de633a954096d706f40df85f79a560dcc69d40c5810e17e469f80631a9203ac06a80d101a603340628c4f021a04244758d431a5e34dc252867705b60adc45d9142818b080c10f85f91a7e3524075803f085a01cc37386e9018a1b8c69b82b71142089a062c1131a86031425284a91a7e17e46a540c5821e34bc0898d4301d6034438b8773007e177c0438b6b1a7e4dc43d5801316f2031417282e71a76352c2f885f718b234ac0bb853102be351c1ab924c98b30dcc0b78c2d824a57925bcc05d11761e825b5c1131a8600fc6a4843f10fe177c10f86e70dde456c3b58b6b1a6617e46a58d49087e19c4450861e96d7080c1718250965f453c03943758226350c5b580eb0216313c0898d43021e34bc5978d33010e03540698c2d1a7e2de4133916105ca34ec1b683752c1530b60878d2f0216313c0898d4301d603540688d9f0a62)) (q (ReplayFast.packedGroup 6 0x3c1748d3b05c64c4c69a48b19a660ba469d82d9001e0f041758d4b098635042638d3f07ae13246a3802511b6350c0648117072234b4a19872722fa21dc45848db85d6352c00784bd11b5332e007816884af0bac29885e904ad331625484b3095e350c69f8d41011e1ec2643c2e51a69228625482ed0e05224e16e820104a21d0439c84c721fe103c6a08d3d07a25a046a447eb85ea465a30ec0f5030601c2200c2e72c5d0d8604382b7228509366a4926307b234f41268d4309321fac218894a849b498c010810d00fd003e1b08c4f001e1064200824d1a7d0d8600783611a86009e2198d3c801f0d846a1830b001e129c6a380271a26313a013c3611a86003c2518d41080234fc0138d45088e43fa013c3611a86003c2538d4703a6167c697400f86c2350c0078d2f004e34ec0ec85d8849b03940688892804f0d846a1830b049a003c69780270c3a34aa449c40f004201fa013c0271a660d846a1830b106606e417491f8906305e46a2400f86c2350c185824d004e34cc0dc800f03a2313c6968d3b010a0ba437f430b81f203f4185424d8bbe100469f83611a860934627889b1a5e20c422388818b3e3512418c4011a7e039420a424d9102009c69982e9049a34ec6af8831199522062ef84011a7e06e469e8041238e02246434757883649da200c3611a86100469581cf1a5e18760eb85d98b3a351a200c3611a8612940138d3300c206e42008d2f01fa18742988d4703b234ec696935b05d20d6c042870322ce45f43a18177189e176420c8d49247e34f22ecc0271a6603449bf85d88c3b0d846a184011a5e03f425280271a6601840dc8d2d010a1d5c30e870322fa21dc201461d804e34cc16e8d3706c2350c2008d2f094a03f46cf861c8eaf009c4548d3288030d846a184a5004e34cc00781d303a2313c6968d471a7603e429891b486c3100469b83610c3b220462744019a920d84627889b1a5e009c69981b905ba03ec30e8419089211146a28d3f1a7a17941e9969f1a1212c43a48d470efa075c20085291a551d561ad94a68c3b0394068861d2d76009c69982dd1a920d8462780e300fe4dfc45085dd003e008401c8d3104021d5412887410dc6089c15a82b71a6a0ab424e86391a96572c3398c2a8eab177c2f28cc48c3b0d84627889b1a5e03ec0138d3305ba352403081b901a219bc4168d310c3a080403f88a10bba008444989510eae1d643aa87430f42094468485df198b437c69f47579a5e03ec0138d3305ba0c3c0f181af138d187e20a8d3e8c3b19bc6a488a1004e34cc6988201060609fc1b08c4f113634bc07d82dd1a92034469e87570096107c69a8d3f00fe007c01090df0bbe09443a087490e861b8c3ce8759044e08a430e91af056a0d0435e8d3b22460ee41c745d9a94e34c21b0cd49004e34cc1b080f51a5e073c0e88d2b1a5a34ec1ad85d919a2401c88280050dda33c22ecc0271a6633141b080f51a5e073c69581d31a8e074469d8cd31a7e03dc69b80e501a2176430f8d4b0886356a669c35b0bca10b429896d3002a45ea1b0ccc5004e34cc0dc83611a7e1794216969f05d234ec6af8cd31063454403b4361804e34cc66281b91aa635040448d591062176430f8d4b1abe34ec6b08d2b2ade00cc1b08d389ac30ba41ad91690bbe4e126afc1d103aa34bc0bb8d2a906335646a98d410112009c6998d131a8e33140dc88311a96357c8d88d3c9abf009c69980610372039406886e727320b7469b8d5b8d0a13ca6accd531a8202240138d331a26351c66284190886351430f80770dce1bac38b93971a7607546958d2d0a4e4d6cb3b4d53804e34cc6898cc5037243fc20c84430c3e34f403b80410dce1ba437787230e721dac3eb8d4b1ab20b8c16e8d351a6e18e46a992ca9ab3187c0138d3300c206e4419915e8faf0bac3eb4d538bbe34f42218d450832549488d84831aa6083c45086210a960fd26a9c5670372038c15983911a5a15dc0cc86a3023a0e7c0ea8d2a9a9f08641594d178b7a18e42ff4cc598da345c6a580c11a26351c2588d3f198a1b9c2568d4100ee32e430f4d13804e34cc0dc81d703b2074c6958d131a75345e06080c9004e34cc0dc84b51976351c0eb81d903be34ea684c0c9004e34cc2f284b104aa351c0eb81d91a560d6c69d4cc5a2b61c8c38b80c9004e34cc66285df22f2094412a8d3503fe00446848d2b06b634ec0e881d91a5e351c3d784ad0a4e350487f84431a8934260dc80e501c6075c6968d47095a35041ec8639056612041c8928c998b03040138d330372342469d8cc51a8e075c0e98d2b1a2752f46974d0983b2351c662c4ad190f5a8c6a040278372009c6438d2f1136073c0e981d1189e4dd46968d471a7617640428d4b1a7209bc1358d491a6e34c407b82df007e342421f8cc4990f321c6484d099a86342469f842d0962471a684c5f9199b110c7494c87804e05dc6958d3906d209ac6988d2d010a09bc69b81d51a760b7c6a481d71a8e17646a580f503720394068859d1a863164a5a91af1a6a19bc86390d509e6177c69f841909621b6a62cc7590b171bac67c4027996a009c1d9c0fb01ee0c2e697889b189d009e68981b901c634e4139826b189e3524698805d1a12321c3778d470eba009c69d82df273235041858d2b039e34bc1e394b5241a320c69a82b51a960854a69430b9a72) (q (ReplayFast.packedGroup 6 0xc6c69980611a5a0214062801d0e0a1c1c38187090e52452c8be87890e3a352c23184bf096e34fc6a185e910a6134e25080d507fe1eac26944639a5a021406284a1063634cc03087050e521c243c4871d1a961c0c8be80d5022e00740188d4108c60acc1c894331a8e131425d8d3f1a8617a41eb91cb07fe134e627841900fd118e6a08d4b0942021406280610e121e24381917d0e0e1e5431384630ad2351c26284bb1a7e350c2f483d70c9e0ffc269845e88c7128423183d51a791c7625081170062131c26484c31a7e351c6a0856928660f5c45841e7863634cc0308d2d010a0494062811700620e9c0e281e70caa1d44394871d0942131c26484c30e1234fc6a38d410f1215a4a1983d70726218c231471d8ea21ca40f386551a5a07141d3831b1a6602140938125018a00c4007871d0bbe17bc69f89ab1a6a208c47b86270c72351c6a084b10ad2216a4d5c1c5018a045c01982090726215c8bc819909561d042b38d4122fe1204313829891ef26ac411471d8ea21ca40f386551a5a07141d3831b1a66049408b803300621e945098c871a8223dc41190fd1a6a159c38e4c878066079c5098c6f1a7e19546968085018a071418d8d3300c21e94384878907ae19b4007862718834adc2314a1383ce19546968085018a071418d8d3300c200cc09281270f4a1c243c487510e520e9c08b80311a8e284c6a0856928660e4c69a88230c4e2d1623183d70f09284e69688f7134315dc24048f780c2189c31c8c411a691e963ad8d4709621e166378d3e8eb7003c2ca475183ce195469681c5063634cc0308085024e049406287050ea212942518d3f1a8217bcb5147518066049409381e70dda34b40e28085018a0c6c69980610caa1c140158025001e128407487851a8e1d6c3a283a70062350c9b991f31a5e34dc1e3830f0cde1d4469f84ab1a8219ac2ef91791a6a18e44114785894e12c469f87518bde284ca1b4655804a00ac00780eb061603a425e8d4283cf34b40e283a7063634cc09280c5022e00940158031001e352c3a880eb061603a46a184b9097612dc69f8d471a8217a42b481e70f4a1e1432a91bf10c7189c4118d3483cf0c2c6a184bb1a8e12dc6a085690e5206540cd81e7221a34ba3a8cd4b10c61d4243cd69b08091d466968085018a071418d8d3300c221b4383879510f2351c3a888a38bc635223a8c0c50caa189c3a8487990da00cc9378d3f2d6e0c6c69985e91a5a021406281c5291521b625984af1689218e00788630d7205b23a8cd2d038a0e9c18d8d3300c2049406280310ea1218e2ef8d4b1a5a07141d3831b1a6601840938125018a00c435285bd0ea3208c69a820907261d4414c86291a82215c01980250056003c25084a9096611ec6a18d3f15c649723a8c085018a045c3a8917f0e521c040cc84b3095e159c69f911b1a81208e1cf82b2863721b418d46db896621e462784270db617846a4431b824e04940188267063634fc201c5f30bf61a9218dc127024a00c413385f11a96177c69680c507ee0c6c1298c4f10c6100c0e38d47098212ec6a08d431146208a431c4b3022e00c41858d43096e12ec6a08d471a920f5c2b4842d07fe218c3ba8d350e4a1e04a1988b188c60e4447b44038be2094c6278d4b0966177c04284028637049c092803104ce17c46a580250056003c074831b189e21e40868d42863700ac012800f01d203ac09381250062099c2f88d4b0966177c6968085018a0c6c201ca1b0db50c6e0158025001e03a40e381bb1a8e34bc9b993891045031601882d9063622c46a589a104ce03146958125024e17c2062c02b05b2009400780c51162352c018831b1342099c32f80e91a92195c2ef8c871a7e032408b8cd119a633c4627842d1a1205740bb84031a7234bc3be826b0de222946984d09801e341c5cb4cf1913609cc138810d00fa34bc69b8d432d6619dc212895499a7003c92a8b9699a300ac16c8025001e03144588d4b00620c6c4d082670cbe03a46a485df190e34fc06480bf0e4244143be86ed199210946308b969993350c9b9810d1a5e313c0bb842d00ed268618d8c8d1a6e0b7c66448a39a7e099c13485df134234c462788a31a91321e18d8c731162352a639c03318e522c6458831a818b0c6c0628d4b11630b8465a4379a86635020b1cc8702c5031618d82d9022e00c406284bd098e13242618d431a7e351c6a088b104ce0d5c43b83791a5614c492a8c87a20e59f21bcc03106360b644588267024e0de41b98d3b2892321a458c0c5098e34fc2618d4107ae13246a384bd1a86032408b85df1a9210941ff87750e4a22c41c894331a5922c606285df098635042648d47098e34fc18d82d9022e00c400782b31a6a0b9469d83c523b20d5c96e8d2a818b0c6c16c8025005600c400780e911620acc69a82db1a6e334406289a299a30c7433348b180560b64012831b00660074acf88b10cda17c62f894ea916300cc1c8831b05b2045c00781270a0e34ac2408d2d1a8219b42ef85f91a7e23b42cbc5971a8d0c6e16c8025005600c40078d3305d60b741718d4b1a6e34d445880e919a20ab418d935299a334cc1718d3505d234ec45882eb1a96003c6688d4713a7274c283859699a334cc1718d3505d6352c31c8d410c4e33446968391004a236c6a180c9022e15a4a19872d0f124de42304cd19a66) (ReplayFast.packedGroup 6 0x1f62127c001098a351c0f08d2b0942072c25c8d430616031425f8d410112017c3838795098e352c2ef8d490ce2194a000c033081e1d1c88286ed0f0a313c1278d33000234dc2698d3c8dff12a437f4001801e00041788cc50dfd093e3c28c4f0e8e4414376871f229610640628751049e34dc06080008f0b226c22284471a5e22046a1424f8832031412780728ea322b4127c005049d1d1e0f08d2b0e8e072c3ad8d468e8f1d4469d841903c234ac062811700660094015815f0bd6105c62785df26ea05dc2218d2f1a7234f46a18d49271a010418588d11a6e1d1c33b8d33238e17e41b1868910891d4620c81e11a56031408b80330392057c20b85df0bd6313c9ba8177088634bc69e8d431a922344020830b00021d1c69b8d330cee17e48e3868904c221123a3c00d22d117ae44d8447106234ba000c1e11a56017c06281170066000417a82f105e60bbc6a58d331a7634d40e480870bd61c0c1858d43081e110c6a485e3275a452c222871f189e4dd4961400183c234ac0628117004a00ac00780e90f6223ac075810f1a86313c6978177037a057c8b3910500021bb401380708e53323469946ff98e6352a31ac10f1a5e05dc8a945eb8e86491c9d644d3a5b235221b2c7270e86082418dc35b049d078601983651a9617ac3c281e106ca352c17f8d3305f634d410480c5063622a4128431b83c20d946a582ff1a66018469683011a760bec69a839304120bd469b83b30636039c04280c5022e00cc3a0874322fe1c943818299033212ac31384d28bd707841b28d4b05fe34cc17d8d3504120bd469b83b3060234ec0738d2d024e049406285df0bde34fc4d5874704a10d960f083651a6e0bbc1788d351a6617ac3a086350bbe45e231ac5eb0e8207841b28d3705e234cc1778d35041220540f080e70066105a2f5cd2d03c20d9469b82f31a760bbc69a839305e234cc104831b01ce031408b803322fe1c9414c81990c4e18a4269c567090235021b2c4d31a7e0d9469981e101ce00cc12f841689a70d9469984d3189e017469681e105fa34ec17b8d3507660c6c0698085018a045c00784b30e0e45643ae819b0bd60f1c0f98d2e8bd70ecc6418d4889a734b40f083651a660bf469d82f71a6a0e4c69d889b1a5e0f1c1d9874d04da34c2231c3b30bd2318c479439b8fae35221bbc0770832103a1b2c0c5001e0d9425484b3095e21b46a18d3f1a82177c4678d3d189e352496c86e722b64a7c12a436580c20ecc18d8d2d010a0314383875d06ca34ec1bb8c4f113634bc8d786731a910dde18d8d2d010a03140f080e70066003c1bb8d3f0bd24a7c8b44377882e103c2ef84190dfd0d961d988351a910c6e0f080e701a634b40628025005602f406381c7037607146a38d2f1a7649fc44d82fd1a96313c69981e71a7e286ca3741e7801e0dd46a441e180660094015800f063634cc0f080e901d60d946a583771a82118c69f84d31a5e04446288d3703ce103c20c87911a91079e0158025001e078407484d31a5e4dcc1b28d4b18a234dc33a84a901d6079c69d831b1a6634b404285eb0735134e2318d3f06ca352c0158025001e0784074803309a612d42548d471a86497457184e9274117ae2318d3f06ee179e2f38d4089a734b40dd84631a7e0ddc6a084d30bcf177cb5144d3863634cc0308d2d010a03140158025001e078407480eb0e0e1e54382872908c634fc1bb8d4106ca352c0f38d3b022e00cc8b48357078a0e440cc85670902189c32788131a91118e1b28d4b0056009400781e101d203ac0f38d3b063634cc69680c50bd212cc2318d2f0376179a231c0eb11364dcc43b946f189d0dde1bb8d3f06ca352c25784570056009400781e101d203ac0f38d3b063634cc6968127018a045c01984170bbe134c92d8d4686ef0d946a5831b1a6617a42f543658056009400781e101d203ac0f38d3b063634cc0308d2d010a049c09280c500661d4431383651a8218d41bb87a50d4a18dc3dd8d3506ae08248f187410e8645fc3c08703053206442314377801e079c69d8377078518d60078125024e079c69d875106ca35042ef85ef0bd634fa1b2c6350c720d9435247518056009400781e101d203ac0f38d3b063634cc0938125018a00ccb1686690bbe17bc3378d3f1a9217ac6a089a108f6120c273924d1a860d5c252842509b648c412a45eb8056009400781e101d203ac0f38d3b063634cc69680c50956179c0dd8d2f11364dcc43b86d5189d179e042916906ae4922269c061010a071c8b4870506ae1ca41e283912865118e31385bd16890e5631a89a086cb0ddca4d41e1863634cc0f083651a6a08242508d2d010a03141ca8d3f098a131c6a38d4b038e228c8a3439588c6350c18d8d3303c20d9469a8209094201846968085018a045c2698d4b0992130c6a38d41038e21dc3828703228e1ca48be85e70bd650ccb3e83950a55134e10484a11a5a031400e90a30bd21d2442b877d038e134c6a383d709823502231c1e106ca34d425080d503ce34ec18d8d331a5a031401584b9243612ec69f8d4b1a8e17a40e3885683c30c6c093800f061619546a184bb096e15f40f08c4f01ea461469741e19a5a0c2c6a184b71a8212ec6a385690972352c44d81af0c02226c6978d330616350c25c8d3f0bd227a40f0897a86cb079c69d84631a720d9440d44638942)))) (q (q (ReplayFast.packedGroup 6 0x34ec015824f1a6e095c012800f07660de407481e11a56070c042805f018a045c380872508c60d5c1e283910332159c8874463810a093469981e11a56070c1278d3707660ddc2ef80c522d1064e1278d37049a34cc0f08d2b06b6064a127c24f1a96093469981e11a56070c04280011a7e031408b80250056003c17a865506f203a4475810f0226313c6978d4302ee129444791671a8e0d5c3a34379849e352c0f08d2b038602140008d3f00be031425084c3099212f43848d411a8e350c3be837886ef093c6a581e11a56070c04280011a7e017c0628d370766165c384877d06ee130c26484bd1a82351c6a1837987ae14c443b83fc86ef34dc0f08d2b049a34cc1bb835b1a760d5c12b8033003a0094015800f08c60784695800f049e352c69b825706ee0d5c1268d3306b634ec36d8d470056009407483b303860314042805f0b2e1c043928117001e4dac1e2863907220de236dc02b004a03a4019801d26d60f14acf89d30745165e0f08d2b049a34cc1bb835b1a760d5c69b8257049e352c0008d3f00660074012802b001e128425580e91a824dac31c8463878a567ca4d43779a6e095c1268d33000234fc0f08d2b004a00ac00781931a760ddc25084a5108e03a49b98c4f0f5a34ba1bbcd370766093c6a581e11a56070c04280011a7e031408b800f230e14c46a38365899216520c9c2570766093c6a5824d1a66078469581c3010a000469f805f018a00c400783650e0246d437f81930e4a1e042988d350722351c38e82b30c4e18e46a083d718810d960008d3f03c234ac012802b001e128425280e91a8604349b98c4f292234ba12bc3b3049e352c1268d3303c234ac0e180011a7e031408b800f01ce0c0417d8d3b1a6a0d6c1c983650dfe066425885670b2d093e1268d3303c234ac0e180011a7e03142f484b3049e095c69b83b30e3e0d6c1bb8d3a84af093c07380011a7e093469981e11a56070c08b800f05de0bcc69a8d3b04120e4c1ad8257231a351c3a08725256e0662127c0011a7e093469985e903c234ac08b80250056003c36d846301d60c2c12780e91a860d6c25d84b71a76351c6a0922b11d9118e0008d3f0966093469985e903c234ac0e1808500be0314383870922961df438f87911a6e118c8518c4f002a0014202815d22bd1e460f08d2b049a34cc69c80011a7e12cc0e180c5010a017c383914b0bd209d4a218d308e3f000469f84b303c234ac0e180c5010a093469985e922d11b6e0008d3f0966093469985e903c234ac0e18085018a0d5c8b4824f800234fc0f08d2b022e0094015800f01d60c2c0748d43097612dc6a392dd1a8109360008d3f03c234ac08b8025005600c4007824d049e03ac18583b31a8634dc17891d70fd647cc13384b71a96351c1ab8d411a92178496e424f849a093c0f08d2b038602140008d3f018a1b6c6a58d3904e6352462785e123811b6e04281e11a56070c062805f049a093c3829105000234fc08b8031001e0bfc1338357067249540948d470a0e4652127c0011a7e0784012802b0062003c25084b30962352c6a382ff04ce03a419c81290a0e443a126c1e10002093436d8d43049e0bf438f81e11a56000469f8117004a00ac00784bd2ba635240748d2f199204343738c4f0e2e05dc68446db84c2093c17e871f0bbe078469581c3010a000469f805f018a129436d87091a961df46a484250f0b31849268d468e3f00040f086550499093e1278d488327078469580850386045c062805f0e021c949698193241634ba37fc1e11a5602140e18117018a017c380872525120e4c0cd92d303ee34ba127c0011a7e078469580250056003c12682ff0caa093c25084a501d2350c9b98cc90226043469786e71a6e313c38b91f702ee0d5c64b424f83c2000412682ff0caa177c0f08d2b038602140008d3f018a34e413991c1189d0936b2c950b0bfa1a7c094400183c234ac02f80c5049e177c12680011a6617e46a58d491a5a02140e186ff0e0e1e546468d370ce6194a37fc24f000234cc12f80250056003c075830b01d212e46a1400183c234ac00085eb838634b2000c1e11a5600041ad8d3b018a093c2ef824d06ee0d5c00783c286ef0bcc17c8d371a6a0ecc42b424d86ee313c00081e11a5617ac1268d3b06b6094e1298d32849b0ddc62784a100660094015800f049a03a41808d4b21ba283a126c07d021a09346a184a71a8d17ae1bb8c4f113634bc12785df03c234ac00e85eb02f25acc03f8d4504f609cc13c810d197634dc6998d311a86224c6a54377894200041ab81e11a5600940158031001e0ddc9ba8177197634bc6a593691a660d6c69d830111a603a21bbc6ff0182128401983768dff00041ab81e11a561c7c6a184a9094e352c6a386ff1a661d1e1ad924d1a751c7e01984a1022e031c0f08d2b0dce1c5c0b0840f001e110c6a28527172d134e69d93611a69093e019841700020d5c0f08d2b018a045c019803101ce128426284bf0972131c1338d471a82350c6a58d3303960224185824f22d6104c69584190bd60e6c627424f8972350c18581e11a56017c25084c51a8e072c06284bf1a8202243d086e7000200cc0ae8527082635142238d3d259e313a000c1e11a56017c06280330002128426284bf0972131c6a38d411a86352c0e5808906161c243c9824f0826106469e8d490ce2) (q (ReplayFast.packedGroup 6 0x10403786e71a92456c2f1917885ef0bdc6a3830b000634cc16e83b304a6313c1bc824f03be34ec0038d3f00d6213a17bc30b000634cc16e83b304a6313c1bc824f03be34ec0038d3f00d6003c25384b5095a350c6a58d41060245b2127c4a1000e34fc035800f1976352c1278d47094e12b46a18d41088645b499a865d09e5001e000800f05ee031c0b4800685ef094c627830b0766000c69982dd115218ac6a440078616000c69982dd04a6313c1d980070bbe3524315820d896203161278d46800f34ac18580031a660b741298c4f076601740038d4b0bd212cc06288e9228e45a43d0800502ba523a003c0071a860c2c0018d3305ba094c6278d490bca470c6a0820d1a6a45e48ad86e719f10836340942c800f0c2c0018d3305ba094c62783b3084e129445486d48007000c17b8d3505fe352c18583b304a6313c6a48673105234c462c8706800701a400780031a8645b46a0820d000e34fa106c0031a8601a400784b90419001e0018d4300d2003c0038d470976083642480e882c7120c22f40078006350c0348d490616094c627800f001603a425e8d4b0bc20b8445391c2800701a4185830304a6313c0078d49001610fc07486550db634fc0038d4b041a132426182671a8e35041ab85f7119214c40b1967d00061df437883c48cab094c6278d490616000400787091a7e17e426284bf1a96351c6a0826102de1bfc32a47098616003c0038d4b0992351c2ce81fb1a5d1c1e16d886e8dff072c6954597808210cc3f4430b861634da1e2c42710fd0c2e1858d4886eb2cac697430b8e520c2c005800f0bc617946a58d3f05ea48d2185c253189e0c2c033806900d634ac1ba8d331a7e10b41e286ff10860d6c69d8d3904ea34c4100803f00e61b9c3b9915b0b2e09446a580c90f091bfe1858253189e01ac69f842d00d234cc1ba835708c634c413a8d3888c75c2401f8b2e878b34e4185806b00d2317413a835300310c2e394830b1a96094c007846323ba34d41e2917922b61b9c1298c4f18da094c62788cb00e5118e175800b04a6313c00780e70942118c3158d3f0f62131425f8d431a8e350421f88a7105518ae21686d488c7094c1e2430b8016094c627800f04ae0bd46a180e90616128426384c3099234fc6a08d47239602243bd917d22964b9401f8d3104d234cc1298c4f001e4e5c41d883f1a750d86170870284a7220c4168d490c56352c005806506c2350c086800f08c612e40748d3104a6352433982d90766226c69785e30402094488a8743056e1d6469a91af05f234ea315cd49001601941b08d43021a003c23184b901d20ecc181889b1a5e000417f82fb060234cc69a8d3b078e20b4698874b0e9a444c2f6c35706b62272231c3611a8604346a4800b113634bc032800f1a7e118c2f68d4b097a03a417f82fb060234cc69a8d3b22f21d0c3ac94b511e517b669f8d490ce620b44324463821a35240058065001e17942f08d331a960bfc8cb436184a6000400784631066226c69781bd105a226c697859f1a8a16746a383b31a9234c410083611a7e1314223840f0aba14be1ed852086c312942f2944c8497129420d923c841b352c2618d410992351c43b83d70112018c18584a10496083410a8d311a6a0b6c45383610e0e1c0c33b875322fa4d441fe83ff0c5614bc2f646db9a6e19dc1d984c7097e352c6a086db041a085469891831a691b6e25f8d41098a351c2638d4b04ce17dc6488655887e19522fbc1cb039a17da32ac05d01120b84250937916f1009e0138d3d2d4601046a08d49191a34dc33b87e88c9b19345b583571a6e0ecc69c83691a5623349ad93a68c9b05dc4644597a2b61dcc8518015269d0dde16e83b30002003c375874300ee1d441bb937483bf34ac0e481de88c705a469543c586ea313a1bcc00119950dd607a8d2f0616350c007918485df10b49a742559a92002c69e8443189e01740358001001e34cc46d83791a8209546a582571a6e4b64373915b05de34ec1ba8d2f2db234d48f1835706b6059c69543758766000400781bf02d2077a177c00f1a92002c03582571a6e0ecc25c83012ba603a45718d2f09d20bbc9d08d4685df07049cc425586f235040358d3311b6313c69e8d490016106425c84cb001e12bc12a80e901d64dcc1cd88bb1a5d09566a48d330bc612bc627800f01a60dd469d83c51a6a0bbc69b83b325b20e6c37381c922b634ac12a835710350f1610491790c521d048bf8caf05310de60358d3311b6313c69e80410886352420c8001001e0de46a585e3078a118c69b82ef1a6a45e48ad86e700ea05a49ba44639a9234cc2f18c4f06060ecc96c867305021b9c377821f22b61d748bc82c306190f1669e80411a92002c20c84b900d6003c07487b115c603ac69b952500e6189c373879f0c990de61ec806b1a92002c69e8c4f001e095c69b92d90dce456c1e28ae32a4a18e41bc43c5989e352469e800f001601ac12b8d3725b21b9c8ad82fb06f334d48bc85df18dd0dde1ab816e84af044c3f5424f89421d6a000c0011a590936264920483c323148c341938c723e4a062c5e91d765a742024001800234fc0f08d2b00be031404281c3049a34cc1278d3706ee0ecc2ef81931a8e14c425887090efa21e20c9c1931a7600ac127802506ee09340f09659000234fc12b84ab1a82207c30142578326) (ReplayFast.packedGroup 6 0xbec33547958f2a1fcc6a84833870e053a418d72325551b6e0ae86da905f0aa410e482d9da239340bb8cb690573d941c98f7290530bf4133438987124a8a412c4d50cfd207e25284da9037011c1f796b101392056b8385ce849b0934409c69f2d2d1936031864c8feb079c2ff47eb9e5e3d141ad8e488ecb10c43b247e98c2e18545d047d796e22df41f38ba68f870514aca47bb82ee05e462f47ad82fe49423d5c17d1d291e9635085d48f47152c2e39127003e052a013c4af004d1e5604887f31c8a0af472a479181220ae46c74785a556103a3bdc01f006205323b3c0d321d11d9624585cb16d91d6e245848920b51d4e3e18753026204d4492475392d204bc5404751896214c4202474d87522ce23a5c5cb00ea51941f94747896e11e2386c11b0e191ca6256936e8e3f06cc02981b08e3b015c02a81b48e134504b16839c8e0f0e340aa46ff82061b8602980b48db704bc0c346d5871244da32ad2ab0825194eb4c81f71de1003e00794ad0ca618643098c2a8ca752b461a85c9295a2952327c03505560ac417d94968c9b1f7c25986e08c6b011c077819f26ca06522ecc1430bb118ae11b950e8c3f050c03545f78baa5774985405b8cae016a2f6c65b24e917ae8078fc107263ada2f3c2352db91766120806a8b171a94b78812702d1152e0198021029513be27781310266269a277c9d7025e2a12269ca4d09aa288a1cdc555073511862a58bd4878b023c2609386818f031c6d28d85056e36621d9c9fd025e2aba1cdc5430a9a2f5a1bcce651c2605cc671437786ee42d43398ff286ef19c433a8ffc86eb160460d436186c225b429c897686cf03d49d44363904a0d8c6e4818118ed0d8e0bd817518cd0d862a594f286bf1a6c351837e8617182433c42e385c6215a17bc11321d50a6665987f484ab0cd41284253825a0c8caa892f684a315dc2bd8f392b79093e1518642849b11bc321420d892a1274104c1070165079e350869906f9077e180938a822b03ec1b040c9809e4a82063c0c71f6a0aec7a140c7857a0ae479d40c585ea4a52013c3d526cd003e5c68b95171e2e72006c6630cd6130c321400781ea59ba001c46925a9000600080031a66001c69d82df1969001e00181df1a65000e69c800105d234ec1758d4b0006033c46d8d43000e34bc006924d0bb100360008d4906f234ac1298c4f000e34bc0bb800301d6003469891b70dce456c1748d3b019203541ab836706be5c2441d85df10c1003600082dd04ea34da003c0010006043c69b82df1a760b6c69a82e11a960b7469980c906f234ac1298c4f000e34fc00686e715ee14c41268d46801b000c0878d37000e34fc00082dd1a6622944d1400780020b7c69d82db1a6a0b846a582dd1a66217c86a400180060004469800104a6001c0018115001e3504697820d1a7e003412a90fe801f12b4062400d93460de46958253189e05dc0038d37004e000c07580d3001e46dc37386ef231e1d740638d35296a003469d40c78dde1d740038d37004e00041068d3f000643546a58d490ce646bc54b8d3a800f009c00080c706f234ac00180eb01a6094c627800f0226043c6628d431a5e352c253800702ee351c699924d1cfa34ea013c001018e0de4695800301d6094c6278357004e34cc31a800106ae009c69981e70996000c12988d10229079e1bc8d2b0006094c6278d4326e6044c69787ad1a6d009e0018253189e001c6a19373022619346974007841a34fc1298c4f0952352c2fc80268003001c699800103bf000c69c8363152d01ae1978352801b080c591400786f234ac0018253189e001c0bb8d2f26e601ac373800c80d7094c62783791a56000c075805d106617ac3d0400786f234ac41985eb000e34dc1bc8d2b000603ac06a8253189e01743d0870322be52043738743000a01dc128841907f2177c30f400790660de46958003021e34bc0de80eb04a622446274001800603ac1298c4f00ba0de46958d3b039220cc3d086e7000e34f41298c4f0082000c0758253189e0004007819100de4dcc1ba40079a7620cc1ab83791a56072400180eb04a6313c02e87a10e061b9c38d8007001b064469e400786f234ac0018253189e4dcc3b28d2e8007000c1bc85eb1a55000e0358d4303be001c69f830b000634cc16e8253189e0ecc69e80410866471c00680890bcd0646020843310fd01ae0ef80071a7e01ac18580031a660b741298c4f0766017400784b90322352400580e905f634d404381e70b161c0a0f3c191000e34fc03584b9001e352400580e9060220bc69d4191849e001c69f839b03ce35046a580071a7e12e4007806b049e0ddc17b93611a6a18a40018d330412077c18582dd22f21d043a4917f0f021d9c14c864f0cde13bc2418461032234b21bbc1e71a8202240038d3f0972077c035830b000634cc16e83b3001e0f1442b837709a50f160038d3f049e0e6e2ef8e9286ef077c18580031a660b741d98001001e17b48b442f79a7612e400781cd172d093e6a580071a7e077c18580031a660b741298c4f0832110c1bb8d490f4619cc2f1865283cf000c1858d4b03ce34ec0ef8d3304a6313c1d9824f083220bc1cd424f800e21720f3c0071a7e12e40ef825303ce313a0efc0071a7e01ac18580031a660b741298c4f0766003c2508379049e077c9ba8d3b26c234d417b8d4b1a7a))) (q (ReplayFast.packedGroup 6 0x371e00c916c84af006412b41df8032077a189c0190625371600c961a9b8700649854dc18032556253bc01914ed17de00c85f69b4b0064aea483d803220f26cfc0192ad1366e00c95c09b330064ac94ae380322b8a182c0190609365600c959e9b270064ad54d91803250526c6c01923b9362600c93609b0b00649c64d798032494a6bac01924fd35be00c928081d300640744037803200da6b5c019219d35a622d907e826304d4098891e9ac348849f0821f02564ccc99893469abf2e5c97c4d5b973a2dcc6a484d52105181e2de8606902b088c40a4d5981620b5233dd66d0cf5354e04881ae9aa313e4a2a4d4f87d653da6a5d08d210215a475f4d478546561c1274d118032351c2bb81431a2135265bf8a0b1721351e035832f1b161c7498e95de9a871a945cbc019242517662ec8d42949700645254b8d972e2e326a2c29f016235141ef849c9a8b0064b2b80369a870064a678577053e332a0a9c019011655640a946fb835a052c0a781230a350a4e02282bb0406026c37d8292996714c46594d418032050cae44c578546093c35083a2985b30b40b448fb87a60fba461c4f90a251f363e68352917b10847874897828e1482442cc571b0605ec3ca47dd8ace11e23e6c6a30a41019605b81ae8033019400c838d112e23ea3b0c23525fd1ab611e92f681c341d47c885e520b103761d4964b2191033e0a3852280d31d8473a406580ca01a43ee93090f990196032801880cf230c733406581ba033c0fd8069110a038406e806700ca517c0f68e350d5a22f429885951ba11ab60338065053214dc35692ef28b51ab635686c29097051c3f0c52101bf1a8c1a84069a8c6221406f80dd019e01a403380650786212c3f081fb03da20b4403835b1c6934fe8e9869f262d34f62988e889a771d847394d118d46332c587c2a907452106151931d07421a8419a81d924464be2356c6ab0d5a21021ddc3bb1a3e59cc84c4b078c7a190c17d96c8877751d41dd8d1096032c3c58084d5160d2c3e26884d7161d34e683a90610c523f3a012c033004a1f9492996dc800f40fc81484b120523bd481a8e6b000e33a269bc6710cee3fea065c4a9019534d669a8dad01fe367269ac0f101e63f92699cf290b3e42d215bc2b71afd06a620f81a89a63422c84f841b216134be77a86771dbd34b684e90af084a42e2695c1bd03923bea689c0ff01fa3b7a2b9c57309824af2684cef31b62067c75a4cf981ae32b41e04cf18d56556a1b0c39b06c1223e042888e8ec31d84298852720a51d8682a852920d50ed6204950a832f07141da83930ec21c940cb4cd38a1e01241f94cd18d4a332e2838505006d04a634f812899933cb478a85e91dad33162b1933a9977035406885948f971f2c66d4cb585460b4a459c0ff086222ca659c75725ce4b02657c08d2991325e042922690fb080443e4c918a4e226a4dbc0d101ca13ca4d8c9b1136d32362c08b86990f2ff49824c7798ee3c7c2cc95ce9907019402796e498ef166cae74c73a0865a147c04c6dac6e44dc1de492789de243409a892698cf0744b534c63a16619cc7f84c61988a31343048c3898b30ef4acf933c98a71a7c31e4c4f895640b2620c3bd201101be01e80f502fa01ba5cac42117292f562af844a974f044c2794b97ab22150c4ab4b95a4ee0104b814b8f8d461404281830525fd2e36ac889770aa62e125bec5250a4e39ba5bcc69d0d4217fa42ac2a10b8a21525b8c2a104392db6281814a96d712f4279468b8c321a2a531c6d30e6e089a4a2c9bf14c604bc4a247f1898611e2122c2450ba91efe3df87f113b604bc5444245a61609142ee4b45801e40ea4e1c22d046e00da4d8c9b11385276620c8072925324a44ec8131025e2a1a494c96d121e04d44944a5fac82297a094c12914ad2cbe7358e490b96397a4d8c3a913612cae19293ec96472c8c77186731e412c8e33b86711dcd2bde8048fdf0cea4042542ce0d1dd205c472e4a8185d20b947b24a55928a07a448649b9920a07b44dc4a1b8d3a1a8c6a74a138d421a74351821929fe3e4c2ff4a0f8d662bea3d5c1bb0f5523660ec88d886370ba418d43bb884a0eea4f4c46b2e31274e07b80769357074c0fd429789520a5a2a8c1c50aa1269e2558c52914b110c45249a3890a231a424c11310911d5e2528756818b044c062497b839e461247bc0ed2d7923ce01d8f9c91d312dc99b48db8986473a469c1752c692346292967e919b0674b3d46ff835a1bfa465c4490f7123262608f40911f12c444748bb8672579a458c4a92c3d22b635a85fe9153007491748a7814654ca452c4b924391fde3fb82849147015c898489da676053a44dc1c32d9d224e16e887c912300cc0b548898e361d0c44492c291070bec31c92f0910303c48b8809a908f0bac42347df883e1f7a43cc69b297521de34c86a10ca91afe0a2813f14ad1a2e35f868b282d21961d488648b77570c2ea869f0b76148498694d090df156499d486d83a6480a432c32906b9218ea1591550a3915be12e82610ccd063e0c7856e90c3185c865485f89f23ef242ec60d0b5a3a3a42dc2ff0509215e098942290a720a4863839c909f311462686491895201e4038cda909312f46ad4847896617a48e8484580424972421c5bd0b820aca41fc46f0af6141c0a68053282120ee5ec854f12f120d6321863d0fe7) (q (ReplayFast.packedGroup 6 0x2cfc1d48b109a53342c11d822f19f5342e1a783550286366a67dcd411b360d42657c3470d8531f62aa87f898570a2c76d4c05865e447c8814be1866232ba5d7c3eb167d2e0e2708688923f138c8a2933b123d2daea5b8bae9543202411a8319218e5c7a524c10705a51a5634a8d2919f610c468549f7abb2338c216902292d355c4610494f825e2532422c84500fd24960128afc9173034c12f8a7c912b295c2ff483381aa0c7a347cdff0501186e8c8814c8b4f049c1bf458b80aa015c0db436981c630b2012c83306d200942d392970b161a3c00585dd112a146a2d3c5a70c36183c5f08b988b4f0da452488b90d8514ee2d385dd027e14ea44ac5010a0624922c5c261001622542c54925ab0208fc01b491fa236112a2c5c5b50d72515c2ff840b0b15242e06980e709e1162e35c87c51c96162a406d35316d514eeae1800b0baa1a7c34c853a86d3009400595810bee00744198d6b06d2139e09f852086d320cc012800b0bee0074ac08d6b06d24384273851f0a6e503c550436986d2009400587a50bee00cca07868f101920ce5f086bd06c22a82406c5dd247609e42ea85dd24761a64b2e468f8a6e2a822dbd49f20710da601286bd04262f841b49591180a16dc4ac8b990d52436a309c1e9137916de30989f72a5e2f22273c11f0296015c2ee436babd22ff21b4cbe10d7a00941098c7d2b224cfcaee81f7182200cc19c8413123e0e1c419890b124a31ac0b2812706d20dac35285b7129e0a0411c92d109ce1a249b5880c89cf139c059868f1395253e005831d062a0c6405984df0d1e18144e5492584f2177248fc0250d7a084c63e95910ca5242e48f8613121625a44928b8312e5247e482891f129e2e0c4a64c11801630266e185d489bf139c26f80e8980b2d7c3098b3897c3503c012495da24e464248cc90912ba026448c4baf820211525a7d6a32b092c7e6e48280804b00943548b1f21b626125a6c11b03312cc618c9440804b2c7c0128c2e963f0094305898b0aaa2a86ac786c294c330149a28be09497528426093c48f471e8cb664a41acf21902519d6a908a927c64fa8a4101322f02132c6b906fa0dfc132816522e9279627f86a4930335ac6e2497588aa013c29144e189c213a407448c1853e0b3a1dbc3b7077203a2455c0af2aa520ee0a488aa8d7f1a7c35f851c8a8339940bb8ce28147126c2ba80a3199514ee45185208a6b1a0c14041cd907614ec2a3896e804b1af40e685410ac6564446080250a6923065398619154915060e6834726122a4c012838714962cc44f24535870e194a0e6d579039a0d1e2a0958c839b0d1c29a930312f22314460866f0399238e27f88e2924712e43c2487583b203a20e6c1ed03990d1e1a3860b0c2a21d49848c10916f5a8c2274875868e22dc491861512ea079413088b90d722d3c43a8a8f065a0e1c916837c92470d1c30a8922927f1a8c9868d98916f0d1c45b861513c2248e45c9302916f0d1c30a88b9116e4c0c5a748b7804a0d1c30a88b9116e56c245cc5550a8225d245bc3470c2a248c0f69303117222dc0e6d5750b4616a41e783cb039a129ca734923a61225d2455c141006d1fd61be87f507011fa635c87e88feb07540b4811f226d1fa617982f50fe9098e1318adc804b1ae4196800b004a0e1c1308ac8868f30241a388ab0c1e186c00587e52dba04ac6bc81470fd22f84602860f279e25fa3f4c1ef0fd1238e9ea924291572d341a388ab11c655dc491930912e207b4b0b8baf079e0c0c18493331465248e10f930923262c7a3f4c6bd0fd1238e5ae8335130a44bc1d3839e868f0d1c4f8892311c630ac35490db1301238e4718aa1070e292a471c8e313010d1e4fa89230c1e0d1c1c38a4b1c5d0d1e49f9309068d24fe53088e3127d0d1e1a38de49497440c11d85e7066a002c35c8261070222a45258a5725562b72491c9f51c66302449183870d720984196837d074e44b45a6d3091699248e71c93091c76298449185551bc92cc60f782610d72002c19685e706fa0e0492b81d503f20f048ce830101b609fc59886e5088e0c1408f868e9c8b047c1c04e3b864a4f744b84e39a6122c7a719cc090c1e38be9848c0498134c246044e2b88da08322ecc32f297217640ec933c94e357845384e2197422b345c690d0971f06945c74e07816206ca6fccacd27ce1fa65c987e9173d37d60ed80e89bdf197c33080e88e9b37bc3a68ab895fb33c4361474d9bde1d3457e4def96160ea45664de99ce633d40bb8efc8433086415848e3825e155447146db83ca150c36d4de7825656226f2c1e928a219dc1e74dab985a0dea3e6c5210f9a140c2808241046600da64dd0291b6640fc81a8e6b19664072638cc7119363b340bd8e32993731c464d44879bca36ac24384851b5136ae80a848b1b5537966d6902d0912405a6f1c2db1ec9377e2b185229bbb55345c84dd9828e58da63acc751dc9375e6cc838096132c248888a709bab096ca254b89971229c26e9c28304fe042c03f4dcb828e1f9242dc2f510b52e261118a1e953b04c454e4a0994122e22657c77b06a5006600c8cae99a300646684ccb8032332a094c0190251228e00c88a2971f00645c749c38032270a122c0190489316600c8c588d7f006435f45bb803216ea6e4c01923d91f0e00c87c2878b00641e24a578032295a2f6c0190bd9) (ReplayFast.packedGroup 6 0x29340fb92110b1a3744737837504be25a64b48ec698bf10546e78c5e84bf37bc12f8b78987b4f5ca708c3c980330042894a4d88ee4f1242bca4d10ae2642623c6a11ffa366a61acc4727ae30d274ac9e9052200da5f4d3d70ba62f0c9a083eb17d1183e74a860f0c2a30ba82dc96906e92fd623b857a90af2f345fa885713f941665e88bf910ae27fa817c1cb1d693a666258bd117f23a6461c501d86c2157c7eec58d1fb92f3e6248c3717ee3a645e750078b863f1c880866a9ffb11b432146458b8619127fdc1ad09393fce3248c2e9fdf580c2bb4d658d3610242fd83e3089601f46b24fdd9ab640e22fdc2850bf611427edca511fa727fc7b4942317a13f061f58bf49f4f1b94465849e9f433f4c763cce91dea05dc73549699d0618244b44e83984637ce2c08c149be30dd46e889929bb710241ee955c9acb11b4278446588ca0f8a6adcc290b02307269bd09d1f4a467c7b14d1f85563f5268ccfa71fba3a1c76392b320d9342eb51847309e2112a682d6a31a6d33ee2048e8297c712f49cf4241a6fe01fc02783548467342c119824119f51f2e3e58e5c977b2f8c1f28bbc9a03418c219904899ff15a468c4c5b9a0a34042208435087633fa62ad2d118aa51f47d0487398b621cc2108d650002347c0cf8dda9a3f37c42108df29a0b34046828437085e347a682cd05087a421a6aad70d1f811eee6aa87bb1af5348e27590ff0972127405384f29a3713ac6ad4d019a02346c21884331a45346e68d843921612dce5ce84d516e53f6634382868c0f195c3034fd792aa13544a54f9f8d46140441d8352880716f41f184030bf63e7c19796c90c893f269c18fc891db40e47339025207a40bc4768eb298bf43fc62f4a39ad1a11e2508ca39142228d48c589989f231aecb494b8d968a147e28f8b8c9e77366c79d495f89a2135c4af451fab223e4206fc0df0a3d3f4ea4f903e9d87135c1ba4e8384e2317273cc69b07c5254e4a9895529c225426d0cf7d02f639326abd47f1709344668889569a1b26dc4248dc725a932fe65f85e30bca40aa65fcf770bc23e0a64ace831cf2122c6ab4c81a1fe27da12fcdef04be4b5423980e891db17a44764c5fa70a1912447cfd3197e36847618c951a1a317c66b8c811a4203c416e888e9d87109c8124da19fe2346c74090951d8642bc16e8da1111d152626b8bcd0a922fd27eac00d0c7d3f4e64690389f933f1c872800d0b8644027e3c63f0c82023c5cb4fc1a3020d52792cf251a4605dc7434d01a116420c21f8d009f3f17e49c24cbf997e3e5c2138f9e9f6f4034734835b1efd3ed6019802102993ec693e835499a332b41978cd0858f0b1cacc4faf89722e9a7d5c40f0c0932366468b8a8d2b445c5cf43bb8d2a0eea7d1c6110c2e30ba7d0cc5528e13e7613595729e6b3cd47ce843f086233727cecce9086640727cdd37f00fe05241aa4f918aa614fc4bb4c6398c642f47fc867521613e26298902a90b332b419796371ed621627b8c6a107c53dae35085bf0b823cee41d8350965b2cb45214b859e7640624bfc61112fd27265c289c916fe4ffc4ab4f69932a07944ff4f6792ee07944f14f43851628ba607c4d117990dd61ba8c2695e7044427841fd869e0d4402b81fc930f261c579815d181d3d068158f830bca410a60ccbf30a72306279dcce50842409279bd10d2a7527de4fb8ebe9e6b40d46718439202d216628c86a48f8354842e6454790b2151c3e04f3393d23662796d35514ae37122b5c08d011615ac1694c5998b2364a790d31b2a8d230601a83191386230278fd4251bd9370e87e8bfc8bb75c6c2ed8145027e22346e14c59ab5a3162493c95d029913be49384ef12d52c56515948716292a760988a9d133936961788266971f091c6d2406582da484406881cf00c9225e5c788969e1f35ac14f944a937f07b44df49bb937607a4a814ee788260f6c28d4ee390de5c5a3f4c2f10fd1344635e8df8941f4fec68846ab8d56283a1cac69f07293b7617990e69db704444d547c38066588a36fc5190f85018603086de8e9701749ac403f807e1d2a405c32d10151e4618187908e1b060438648e581f623921cac3e107293b5e175946e9d9b22342dd4ec1a4225ab24ddc9bb03da242275fd01d2052106c81a40a9815253c2455c02111552e8e1f1869b0c05256e1f483e7159e256c0ae8ba29d730b5c75c82d49d7735649998eb986220aca525d3c5149611ea586c3e907ce2c3275bd63f04fd33e606c8cf89d5720ec18283548feb09843fa4ea9897a113a753c4652b753a96b6e814106093a7667886c09a6f57dc2254c639a6e318a6eac25b1ba93a5e5f98b1b1696521c5184e95986e182c6214e91859a4d22746c16b2422140c28e4dd5853e08721f9cdd51ad5005e00b877107e5375614f8dd49d1339740bd8cda9cfb12f43344e758d764642737c3bd03ee076a731c02519e24c02657ccf1195d397e30587fe9cab431c1674e4f888a550a2dbc2990b6d23b608e88ec9c9302ac315468f8632202486382350d1d391e2bd85790d463ce271dc033003a364a71ccbfd0af138ce79c933c9683110c1f14b138c1625c256ac3610d8528a65898ad517c628a4a438b409bff002c6ff4e2f848e37fe11e8da49bcb138c24a96292236113a6bcc61307952d3e2718b4f22891186230860b0a1124961a389249623)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35410f834b0806254c65d84151fde240e1de888f1ac61d32201c033077a280444a93c50b2a100c447d00f20b64032201c4030e99003e10c800f045e08ec6e0400f843208bc11d8f3b2c92086411e822f0476223c48189530d8e003a4a9c6b50ac5240e10c834b047a08bc11d888f0c0e3cec6b5821f077a07dc4818403100e4aac50089f7278a26dc854949f19ee412c210905488071ff43ff8a412681003e0fb8403001e3b1a481cf6b0d49223e4488f3a88071fe4657891b121e26444a381e9079908661a780bb080609042ee82188c2b3f4c3fd42198d461a7410c93530c2920fe0f4893a8d1736047e64615a87e03441de810b021a1a8c65d8fef0c2a2bdc1ba900c8c2b07dc4d8908b06ea3422201c34f0662503475585dd06aa4844303840311ce0a1a303c3bd03ee1d34403895888070d541a782870d464844350846513ee100c20a85b781ce20ca232c4eb1f5e11945d3440391d60ef40fb89f707b210349e2849d0b2a097c3fc949f142d097e1de8dd1100e3b1c1ba86170ff902ee0fb80bb02aa08d4a01832f077e598c12f927d0042014c16a82d7053a0c5c2ae9211053225640fb82990ff20ef4201841313ee2594303883f09d5100e8778d0d29f2340467a43bf848250fc08582d684bf02ec0aa8333065e1a8c198940302923cec5fa823502d616346e98e6f04be5c74143425f86620c4418b825f04cd02ee1df86cf142a0efc2ae8403047602ec4818351029a048cb4b81fd047a07dca7c858d0c2a4cf4068937f0b6d1856a7c855d029a00cc0fb8abf1c410efe201823b0176240c1a88a15029a048cb4b803303fa08bc0fb855d0c2a43bc345933d10a603440728f39136e23ac1df937f0822259414c888e8d1743bc11d814d006607dc1de89b912ca1a2c3dc895a8c2b100c11e823b142a02ec481835103fa15740a6803303ee185499e80d101ca26dc9bf82991f56344230aca15080608ec05d890306a207f40a681232d2e189c0fb86151421240e1978d9b0c9e311a05dc9030d9e240c50a8403047a08ec10f81f709d637248778ae912ca02ec6cd84130d164cf4068937f053218144a9468b92ca0ef434589fb8e9a402a345d0ef047a18141208cbb1a5a34c436689fb20b502ee05d81f700660534b1b8c6d140e1a2a6e4ca150ab929063ff860d0ff926e62089437266a039c5204903880608ec05d823d045e28540fb856529f2372457489031b360d446fc8daf1de23acc0cf89b89bf353e42b281f7157e4cf406880e52c024dfc7d54abf877a2b042098abf0f722e12560ce5b2db6195cb22490383ee00cc2e1814d2c6e31b45618a0708ee240a55fcc5b04ee09b4b1294c700ce34c455f860d1581372650a94f90aca100c11e8dc91bf2346a6e4c1f7080608f450a823b017613ac5748593069615943138c5b0c2b08f4117824104ee09b406980d1152e185499e82aa8b2753e42b2963718da281c3fc8592940f0d4434e86a32c6e519c120827704da034ca6380672d9255145034ae9915205aa50ac403047608f41178d6b1e76170c50a86cf15d2090413b810d152e1a2432b8f911b912ae603394c71571373eaa789829b931a2432b85c3158638841ec8d63201e401421290089ac71ffc3fe860d1d7d2ba650a86cf080608ec1178f3b1c56170c6b58ae9065e1a9435d96db0cae0f644778d19ac024cf2574ca150d9e100c117823b1e7600cc6b581f717ea05ac5084ac3abae18f250ac403045e08ec79d85c31ad6285419786a515860904068933c958735ac99e80e311d62bac35a87f6942b00cc0b585c3047a08bc31381f7077a2854120827704da034c155861515861ad430190ff160d2b0e2e18d1e942f257c83246158a3e158ca6380671a322b145618615157d2856b2483bd006605ac2e181f706962934352858d142228543fc949f2d323bfa50ac6b50b1a374482d8ec694230ef428f856312b70a64481c7f90c0d23ae07180d1063d218691c839e8d171fe41de81f7123a358c4818905121a24244af88608c8b184c4a0440383ee0d541a791030d461a7435083bd080649f40278645160e1b3c710856529f2484487f82990ff2412467a842120a5191620192f706aa49f40279103077a07dc908855d12ca0a643fc90491dfa39cc4dd8607107e13ac4ad8fd720c5181e2c6949f20d5164e2758e210aca53e44af906288074bdc1a7835522060cc441d8a4d02921a8434e86a308062c1c239846d21c6181c908858d1cde37242c980d30cb63e6c31f90d704f9164e1338dd288070d3c1aa812122060cc441d8a4d02920ef435086a31b9e034c06880d5055605bc2c98c470176100ca4f891d0ff236ec7e682bb1eb1100e0a480bb22060aac41d8a4d077a07dc201829911d619148778fd48c8b07dc710851f1b06531c50a8a110d16285a201d1030556052427583bd03ee20ec52685930a6e100c133866b082a191483f845711d62b9457b874d2d325402572c3751f6e2ba48628ae4880702ec2759103077a07dc6e9840321fe41fc1388efb1e9632341ba908b1eaa3d6c2128f529df713ac1de81f72102422c8078ee11376185c2e58c8d20953b8677086771df5422e3fe874d0ff6185c0635081877a0dd48068d09136141fe6e889f71919373e1a7835522060cc441d8a4d077a373c3fc858d293e40326e7cf9b069e0d5488183311076) (ReplayFast.packedGroup 6 0x1b3c11e823b029a048c7da821f0fa615dc2bf926f077a18ec80786630c5607dcb4c87e31df2178478147d3877a1634447863b914e201c2a18c1a88ff037c30a800f05e208ec11e8235045e087c05d847f065e10444298f39073e0e8c36796371f6a039420b814d249e18eca8887d303ee5a643f18cbf19911f8e2a18c148fa740ec82d90388c77039492783a911d60a24b1b8fb5082e04ac29b863b1b161f8c3e98cbf26811f4e4348517279e1f4a434cbeb145643045a1463b889214dc7da8417025607dc31d89bb186e30bc5918cc88c7707dc43496990b9e416c591863b1da921a634885ad0a262fba3f1c9bb13e206ac4fa463ba12e310a23fc0df0c2a0bc411d823d046a087c05d83bd0c760d44351869d0d42291c36780950a6e366c23f8b0708ee1f8a31dc0df0c2a0bc405d86cf047605340919211077a08f411a822f043e07dc31d8a4705321a641368d1f01c6039c7f78595106a115c572888f100f1ff4a7087fe8c770ef410f85370c7611fc7f787e38b1a223a31dc537242239bc2bf862bad32168a23fc9b10ffa1ffc2d685cf0c1221a206fc615001e0bc411d823503ee02ec35a90ef0d9e18ac23f834b223e037a23fc351066605aca33826d088e317206fc235077a08f429b823b043e07dc0a68fb52422186c09185ab0c763fbc45388070dca09dc2248fa701be402423f85d11b6e2894b4c8bcf079a2cfa31dd211077a14dc0fb88592d223e9c45f462b8b7a49e430d83510666366c0b5840928ce09b462e461585e208ec05d8615065e58dc208814d1e7218ac31d446188c21b0231dc55f06c240e4a88949e8c57185419780bb05e258dc3688235223e0e8c2088f3901ca21846568391001e08bc0fb862b10a6157c1b081f705323ed435d8417190618dc31d88ed1ef918ae32b855f053209dc72786888c2b1f8c05d862b0ff20ef430a462b85e208d41de823d03ee02ec3f18ae905320d8413b826d298e019c55d89ad10be2af21cbc60913210bc605d800f06aa0d3c8818fb106421a74029807b05e218ac3688a47242214dc16a828912061fe41cb893892070ef40fb88bf900e229e4d8863110be1e1a434cc1b10be2c5c5a3886515b52166908858d1cdd1f8e05d855e85e301ec02986a127de440c1de869d1f6a07dc90882f10532291c3fc83611eae412477e906d0fc3172c4dd42f180f60a1c14182f122061a849f783bd0d4607dc29b855f0d9e23ac18f80d5022632ec4538fef08f21f843fc949f0ca6412c7ac85cb20e11f861de8807090e26c43c3885f1f7a13ec5d6461586c2402a18ac69f012a35aa05dc315047608bc05d8869062a1f8c05d822f04761b3c6e0800b077a185210cc7fd1cbe58aa05dc00f0fc60c5411d8235045e156405d8cad065e58dc6b581410432112413b8689180a2e5c32b955c843302ecb1b8315047608bc6568d6b10760cbc430800f0ab214dc3f182351bb6113c2658687050a214c42c8f6b0d4e0f8c602847711920864a4f85a08ca707dc4dd89191af908660fb8dd10d86356a05dc7e1062a0ef400785590fc608f411785190176112413b86890c8e194c41d82190af6293422b8caf117d08661de858d195e58ac6ad900c8177003c9088519062a0d2c0a085590fc608bc05d883b001e08ec11a8ddb089e1a1c14290d704321a047e34219877a07dc65782192c56201a3f1c315047608bc3f18869062a1f8c11d822f077a240c34d8d6b148e194a481c7e30a3521a66568dc0862b0d3c18a8aaa8ca7002c30ad00f1d3a58aa05dc3bd01750c561a783310d42440c1aa800f0ab24fbc18a86d1063220249f4827f2a3e20eca7f846d22890c56007831508923f6414381130ca50c568818355001e15641de834f06621a84351812b062a1b9422387e3093e21a486b82710d12191c17f82671cb632bc30a900f001620ec1f18457117f30e48a48c4a90d30d541a7812b2206317413f8683077a32bc30a900f197e31123f1c00f0ab21b4218ac355001e0d3c1988315019a034c41d844f050610241334315801e440c1de834f06625034329844f05060a1c18a8267081202ec755465385060a1c178831e8c0f106c8264465884a107c8234411865e4cf21d4c0e311d61fda12fd05d1f9618a483742438ffa1ffc52085ad0b9a21741f48b0d159e0ea459d410b909e4042007c00f019a32b467c824101774ed40fb87e3100e4efc434400f801e055434e80bb0822157405dc00f28060554198883b046a0cbc1df9663077a0ccc0b58607021627dc1ec93c50b1a02eca4f87f920ca412c2198cf68177090c0aa832f066605ac05d86068217055411a86a3077e598c3508465050d02ee0fb89f707b24f142c6825e801f02ec602800f017622fc08583510d3a1046366865282170ef465781f712a6090402794a50f72042c93e814d047a09b4019812308221b3ca7c94c700ce2b12208c0d501a232bc9a9895b21de10447f78cbb1205256ea7c8c631899194ea7c865292a70ef40fb921105321fe44b296991df922fe007855c81bf0ef40fb89bb186e1ff47708f00801f003c06f8149001e22fc1178dc0917f003c45f4219995e24dc4998329043122fe555834e880704341204219995e1fe448d893727462632007c8bf0176301410c822f047635ac28d800f04820864117823b1e7602ec086826d1ad608f418980d126a6)) (q (ReplayFast.packedGroup 6 0x58ac20193ef0b26213c06f90748b27212c1f08601076a17f41a7855f04da09a42fd4329ac56201c194431180ca170c31e85c300ca0c445ed86070b2601f4685800f00ca170c1888bdb0c0e164c23b858d08321ab4425802100660ef40cd853702d611244068235280604ac7e390c704fe0b24434880320b641948398f591f1a19c430a96a090d31e1c31893cf0ff120362c683bd033604040da812b1422200c82d905520ca412c8398dbb0bc219c42458bc49007163483a905720ce41346de90711cee018c259808301e6497c741837503961bcc32587a08b2700d422787d3046a164a303c00f1096259427580650b860c445ed800f1096200c3038235077d181e27586ad077a04041218465101a04ac0da44658c0e1194822843120a1181e82b860720cd200e356884b004200d41dd87d3046a200c406c99117010c46239800f08060c44503844a8fc7043427845938b8600d44858d1e8807212c1e6c55b08050196007806501b20f34ad28d290fc6285c3318409101a12521e6c00f1412003c03280d9006a0f749b4859310d21b3c01a8f93101232bc1ed83bd2c5615ec1e64869958608d418c827e8b27019400784c70b2621a4331866908120bd445c486987ba03642638869098e1054448c84b0c1f15748774593801e019442583db01b20ef42c98caf0cc658ac204857b0c1d164e3568065006a4da41ee8021001e03642638593046a21a46e9459380ca0f742c98833881222fa2c9c00f00ca212c01a936907b600842638e210aca53e46e98953020222446aa8b450b260d2c2f740d9811e0f64694406580ca03644198a178d021252288c51728261442419c00f00ca036436887e30cc61ad4331888d092a34a425e85bf2b751f8e44696690ccf34a42e183318c9e3ff206cc06501b21b3c0078065195e212cb1580d90662138c5ea4331877a1594a7c8e212092414c20d841f0d02419a06cc00f011e34a4236846b0cc61b4435a87e280cb0cc4367833100ca003c4198a17069e0d44117823b027a199c06c869b02aa289651286030cc620d40738d1e944b435c17f826d0c8639f422746678f4a569452b40d9869e08ec11783e30d4a34a488086b501b250043334a178d461a841f18a09ab4a34a2419c33100ca003cad28d29006a00cc010883321de1b343d28e7893f7034c06a866a9067212c2ae47a58cc62e5c31b80d9200d100e2758a088663100c0aa823506621b4418c88092caa5a2a201c7a50202003c18880650806033c22580c5106609b41b090e1019e27ec694800b207527ee1de89b9195e58ac829904920da3e2c2f287da93e3170c56149b98b7e2e8a419c0cf069e09fc35186a121ae0f8c1b08caf1a52360c40b47a5801e0c443d284030d02114a201c0cf29f226e462a840303511e9618887a51065216e17a831e8f4b1e942254833801e0c4406794f909d606a44dc47a5897a281a345c85b0cd620cc3fb4311801e212c2af406580ca055434e868b148e0194a018235001e023c69480350326212c26183bd24221e9416a82cf014a06b41888df48d170194007808f1a5200d40c988090da10196007808f1a52212c01084c3284e0ef4345834f047a28040328a1713f61b3c877866b21ca034c071890b05fe07ec225896513e22ae24fdc21f0d7628244fd80c50cae35942754a178d8e157a50ace9715bd28463c388c30c61282622581a91c4127ee6578e988d17130c34589fb08961a04503c4f100fa11424fdc00f0d16212c2618965137227c60d484ed021a31524dcc3bd13f51a2e007808f1a52212c34587a58986157c2ca858d0d9e11dc3e2468b801e023c694884b0042130c345932d018a15742af84490d9e0a1c278834b022206da345c537001e212c26194270aba157c36788db089e01f4080868b0cd61e560718a5c8d17003c0478d29089e04043d2802100ca1a7442583bd18ba56ec67d826d08ee0d5409580c70f2a26e43fc949f0d1624724dcc9b902ba230c56f49b9976e300c5ec960918191e561de87950ff6293c72c86771ce1031e1de80c70ff639dc8339057209a41c46598dbc93633ce42ca49ad97ee54e45f9495398b65b0414241a9835241dc4a99087084641ea0d4c1a91a6126462e185130a2e4ec427b83e308ee28224adc657180906a60d49083084a41e24a9c42f083a4262481c113063d23b623b83e2917f0f642038834914f0f64a854869881220d2307c55b29f216346ad906a882310443078be490bf32bcaed4807995e312c5fc80df2c0e2f423f1c5bf22363a9a3e9c2871b4a0a0a121c2430e9918562c685cb20b6412a1e6cd5b0b1a576c7e6432996522bbc61883290799183e1f283e9177d10461f383e917510f3659493a3147d0cce26b8b7285e350843ff42c3983a2fe442f89fe821732bc331810a81bf183c63040bb9d12402a007c0bb001e0bc411a861501be0f3419784111e72447c1d186cf047a08d4b1b812b123a03947da823b0666105c14480d1043e1f4c6c584f1089614dc15f82c312321f8ca70830912811f8ea57851712d51f4ea4f863bad3225bc4bc85390b4511fe49a893912922474a43898e879b0bc406f8615046a1b3c3fc89492d3224741e6899286671ad42de861a81bf0bc411a847f01be0cbc88f40df88fe037c30a82f1047a087c0fb80bb077a1f4c1a883330d9e05ac31d8a848fa7) (q (ReplayFast.packedGroup 6 0x97c24e81ad0481097e26584f102220906289858d048237441ba8b4b0cfa28c2120c96b122a19f449e40c780ca0014197815522061b441d18883228a001419781552206003c0968cad0da201944ad865b018e17b4a5c81d104762832063c07d063a1fda032c00f000a0cbc0aa8dd900ca1b3c30789fb04821a2a05dd24f0602552a032c005065e003c0aa812d220608bc6568d290da2256c429806508da1a04341849b014e29f2032c005001e0cbc0aa812d1bb232b4b1b88610aca1b4432c8027152e077c12084ed18b60a644ac4027a97200160078a0900ca003c0028027018e02ec11a8319101253fc13f40bb800a438436780ba84870fac28840bb801e01940028027018e32bc4258c39077a090c01a82b1017610641e8825f09c63794344849504ee09c41ec867b2d5e311212fc3bd18722ccc5fc825f07d6217c7e2425f967a2b445119487179502ee657884b006610241da85930c020d3c136836102d6157c05d4243800a32bc367962a818f58640108033006a525c7e380c702aa08d418c829d076a099c13f40c7816e1e541554027800a01940078027018e05544048a131541031e007800500ca009c06340bb8176097c4c640c7806a0ac465783bd109643843678e212c5630e4a7c855b2092031c7e540278b86009c31e8155114e2a82063c3e90651009e0108033006a525c7e382ab01a6038c05b8a5c800b019400294972b86031c1218399004e042e1888c36804f01940029497001e00d408595c3077a193c12180c706960e64657884f0066009c06c83db080e0f8410f83a908ca291c34e849d092a0d440d6844502d60a6423f43a99a724d0461f4027890627a42c683a920aa41c48258fcd0fbe17843ba87811846305401390c487530dd4741864918490e66ae183bd20ea27a482d858d20e50d2e1de95c3292e0d2c61b831120210d2e4258035292e042c32783bd06961a544d683e9209a3f143068617165a30ea1a5c3bd2021090e007884b2b86031c3ff87fd0f0e16b431886af048613e446183990d2d0ca65f88f4316310c467f98c32821708d475d40c780ca003c2df80c708120f7c5ed8592818f019400289dd001e32bc1de80c71c4258ac42594f90ab6313461c861720d9031e2df8bdb01b2348c24a4005806a01941de800f000a03641ee93ef0696031c31e83bf062208d41f0810a862300d400283dd27de0d2c063800f00ca0364203863d077e0f6c01783bd05620c4461b8bc109aa0ca423283a9088a0404823875b1b710ca669c8a3d0cfd0c461de800507ba4fbc01a834b018e003c03280d9080e18f41df884b056232bc1ed803307c60ca41f0821f08ca291c34e835102d604ac2a48311142a0fac2cb86091791165e9a28bb2875311541d4890b0f621fda2a4c25f1ce63124304898688cb111c22183a90b2a15d482d905f20ca41cc67b904b0ce2165a1f0c3e1069d0f8e657884b01b20ef4826906120ea213c1f18a470d3a0d3c10f8be887c7111c22187d320ce087c2428bc2877f003c42587870c62090c1df43e18d3a1f4c2238a46877f1ffc31886af10961e1c27c87fd14224d0c1ccc12b2c9d090e29e87f8818f0d2c00283dd27de003c42580d907b600d403283e10486031c11a83be818f0ef415883990af6031a1ccc39907c63e8c61b43e389d6185c3068bc50fae13448234399a09a41d469c8bbd073226b21f0c00507ba003c06c80650c790d2e002800f10960ef420484eb195e0f3471094f90ab60d2a1e6c40911210d2eb15854920c50c469be8c188457087c74c4005800a0c4403283df04560d2c1e68a468697003c0028225069e0d2c0aa806507be119413680330622212c11e816b06a204ac10f853714220f841f185ab089220342ba857f0bf630dc9fa8bc08bf7173c1de85d1202217ec2fec5e30bc23e1a2fdc5fb07d6230c5d845fb95ae2fcc58a8b4288cb113c485840392061fda1f0c4f70a262fbc51494e117ed0f7e2df8e790bf90d2e002831100ca003c425834b0456157436683cd8d361a641f1434b8b7e2f6c1e6422b995e213cb158035077a08940aa82b12bb63f42112c6a31ee1031e1de84eb0d2a17ec834904f1fa22e045c98399090a2c0c50e4005801e0c4465783d1006600d403283bd06820f841ef884b080651745ed84650832181c03e816b0696112406382b5046a500c09588690c2a3fbc07182670cf61fac808874d0e6e0894002822a8e6f1cdc39e87730f3a4d3c312867120a11fae3f5874d0b9641148cf8f848fd7413c2e58f5c8cf741d482b8f5b233e3e3a30ad5f9111d0d56304867a86973414225847109e1031e201800f00421b1c50080c70696577a063c3bd0806517401a83110562003c425845700ca0f845ed84650a6e00cc303816b089220343638a0106421854238810108320d5409587eb018e413c8228db5208e41347e28f510ce2178415d8a428fd730dc5148a612816230c60340c7820200d4158803302d60ef43f5827f04ce038c2ca80c70b963d123f5c3d104e2403c2e58f5d0e9b3cc47a987eb108d18563fe87870ffe35443184607889e12dc9cf890b0fed119603283e108062f6ca2e800f10960c4423243bf877e1f4a232c4eb08ae0ef42fd84650ffa1e1c3ff8a4107d241ec1fc86308bf71d341de869517022e4c8a4904f07d62dba201c00f07c20c446578065077a) (ReplayFast.packedGroup 6 0xa9c03583bf000a0e3410f83df17f22f441218c3887bf003cae383df2736436c4c543df854e01ac1df92f3000a09e419785bf071a157c1ef43bf854e01ac11d8209065e0e8c31c820c854f0014095838d07e63f6c002834d07320a9c104832f074618e400790c709c61a0c1df43f3801e0fca1dfc2810dca126a153c00f065e00142df838d03ee53e42b282a700d609e463583bf13290a9e002838d04120cbc1d18639001e431c095834d054e3f6c1dfd4f92b690a9e15382811092239c24c42a78dca1ee424c4209a1c20e64104800f195a00141c682a7169e187c095806b045e08ec18942a7854e0cbc4578005069a0efa153c209001e00146568399071a0a9c10f834d045e08ec13a868909c60c4c1f98bf918722f441f585112522304a1f9d5c708c21b0a1efc1f7137614246bd8c6b12310a9e002838d073201ac18282a729b2132c1b08464860b003c002838d0bf50a9e035812b000a0e64104838d001e0cbc5f088530502239c1538537095e56d47ed42a78412003c0358fb52475086e4e7912d16790826002838d195e0e6410482750d12132c5d08caf132a562c5b44209800a0e34104839907e6003c1978cad060a2f841ef83a3043600d400f82a70d762792153ccaf054d0f7e86383a2860b214c1ef8305163d0826002839904120fce13c94d90f7201aa104c399001e00141978cad071a11fc1a6822f047609d4135868904120c4c0fb85bf29f21594635856529f21a240fb89111a32525cb928c55107e0fca23fc005071a003c1978cad00d611fca0681491f8e2e5c154863d1076138635d8a0088ff01ac002838d001e3ed4a7c856508263154ada89c8854f4cf40728481054d0fce6538ee51e4e3b4c7888f09272a108476b43cd928e07944e043b5a926349421988bc801f001419785bf195a0e3465783b5001e17643b0855f06c216346ad83cd1d09003e1da800f02590ed61cc800f195e00141c6832f195a0ed423f8235063219f403582d700a614d427083f3107617c42f7828113724b34235891f0b27356c29b862a89c332bc2704535ac321a2427186e088ff0ed41cc800f065e00141c6847f0b2619741d192f100d60efc09585350c3f32bc7ed4535923e3e9c29a4593865e003c88f8005071a003c65783b507325864035812b077e052405984af14a232bc7e944af89c6127a1dfc32f17c2266a1daccaf000a0cbc2df838d0a3e158c2c9430581c60ab41d142a78ac6147c0fb85bf267a16346ad80d11f4a42b485d8f231ec63a1403f82eb011212bc8b08d20801f0e646568005071a396cb6d865705520a9c007830500d60ed41df883b081211dc300826f04e61a2422884cb0a6e356c2d043bf800a0e64b6d86571cb60a9c0078305077e0ed41c6832f09c316fc2af83610b250efe00283992db6195c72d82a7001e0c14035832f071a4bfc327855f081218041398450860b0cbc656827504d61a2430084e309c210243a38f392a220c121dac3990cae003c67880051cb60aa4656806b076a20ec204860104e64c0422843b599e200141c68ad4801f1a2c002838d0732195cb6d957f04de396c154826b0cfe1594a7c8689096e01ac02d96e1099609cc356832f0b7e0ed430a861f0c9e2324a4b8d5b243a1cac0078ff6876b1594a7c81f70e6e1cf451683bf076a255a39ed30f12351cde4a383bf14311a2e002838d0732195cb6d957f1cb60aa4135867f29f22bf233fccad1f3e2baa33ec29f264d19ee2d9862e8c9f0cbc6568b0f1a8118561978e33141d183e035823b065e364c54b933d016e52c2303c32f263917ee1978cad028205245cb83a30552165a2dfd33d03aa0e7a2cbcd6b2ab90b0e60e899517f214f416189948b2707dcb4c83cd1c7d156e97883a28a9315240c1817918f1152664f817b1c6d11fe89083a288e758ac2398afc869f044c1a7447398fa58aa232d6990b51101e4ca89ff14a22da40f1905887c7039c13343e18b7a096c5b843df81ce02ecab343dd85ae09bc68b43cd983a26540ae8afa877f1eec66082bd18e90ed64c183e912d90ea628e869b14e90e66002838d0da10dd679f8fce86a3073c43140c78b8a031a1a7d563063d0d2e500803684830904143432996520a2c51f431da1521252188d55509390906473831f0226127a063cb970f4a02347e34065a5564404b054027a7f6332c2bb400f952e2832002c00f000a32b41978dd9220658dc6948155047604f409688610b860194a4b80271f8e18f48f784731402031c36786ba818f0f645ed88ef0c02157c1b085932c024874136826918aa0f0c14c94c71275009e0078005195a34a41978155025a0194a4b9103045e009c0638853073e2a5c9568a7d1a16090212fc50517e9031e01390ef0da1009e002800f065e05540968cad1a520194a4b85c32c6e2184881823b047a08bc6ec855f0aba031c4298027152e02ec05b92ad25760a14507844718ce525c05d92bb152e13c4956824108ae097c81f951d06ee3ffc33b90b684bf0dd4741905b293e332412f831103da2d72188cd4f03da2cfa12fcbab15be2f640ae8c948483170c31e40c7879a2f6a05dc0e72a95019606386cf000a0cbc03280bb073d019603280c70c8e003c0028cad1a520cbc0aa812d0b8658dc430812b220608ec1178dd90cbe1ad420490ef19a21a9450086030a6e13dc136844f0996)))) (q (q (ReplayFast.packedGroup 6 0x8c35b8ac904ba09b4366855d00ca113c996809506fe599c0d940959ebe06ca011c0d9041200146e58023012a073411596dc88230c041214407819a01fa04ac0d90412073420380050bce0cb401187e52dba04ac0a1813d045e02545cb8d2908221b3c4f8836108ee11a66008bf88823087c09584110a2a1adc5008065144a18f2208c4eb12ca157462f81a92aae346a203c89701b303641049103065e055488f820908221b3c06c847f039a0cbc0aa84068823082400280d9220608ec656822f0822332c23490f50b86364c1dc8fee88d311a423fc41104120364881823b195a08bc6658bf51e7511a60e6820901b2440c11e8547065e0554b1b812b06c2134c27081ed08fd104610480d922061044b1b822f04760cbc0aa899b08d200142c686b70d9e4bcc11e821f03fa0ed40fb826d1be23e8482d8dd10ca653844c54469995a05046b58b9721ea003a208c1cd0412036419781552c6e04ac0fb84d30b1a356c23481ed1de50c16136837a81b3082406c8411060a145e002832d0d6e555c2ac81fd101644dc1c0837f02460bc2208c209000a104435b945d01b20cb428b85970a6a0a9c11d89268a2f0824002841101b217642fd800509fe4f445fa8ea48823073420894f90ac2438418a85d902563ed420990790a2e15565eb8bed07f22dfa208ccc501b10ed6002832d03fa0e0206cc209000a03642ec830528ba1adc1da8927003a202a1dac0d90412001418286cf0d6e1764196814102922b2412c82a704da555c0fb855900ca13acb4c858d0cc60ed464686951e550c160e68209000a179c18285d8862b10446a440d98412001419683150bde036436786b7071207f41c0837f04ba09b492b83c101ca582cad940d98bde073410480050bce1ab418a85d902560a9c10f8515045e0cb47da81fd01b209b42f54515987214543ed94e10aa917be18a8209000a17bc2fdc55d2aad17be18a8209039a00142f384068bd70e041bd8699224628e45614315839a082400285e7065a17640a48141012a2e5c18a86b7060917661048596862b5b8c35282590629171e12c825d1a3d165e89b80048aaf30f461a45559f822f3228ac5d10d2216b428a8bec86530ca46184331866200da2a3cb5b167a2d445b18b488a6b292c50093c48a23518463f4509ab5254da269c4d3128d13864fe81e310ad134e48d8961299a243a234c469143111fe2d48cbd09a511a64e08b3d079a508a230c63f0c82170c23c43f384de0b5a1efc95f1fad0efe35c82610f9d0e662e389e68563025415843758c721a2206cc55f247611444f880d91f690d4e1db839e8663332c47642f184ba090a158cb97066200da121d4e90aed0736121800f004a08240e6808d195a151c67c85ea839b0a9c11d822f048607346b5957a812b035c67c809502d23eca153d6dd001d097e656825f1a5107360e68242848f2e5c35296e304b235aa121c00f046b0094362421bab4a199a104c387001d01ae65681491c5620ea007c00f2a1a01aa007c005071a003c035823d25ee32bcb1585d70d4256041de82b1041208f45c782471bfe022c1ba8816841300141c6806b2b02003c11e92f7056232bcb1583bd041244bc0fb8a1916c22bfc1e68c2a841332bc4ca406b800a0e34007806b195e0e64104821b05122024aed4209800a0e346578b6880d700141c6800f08e600141c6800f04120e64035880905122da410dcb3321922bea104c3472b3a4344897893480d700141c6800f08e600141c6962700d600141c682090a6e033c1b04209ab6a003c1cc8e5b2db6435c9778d1680d700141c6800f073201ac104962b04332da4b4c83ca8413082410d95c7046a08643604235ab8e0ef4ada853716d608d4360860b1af22d7a11ac1f7137635cc2aa891884375b6c32b8e5b21ae18048718d170d4e1b0c29b933b06c108267108ac1041258ac10d8c3910ba3112104d5c71c42560c1df86c280d701ac1cc8b4f000a0e3428f800f000a0e347108209187201ac1de962b0ac607dc77e906d079a18343094209800a0e3471082091ede1864007806b000a0e341de82f10ac641b2104c3bf28ed01ae1cc800f1cb65b6c32b92791582435c234846f09c658645bc95d1270203a442c8352801f0824a8682090c0e32bc00783991012431c11a831900d619f4002832f195a0e3412185d90ec235041e8933d073e039479c962d054e10641408689119611141b08d5b1a6e42ea121c2090732003c34782090cfa08d40358cad048620ec007832f073200141c682a709c24512153c2090732003c5504243841208d4035839906320b5c029867d0c0e003c002838d1f6a05342e38e7484130cbc65682091c5e08240968209112e00141c683610412090c2308021006a00141c68615001e0cbc15383df18722fe423f812b00d609e41f9447fa762145c1f58bb888c30824327860e87bf0a9c002838d0412090c5fc8c391416145c095806b043e1442121c3df04850fce01986bb0abe019422843df865e0e641d18639142d090e19794970c9e56ba104c00f04120f7c356824287bf0cbc38480e526790efe6ee85571b9d0c160958fda8487082419783a30c6e090c19783a30552003c6568005071a0c14035823b0b2d0a9e00795b48487003c002838d054e01ac10f83bf04860f7c5fc8c1317a230e42d683eb0ba10f7eae384608487) (q (ReplayFast.packedGroup 6 0x15742758259264a3cd429087d70ec21a7ca3385c706e6511a02cc059287e01e43dc849e80f30164a1f82610482555c2ae82590626127c03c83108eb75a64384cef520b63bca02cc2610482555c2ae825d04b20164315863b050e0c7c089913a8c571c243154363ad5a399c1b181c31d6509062b18b8c80b3097412c80590c76090202cc6b704c21b0c20981f704b2016447194dd0b1a127c4db87951002519ca4f875b1212241430b903e80b3097412c8287063e041402c47d78b1a13ac1ef949f20651f4e25e866a8f9f0ce489447cdac723ada02cc05906251f16012903a8cc31a6c33043639cce33941ab83631c2a4d7408c93a68f773fa47a68db3057a326a3d2cf7709623dfa3cac8a902d11dee7098e0f083638423b0c58d0cc61a54646904085a3270c16845a78b4e1a9236fc0950dbd1d6e486887312a91d3693596a308260f6c2ba473dad463a4c24a45c79a3e171cab182848cf7312caed867b18891cde2bf95112b6d1cae4bf895085e31a7c0a48fb305e259c2384c6b70c0e0924a6e81548e0f558c7e4400f8d72003a37dc22314d90c4618884ea8df3152c29746df8d6e09841bd90d303ce17fc3e281688dab0984002867d26da5aa414146c38a965922356c5630a3e42e2353c86d2941195e19b86568d23434cae2468f8d6e198634f86a32dc518de31b80052d5a19f4b3394da829305240d2463784c237ec5ff837b10f210445bc4331a64a051409f8b97066113d627f9317197643ac27a40958d6e1b3c13090ef0b7a2b74b7188bb066a02540f7844701b60a0c4e188eb0c6d025613085bd0bfe1984b7183350d462b7426380050aba1be487f85210042152c583927b1ba637ac165937f012a03446d546378b7a098435c8c2d06f6495c31b468ba61a20f233fc34b1b3e0514291467d8672047c326466d943e183452246679442088c539465da1fe127232cc2cd05050cce1998c0f17390dde1bb80368caf08b442a465393863c3a327c80f1ec119361308bfe8c77015c12446378d7209846f785fe801f003c5ff46359f8e190c26181de8c570a0c143825d063e439cb79461f8d0e126a30dc29f2b99186605581548c2b038c072866c8c1f02ac11b807b028a0162303c031066e096456445fb8a362db429145ef88da12522f5c8b7092917a664084948bcf0924107924a819b03342ecc46d006d0d96b4b869f06c9173e272913a8a6b14d403f4597828a532a2b0c561205e38b22b0c1c3038e39a22abc0ff01ee338a2a3d43f093914d6086913a86cb11bc8e98d8b1c8e0d9228bc11f29b514561cf833d29b5144e82b85e91f1d138615183a089a716b43f6447f88de204c127446989fe5a5a1dac6e900e90e1e19d838687334bd489c9440872b16f46e2438d8ace438a1c4c5ad0446173a1c3c5c5105d0dde01688c085631704158422f86b608ba1a9c4c307290d2e280851a84cb0ce413240cd827e1b7a051c0cd01450cbe002924282a7014c0a942c3883e1932158c33b1ba90a9e0468d44848f014c37d423b8afe31da117c2e9111100fe21c803e845706ec31a421b87d60f9c5c0420989f247f20fec0e72279069627f8fee82ab05140da414983ae52820a3c0d12bf5050e05289ea828322345cb413dad4631bc3204129967a2d8422d8b5481b306940a387cc814f0154748406b8d4204a2032c44b08a212dc3f1400f823e2b22002c0050412003c19686b90fe90016035838d014e32b419791032c6e1c1c00786b7000a3764694813d0455001603580a7071a440c117832f0e0e266c032806b001e1b3c05386b7071a58dc881823b065e1c1c656945d000a0ed42fd880b03fa186c0fb825d04d209b4091837f07465a5c1dc91250b1a2b8c6f8814106ee03620a0c969293d0196007806b071a029c0329636814f01ac1c6945d000a029c00785e72a2e1b3c35b87e5071204ac0a1821f045e569410d8d290d9a198c29b82b101b226b4461851309f6294c61094e117f503662c6904320b64102053c155001e029c032806b0d6e0cb41c6945d0bf6145c06c406580d61adc19685e7071a00140a0814915920964032415580d60e34a2e8005001e179c19686cf02aa091c28b95570b1a07dc89b81fd1f4e3e8482d8dd10c75091e0aa800f0bf601aa0aac00f00d605540e6c5592aad0556002806b001e1adc367832d071a4ee405381410292091a053c06b0daa003a035c155001e0e1c2f3832f195a0014368806b1a5204b4a4b846d0cb21a0424d80a706a501ae00781550bce5b74117832f1336003c1c3800502aa179cb6e822f226e01ac1b081cd047605342af81232d2e3f720aac2a7000a05540e6800f070e1f94b6e812b028608bcad283611a5211a4158cccb08d615ea153c89702ab05540e682c284bf0fe44ab4155800a0a9c117823b0bb2050474a800f0bce05540028b4f001e0e1c0e6851f0ac63f7211ed64d174105560e68155054e087c11e8c3901be155a0aac1cd0bb20b0c002800f070e179c0a08149056208bcb6e40d99f6a1dec1cc4065841a22341a54023803e02ca002c20901b2008c656832f220658dc6ec8d2902aa04f403280050d6e08ae9558a010d6e1b3c564812d04da170c366855d106a3aa431e40658412008c197815501b204b410480d9004637640e6825f2039008e06c8209000a179c19687e51b965b740a1813d045e) (ReplayFast.packedGroup 6 0x3a8c04281d51ee6038c029808b1efe070408f8357066a0cdc1968d9902960f440cd8027102e3d945408393032e2c742b48f7907b23ddc3d294072755065e1c980850ec6065a40bd52d0555204e2ce8f7a90230494a71480f8b3a3dfa406c82d024a05a2405c195023a3932404c7ab1d45201e2cf8f7a9007481476847d79da21f5c65b46c189521b023f1ccbb0fc63dec7bf859d1da2042408782848feb1bac47947ed8e021fae0dd8ea28fcb10e47c047e3821a044c14247db838206fc7bf88d91ee51f5e416817d2356380a3e7c82d02fa47fc70147c9816250421b2c36502591f162ff8603098e4e423ddc5bd0d1910362068a548c8b11c432241aba50a06aa3cac0a52df620421e4d193043e0f24b75925885370a6c169477ba0823e2473641318ef626740988a6a8ef72a744a789c480d301a469d476592c613544c9476187aa1224394962101391d6e25d8874842f085c1d1425f84be0aca3a6c01f2da11c1e043928e8dbf0fdc36f827104ee32fc7a68f81233e410a36fcceb0bc233a2360c67109b51a4601b8d9915051a3e0a28d6a8cfb07646c4466d8b6a1ad47ce46378a4a14c4743462b836a07da203c01b080d184e36086a91731171e08c8cc28aab1a64350931f1f6515267cb85271ca1147e031808909561c0a27ac60907e111c60f289bc881b07944df42af825a0aba1e6cce119ce15a464543b9800a0e3a1b9c0d301c607ec0db436782f205ec655436386c64a5c1b3437198b64aa462a43678e3a0d521b1c12d2c7109f613e841f0872328a1aac20f000a0922198c64906a90c5e34d86cc861b106c40f42f181fe450c8e482b509060402172c7170ee614c425887c91a0d0b36a1a89fb256219aa159c5491bd101a65be806884fb3c142168ca084bf22143fd42559726086c5ba4241aca20e7a0add4352a7502566fb8ca502e638f203cc0e923f607441af4059896a12cc81340078482001c1ab809500b2177c877851f1efa3f7433080790cfa22740cd8aeb02a24db45bb901900723d246d783150906056cb548ce482b75c2407696fd0e8101e6877851f1fba4ca470a86371251016604a800700f204ac0ad851f00b23f74330874d04aa146c80c831516122e14027853482b70254aab4079aaae147c7ee80790e9a409204ac0070ac6157435b86cf02b6025436f82b3001e1a8462e8b792ae61034725415b800e158c35b855d02b6097c13e804f027e01fc56480d301a20cd4172427da87e06d212fc15b0ac61adc003825f2d56013c2a58dd682b7001c2b1868f05e21adc30386cf0aba09f4159815b028a04fc01b8ac90d420cd411282cd029211c41bd92bb29410b361428283062e0b3438383110b8d0ace347852084fb001c2b186b70566152c0ad828313864474722415b8d6e181c367863b04fa23ac34891ff02b6467212fc25f0ac50bc643b841521ea039c07282e587821a42159c563000e097e34785210ab9001e00382418d7a158cac887c4800f001c120831907721b3c2b1851f06323f9c15a8fdd0cde098412e825919ca03dc12f80591c921d3466582550486402c16f830d0eb21bac80c8b85008201ca02cc51f0ac601642a584132049097e7ee93291c2a0d8c4944241800e1b3c28f856304c20904138826d287e40ecb1d866d147d090600386cf0a3e158c7ee826104b2090203cd3291c2a01e42aa42418a3e158c3a6902500b219fc2aa80791c2a18ec7a48b8517122e4203cca7113120fe455340598a3e158c0fb8ef1079a3d9c0f6825f0c25001e02c84f504c20904aab855d0d6e001c27582b504ba096403c819b05e214640a2813f1e6a0d9c0a4874d0662095433182b30d2a090c6758fc3205639b481b9011203e010407c808705ca12940e491c686cf13ac2c687d70ec232346a18ce7203640cc1b8804101f201cc6e886e90dfe1bd404d8db085e3098412095570aba5ab4992836680f30904aab855d0d6e13ac03c854b1e6a2564315814906e6270c17896de86e707dc7638287062e1b841b989bb165e05dc384ccb10b963372315c1f70b1a1c2464689bb207e406c6e885cb023e270c7a5407983ee13ac03c81490e9a519c4fb895880f313ac79a80788b8f27dc3b0436789d616343eb837928d63b0c64642f189fe46443e7884105e1001e1b3800709eb09c41dcc26d2e390d9e6448105936e4614703400784c20904aab855d0d6e097436181050a32001c4db91ff06ce270c88e87cf06fe4c741e04367936e098412e8287015221246e3831100a60b240a586410f9d001e361841303ee090435b835713ee127c029814b1b32045c08f91910f9e4c747d984f5078253a43848c8d0372001c673901b1cd237441b3410584c20904aab855d03ee4c942c6875a80f307dc2c68709191a339c70b817d12b10166130824100b2555c03c943f020a06d48c081b2820b50fc13682710aba090435b84eb020a152cb55804f082636641bf807f24ae0ee40d28cbb0f76416c2e3410583ee50fc13682410d6e13ac99285210b1a1c2435189bb0caa0414646903f0b8f3d2c6d8901b0eca40ca082cebf0ef6183430b8613128901e613082412aae157412e825900f218ac31d828721ce0c7c08281b280f30984275825d04b207dc03c863b0a963e54143841311d60c7c8ff8cbb000e5a641b9cec91ae23bac3b28eee80f307dc13082412aae))) (q (ReplayFast.packedGroup 6 0x3dec6e0933b03fe43ccb338f7f1c9a234408e9682841704ac0078ed11efa05d472690ed03e606d20fac0a7050507ce0288f7b001e3b440f981ad1c0607d465b817312f639320fac00f1da207cc0d68e0300a23deca1f84491efa05d4b568e4c83e7003c76887e303ea07cc65b800f1da2073c72681732412380a0f9c0511ef6003c768943f009a11240028f7d0bf6053c8768e0302ea3932028c051001e07dc768405180a2003c76887e3035a380c0f98cb702e6473472641f383e63ddc03187e300a2003c76881ad1c0608ac7268f7507a6013475181c3010a50fc20c84a50236005c0248f81033607ec6df81d11efe3dcc29887570eea1c9439c86d726c64a24a4c83f10b620cac105422b801e568c76841f380a2003c76881f3287e111c0028f7d048e380c0ba95a31c9907ce028800f1da208ac701920f00a2003c768822b1c06458c15a81ad196e3dd402080f900ba1f8c72685911efe3e0425381cb03e607447518f73010a0ae47b682df1e0d0ae616482659502331a115ccb71eea10cc07c800f1da205cc72694e300663a8c7c0822b24de5a8c6378f7f1ef23e0c2b48485293a289c360422b801e3b4465b81731c9a073c0b68f7529c608ac028808b0fc6102c13282979b0a0a12115cea302da198421990ff24e63de42628f7f0afa15a45c542298d9e2e7a028c0511ee9083e17a84c323f5064607987d1013906067be8da10302599c701405180a201ce2188f8080a3361c245804709960144039820f0322023c7bc849907aa0fbc002850b0056006c41381510266380a0c8c303196e017424580f3001e3b440cf81910dd21bc437586f50f26497c3d484db03360ad433791db1dba06e47b988e1106e0afa107c051196e361c04fc771101901ce0288cb71eda361c3fa848b0dee1e0c3c787a928f60a5c15a82b91e5e3e0c7b2820f11060bec1568f790c4e231a028cd8700e601440278f2f1c063e042e5848b008e08a439d876d2932027c1fa42298dee497c103c1a11d450816a718e4c80e71f8c03f8d870916011c0798f8100e609dc79785cb040a3e0c33886c10f1e45f43b6879b0fbe0fd43128f770a9e111c7be4205801e3b447c0800b0fc601fc0398d8704ee3cbc75185cb000a01b42458047099629dc7bf82050e761db4a4c83f5002a0f4c28582291eee04cc2238e03257228ca102c6f724be06842cc818c833f12a42538f8314ee3dfa04fc015026608a2039cf81000a361c7b6827f1d4619dc005848b01e6003c76887e300e622cc14b84db1ef23e0c25084a703be3dfc7b983c50ece0bec0cd85511ec901ce245804701e61e3c3c6876d0dea497c04f819b03420ad415c8e031eca053c1aa850b0b920fd2007c7e3001e32dc0398e4d02f205c47be8e030192232c7bb8f751ef60f4c20d80fd1f023a8c08e82071b0e067c245925f013608ac102859d0dfa4a9c7b687931165081e0398e4d02e2380c0078cb7009e1f8c0bc8f7d1eea232c7bd80c91eee0f4c20d80fd1d46047404284a5037a017c00b8205065a0bc4914420580e639340b88e03001e32dc3f181791efa3dd44658f7b01923ddc1e98ea3023a02147c0805f04ee3cbc02594990ed21dcc36987570496081410386af0a5a1a5a00bcf810fc6120c05b82b505e209dc9c780171e5e3d941f583ed0406298a178cf811eda09fc33b82f10596378a00bc277271e3cbc7b2804b0b96080c00b432d810a3e047b6827f0cee0bc426d82df05b61e347b98f650e4a083c16592452245026e245881a80e7003c65b87e31d4601cc701819d023605fc7be8f75013600ac00e807f083211242238f7b1f023ddc07e83d3051e0aae7bb8063094a1f8c0eb96b7004a0a4c6ba80191ee645647b242939eee3e0c65f934f0ce2188a147c7e30136007403f84490313203c7bd409ba34e3dfc04d84491025026e8d38f7f1c061f8c7ba80491d4606740ee937f287e01fc6c381af004203bc3b08f791f023cbc8d38f750b9605a40b590ff01ca19847bb89a1083e4bdc4e34073823e003c65b80052d5204ac0ab926502d6541428d85370311003e0ee806d02fa060c4168e031efa047c3eb8f7f013601cc0b58169001e039420a8443102501ce04d806d03ba060c7be87d71efe05f4701882d023e03d47bb8ea3052601cc0c9850b29423dd4a03804107a600140a5854b00a6361c0cf87611036122c7bc84830e8e3dea0c9c005029d01ce0ea839f023e01b47ba940702d60d5ca82837d0aee1adc2af8ea30f4a3dfc0ee81b30a16066c0ea8f7301c63ddc0e080f500ba01b41478193102e01040ea80e501ea0aac3748072855700d47b9873911f6120c23c93931ef246f47b6428f9eee010407a828e852701b40ee87ce851f4b8493b41978ec23de204dc06d03ba1f5c7bf817d1c0620b407a86a30d3a1a843b18d87007620bc1ab836f066a0cdc1968f731eea20ec1498f770f4a0da4751803b1efe070407a819f0ec23de47b9803b1efe0174147809b03273d9454081968137020c1558193056a3e0c04d82ed0eed0a4e08f816901ae3a8c0cf87611ef20f64b5188a30bfe3cbc0c982931ec920ee7ba803b00da1064a03843321fe3dec92e8f790a963a8c0cd8760905f01b40ee817d1c064844416481f800a0542147cf7507a60a3c1fe480d8de223ca3b1c06d03ba1f5c0be8e03105a03d402e880d2422) (q (ReplayFast.packedGroup 6 0x3d4183c70d1ee90bee0288e4d1c06046c0078f7524a21c2c38b9469119e3dda122c0fb23d1053646895f524a1048e3f4828482433df4064c4351f010306020861c80a3003c0288245083203247ba814d05f6066c09184830926361c0238163196e232c22281211efa3ddc72685290182027437b871b032d030612280c9001e106417d819b0246120c0a684931b0e3dd40238163196e11147bb88cb1efa01440908e4d0a520304195944482c723dc07691a2824703240a684b70fc613c4028816302463df20b1c8cb1aed05367ba8245083201447bc8163023e048465b8f81060e05340298057066e361a183cf7500a2058c0908cb700823de41228419001e066c1838d8711ee03b424491a2860f058c08f8051000a2dda0b1ce4d1ef2058c1838f7c866f3cbc2e5909282c73dd40648245001e232c2218cb71eee12ac5ca80c9048a110c7bb84ab119632dc7c0805f01123dd420c85311efe12ec0b1819b10060bc60208f7700be003c07a81bd2d8a46c47cc86e7197e1c8c3d088d91ee60eac9b18ea282c7032425d824508863ddc2558f75119632dc0208f8107aa022420c87e305e21b9c3b9877f2d7e177c65f88d91ee6164476888e51eda4b2c342862702c613c2183ce4d060e149c7bf853700a20d842c6953f0d990c1e7268f790192091420c800f060e11147bb967d06571de48828196860f39347ba82450832003c65b804105e21b9c38b819685e332dc007807482471b3c1b040c981923df47bd859f1da2048c7bf81d305271f8c0fd41618ee61c5c1fe801302c107c62cc8f7a82473dec06485991ef9048608f804f103d03267bd82450832014400787e305e23b447ba81f1196e03247bb8f81000a0f4c00596a90242048c2ce8f7f0abe1af4149858d1aea09447b990d30ff107c617d800f1eea5be437887930dce1c8c38b806d1da203f4122841900a2066c94e8d871d4602140dd859d1efe46ac2af8e4d0d9e226cb6581f10fb2431217dc05103250bc67bd8f75048a106402887e305e232dc0648f771f0200141e984a5029e066c0d68d87008e122c92f819106d21bdc125876d09e90bc60fb800f033606b494e8d8683e303f40078cb700ba0104b7c81f10dce133c3d082d9060e3db4a558282848b091402889651ef909162ae8051848a3df402882bf9ef61f8c2cf85991da20ae64d58f7e848b01447bd850b001e1f8c28c8f7505f61564122848305e232dc0648f771f020cdc1b4824b197e0cac15c868304fd0ae63f1850b00a23dec28c8f7505f6091424182f1196e03247c08f7706d2092c65f800f0ab20cdc19591450986177c3ab800b057e58a415c436987a61dd48be87390f1e526479782771eda03fc33b830c86570cacb7a8982866f14eca86932e8657182c1cb42f185e2003c07c80412df21ba437887390f2623ec1f783f51eee0f441ea8f791f02023cb5186c10b963e0c79792b90bea228a17dc32b09060bea195c0511ef63dd4178850b001e1f8cb2f8cb700825be4374873911f60fbc7bb83d521fe3de2178c7e3083610cc7bb80c9196d0916122800f12f1091629b80511ef6003c17d8559048a4c0c4b042459eea0cac7bb83d3094a018c2ac8419001e1f8c24584851b0e022c37f80530dc202dc768819b027e3a8c04281bb066e32dc00b82f11f02091408e82771c9a3cbc90885cb004a260a19bc1bb001e5be437387230b3a3dfc8d58e4d0a5a15b4b65432b8ab23dd428c800f0fc6111c65b8f812df2002c37387230656122c2428d871ef21bfc02986e121c60f64a9296a31da2066c09f8567072a3a8ca50929b0376202a195c00f124a258217dc0511ef6003c2b186cf07bd0146028933b057d014602885190af60afa15cc519001e052472685311efe4aec7b9837b0d76228c71d87f880a30ae47be800f00a21f8c25b84ed1f0215644928994857f003c2c6949f1efd0ae602884b70a6e4cec95e851a8417166c76841f3924a31120cbc89b1d45014624180511da2065c7be800f1eea223428d933b0d361a7c35181230cc205ac72681f3041632dc027844518123e043668f770c0614a44b98b1312ed082e20c8f7d0906142c020861d0dce1ba438b873907de004c3d785270b1a3dfa0f9cf7d001e1ee44918f771aae5ae20cbc50b119632dc7ba87e501ea065c020800f00e21ba439c88fb07de3ddc1e8925c832f01040078419088601c47bb81818dd21ce447d40518906142c007805108323dd444696671c9a06042248443196e3e047bb804111f61da43b8877305ca1bc43ef8f7f13a63e0c53b8f6c8303599c726812b001e3df428d933b0cc243cc7bf8ea30a4e226c49780050e3207dc490872503364edc9b140518f7201446bb953a80a312dc7fd910c801f003c768820b196e06040078ed103ee066c0288f7b03e6361c1058cb7007603b47518f751aee065c20c844311e63e041428f770dce1ba41e987730dea4d3c04e8f8309062f8a0cbc1f31b0e082c65b803b01da01447bd87e321d613cc7bf84b7032d082e0288f7b001e3b441058449119608ae1158ddf0ac908ae367815a841701447bd800f1da2082c70187b9009e11140028f811eee002c11596a905723b6ca8842b980a23dec0078ed121e63e047be800f1da23dfc1cd86cf21de3a0c1668cbe8457003c7688ea31eea0f4c0318f7d03e6361c023808300a2) (ReplayFast.packedGroup 6 0x3c3f18f7b002e32dc02e80f92df21b9c39180bd03423ddc25f83d92d463e040918e4d033e03a41e281b903a23dfc75193a91ee6129c64b82ed15020ec47c186390332159c240419f8fc6003c0478f7b002e06847bb84bf2d46048c7268f75196e5be437580e31ef632dc07c805d0fc60a5c7b981c9050a067c6c688e11ec9048e0e7816d024647ea0d0c00f1eea005c65b96f90de21e4c37387730dd603e402e81671b0e092c0d08e4d29c6073c00e8ea3010a07140e38f7f098248120e2c4a51eea023c3f1870305b203a42618f830e0e192c1708f65061a3db4241938e8343129405e800f1eea005c65b96f90dce1c5c37580f900ba1f8c6838f7f078a3a8c16c808503861c0a05ec0511c06045c08c8204802f059c6c38f75002a023c3f1804d00fe10642238f771f02018c1e984a5002e0da426783ff197e130c0ef80bd1ee61c5c0d08f6d01fe19dc16f875f056a1b94751819b038a0cb20d0c08f001e1f8c1078a771c9a341c7bf40bd87a6014470180490ed21e2ca4c83f11e5e182413b830d01fe3db200bc0150fc6059c6c3804d00fe111c7bb84a51eea0f4c0318f810832023c0288e03090602d40cd8ea3010a046c00b80bd038e070c7bf82ab1c99059e00a80511c063a8c0d080430276059c20c90ff280d059e02880151c063a8c0d08043027632dc7ba8049001e058c241839a8277112411540f7883e3e0205ccd070a621c843be9276802b3dd405c819b01ee0f6425f8ea3002a3dfc0e380511c06046c1038d871efa003c928870b0e4606542b3813b08f102e61038d870172013400a8f7f1efa1f8c05a813b892607c207bc2071b0e02e402680151efe3df40288e030fc63ddc29280f7016a120c2498f7b1eea1d5cb80967481ef00547bf8f7d1eee01447018ea30236003c0cd814d1ee902e600a8f7f040e361c22b87e3196e082c1b080f71ef63db425b84930d0e13c205bc7e303f1005605b82071b0e005405880511c063a8c3f180b9033a164476840b9840e361c05b801501623dd43f182fb1da21d9c1e2401580a2380c7be82071b0e02dc7ba850f0092124c7bd842f0a46120c751811b001e1f8c05c80b30336494417d870b0e261c543888ed1231e1c8c3ae87710dda0f141fa83ef2df20b642e48015196e04ec13b83551eda3d947c080ff23d619dc1e5830e827701441038d87016e148c7ba87e31c063a8c08d848309263dec05c80b30336003c7be9251009210bc28787150ee20fd479785cb1f0102e60288e031efa143c024842f001e013402a8cb71e5e5be43748739229a0fd409d8223122902de26080511c063a8c08d82071b0e3df400787e31eea059c05c80b70202066c0108cb724a21c3423c870b017a159c930416780a2380c7ba804909823a8c08d8085040e361c7be800f0fc60ad40b38021009a015423c95e9196e3cbc2b3862700ba10dc3d58ed1078a0b6414e8f6504060a543a786eb0db25be403883d31ef607d47bb41679eea15cc26080511c063a8c08d82071b0e3df400787e3016a066c928870b0e460bec768846108fa1f0cb488567032a070c0e28e4d1ee649c40b342fb80a2380c7be8ea30236003c928870f0b3e3dec18081d705f51186313819b0ae61304751808f00a21f8c0d883c503a60a747b2928b1ee635d47f7846086c332dc07c820a840f3a8c1038ed109163dfc0288e030346010c7be82fb03ae0c04387836086031ccc18042079efa01447018207196e03b475181a1060d081e25a83d921ba081a25acf771efa0144701800f040e3dd42878edb1efe23443ba914d10f63a8a103c0511c06081c021448b8b363df20fac49321fe111465b80f703ea3db2105cf7d1ef2082c0f843ed80a2380c0e788091da1082e7be80511c0632dc01e800f0fc612dc1f684ed083201c437387730e2e1e7c4698e4d096e1f8c2788f7d1eea23447bb95250416189c337808f0fc647ec16c865b1f0612d432843ed80a2380c01e800f0906124c6c38f75086e081c0b14191abfe15da04dc2bd05c219cc44040439ef63dd40398f7b1eea497c37b870f001e4a7465b80511c06010c1f68f7d0136142c267813703223ddc223855c8323497c37b876d22fa1bcc245808300c606441e9824b07e21b4c110c22129c1133e0288e030953046c751409ba4be1bdc38780f30086026c009813887db497c37b870f01e6143c928801301350646252848b083606421cdc0511c063a8c0d08cb701da003c3f18f75253a1c347bd8f7d096e32e42788f77280e0f4c47b8f810dce1dcc17786811f050e5e0288e032cca1c6437a88b509123dd219bc493066e361c37b870f1d4601447018449001e31ec43d406f80a201bc701437d80a2380c007837d196e00f407a83970e661baca038070872f3ddc1be8cb701ea0144701803d1d46067425b8457001e1f8c276841900e21eac7ba86e70dd643143b987170602226c93b8e4d03ae1e921bec4b70fc61124276436180a2380c0ce811b001e3df49288f74866f01447018483092622d46c343018fc6371c25b80511c061c9c90a83011eda3634179882a86030144701811b03761c9c0ca85670fc6371c1808f83001e09147b982f9066e3df41b08f7707b2110c88d935f0b7a4aa21b0c1bb010a018c2598114866f12dc2cd858f1efd0c0600782f506023db41228f7285f7014470182fb196e))))) (q (q (q (ReplayFast.packedGroup 6 0x380c0cd81a32e26361a021c7e305be0b6c1708f731eca3e0c046921a8047030c16c80151ef23dd41ea80511c06012400484ad0382022400781192cca1b7438c8781002232dc1cb8d8700463db416d8f6504fe0b2c1b186e4804701340ff80151ef209dc79782031eca0b249c782ad0906189c22f4011a20a1bb403740099eea008c00a8f79001200447be80511c06010c65b803d0c3a1ba439c850f07aa0fbc22c880880873dfc01180151ef200242558f7709463dec0088f7d00a2380c2228f750a1e010c0eb926b24ba43bc019943d1f022dfc012816e808701447018f7d0a1e00547bc800f1c9a0464a1f80ef1b0d00467be80c91ee900267ba80231efa03240118f7d00a2380c0048cb701ea3a8c0ce83068013022c7b980231efa00547bc80511c06010c004801105be3db413b8f2f1d46046c0ce8f811eea172c1ea87ad19a61dc438a400980463df400a8f7900a2380c00480a71ef63dd428784850245029e0318f771efa0144701844524ba3dd4a1e850f1115010e0118f7d00a2380c00780fb1eda3e0413b8f2f0bba3dd42e585230a1e259a008c0111f06022c7b980231efa01447018121037e00547bc80890e021bd43d0872f0086361c381876d001e09147b68f81014e3dd2021c1bf00a2380c00781a300864b6c12282b5018a3db2008cf7501163dcc17681bf00463df400a8f7901120144701850f018232dc008800900c63ddc07b8123090a3dec29184451115048e00a8f7907aa01447018049001e0fbc3b78711027204860ce8ea281ef008c09040ef89121ef2008c0231efa032400a8f790112008c7be808b1ee606fc17680c1196e0144701850f002203f407780fb1ef6361c7b68f81014e1da43b987df1eee111413b8f2f0bba148c3db40a7802a3de41ea80511c06143c0248cd307de172c24180a71e5d004600a8f79011206fc17680c1196e0f540288e030a1e012400787030e0238c4387876d22fe1cbc1f784830912361c02692cd0202066c15a824524a23db4008938f08023d92060c05d086e03d489f80c08117008c7be8f7f002a3de40288e030fc6076407b84bb1b123d947ba80490a1e0f540918cb700ba10dc07a80c10dd21bac39c83ef0912361c0458d751f061fac383412380a2380c0118f7d1eea143c7bf80151ef2003c0918f8321ee361c24484a90f79048e0288e031eea01247bf81d90fc603dc25d8d891eca008c0ee80151ef20b9c0918d6f01163a8c0d788011b0e1ecc244916482473db47b282e7002a3de4314864700a2380c7be8f750a1e3e0421a867302463ddc22285230c822dea091c7df0bc2274207bc023100e3df2011c1231efe008c7bb80f71ee9048e0918f7e8087014470181a30085048e09180151ef2008c7bb83d709563dd40b183ff031204dc07a80fb1eda212436f4137831212ec00a8f7900463ddc25583d702463dd409b87310e32014470180630112003c3f187eb0e020b640cf8e4d0232057c0d0808b0eb63dcc75183af231106863f1818909760054091849d09d9067e0eb9174831300547bc80231eee12ac1eb81231eea04dc3c6816307fe018c0448f7b01fa1f643f6866f0bbe0b6432593391f05058e09180151ef2008c7bb83d709561dd409bc781002a3de43f181371ef612ec27684832122117209bc78121225272091c419002a3de40118f770956018c04480511c06003c3f18f75024612ec2248cb71f0203d47cc91b1001632fc37387db0f420b6407481d71d4639340ce82f08247008c7ba84191eee3e042278ea3001600547bc8f7b090a03f40288e0300920f5c25580630112003c3f1811b033a010c6c3813711661b040918f6d1f063cbc17a8d7518ca172c7b987692876456436986271eca07fc16482ac826f06740dd811b090a01241eb806301121e3c3c6917d0e1e1db436c87252cfa092c09b83f1064e16c40ca84fd260d048e00a8f79116609dc7b64023802a3de404480511c06003c3f18f7500920f540118f7b01fa128c24281230832111c65b8f812df251cc37386f10b961c8c3bf87931e5e117c45986271d463db4163811b037648548d9874b051a3d92091c4c5081e0f6c00a80bd8af61632011c4c50886005e279840f0a5e520a00ac0511c06005400b8ed10046361c0d180431972008c6c380171da2014470181a300863dd40248015001e0df42418337196e501c0b14023817a124c7bd80171da2203c0118f77002e3b4400a80511c0643fc20c84471d4632dc84887aa8047005c76880bd09263dec24180511c063dd40078ea3010a046c0dd819d0342067c0c48123011e1f8c16c80e903b23dcc1768a8105be3e0c7b686390592008c15641a1883612941e9806301fa01243d087032392455c385876922fa04dc1f882210495062605e84931ef6005c4078ed0824702f42498f7b002e3b44260880e817b02f47bd80171da200540288e03024606247bb90e321fe159c2238ea30f5632da0c4c189196e4b340cfc01700a206c20c4c0bd1ef63dd40c4857f002e3b440288e0308ae003cb7c86e70ee61c8c3ab8ea3023606ec0ce90c30329062600b8ed1017a06220b3c28f1c99048e7ba8419083643fc7bb40bd802e3b4400a8cb906f9005e0288e031eea012400a87e302ce361c00b84b70926229490e84f11eee10642248f810d023e0c3ef8cb7001e5c0a00bcf75011e) (q (ReplayFast.packedGroup 6 0x5ce7048e5702e6333a0ffd1210f9907d64e781e9167907c605883111911079656281ed126502562888094801f0ef4007402d805a00ac0dd41df806a17140ef41c1811a07020efc2a10381072601b8d952dad071e7758ef50b963b220e2c2790609070e04785d8838318fc3f88642837700dcad2814a82cf3c941b3816683473f8c80283c71dd906865b294fd13f9067e30d812c832f148c28d944b0d1d06463558c1c8313166c32741838a46013c2fd40d381a646a20b7c53f0a8625620b3cc850306390a0b1c92b222224e2008c0110fe505862098415006a0f8a0a6c6f9081d04ee304860d173d04e6ac485a0826f2d3c27187a6826304c448081e9122504c60f681e5132d048e09994ec82430e2c00281cd000d029e13e80a68117022c1b5411b837e0912080c5c104c501be354806e81ef070cb6540ef845a0ac2064d5b1155d000e32f8002818f170c41940c38b7a031a060c0c1170d024e5c98acd01261752060d3091741024e06180930682084c2ee821f069204ac3da8130812717742da92970cc61a5434c80c301820cd411c80c90126410c7f5802504d2311443b8f40812709d41359001004a311432a809281932e7c0648b370612287a064c0250c25030e06092970bba1b3c1c58b9f0d6e08e4a6183a716724ddc51040c18bba087c8c98b0a817f246c5018133145d02e6590893702ba2ad2053cf151e1a108465540a3814615644ca40a39cc6307a045c0511b8501ce208838480df1abc60e405180a201cc045806f003e0cd44cd407388de028c723831c80df029c367800500a20d94148808b00de1254723849d0996138c34384df0dca0154140912105fa01cc1ce406f8522022c02880b9014e00141b285f70d9e007c4cd832108ae02fc1d383a1051232bc61c92eb00dd02fe65782188117001404540a7800a02fc19a84ff2d2e0144053801f133502fe00293250d9e029c029804f27aa127c1c78fd8814f13fcb4b808b80a20d94053820c80e71a8c039857f011502e60188bba816f32fc63940a797fa0a44233846b257636541cf40a3852211bc1268d3f1c8e0aa434080a30bd9022e98b96f680e753e42d0406f93f22ab4a8c8bf080a30144148806f015e15ec35196d71995014618c805108d6023c4e1807185ae0b3c057829f006d0146028846b08ce007495d8d9280a30144a8893fb0aea141403780af06ed01be723849b0c3e0a6c26f405188fe00145fe404da42257fc2904043820206ca01fc03500420922011c0ab05a50066b5b8190802f2f4c2a68970802b08ec69995ce8023131c25e844a801f58ac77440099eea006420c80511c06005c65b803d001e0ed40288e0300123df4287800f002e32dc00a8f7907aa006401e84191f0200fc79787e30e7245341f784830912361c4f9819b09524942004c019083201447018017196e00f400880091da200547bc8089001e1f8c2218f7b1f023dd407c96f9090a002c1ea94730dce1bc42e5877f0f263cbc4d1949d11661b0431385671eda3e0c16390f1098e077c7bf8f730b0a099200cc0191eea005c3f28cb68033003c4ac401780323df400b82be8033005c7bd8011002a003c223943f1eea121c24c80731295005e0048ed100a204ec0288e031efa3dd42878011088a12e43f18f811ca610d4291892516fd00460048ed10022073c14940119eee002476887e31c9a004429882b88023004400a8f791eee008c38c8781134e005cb438f7e802f393401187190e4a005c021819b1d46002476881d30fc600647b280511c06046400791ad25120e449198f72802f3ddc00a8f7907ae12ac7268017014e1012021c0091da2074c05b40239c9a003c0cb4017801e0caa008c0511c06393408c80151ef23ddc25580091da2003c24180111ef63dd42448d87002e501c05c8edb1efd005e0288e03023200547bc84ab00123b44007804d259a43e40cd8ea31efa070c20e852924a205843854011802a3de42428f74801300244098009038200547bc80511c06003c7ba80490022008c00b84190892110c65b8f7701ea01c4375851e802f005c00a8f791eea0f5400480511c063a8c2b488cd0e5a1e24394848907ca361c3d5943f196d005e0288e031eea012400480151ef2003c751811b033a15a400b813880473df42cd8008802f1f544664011802232dc0048023002e1f8c02188451eed010e004857f00a2149429881671ef9005e22284491eee14947be4011817e0b640288e031eea012400a8f79001212b40078011002e106403886e701163ddc7cc82e51c9a010c0378f811eda002c12b8cbe811710640288e030fc6110c25c8f7d1f02234c0058e4d00de03a200bcf750fca01b404580511eea00243f180c11eee12e400b40c1801e01447018049017e01c437382d9002a3de425683f71f320b942ef8e4d00863db405386850fa5029e65f8f8080df00547bc968707d9008e05f8f75004632dc03787e5170d022e65b8f7500a2380c0078f7d0a1e10dc291894c80df01447018f75009200547bc8009095a003c20c80710dce1dcc93b8f770886122a011c00900461124245402380a2380c25480231c9a010c7b6806f1eca0b9c4248f8280df008c72680431eda0b647ba8009002a3de40288e03001e02344248f8305da3dcc0ea87b11eee01bc0a68f7d2952361c2448f81116a4b9c3ef406f80a2) (ReplayFast.packedGroup 6 0x14647b481f71dd6022c029814b072a045c08f81491dda04ec036818c8293110cb7f413b993a010471a835711f61da438b92550b1a3742045ceeb0a16120c20c849f1ae211242218047193a022c776409f800a1b0c28d81830cc2098491d408b813e23ea039c1ef039a01cc6ad8f69011604de4358522811700140f781cd00e63da4361955300a617ec29b8d5b0b4501ce0f781cd00e61ae40d28615026e1b42039c00503de22340fb81cd1ed213fc992808b0af6119c3a6814926761b0c0ff950d00e60ac424f8443057204ec89a963104865b7c17982d085730984a7f856f109e2574168826f1ded04eeb358c450cc6213c6648f1702763b62158c0050292014ca508f330f4644d4abe4073aa1a0014446814909fe4c9427184af0632014c3448f330f4617c403941ff83de07347b4932503fe12bc6058cbb294107fe0e68005056107be44682b909c626bc04581ef264a13fc0a49629027e24fc01b94a1034a3cb412c91350c2a17aca6c837a83df073444682b909c632242dd8005228a022c2c68d5b2236113c0f781ff1f7e40fc80d83290b963d2c13b803f1b4507be271827b29b2365c323848103de19ea15cc1cd0da1068610f83490571022e0e681a101160aee05882b7895e1b42045c005039a1b0c04586d08343073415b80ef000a04b4361955301220684045c08b228906867b4899505760afc65e83b303410afe2848a348577125c5a842b995224a0c53242b7839a0014028812d1ed20ac61588a0301922994a0e89a88563073499d9325025614dc27f82b705622d9494281a0856f28647908998856307349ed8cbd16b6546c2ee42ad80fa139422a42aba3fe05a42818520829b12e40a6428d8cba12e4acd425593ee024a11dc611012508a62a9809284431374b88421b87d2024a0f9c1e92a8e10ec2d241eb81fe07ac2d44159885e024a09dc5e503e5048e07a828c8183143c8884093855604ec0608b350276024c0608b050246256498c912e8183024c10d80c10246503c090815910a1024e10d812306ae03048c9821f0716024c2e4822104c2374c00d8120843700145398b812a4e2562091cb39000a03041148a73159a0c8c1a18a730436272c091823b17262b346b08666824729cc11d8b93159a2dd426a93e102560954091895884ab04e42bf94a1191908ee566832304425544a36421b84362b32110cb990277256409d823b159a00145398323167208845cd80c10d9e2e7cadf83430512087ca9895e284770d5c0028a73012608845cd813b01821b3c1988b9e844304ec59c82b104420cd41cc82ad1726030410f94e1045108860028a73055a2e4c44c813b01822c2c19286cf173e5384a7b8345043e04ac11d93230442095211dc00514e608ec4ac42b1959a0014539832316721ac41568b9302760ac45cf94f726864f8428684f7025614845c042b1800a29cc910821f16625bb458542ad95b204ee156813b0b92001453992f713de024a156c0c102761b3c5cf8b3914420c241568005159a29cc10d89cb025a5b9c58542ad8b920d5c002809314e504ee5c980c1055604ec51042ab800a29ca09dc3890d9e04ea10dd3e312b1048e5c0821b024507860e5853103c10a9e19d8b0e8427363c10982b71b390a76a6e863b0001093e2928d3c81c301a460a824f01c10a6ea1a91fa852f343c73d81771e25080e101800884131abc10442959ed2003a149d4952d11093e2fe8512810f06fc16f811b0e6a093a012c025010d0a460028a88851f0c841d2408381060b0a08ac08302290a3604191b284fb020c45040cb8106032a030c08300c1099604188b084c7020c8b3425781064e72127c0830e09093604187a08497020c38142458106450a11dcb39139604bc1a2911106420e64585423594d229ba119d33f281e54347668b4f0ac508b65ae8baf169508ae05d92ba8443077c2904219aa1a2b2a077cc0327d630a41158b8b043256e41168b5704422bb40028a9b11ae16341198235147625f40ae86db10ca150c4f68b270c1e3b046e08e851d0e03bc82d4235a7d630a41158b8b043256e461080051536088453f8aec84674fac3678c28843325f45ef800504322a6a116c0051536088457693eb185208ac5c58559174908869f58c2904562e2c11081cd17bd08ae1168c290456434411a8aec845b25f45ab86cf184e08ac0f69500845725f42a28c02844308840028a9a844325f410cd4531805084e6c7879105763cf2042c04125ad015602a8084841f148c2b1807b0625081e1038feb0cee40da103c6710ce63f92102c417016d080e81f85e5204d07c609593228107020c044c925010f0d1c362408381064bb44434083900a020c47e408589264cb2041c0830d9e23d440c82c1110d020e041820f040d020e10782050406022404196110425020e3678089010a020c04380d101ca357470381b50546364424094b9164a3b8c0f84213840a083c1018089010a020c0438d5d1ada381c0da82a3223622ac6b382a70426485c6a685311189084e87a943515290226a868c570111083e101950d0f920226044808711ba4bac478420d85aa06d49b6834d0465080e3678202841706cca5081d30349081e46a80850112021c2b8931510cd030e061824e840b1b3c05882038112020c47a848f113d077e28184ff0a02077c30c80368387125424f80ad0385))) (q (ReplayFast.packedGroup 6 0x392415181c32a1a02242d7829f0512040c0ec802701de4f2412841038546070ca8680890b5e0be404682892c3a2e0a052c319014a07447d640a5aa1a02240e880a5196a0b4c0e182890b5e07ec0888190814b040c0e880a503f5040e0e881f90222040c1698cb50512070ca8680890b5e0646a6b862e815f0b0ca9382be802354340e18089029201c40f985af0322024c008853f015d07ce2bf8c8705c9064603880a326760642051c5372be6028a008c2bb002207040f98e8e83230b9410e80ef060e070a057c5a3151a07d2038d50d00a215ac2c68bfd093a02bc24a8687032200c401a821100e106460078d6b15d505260a48191041701442c68bfd2cd106460a4814b848600940f841498292052c145847303e20f24121414b84a2052c10e8191294215fc4d282fc8323070c07782e523e9052e0a481910386543404485af05620ab45a9832302962754077414b8f865284105822b25360bf41dc83a102ba0b2c597414983e2070ca8680890b5e052400c825106860d1410f812b06320b3c14493c902950c360f682fc8293070c10e8335029203bc172830789fa43641284305aa7a0bf2180c5dd011106ae0f481aa8113022461c40198112006217ec08913290646044819083eb02240fa40bf811202fa17dc0891ed10bd60448c4485e70224b854129811204a211ec08904790bc6044833285cf022418a42e58112356a16dc089109d0b66044862085ab022447f42d1811223e2164c08916410b1e0448a90858702245d442c18112288a15fc08914f10aee0448bb48573022459e42b7811227f2159c08913310ac60448a64855f022454342ad81122b1214bc089145d0a560448a50851702245b4425981123132128c08917a1090e0448b32843b022460e420f81122bea101c08917f107fe0448b1883e3022455941ef811227020f2c0891369077e04489fe83b7022451a41c38112312a0e0c08913c506de3068092834b544407740a981624ccc64480a906320c420d0c4ff01dd060619a86a4810f03ec043415586e2024a0a9c4ff0a021a7c0e081de82974c94077414989fe09420a0c57501dd04eea5080ee82033c6485340dd83c604bc0d540cd81ba464a05ccab11326306c04fd45317ed022e80d90150ad23ab2039cc8f0ad233f202ac605089a024a026c3bb012500960f89110802302245a8400f800a022cad2800f0ab2507c34d80250116027c1568073077a0134367886f0b1a1a7cb93812b0cfe004412d8917115a102c05c84cb088a015424e9669035a4a64140821f077a0d2449595b70566581431840558996096caaf849300aa087c0d981dd0b4a0d24adb40b9804a003c026941f0a025c9c437849f092a06b424081db1bdd00460078559283e01cc012804d10de163428080ef0d9e48ec13c8273032e004405684452dfd02b61de80e10c621ffc2c08fa8813f003c2ac8317283d01ce0079727028a507c280886f00e6020441e408b801e5c9ca0f869b0d3e5b3402b85030ab21d340a98183004a0134367850109ee04ac43780ef2b723b8c24f849d08ae48ec877805504de0b5c045949f0ad9022e0fb80ef18e2022cadb856c811703bc9f090c526222b8202acd1705020b541a7401995660c94599400f8032003c012858d01160ef402a408b995e356a02ac3b908e6403200cc00f0032022c2e7888d0a42592434f8503013e0c4c02a888d036e554c6c982a90c69027e05681b481170064446800f027e0514039867f0d1e00dc15b80b1025a11b42f78b97168101ce01a8055054e554a02ac0b1054e04b200cc00f0b1a009400c8d5b07723da40fb8ef280330094657400f804a003c36880510d4e0152007c2bb0da24cec1b280a3264a11a40128019095e06b40d28caf077258ac1de800f01c639740f282af017205747dc8c17051628d202accaf07720a52024cecf1d1615a47654025804a01cc446804908d208840e68055092a26bc2f7893f0116311420b844f0b1a356c04f869f09ce050204fc09f0a4204fc0e182591f5218e410e82790405027e34d8d6b04b2181c7d482790c720872045c45701de07341ca8d5b09ee15b202ac08b00e6110c3dd808b08861124271800500e622340248469039a265494b809f0a421a7c066831304b2195c1a782810bce0d5402a83731fa903360568154813f04ac09f8145172e0334077800504b2195c1a7809e811701cc0248469039a223411089950a36148c33f84f70d3e04ac32b808b09c60d3c08080ef1ab62f7441a410184b203bc0028101088a027e0d08280811701cc11081cd01160efc368408b86962072024c07308d201cc2c681cd06ae189c4ca80490116027c6228f6903ee356c002813b0306111c1398f131e52179476a413b9e16142c24184191952010409d80531d3617ec88c8149052e39041e988fb0ed21dc438b877f0de250c443f83fb1e3a117c2498f1a82773c2c0208483093a35f4b5188f303023c4a04fc00500e6022c3a686c3111a07341ab84190bbe16f435c82611302320c2c68d5b00ae014c7b481f719523b547678d7d01da118a045c1cd0b26148a024c0ef111a07344ca850b0906106404585230a423da40fb869b0a0619847758ded0c0e0984024820f0292519c776816903ae23ec77987690b0616043b99276811707340028073111a1b0c4ca850b09061064095809f0a6e) (q (ReplayFast.packedGroup 6 0x23400180c984860a5409b8190811b0234008800503e20e240ef409985fa078c65e80dd01910236046812f00a3077c14a82510132082c14583a7153e0a240d38393000a090c147805084170a54105808883df5b6c22b8490825f07bc0978295011220540c841ef817e003c195836308c9061e00281f104b25c8410f87e6825f0044121800503e204bc18281ee825f0fdc008823d05ea00140f880bf001e0c041d38473043a077c130966b05fa055c09781e3060e061a180c005079207c211ec0bf001e08f2179c0bf001e158a164c31905e50ac610183c4855f068405e8296853f4244819429783420502011c1a10045080e07191328353086c19040bf817e1b42079c12b29aa0f2a05fc0bf0406583c10e40bf800a02fc1588b4b06162d4a05fc203032202fc04081a901e609441f580890bba4f1c12140f3aa1a4bf407941a9800a02fc14a80810352087c1118300835300641a140bf817e06a414a800503e20cc40ef41a9817e001414b89db03520aba05fc203002200140f8829f017e4d14164429f800a07c48888005053d0cc609a81aa86430b9c3e0430ba8a60bf2181c57f02750bce0b785a885b714641ca8140858343fc146849485730f341a690271d5e15a4810428d851a13aa156c2ad066e0d8c67142ad86ee33a2154cef51dee19cc76f40278d421a742ff84c718b9008e16195e901dd004636882a9004e0a2c01194b90021008e3688023004e52e40f8839f06420a7c1a242a98da2009c27042a784e209b4a2042a38576125214fc39b04050a6e08190be841f3b1485a8569215507fe6348e27066e387a0bdce65206205ec0bc8ce323023bba0f2cd150ad2347209cd37d038504de9ec808881b30d1409581390a3a028c05240bf83ca04d40ff408180462b2c001c08101b2000c1b881450e3e077409b4003800a083c0448003017e1744105c223032102fe349820a8007080c002800301120bcc1f580bf0571082e0f8822300a102060018023025a001404080d905360a7c105429b806200d42e2829a853f0224107808103e235ac9ed4003841603641b890910006003c3564003801e1b440118081025a0df40018e5b2db60aa4236868b0d361a8c3c2944e853700dc1548fc70c86130c3ee420f80460a5205fc0230682142c06c84fb041e0b0405f956c841f29fc14d83a7288e083a14dc2232442083c111833507960d240ee812b07460a246a994c48417008c0c88203052a008c096929701121bec17e40d98102008c096820b01b20ab416782c30992314a105d1ef07460e84350970e81b3008c09680d9054e082c38f8d931b2a00dc1d181a5197619f2105c6d104164814167420b8392043c08880d1004604b41058375250d082e1ba83a0839303a41e281d101bf4ecc07740d985360a7c161405b834a03bc14d81c880475434044802304160944368802700b6070c2d780d908b6296a06cc6d12a1a037c04440238046082c128402381b20bd4a86808901be09641d7802305b60c2a06fc02707420e7c14482a30d46070caf582c281b303640e182a30046009c1d04023aa1a082c12882d504b20ebc06f82a3005219e441286470606008c6af420b84161b4206cc2f52a1a022406c825104160cc412c40d98c4e543422d83b1076603640a443b3840613ec1b890d88763189c04482f50b5a0b6c31643af89aa09621cac3952059082e367802729721b3c01384e1041503ce10d808881e303cc0788e0a874b086c7f6439b83e204d40ef43999a4e33fc64c43979b5a3f9415e8f4682e339940b88eee872b40cc2b48eb084bf097c0b1438f93760b9c2064389860a090a1c2ca97017613ca1bec2f5036e02221bbc34d20690dce0e992b686e3160410e42bf857e2054160436b85760b3a1b4c41909b501d620c807480ef106403b42d988320b621b3c41907fd0d9620c83fc8127106c0494363884a024a1b0c4d901250d562118092869f1084049434d884e024a1a3c42b01250cf62198092867710fc0494337885a024a199c43701250cb621d8092865710a404943298862024a193c41f01250c7621c80928633135c0494317883a024a18ac43501250c4e21e8092861f110404943078a8a024a17cc3f901250b9e30b809285cb159c23e40ef8aee03ba167c57901dd0b0e2bd80ee857711bc07742ad88ea03ba14fc47701dd0a6e28280ee849f141c0774233aca60a6a0f0c4b103c106260ee8188842f085410b42118d9e08ca04dc045013507e62f4809283eb011c3b041f38672169a0ecd40f05e906a606e82fc832300140f84129832206a40948e7e8353178431b4191849e39fc29390a08253152429385e3213d040e1f38092814f029c04940af889606a4049407198b6024a013c02700e25582052c4d1012501c610f8005004e0e8c1908051868607c2014c33d0745009e18c82a303860a24a868089004e03bcb0992eb0c8e115c3448e472c85009e1518051000a5434044802703860a241d38567005201c40a482e705fa53e42b28d69015d01c6895810280a3009c04982a3014a0e9c703800500a203bca86807101125854410410383ea0f2c15c4027800a009a046c28b225a077a013c2a303860a24a8680890b5e009c2718190804f0a8c0e1950d011216bc17c808d0512009c0e183a70c5e18cc323868909d21d6c71c80ef0252116c0fa83ca804f) (ReplayFast.packedGroup 6 0xee012803b206a43fc80b831d19c650fc24a848712c500ee8119035064e405a012c04719c600ec03090ff004901860308eef00760244023837902f61574a1a851905b60dcc161409180c23bbc0e7804719c600ec0b48033286a103c0124061807600140238ce302fa1504709811f04aa469c87f91ff072a039409d8b25081d00ee0238ce3206a002c04880fb03ee50d4902819b00c240cc0908e6506f2072c0d68eb11b5a047401d9017014607d4373902d0e46065424f838c8243000cb29943522de314435b80db1022582a07dc003000a011c6718eef02fa15040a58e13039a047ca6d814e8123011c2274061808e338c07580ed01ea36b47778233035a0de2023c003000a011c7778061024239940b881bd1c2605e42ac8447206a064c80b96a92be2408c0cd83d3022e3ac40488dad0d9e012c7f280fb030e09b400485e505ba05fc04185c9206e0a7470382cb0d8e3eec8c882e3284e313a0c3ceb107a6066c81a8f4704fe172c0bf85df0bc240dc17f866b2672130c1ca81a482ff0b643cc87970e4a1dcc07b8751053d012e1e9903504ee09c47a380090b96012c2f282570f2e0b62048c0910006011c09081711c2601840bc85590366064a0bcc061008e04840b88e130aba405cb2f80d501a240d42ca8327204643fc1ca82968243001403081751c26011c777812103da2d2c0998a668243000c002806102ea011c7778559080e50fcb528121035e1b3ca07840d0c8a08ec81a41758006047cb54855923fe0344b2f40618006011c777903102f205fc7328e132aae4842023c003008e1adc08480050d9e50d4b2996a72b46035c0e981d100f20dec1bf81c504c209c499582cd206a04841038bf701de3a7c558404783ee5a9cad1819b03a607447328eb12066402402381ad287e384c0ba9031088e405c81183d30a6212c41b286310eea0e44acb40479b5a0184023901680c336b4ad18e6500be5a9c0e8900903a640cc75881b903ee066c030800904da09c481a8f471fca34d41cb920101360b7c2a888810de640dc7dd866f049a0b342fc88db211d0186b5381d12012074c81995a31cca0d6c03090310a4e2b9a030d5a31cca5a9c0e8900906b60ba4a1a81091d6204740e99033202e01847a3827726fe34d422381e1204501861ad806107a20f4cb749022829701b40be85412422384a0a4c319264104e60f68319045216a209bc22902de25e2097c3190b51040e00182c90d9e2fda080c10115be2f644b786db052104065a581e900060e2c002814f03ee1efc6f640f38716000a040c4ef01010376367800281b30ac4848839f0d460b0a064d1bb156d02fe74f8bd8814b043418840a381da2762044c2e70e5501ce044808d00e6026418e81e51925026683e85691d7901ce19d832900e50236046833b0652340a046cd1d063a4212044c3991a960cf41074025855a00948144081800a07dc206814f1bd901be73690410a4e40f2028c50f1c190126024805119de0ccc8294051862e0d3c67a4049a09233b41a39044804b0cec81140238cc6031c637401982de4092008c049031204047b185691d41000e008950d00050046002828b0022006405f80030baa4a5c2dc80228033004405f81a105e6146a008c011052a02fc1b8808100320b1c0e081ab1bce551a00cc01909fa000c1b8825121b24a5c0e14019802202040128019056602fc0ed8003267e14dcaa440258006084405f4019802200640408099056d006600180250032087ca3692f705ea57b40e14025817e003c001823b03b1006618482c521960244265849e8023000c05f824305aa08741b885bb09fa063c0ef40038006077c05f821d004a0a2c00c82950022090c8c581a10a360c0c0514019856a000c17d8019051601441e540038516000c12180bf01120064128821d05a201bc1d683ab011a0f3c17e8543261e07acb0b9537099a06840c893db04890236186828a80df0bf4897828a804b0a2c00c808900de0874128816f0206029400281f10b520bec0018025048501be04680c9000601bc1be808905ce00641288295041609640ef810303de04e2064c0c9011b01bc1be808905ce0044239808d0206061a046c01904a101be04680d906e201bc04485cd043a05bc9d2408d8032023404440d98032022406c8011000a0afc081820b0ba5036600c808901ba036407982f505360942079c06f077e5b6c23983bd21fe415a06ec019011202fc17882510206123422b82ae81b3006404481c3283202360818250804b1f9c1e4820a80330a2c0468019004a070406e82b2804b023400281f1017e00941b8800f0112036414a80dd800a07c405f802506e2003c0378089044620543f38343062a14ca06cc1db102a07a4aa3832d0b49023600c821d03be0044012918b0485009600280bf011a00440f881a1004a0222046c19100320a2c0ef912d017e0874007816f00320bec12181df05a20a2c04682b50da219bc1d683ab0b465594a28858706c20912046c089017e0684012d3db052900660c88003068202241218019004a583414a406f811a000c0c880dd00de0d040a5406f811a000c0378473025e064488880f3051501be10e80bf011a03740c883410da205241df80dd017e02340c8834102920a2c05f82f500de02242d680dd011a054c0c8812f064a094429580d8825f0234001824281bb)))) (q (q (ReplayFast.packedGroup 6 0x22405d4109804a1a7404a8023002600d40a5808501ba02240848bef012240fc25d822b13621e1c80741098b363bd405dcbef01232fdc3048be68113009434d851a80330254044808516be02245a982f90046004c0448b53010a3a4c00c408981122a5c011801301760242078d0031fc20f1c77540898046004c0428e93006a02240d194c706562a62044c0230026037427580230026044c0448091096e151a044c0230026044c07880350296021406e80250d3626dc17b810902da0a64044948d207d03c607880dd029602149e68c3717ee310c10d90be81e3021477380dd010a310c60d816f05f24092056c3bd042e20a2037d0c711b602da011c0250d36132c04280af2d460b0c06e806f09960214057802500461a6c28d8035212202b408580f10029042e00280b881e319c42cf8ef6815b001481d903d0ce202e2049c203267101be01a808500de40647788093204a49ac2ce903880df02140ac8355202610541aa9013098a166480d40698a061404329812c80a30e041bd83351ebd00fe54b921e806b021406e8005004a025434d803500d20b348b781f72ca650d490280ef007e54ecafe800f016206d4af88b2504ce105c056403fa86a021401f8415015d00fe04280250d3650d490280ef03ee02548b780dd059a01a434e8035007e1a640a5800508aa05e4a94883502f602b4078841701162c94037810b135a0fac08e8051201501be808806f0c6105ee13682711ca905e6b5180ae82e3242c0a393a11b8e05020b4d0ff24d60502084c9b7215213cc25b814080d30254012869d048100fe12083bc806b50d40429653012a0374873800502960b348b79205004a1a740fb87f70212487c1cf803f04fe099c01a8417042a1a6c0cd81dd0136091c28e8121079601a45a9409b8136084c3fd8fde807f00fc332841701c1026e10987fb1e8a403c808809b1b4d052e01286990ba904a62f18af4824f17846f941218c621ffc3c38539207a40942f0903a81c30ef4070411f94be299a00fc035003e364a070c0e10ffe18c40948fa88237035408d810d006a103c057411b823600d40aa411d96222b4a08dc0d5006a103c08a4119846a464c58041158096245a07dc0550a361314351878481ef0ef407b9083208e277c3c340f7877a03dc831833319e503de3c3821b0ff903c61a584168133026484240038cda000a075d5b900050256aab80028123394c001408797b6000a042d0ef000501d6364800280c71b1c00140618d6e000a025c6b5000501162ac8002804b1b3400140178d96000a000ce270026009470f804504f2000470084470a4638742ee85cb1c46005c2a1934512cd01166348045063a3872022c00300261b2c22a402587ee009403081fe804b0094705801304e609e40008e051c020b742f2887d0e921e7416c85cb1c39000600982731c0a09e47008201004a382c16e8e27287e000407882bd222a38a402297051126177c9c28e1e808b011415e87410e861b8c3ac822705ce1cfa012c00300260e2c012806300950096009826f1c0a09d470080250dce456c100827b1b9a0c6c70d80752526025203ac00300260e2c01286e70e2e37341378e0504ea3804100915b0636386c3658e2301764aec7128c911bc10096012801304f631a471380851c3900960098e27001609bc70282751c0209ec63480eb01ea37dc01292b503ee487c6e681d30336386c6f08e2506b61d5408e87410e8a1c9488280f70b0250a2030c00300c2114a031c00300c31b2c009404b9c4645bcb5b94e4808f04044eb403b8202241a012c10f0465004e01d8005008e004c03d804b286a5a9cad181f7240a07440d2813b02a203bc351835f2b5e00943fc8c408097012c0238005027602440d294da80973bbc0258013008e0014012892b2576165480481b903ae3ac4732811d00c21fe41c881990e4e1c8c38d822f0e5e057c004832304e23f9408d819d06890186001803b1dde012c2ca81d72576004c81a80050d6e07340e28fb31e8e175c0f9901729b61f82025c04701ca012c7328169024e0184077404b8006004c01d80872aae111c8118063202e0f4c367835700ea384c25080e7037a0464885804b0e421c6c7f2877d022a0d941b390370a62177c99c9032810f3ac401280bb20121fe41c880751c2603940b68e650232017c0df84a10026011c0cc819d0e4e021c1178fe504e2002203ac03b002601ec0238025000a01d405d90090ff203ec0a881a100c204ea07dc0331b2501d600181cd2d52093c0d2806189820b0a009c0030076011c00284550ab2004c04881a529b6004c01d804708aa40cc0d2806106ae338c012943529c6399406c8e13007a171c8a8807481b3000c2ac80050daa2c9495740138026469477740138006024401d820300c21b3c1ab84550ab2338c81a8025000a03d403b86e70ee61c5c06c86d5164a46ac99c926f1cca40dc81181bd02be004c17740d986ae384cb56910b1cc9028e65d80d90a29018601d8061089d02460fb96991ddd018601d802519c6011c80b804100ea1b9c39180612d6e16241158e65201234ac3fc83911d6204740cc40618076011c22a802519c6405c02080750dde1dac3738723000a24ac81a80612d46177c16c85cb1e8e464c0778003007615640238005049e57fc9b68eb10ac22d347094061859e011e012948d053d) (q (ReplayFast.packedGroup 6 0x64149812524920394aff80630d4a0024421921122de3b042da85bd0cd200f404285f3010e022412a40878012002c0b58125003257fc03186a50be63b04042853708ca132c2274031801605ac019801d006205b407180190526049492480e52bfe018c3528009108648448b78ec10b6a16f4334803d000a3ae416982690c02103c02294fb093e01fc009403d8066007400580e305260344aff88eb01665b24454880101350026005816b00660074018816d01c6006414980632492039409281b922de484404282670cd6582c00480b70ffe404466d8e0d200a3ba425982eb007a05f40914085801605ac019816d01c65a9403d80871d820a4c3728084810f002c00c800502ea5ab400580192d4a49240b5816d01ca38ec019812508925adcaff80630d4a0214966849513420d4c2de817b001600640b581252d4a111cb5b95ff00da055c29b80bb016e11c40c540858032002caff96b701de5a94224804502d60494019816d01ca45bc0028175093e1f7424380bb1002267c4d98b2b139901be4dd8f1e808f09540ad80a68017002c0378239281e08c410f80dd000a4a5c33180870d4216e4023892b232624e4429855b01ce08144c54047800a002c023806f00320214022823f281e4a5c048809528a6024c554409581ba198c00c80450a6e26b4af990430afe16040d28c108127011c35780050016037400c8085008a503c94b8091010e16ac33184f928a62ac455681ed0c921a5c1e58a5906b239b2048cb4b09f20244a298a66812324ac496894127fa250a043c5d500150216005940f001601bc11c80dd010a021c12a80d30805021e005806f047203740b084150b6e0a12042c06f01ba4dfca1f810d093e019a037c5dd0015011e005940f182a037400c800515262b9c60d8047008a25e45ac8bd8808f002c06e823b0632004cac080d3070a099cb7740258c8a37b2005c08500de011c005802503da024c17c809115e206dc77a80872051024e04280dd008e00940f680190a6e04bc60d402592f2024c042806f00160be404a8985126a29fc48e80dd1326009418c94e10026087c39e815b01525a647764095810a006429b809515e20e9456f4095810a01bc0238093012a2f9c53f8a31020607a44ed80dd17ee0c64a708013043e02a42754095810a01bc17c800b0032037405680950632004c6669028812b025461b40ad84764f3204ac0190a6e0e92049c08500de011c005800514b224ac00281ed1526024617c815d1cc238d4043d435082902160378005010a24ac5498aa514b20574735860901ba2ac2042c019008a01bc042896f130a24d44bc84f909a5021600c804501260064022808528a62b7a042c019008a01bc0ae94531cd60374048406f80160064002806f008a30545f7898b28a62aa2037c06f0016262a037c04700162bd460a81ed003205742ae8e35234a39a42c0813a808f2d4c4a48ac7001600140ae801916be299caf79453169601140d082f902d23982005c019000a011c0228087001601bc533400b800a021c0428019008e011406e809300162b7ca298a58801707b400c804502ba39ac71a965303ee4694a1a803f1cd239742c0836b0cd239b400594530f0e3584096400b80160014558811f0ce20b3c096801302860722049c00517b22a4c5ac8ae6810f021402380870996001400c892b008a14dc49a897912de261435984f9268a4b8c09587bf131e0a941514087800a006449580450a6e004c2218449022a24d44bc896f130a1acc27c9535268a4b8c488812b131e0a942de82bb010e59a424e80c529ba0a1a042c0470032001406e804500fe004cafe8449010a1fbc00c8537261e08b2042c0190a6e258c4bc896f2a56261203fc0b90eca135453d8bab28a62eda037cb5328a62d2a023c0dd008e019e27581490025011e023808500de3224042804700ce01be06e800500de034c146815b120604542cb82490a6a0a1a037c9af227601fc0fc404781ba006429b8005012602540378c37008e086c7f68a8f29ea2782037c0dd012a006429b806f16ba16a40f489f4812b004c79b8005029a02b405e89bb012902f617396991de902b679b840d012b3bd477683271dd5024e18c81f7081a3bd41b1833b1dda3274a1f865c81132e9c52484f2810b157400c406f803214dc0d4810113b5019e06e8104806b19d47f440258032011427583df0025008e375824a80330374042802300260064012869b00de40ec0449039006a035426e84bd097205c481e8127204900d6037903b012a021406e8035249e4924056903d1cce00242f18c1515ea05744c5403580de40ec01a8ef1004a1a7404a814b010a037480580930b7e0e7486387f300ce0024094903c81271ffc3fe87f90c1207b45b3408980de022428580250d3a1a6c04a80230026021406e84bb0456024c4d880bd20165a8c090406f8112009434e80950046004c002854d125601bc25d822b13621fe449c80c1200501be00280850112153428580250d36008c009806f09725a8c20b8141164a523480d850f1c2d01be00c8095004a1a6c34e80dd010a02242a680bb0a16008c01a845100fa01ba05dc5bf249203bc3fc948d201901be00980050176262ca46814102e223a403782bb0366198c04080b704da09c40bd821302620aa205dce69204e14a44bc40898296021406e81092076) (ReplayFast.packedGroup 6 0x14af88b2500260b5c6ac826f2cd2236c68b8b791045004e003804b04ea08dc4e194091b26210c8c8400b800e03cc0098351286a48140fb8019019e002a00cd56b146e24742a1801880170374009804b03ee594c873800b0f8e003cafe89751b82096c01f9435003e1afc2ff8917240a148c09d838d24f64e04140806d0256058c0ee8185031a0324888801d8a862a4a005c351286a481409b815b001a002c00e8b5312922b1c5b3815d06323a0200ec30913262be460d815d00334f4c09d401381ba07740098b4b17ee32f45184013801245bc00280dd2ca6439c0ee80130032247465e89928033006400e8b59152500762a6945302ba2ac49f88a0480332964a298ae6802700144a48a6728a62d4a006c1f7287e46040da400b801600347fa830f19a90036189832d19b1002e66b8ff106763fe2004c0f3000f003400580dd0012098406d82830fd2001c1bd864d1bf60ce45bc8c5d004e495c1e0938310b649ec06b83d91385001e004800b04c2004c006828301b6001c00c919d24e20dbc2de8bc6800f0374004800501ae07540b288eb281e47944e18409000d0066004806106f6079c61640138cc20022006c00b002600340048019008a111c36a82610d1a5ab4b3840138016037400c8005003a503c022844903ee020400980212d3234bc13b81c6804300140a781f700dd0076005800d80120014203940f000d002e00e802f0062009459781c7037a017c018801d001600940e38009005e2cbc0118357001a00840bb80770dce1c5c0af8117006200740058025038e001400c804529b65a62006c00b001200740178019008a0184002800d04e259c445d94db0055003600580190892004c03e8031003a00940e3800901ba09fc023800d06da00a442683b72d3200d4331812d056a099402e4035854e0884021400d80120094005827f04ba00c402380190892004c03d8447003a071c01180610c0e00bc06e837f1f660ce401a805d001a19ac8808871044900d617080cb034603c41e38083201d00a60048025001600c402380190892004c223801d038e00bc597802301ba01141ab8005226a07f4927802b00ba536c17080cb00b2045c0f68262804b002c017800900c2037400c8039004a112422381c504da004c3309671030244d40fe924f016e3054621877b0ce200d2011c00b003a00c400c8023007200942248d130025009601c821f001600240308607003a00bc06e8019008a00c42e48005050a097401295a50b1606cc12480b1059606c45928b771b322574014837f027a0f040a3844e804b00140a7808129c2009201cc009003a00c42e4826904ee1984015800900c2162c0d98085065d008e00c81c701fa03d4009844900431c24674401d805e0024030800b01ba0064022803106ae00140fb91a52ca650d41668051033656940108271256a043c18f8d850aaa09a40dc82b503e62cbc02e805f003a110cafe805909064c8c05881510072008c050803d0dee03b438d8cdf19ce322c29894308047008c6d4403d813a471437b82ed0dd6276466d40239b66172c6bf401d801200c4017800b00c2594c028802104d22cbc02f92b500324694a1a81f72b4a043c03c80ef01ba0b3402e8d8506fe511c0dc82710026113c06c96a3082e031c1e6808b1436010407c89d9003a1bac13e87ca804307dc00580092b4a50d401780610042105c01e833906fe487c03e8111089d00860058009005e03741668019234a07dc02280310b9200140108b250ac20e0c0e880230892111c0e28013165e017c02380ff00ba016433a82e104ca093415a878b2bbe120c1b4405da086407c2e58f4e808f3fa47f085cb1e79008e00491a5286a594c0fb95a50706034403c80ef00c20744a238fb3036a158406e8287065e0b2c991863f003a2bcc17287cb02e651ac00983cd0116155c16f84a700ba010401189d8807b0024030869100f61c74143402f801600bc015800b003201140028517036100bea1a897b2b46538c01992ae8057002c06e8019008a00c4002814f010200943048e190032002c02280050f7d00960fb80050ea6009200ed48d12723ad480683931f7d002e06e803d002600c42e4800900c20014303800b000e007400d802b005e023c2039439057100f601885c90012001427593b9000d00c600c803101ba00f4031855d008e0c640098ccd02b613ac4db82ab2152019c766969880cf3bb477985311c69011e00c80630aba00f401880dd010e2d9c621806703da0be439e8eed008e07dcb8685da810f03744c94063807a0374031899301ba00640228005013e2ac2031c031007a018c94b800512560064022896f131614dc4c785b329de1efc10482191271018e018803d01ba00140318a67155220e40f692970cc62ab43248ef7234a410439b85f680c7006402280dd28a64a5c5a581ed003214dc33189ad208616a433b95e2807b006429b800512f22a4c01e94df17b100f65a9897901ba306c00c8045027100c600c8537000a00c4022803d12e22f4ca6f8a8a807b00640188045000a26145f39453154900c6004800511be001a00ec01902761572005c009000a025c003400981ba002c0b5803302da0394092801d01a2038c00c96b72bfe018c76086a5001216f433489a1006202d401e8601081e53ec24a40858cb20a1201ec00b02d600cc00e816d01c6))) (q (ReplayFast.packedGroup 5 0x15c0a3890b2bfa1ec41e182d705024cf486b825e801b002c28d85010a06148c00280030bf600b40dd800d08aa004c00c8011070e01a2008c00b000a17ec001800d08aa006428d85010a4600b40098197000e068484886a30d3e002400780eb002e03741de801101ca582c00087c502a656843fe811f28361fea008c009000a002c001800d08aa146c29180130256058c1de800f0342001c1c6909101d65a9cad090910c621ff42a18015002216042e59088801b002c291851b0a02001401685fb000e000c00780dd028e242cafe84b901d2041c0d940078016146c0d090910a02140c34f852300123a340028003001e005c06e8451015e019400c807b0306051c485860303761f4c1e180e10c7a067a001c0dd000650fc00680a5000d003600184070032002c77383a9009e597c08d8dc0800f002c0574003801a000c00f8021009a00240058e8d002e037487f800707be03ec0058297291a42d4857830f1a39001e003801701ba002c0b3851b01f606840468581181a0b9c60d4021803e037400582c100a9007e004800d0006002c7468007002e03741c289b709d60a349dc89170cfe146c05380490d460e3c99e81670ff10036005834b02a9001e06e800b02b60034038400381d651b4ae18003000d00661398006802f01d4003401384f2001a005c017000d00060038017009607dcad294352ca6002c06e80010d7e004c28e862b0a0202ac0588d9f02a6096cb614013800200140fb95a5001606b40a2813f002600640dd89c32945006600081f7028a50d49028022802707dc0008145035a50d490295a50d7e0014b29800b01ba19a401080268003001c0058005002607dcad28009007e50d4b2980dd003200040d695f1164a007c0128669004e1a84120882327863ae2013c007009646442ff89c307e5009605795f1009616f46a39191067e28cc3c2401f800e0014592804b08f616f48c889c307ba0832000c00b0012004c00c81f72b4a50d4b29801f0f2a07ec0e981b50156009400087dd08f6069407780370d460f82000c04b03ee5694004916f2ca650d400581b5015601ac06e800104b617fc33482a124f50006b29943503ee002c004803f0026006400f879503f6074c16781b5015656940128d93000a037401b807f0002026401390af20ca143c3c34027a91a160405f8736804b07dc00580ab00470014010c013009607dcad28009001602bc204883107b20034039805a803f001cb3080050096569406e821f04f209ac11b8455015e007c62c803307b222540618668803f046407b4019991207da009c007009607dcad28009007e594c00580dd02b657f400780b1036a) (q (ReplayFast.packedGroup 3 0x53c00693e1126100360038135154607dca8a93e10b9624b40f48dfc80172444000c0050012000c006800102662b7c5ec83230f7e2d2c432835d16360e9c2a181ed2a6e0042000c001001a0024001801d074e04ac3df811f1526299c0f681b12a6e50d490280de8003005400983570002007401f82cd1562299c005906d001e41ba00ac003001a1efc09581b08027002452c401180060e7c35180a301dd003e338930e801b0014006800315124f3c549400d80064f84006800915bd0036006853d29dd00369f0800915cd001e01d80038012002c74680050006003c06e851b0a461a8c0958007001a006c03d897500a6) (ReplayFast.packedGroup 2 0x6e8001000a001c004950d12560034001891d12de0334a91893904a62442004c0011291001e0008949001e0024003800b000a00044958d611269003e0008005125624744c28a7f001b002449a400b80022614001896f12c60facb078978800f0004002800b0012000c003892b026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39109 : (runProg 6 (evenMask 217) (s39109,get4 s39109 0) p39109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h77 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39109 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4112,(R Z7732 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z5204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5794 u107 107),Z1789,Z1789⟩,⟨(R Z2662 u116 116),Z7090,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z194,(R Z4460 u96 96),(R (R Z7806 u98 98) u116 116),Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z5377,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1923,Z6760,Z1923,Z1923⟩,⟨(R u128 Z2912 128),Z7283,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4734 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5521,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z6859 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R Z7459 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z561,(R Z4891 u76 76),Z561,Z561⟩,⟨Z1391,(R (R Z5671 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u48 Z2402 48),Z6950,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3663,(R (R Z7595 u28 28) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4263 u96 96),(R Z7748 u28 28),(R u65 Z23 65)⟩,⟨Z873,(R (R Z5257 u63 63) u127 127),Z873,Z873⟩,⟨Z1822,(R (R Z5827 u63 63) u127 127),Z1822,Z1822⟩,⟨(R Z2690 u20 20),Z7158,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z272,(R (R Z4552 u63 63) u127 127),Z7829,Z272⟩,⟨Z1056,Z5405,Z1056,Z1056⟩,⟨Z1977,(R Z6785 u98 98),Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z7316 u77 77),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4790 u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5557 u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z6878,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3430,Z7482,Z3430,Z3430⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R Z5707 u63 63) u127 127),(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6987,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3818,Z7624,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4334 u107 107),(R Z7767 u28 28),(R u1 Z39 1)⟩,⟨Z907,(R (R Z5302 u63 63) u127 127),Z907,Z907⟩,⟨Z1838,Z5866,Z1838,Z1838⟩,⟨(R (R Z2769 u118 118) u125 125),Z7199,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5438 u96 96),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),Z6815,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7382 u77 77),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z476,(R (R Z4833 u76 76) u96 96),Z476,Z476⟩,⟨Z1288,(R Z5611 u96 96),Z1288,Z1288⟩,⟨(R u48 Z2248 48),Z6895,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3500,Z7518,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4989 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5742 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z7021,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3996 u76 76),(R (R Z7650 u28 28) u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4408,(R Z7785 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),(R Z5346 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1895,Z6728,Z1895,Z1895⟩,⟨Z2864,(R Z7250 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),Z4696,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5475 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2062,(R Z6842 u28 28),Z2062,Z2062⟩,⟨Z3326,Z7435,Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4857 u76 76),Z515,Z515⟩,⟨Z1370,(R Z5648 u96 96),Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6922 u28 28) u77 77),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3608,Z7558,Z3608,Z3608⟩⟩,⟨⟨Z769,(R Z5026 u107 107),Z769,Z769⟩,⟨(R u65 Z1704 65),Z5774,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z7063 u77 77),Z2619,Z2619⟩,⟨(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7689 u28 28) u98 98),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4192,(R Z7736 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5213 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z5804 u107 107),Z1794,Z1794⟩,⟨Z2667,(R Z7118 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4468 u63 63) u96 96) u127 127),(R Z7812 u98 98),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5381 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1931,(R Z6764 u77 77),Z1931,Z1931⟩,⟨(R (R Z2927 u116 116) u118 118),Z7289,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4745 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z5530,Z1197,Z1197⟩,⟨(R Z2131 u107 107),Z6863,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3390,(R Z7464 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z4896 u76 76),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1424,Z5681,Z1424,Z1424⟩,⟨(R u48 Z2408 48),Z6962,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3670,Z7599,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4276,(R (R Z7752 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),Z5271,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1826,(R (R Z5837 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2735,Z7166,Z2735,Z2735⟩⟩,⟨⟨Z289,Z4580,Z7834,Z289⟩,⟨Z1067,(R (R Z5411 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z6790,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R Z7331 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4797 u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u57 Z1248 57),Z5575,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6883 u116 116),Z2198,Z2198⟩,⟨Z3446,(R Z7486 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4950,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z5715,Z1554,Z1554⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z6993 u28 28) u98 98),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨Z3824,(R Z7630 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,(R Z7772 u98 98),(R u1 Z44 1)⟩,⟨Z915,Z5308,Z915,Z915⟩,⟨Z1862,(R (R Z5870 u63 63) u127 127),Z1862,Z1862⟩,⟨Z2826,(R Z7205 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z4628,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,Z5444,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6820,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 Z3104 128),(R Z7401 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z486,(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127),Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5615 u96 96),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2253 48),(R Z6899 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3506,(R Z7527 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),Z5000,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5746 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z7043 u28 28),Z2560,Z2560⟩,⟨(R Z4008 u76 76),Z7654,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4420 u63 63) u127 127),Z7790,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z5352,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1900,Z6743,Z1900,Z1900⟩,⟨(R Z2875 u127 127),(R Z7254 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4707 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5485,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2075,(R (R Z6846 u28 28) u116 116),Z2075,Z2075⟩,⟨Z3352,(R Z7444 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4863 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1375,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1375,Z1375⟩,⟨Z2310,(R Z6926 u77 77),Z2310,Z2310⟩,⟨Z3632,Z7571,Z3632,Z3632⟩⟩,⟨⟨(R u48 Z774 48),Z5031,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1726,Z5779,Z1726,Z1726⟩,⟨Z2632,Z7070,Z2632,Z2632⟩,⟨Z4060,(R (R Z7695 u28 28) u116 116),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,(R Z7740 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5808 u107 107),Z1814,Z1814⟩,⟨Z2672,(R Z7130 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z247,Z4484,Z7820,Z247⟩,⟨Z1041,(R Z5388 u107 107),Z1041,Z1041⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6772 u77 77),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7298 u77 77),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6867 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3417,Z7470,Z3417,Z3417⟩⟩,⟨⟨Z615,(R Z4901 u76 76),Z615,Z615⟩,⟨Z1447,Z5696,Z1447,Z1447⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6973,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3694,Z7604,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4296,(R Z7759 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R (R Z5276 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1830,Z5858,Z1830,Z1830⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7185 u77 77),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z293,(R Z4592 u107 107),(R Z7844 u116 116),Z293⟩,⟨Z1074,(R (R Z5416 u63 63) u127 127),Z1074,Z1074⟩,⟨(R u7 Z1995 7),(R Z6796 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R (R Z7357 u28 28) u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z453,(R Z4807 u76 76),Z453,Z453⟩,⟨(R u121 Z1270 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,⟨Z3470,Z7492,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z4965 u63 63) u127 127),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1564,(R Z5720 u107 107),Z1564,Z1564⟩,⟨(R u57 Z2516 57),(R Z6998 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3868,Z7636,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4376,Z7777,(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z5312 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6714,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R Z2849 u63 63),Z7220,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),Z5462,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u48 Z2041 48),Z6830,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z7413 u28 28),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4843 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5623 u96 96) u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u48 Z2259 48),Z6905,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3522,(R Z7531 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z739 71),Z5015,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R (R Z5752 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7050,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4020 u76 76),Z7659,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4432 u96 96),(R Z7794 u116 116),Z163⟩,⟨(R u84 Z1002 84),Z5361,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z6750,Z1908,Z1908⟩,⟨Z2884,Z7260,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4719 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u112 112),Z6850,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3359,(R Z7449 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z547,(R (R Z4870 u76 76) u107 107),Z547,Z547⟩,⟨Z1381,Z5660,Z1381,Z1381⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6936 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3641,Z7587,Z3641,Z3641⟩⟩,⟨⟨Z779,Z5044,Z779,Z779⟩,⟨Z1735,Z5784,Z1735,Z1735⟩,⟨Z2652,(R Z7074 u98 98),Z2652,Z2652⟩,⟨(R Z4072 u96 96),Z7723,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4251 u63 63) u127 127),(R (R Z7744 u28 28) u98 98),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5245 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1818,Z1818⟩,⟨Z2680,(R (R Z7135 u28 28) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z267,(R (R Z4512 u63 63) u127 127),(R Z7825 u116 116),Z267⟩,⟨Z1049,Z5395,Z1049,Z1049⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z6777 u77 77) u116 116),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7303 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4778 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),Z5549,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2166,(R Z6872 u116 116),Z2166,Z2166⟩,⟨Z3424,Z7475,Z3424,Z3424⟩⟩,⟨⟨Z625,Z4935,Z625,Z625⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5701 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2459 48),(R Z6980 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3794,Z7615,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4312 u63 63) u127 127),(R Z7763 u28 28),Z35⟩,⟨(R u84 Z903 84),Z5290,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R (R Z5862 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2761,Z7195,Z2761,Z2761⟩⟩,⟨⟨Z297,(R Z4611 u107 107),(R Z7849 u116 116),Z297⟩,⟨Z1079,(R Z5431 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z7363 u77 77),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z462,(R (R (R Z4825 u63 63) u76 76) u127 127),Z462,Z462⟩,⟨(R u121 Z1277 121),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2243 48),(R Z6891 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3489,Z7508,Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4979 u96 96),Z705,Z705⟩,⟨Z1591,Z5730,Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z7004,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z3984 u76 76),(R Z7643 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4388 u107 107),Z7781,(R Z87 u98 98)⟩,⟨(R u84 Z945 84),(R (R Z5326 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,Z6719,Z1873,Z1873⟩,⟨Z2854,Z7239,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z325 71),Z4680,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,Z5469,Z1129,Z1129⟩,⟨(R u48 Z2048 48),(R Z6837 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3321,Z7422,Z3321,Z3321⟩⟩,⟨⟨Z496,(R (R (R Z4848 u63 63) u76 76) u127 127),Z496,Z496⟩,⟨Z1353,(R Z5639 u96 96),Z1353,Z1353⟩,⟨Z2282,(R Z6917 u77 77),Z2282,Z2282⟩,⟨Z3547,Z7536,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z7059 u77 77),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,⟨(R Z4036 u76 76),Z7677,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4448 u96 96),(R Z7799 u98 98),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),Z5371,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,Z6755,Z1919,Z1919⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7270 u98 98) u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4729 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R (R Z5507 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z7454,Z3376,Z3376⟩⟩,⟨⟨Z553,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z553,Z553⟩,⟨Z1387,Z5666,Z1387,Z1387⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z6940,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨Z3647,(R Z7591 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5052,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1773,(R (R Z5788 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2658,Z7078,Z2658,Z2658⟩,⟨Z4092,(R Z7728 u116 116),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R (R Z7733 u28 28) u98 98),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5206,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1790,Z1790⟩,⟨(R Z2663 u116 116),(R Z7097 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4464 u96 96),(R Z7808 u98 98),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5378,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,⟨(R u128 Z2913 128),(R Z7285 u116 116),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4738 u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6860 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,Z7460,Z3385,Z3385⟩⟩,⟨⟨Z564,(R Z4892 u76 76),Z564,Z564⟩,⟨Z1392,(R Z5676 u107 107),Z1392,Z1392⟩,⟨(R u48 Z2403 48),Z6955,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3665,(R Z7596 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4264 u96 96),(R Z7749 u28 28),(R u65 Z24 65)⟩,⟨Z882,Z5266,Z882,Z882⟩,⟨Z1823,(R (R Z5831 u63 63) u127 127),Z1823,Z1823⟩,⟨(R Z2691 u20 20),Z7163,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z286,(R Z4556 u107 107),(R Z7830 u116 116),Z286⟩,⟨Z1058,Z5406,Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R (R Z7322 u28 28) u77 77),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),(R Z6879 u116 116),(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3441,Z7483,Z3441,Z3441⟩⟩,⟨⟨Z663,Z4947,Z663,Z663⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z5708 u107 107),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6988,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨Z3821,Z7626,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R (R Z7768 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z908,Z5304,Z908,Z908⟩,⟨Z1849,(R (R Z5867 u63 63) u127 127),Z1849,Z1849⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7200 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5440 u96 96),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z6816 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7388 u77 77),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z483,(R (R Z4834 u76 76) u96 96),Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5612 u96 96),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2249 48),Z6896,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3501,(R Z7520 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5743,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2550 121),(R Z7037 u77 77),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7651 u28 28),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4412,Z7787,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5349 u96 96),Z958,Z958⟩,⟨Z1897,(R Z6732 u77 77),Z1897,Z1897⟩,⟨(R Z2872 u127 127),(R Z7251 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5477 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2068,(R Z6843 u28 28),Z2068,Z2068⟩,⟨Z3327,Z7439,Z3327,Z3327⟩⟩,⟨⟨Z519,(R (R (R Z4858 u63 63) u76 76) u127 127),Z519,Z519⟩,⟨Z1372,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6923 u77 77),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3610,Z7561,Z3610,Z3610⟩⟩,⟨⟨Z770,(R Z5027 u107 107),Z770,Z770⟩,⟨(R Z1706 u98 98),Z5775,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2620,(R Z7064 u77 77),Z2620,Z2620⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7690 u28 28),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4200,(R Z7737 u28 28),(R u1 Z11 1)⟩,⟨(R Z833 u145 145),Z5218,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨Z1797,(R Z5805 u107 107),Z1797,Z1797⟩,⟨Z2668,Z7123,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4473,(R (R Z7813 u98 98) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5384 u107 107),Z1032,Z1032⟩,⟨Z1937,(R (R Z6769 u28 28) u77 77),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7293 u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4746 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R (R Z5531 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6864,Z2136,Z2136⟩,⟨Z3412,(R Z7465 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R (R (R Z4897 u63 63) u76 76) u127 127),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨(R u84 Z1429 84),(R (R Z5686 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2412,Z6964,Z2412,Z2412⟩,⟨Z3689,Z7601,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4280 u107 107),(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨(R Z890 u20 20),Z5272,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1827,Z5854,Z1827,Z1827⟩,⟨Z2738,(R Z7173 u77 77),Z2738,Z2738⟩⟩,⟨⟨Z290,(R (R Z4585 u63 63) u127 127),(R Z7835 u116 116),Z290⟩,⟨Z1070,Z5413,Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z6791 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7342 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R (R (R Z4798 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R u57 Z1253 57),(R (R Z5576 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2200,Z6884,Z2200,Z2200⟩,⟨Z3447,Z7487,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4951 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1555,(R (R Z5716 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩,⟨Z3825,Z7631,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4366 u63 63) u127 127),(R Z7773 u98 98),(R u1 Z45 1)⟩,⟨Z917,(R (R Z5309 u63 63) u127 127),Z917,Z917⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z5871 u63 63) u127 127),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2832,Z7211,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z317 7),Z4632,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨Z2030,Z6822,Z2030,Z2030⟩,⟨(R u128 Z3116 128),Z7405,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4838 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1322,Z1322⟩,⟨(R u48 Z2254 48),Z6900,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3517,(R Z7528 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5001 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5748,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,Z7044,Z2576,Z2576⟩,⟨(R Z4012 u76 76),Z7656,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4422 u96 96),Z7791,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z5353,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z6744,Z1902,Z1902⟩,⟨(R Z2876 u127 127),(R (R Z7255 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z334,(R (R Z4708 u63 63) u127 127),Z334,Z334⟩,⟨(R u7 Z1148 7),Z5486,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u112 112),(R Z6847 u28 28),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3353,(R (R Z7445 u28 28) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4865 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1377,Z5655,Z1377,Z1377⟩,⟨Z2313,(R Z6928 u77 77),Z2313,Z2313⟩,⟨Z3633,Z7577,Z3633,Z3633⟩⟩,⟨⟨(R u48 Z776 48),Z5032,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1729,Z5780,Z1729,Z1729⟩,⟨Z2633,Z7071,Z2633,Z2633⟩,⟨Z4064,(R Z7696 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4240,(R (R Z7741 u28 28) u98 98),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5234 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),(R Z5809 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,(R Z7132 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z261,Z4491,Z7822,Z261⟩,⟨Z1044,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1044,Z1044⟩,⟨Z1954,(R Z6774 u77 77),Z1954,Z1954⟩,⟨(R u57 Z2946 57),(R (R Z7299 u77 77) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4771 u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,Z5545,Z1212,Z1212⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6868,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3418,Z7471,Z3418,Z3418⟩⟩,⟨⟨Z620,(R (R (R Z4902 u63 63) u76 76) u127 127),Z620,Z620⟩,⟨Z1461,(R (R Z5697 u63 63) u127 127),Z1461,Z1461⟩,⟨(R (R Z2451 u112 112) u127 127),Z6975,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3696,Z7612,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4300,(R Z7760 u28 28),(R u65 Z32 65)⟩,⟨Z895,(R Z5279 u107 107),Z895,Z895⟩,⟨Z1831,(R (R Z5859 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7188,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z294,(R Z4600 u107 107),Z7845,Z294⟩,⟨Z1075,(R (R Z5417 u63 63) u127 127),Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z6802,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),(R (R Z7358 u28 28) u77 77),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z456,(R Z4811 u76 76),Z456,Z456⟩,⟨(R u121 Z1271 121),(R (R Z5586 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u171 171),Z6888,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3471,(R Z7502 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z4968,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1574,(R Z5722 u107 107),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3898,Z7639,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4380,Z7778,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5317,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1869 u116 116),(R Z6715 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2850 u63 63),Z7224,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4646 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5463 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2042,(R Z6831 u98 98),Z2042,Z2042⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩,⟨⟨Z491,(R Z4844 u76 76),Z491,Z491⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u48 Z2260 48),Z6906,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3524,Z7532,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),Z5016,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5755 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7053 u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4028 u76 76),Z7667,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4434 u96 96) u107 107),Z7795,(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,Z6752,Z1909,Z1909⟩,⟨Z2885,Z7261,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4720 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5499,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u112 112),Z6851,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3372,(R Z7450 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z548,(R (R Z4871 u76 76) u107 107),Z548,Z548⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨Z2332,Z6937,Z2332,Z2332⟩,⟨Z3642,(R Z7588 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5045,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1736,(R (R Z5785 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2655,Z7075,Z2655,Z2655⟩,⟨Z4080,Z7724,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4252 u63 63) u127 127),(R (R Z7745 u28 28) u98 98),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1819,Z1819⟩,⟨Z2683,Z7140,Z2683,Z2683⟩⟩,⟨⟨Z268,Z4524,Z7826,Z268⟩,⟨Z1051,(R (R Z5396 u63 63) u127 127),Z1051,Z1051⟩,⟨(R (R Z1974 u110 110) u118 118),Z6779,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z7304 u77 77),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4782 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z5550 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6874,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3425,Z7476,Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z4936 u63 63) u127 127),Z652,Z652⟩,⟨Z1484,(R (R Z5704 u63 63) u127 127),Z1484,Z1484⟩,⟨(R u48 Z2461 48),Z6981,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3795,Z7617,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4318 u96 96),(R (R Z7764 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R (R Z5291 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1835,Z5863,Z1835,Z1835⟩,⟨Z2764,Z7196,Z2764,Z2764⟩⟩,⟨⟨Z298,(R Z4612 u107 107),Z7850,Z298⟩,⟨Z1082,(R Z5433 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z6810 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7367 u77 77),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z464,(R (R Z4826 u76 76) u96 96),Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z5598 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6892,Z2245,Z2245⟩,⟨Z3491,(R Z7510 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R Z4985 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u96 96),(R (R Z5731 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2542 121),Z7006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3988 u76 76),(R Z7647 u28 28),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4392,Z7782,Z88⟩,⟨(R u84 Z947 84),Z5334,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,Z6720,Z1879,Z1879⟩,⟨Z2855,Z7244,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),Z5470,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2053,(R Z6839 u28 28),Z2053,Z2053⟩,⟨Z3322,Z7425,Z3322,Z3322⟩⟩,⟨⟨Z499,(R Z4849 u76 76),Z499,Z499⟩,⟨Z1358,(R Z5641 u96 96),Z1358,Z1358⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6918 u77 77),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3548,(R Z7537 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z5020 u63 63) u127 127),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1700 65),Z5762,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z7060 u77 77) u98 98),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨(R Z4040 u76 76),Z7681,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4450 u96 96),(R (R Z7801 u98 98) u116 116),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R (R Z5372 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1920,(R Z6756 u98 98),Z1920,Z1920⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7275,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4730 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R (R Z5508 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z6856 u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7456,Z3378,Z3378⟩⟩,⟨⟨Z555,(R Z4878 u76 76),Z555,Z555⟩,⟨Z1388,Z5668,Z1388,Z1388⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z6942,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨Z3649,(R Z7592 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5053 u63 63) u127 127),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1782,(R Z5791 u107 107),Z1782,Z1782⟩,⟨Z2659,Z7079,Z2659,Z2659⟩,⟨Z4100,Z7729,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4119 u63 63) u127 127),(R Z7734 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R (R Z5207 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1791,(R Z5802 u107 107),Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z7102,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4466 u63 63) u96 96) u127 127),(R Z7809 u98 98),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5379,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,(R Z6762 u116 116),Z1925,Z1925⟩,⟨Z2914,Z7287,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R Z4739 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5527,Z1184,Z1184⟩,⟨(R u121 Z2126 121),(R (R Z6861 u98 98) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R Z7461 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R (R Z567 u28 28) u140 140),(R (R (R Z4893 u63 63) u76 76) u127 127),(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,⟨Z1393,(R Z5678 u107 107),Z1393,Z1393⟩,⟨(R u48 Z2405 48),(R Z6957 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3666,(R Z7597 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4266,(R Z7750 u28 28),(R u65 Z25 65)⟩,⟨(R Z886 u20 20),(R (R Z5267 u63 63) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1824,(R (R Z5834 u63 63) u127 127),Z1824,Z1824⟩,⟨(R Z2692 u20 20),Z7164,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z287,Z4568,Z7831,Z287⟩,⟨Z1060,(R (R Z5407 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7323 u77 77),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4794 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5562,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6880,Z2194,Z2194⟩,⟨Z3443,(R Z7484 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4948,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1499 u77 77) u125 125),Z5713,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z6990 u116 116),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨Z3822,Z7627,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4359,(R Z7769 u98 98),(R u1 Z41 1)⟩,⟨Z909,Z5305,Z909,Z909⟩,⟨Z1851,(R (R Z5868 u63 63) u127 127),Z1851,Z1851⟩,⟨(R Z2771 u125 125),Z7203,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5441 u96 96),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z6818,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7390 u77 77) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z484,(R (R Z4835 u76 76) u96 96),Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5613 u96 96),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2251,Z6897,Z2251,Z2251⟩,⟨Z3503,(R Z7522 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4992,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),Z5744,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2551 121),Z7038,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4002 u76 76),(R Z7652 u98 98),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4416,Z7788,(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z5350 u96 96),Z961,Z961⟩,⟨Z1898,Z6733,Z1898,Z1898⟩,⟨(R Z2873 u127 127),(R Z7252 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4704,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5478 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R Z6844 u28 28),Z2069,Z2069⟩,⟨Z3328,Z7440,Z3328,Z3328⟩⟩,⟨⟨Z531,(R (R Z4859 u76 76) u107 107),Z531,Z531⟩,⟨Z1373,(R Z5650 u96 96),Z1373,Z1373⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z6924 u77 77) u98 98),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3611,(R Z7568 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u48 Z771 48),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨Z2623,(R Z7067 u77 77),Z2623,Z2623⟩,⟨Z4056,(R Z7692 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4204 u96 96),(R Z7738 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5220,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1803,Z1803⟩,⟨Z2669,(R Z7128 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R (R Z7815 u98 98) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1034,(R Z5386 u107 107),Z1034,Z1034⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6770 u77 77),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R Z7295 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4748 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),Z5532,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z6865,Z2145,Z2145⟩,⟨Z3413,(R (R Z7466 u98 98) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z4899 u76 76),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1435 84),Z5693,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6970,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3690,Z7602,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4284,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5273,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7178 u28 28) u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z291,(R (R Z4586 u63 63) u127 127),Z7837,Z291⟩,⟨Z1072,(R (R Z5414 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z6794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z7354 u28 28) u77 77) u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z450,(R (R Z4800 u76 76) u96 96),Z450,Z450⟩,⟨(R u121 Z1265 121),Z5578,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,(R Z6885 u77 77),Z2204,Z2204⟩,⟨Z3449,(R Z7488 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z689,(R Z4953 u96 96),Z689,Z689⟩,⟨Z1556,(R Z5717 u107 107),Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z6996 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3854,(R Z7633 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4368 u63 63) u127 127),(R (R Z7774 u98 98) u116 116),(R u65 Z62 65)⟩,⟨Z935,Z5310,Z935,Z935⟩,⟨(R Z1866 u98 98),(R (R Z5872 u63 63) u127 127),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2847 u63 63),(R Z7217 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4636,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5453 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u48 Z2032 48),Z6826,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7407,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4839 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,(R (R Z5619 u96 96) u107 107),Z1328,Z1328⟩,⟨(R u48 Z2255 48),(R Z6901 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3519,(R (R Z7529 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z5002,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5750,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7048,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7657,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4424 u96 96),(R Z7792 u116 116),Z141⟩,⟨(R u84 Z999 84),(R Z5354 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,Z6745,Z1903,Z1903⟩,⟨(R Z2877 u127 127),(R Z7256 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4712,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u112 112),(R Z6848 u98 98),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3355,(R Z7446 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4866 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1378,Z5657,Z1378,Z1378⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6929 u77 77),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u48 Z777 48),(R (R Z5035 u63 63) u127 127),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1730,Z5781,Z1730,Z1730⟩,⟨(R Z2635 u179 179),(R Z7072 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4067,(R Z7708 u98 98),Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4244,(R (R Z7742 u28 28) u98 98),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5236 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2677,(R Z7133 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z262,Z4506,Z7823,Z262⟩,⟨Z1046,Z5391,Z1046,Z1046⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6775 u77 77),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z7300 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R Z4774 u76 76),Z386,Z386⟩,⟨(R u84 Z1215 84),Z5546,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6869,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3420,(R Z7472 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z621,(R (R (R Z4903 u63 63) u76 76) u127 127),Z621,Z621⟩,⟨Z1464,Z5699,Z1464,Z1464⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6976,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3756,Z7613,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4304,(R (R Z7761 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R Z5283 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,Z5860,Z1832,Z1832⟩,⟨Z2757,(R Z7192 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z295,(R Z4602 u107 107),(R Z7846 u116 116),Z295⟩,⟨Z1076,Z5429,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6803,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R (R Z7359 u28 28) u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,(R (R (R Z4812 u63 63) u76 76) u127 127),Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5593 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u171 171),Z6889,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3472,Z7503,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z4977,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R Z1579 u63 63),(R Z5723 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2535 121),(R Z7001 u98 98),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3955,(R Z7641 u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4383,Z7779,(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5323,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6716,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2851 u63 63),Z7227,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4647 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5467,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2044 48),Z6834,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩,⟨⟨(R Z492 u76 76),(R Z4846 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5630 u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u48 Z2261 48),Z6913,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3545,Z7534,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),Z5017,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z5756 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R Z7056 u77 77),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R Z4030 u76 76),Z7668,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4436 u96 96) u107 107),(R Z7796 u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z1007 84),Z5369,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,Z6753,Z1911,Z1911⟩,⟨Z2888,Z7262,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4727 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u112 112),Z6852,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3373,(R (R Z7451 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z550,(R (R Z4873 u76 76) u107 107),Z550,Z550⟩,⟨Z1385,(R (R Z5662 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6938 u98 98),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3644,(R (R Z7589 u28 28) u98 98),Z3644,Z3644⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5046 u63 63) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1738,Z5786,Z1738,Z1738⟩,⟨Z2656,Z7076,Z2656,Z2656⟩,⟨Z4084,(R Z7725 u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u65 Z21 65)⟩,⟨Z859,Z5247,Z859,Z859⟩,⟨Z1820,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1820,Z1820⟩,⟨(R Z2688 u20 20),(R Z7147 u98 98),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z269,Z4540,Z7827,Z269⟩,⟨Z1053,Z5403,Z1053,Z1053⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z6783 u28 28),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7308 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R Z5551 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6875,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3427,Z7480,Z3427,Z3427⟩⟩,⟨⟨Z653,Z4940,Z653,Z653⟩,⟨(R (R Z1495 u94 94) u125 125),Z5705,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u48 Z2463 48),(R Z6982 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3799,Z7622,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),Z5299,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,Z5864,Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),Z7197,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4614 u107 107),(R Z7851 u116 116),(R u7 Z304 7)⟩,⟨Z1088,(R (R Z5434 u96 96) u107 107),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6811,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R (R Z7372 u77 77) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z472,(R (R Z4828 u76 76) u96 96),Z472,Z472⟩,⟨(R u121 Z1280 121),(R Z5606 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,(R Z6893 u98 98),Z2246,Z2246⟩,⟨Z3496,(R Z7512 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R u7 Z710 7),(R Z4986 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5739,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2544 121),(R Z7007 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z3990 u76 76),(R Z7648 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4400,Z7783,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),Z5336,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1893,Z6722,Z1893,Z1893⟩,⟨Z2858,(R Z7248 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4691 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5471,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2057,(R (R Z6840 u28 28) u98 98),Z2057,Z2057⟩,⟨Z3323,Z7428,Z3323,Z3323⟩⟩,⟨⟨Z503,(R Z4853 u76 76),Z503,Z503⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5642 u63 63) u96 96) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6920 u77 77),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3550,Z7538,Z3550,Z3550⟩⟩,⟨⟨Z758,(R Z5023 u107 107),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5764,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R Z7061 u77 77),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,⟨(R Z4042 u76 76),(R Z7683 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4452 u96 96),(R Z7803 u98 98),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R Z5373 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1921,Z6758,Z1921,Z1921⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7276 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4731 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5509 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R Z6857 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩,⟨⟨Z557,(R (R (R Z4882 u63 63) u76 76) u127 127),Z557,Z557⟩,⟨Z1389,Z5669,Z1389,Z1389⟩,⟨(R (R Z2347 u77 77) u125 125),Z6943,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,⟨Z3651,(R Z7593 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5054,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1787,(R Z5792 u107 107),Z1787,Z1787⟩,⟨(R Z2660 u116 116),(R Z7080 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4104,(R Z7730 u116 116),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4120 u63 63) u127 127),(R Z7735 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),(R Z5209 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1792,(R Z5803 u107 107),Z1792,Z1792⟩,⟨Z2665,(R Z7108 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4467 u63 63) u96 96) u127 127),(R (R Z7810 u98 98) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5380,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,Z6763,Z1928,Z1928⟩,⟨(R u128 Z2924 128),(R Z7288 u116 116),(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4741 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z5529,Z1191,Z1191⟩,⟨(R u121 Z2128 121),(R Z6862 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R Z7463 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z4894 u76 76),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u84 Z1422 84),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u48 Z2406 48),(R Z6961 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3668,Z7598,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4272,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R Z5268 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R (R Z5836 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2719,(R Z7165 u116 116),Z2719,Z2719⟩⟩,⟨⟨Z288,Z4576,Z7833,Z288⟩,⟨Z1064,Z5410,Z1064,Z1064⟩,⟨(R u7 Z1986 7),Z6789,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z7325 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4796 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,(R Z6881 u116 116),Z2196,Z2196⟩,⟨Z3445,Z7485,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4949,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z5714,Z1553,Z1553⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z6992 u28 28),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨Z3823,(R Z7628 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R Z7771 u98 98),(R u1 Z42 1)⟩,⟨Z910,(R (R Z5306 u63 63) u127 127),Z910,Z910⟩,⟨Z1853,Z5869,Z1853,Z1853⟩,⟨Z2825,Z7204,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R (R (R Z5442 u63 63) u96 96) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z6819 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 Z3103 128),(R (R Z7393 u77 77) u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z485,(R (R Z4836 u76 76) u96 96),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5614 u96 96),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2252,Z6898,Z2252,Z2252⟩,⟨Z3505,(R Z7526 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z4996,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5745,Z1614,Z1614⟩,⟨Z2556,Z7041,Z2556,Z2556⟩,⟨(R Z4004 u76 76),Z7653,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4419 u63 63) u127 127),(R Z7789 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R (R Z5351 u63 63) u96 96) u127 127),Z969,Z969⟩,⟨Z1899,(R Z6738 u28 28),Z1899,Z1899⟩,⟨Z2874,(R Z7253 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4706 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,(R Z6845 u28 28),Z2072,Z2072⟩,⟨Z3351,Z7443,Z3351,Z3351⟩⟩,⟨⟨(R Z540 u76 76),(R Z4862 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1374,(R (R (R Z5651 u63 63) u96 96) u127 127),Z1374,Z1374⟩,⟨Z2295,(R Z6925 u77 77),Z2295,Z2295⟩,⟨Z3613,Z7569,Z3613,Z3613⟩⟩,⟨⟨(R u48 Z773 48),Z5030,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1724,(R (R Z5778 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2629,Z7069,Z2629,Z2629⟩,⟨Z4059,(R Z7693 u28 28),Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4224,(R (R Z7739 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5221 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z5807 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2671,(R (R Z7129 u28 28) u98 98),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4478 u107 107),Z7818,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z5387 u107 107),Z1038,Z1038⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6771 u77 77) u98 98),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R (R Z7297 u28 28) u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4749 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),Z5539,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,Z6866,Z2151,Z2151⟩,⟨Z3415,Z7469,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R (R Z4900 u63 63) u76 76) u127 127),Z609,Z609⟩,⟨(R (R Z1443 u76 76) u96 96),Z5695,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6972 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3691,(R Z7603 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4292,(R Z7755 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),Z5275,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,(R (R Z5856 u63 63) u127 127),Z1829,Z1829⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7179 u77 77),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z292,(R (R Z4587 u63 63) u127 127),Z7843,Z292⟩,⟨Z1073,Z5415,Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z6795,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R (R Z7355 u28 28) u77 77),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z452,(R (R Z4804 u76 76) u107 107),Z452,Z452⟩,⟨(R u121 Z1268 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2206,Z6886,Z2206,Z2206⟩,⟨Z3469,(R Z7491 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z4960,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1558,(R Z5719 u107 107),Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z6997 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,Z7634,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4372 u96 96),(R Z7775 u98 98),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z5311 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6713,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2848,Z7218,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z4640,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5454,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 Z2038 48),(R Z6829 u28 28),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7408,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4840 u76 76) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5622 u96 96) u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2258,Z6903,Z2258,Z2258⟩,⟨Z3521,(R Z7530 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z736 71),Z5010,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5751 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7049,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7658 u116 116),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4428 u96 96),Z7793,(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z5360,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1905,(R Z6748 u77 77),Z1905,Z1905⟩,⟨Z2878,Z7258,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4718 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5497,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2079,Z6849,Z2079,Z2079⟩,⟨Z3357,(R Z7448 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,Z5659,Z1379,Z1379⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6934,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3637,Z7581,Z3637,Z3637⟩⟩,⟨⟨(R u48 Z778 48),Z5043,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1734,(R (R Z5782 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2651,Z7073,Z2651,Z2651⟩,⟨Z4068,Z7717,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R (R Z7743 u28 28) u98 98),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5241 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z5812 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2678,(R Z7134 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z265,(R (R Z4510 u63 63) u127 127),Z7824,Z265⟩,⟨Z1047,Z5393,Z1047,Z1047⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6776 u77 77),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7301 u77 77),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z387,(R (R Z4775 u76 76) u107 107),Z387,Z387⟩,⟨(R u84 Z1220 84),Z5548,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6871,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3422,Z7473,Z3422,Z3422⟩⟩,⟨⟨Z623,(R Z4924 u96 96),Z623,Z623⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5700,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6978,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3793,Z7614,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4310 u63 63) u127 127),(R Z7762 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,(R (R Z5861 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2758,Z7193,Z2758,Z2758⟩⟩,⟨⟨Z296,(R Z4609 u107 107),Z7847,Z296⟩,⟨Z1077,(R (R Z5430 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z461,(R Z4824 u76 76),Z461,Z461⟩,⟨(R u121 Z1276 121),(R Z5596 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,⟨Z3488,Z7505,Z3488,Z3488⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4978 u63 63) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1590,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2538 121),Z7003,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z3976 u76 76),Z7642,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4384,(R Z7780 u116 116),(R u65 Z69 65)⟩,⟨Z943,Z5325,Z943,Z943⟩,⟨Z1871,Z6717,Z1871,Z1871⟩,⟨Z2852,(R Z7238 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4648 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5468,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2047 48),Z6835,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3319,(R Z7421 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4847 u76 76),Z493,Z493⟩,⟨Z1341,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1341,Z1341⟩,⟨Z2262,(R Z6915 u116 116),Z2262,Z2262⟩,⟨Z3546,Z7535,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),Z5018,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5759 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7058 u28 28) u77 77),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R Z4032 u76 76),Z7672,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4440 u96 96),(R Z7798 u98 98),(R Z166 u20 20)⟩,⟨(R u84 Z1008 84),Z5370,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,(R Z6754 u28 28),Z1914,Z1914⟩,⟨Z2897,(R Z7263 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4728 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5505 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6853,Z2083,Z2083⟩,⟨Z3375,(R Z7452 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z551,(R (R Z4874 u76 76) u107 107),Z551,Z551⟩,⟨Z1386,(R Z5663 u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z6939,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z5050 u63 63) u127 127),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1765,(R (R Z5787 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2657,Z7077,Z2657,Z2657⟩,⟨(R Z4088 u107 107),Z7727,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4260,(R (R Z7747 u28 28) u98 98),(R u65 Z22 65)⟩,⟨Z864,Z5256,Z864,Z864⟩,⟨Z1821,Z5826,Z1821,Z1821⟩,⟨(R Z2689 u20 20),Z7153,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z270,(R (R Z4551 u63 63) u127 127),(R Z7828 u116 116),Z270⟩,⟨Z1054,Z5404,Z1054,Z1054⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6784,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7309 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4787 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z5553 u107 107),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6876 u116 116),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3428,(R Z7481 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z654,Z4941,Z654,Z654⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R Z5706 u63 63) u127 127),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R u48 Z2472 48),Z6983,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3800,Z7623,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4332,(R (R Z7766 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),Z5301,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,(R (R Z5865 u63 63) u127 127),Z1837,Z1837⟩,⟨(R (R Z2767 u118 118) u125 125),Z7198,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4616 u107 107),(R Z7852 u116 116),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5437 u96 96),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z6814,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z7375 u77 77) u98 98) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z473,(R (R Z4832 u76 76) u96 96),Z473,Z473⟩,⟨Z1282,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1282,Z1282⟩,⟨(R u48 Z2247 48),Z6894,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R Z4988 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5741,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z7012 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3992 u76 76),(R Z7649 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4404,Z7784,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5339 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,Z6727,Z1894,Z1894⟩,⟨Z2863,(R (R Z7249 u28 28) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4692 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,(R Z6841 u28 28),Z2059,Z2059⟩,⟨Z3325,(R Z7434 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z514,(R Z4856 u76 76),Z514,Z514⟩,⟨Z1368,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6921 u77 77),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3551,(R Z7542 u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u48 Z768 48),(R Z5025 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1703 65),(R (R Z5767 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7062 u77 77),Z2613,Z2613⟩,⟨(R Z4044 u76 76),(R Z7688 u28 28),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4456 u96 96),(R Z7804 u98 98),(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5376,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1922,Z6759,Z1922,Z1922⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7277,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4732 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5519 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z6858 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,Z7458,Z3382,Z3382⟩⟩,⟨⟨Z559,(R Z4889 u76 76),Z559,Z559⟩,⟨Z1390,Z5670,Z1390,Z1390⟩,⟨Z2401,(R Z6949 u28 28),Z2401,Z2401⟩,⟨Z3661,(R Z7594 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z811,(R (R Z5056 u63 63) u127 127),Z811,Z811⟩,⟨Z1788,(R Z5793 u107 107),Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z7081,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4108,Z7731,Z4108,Z4108⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39109 ok39109)
