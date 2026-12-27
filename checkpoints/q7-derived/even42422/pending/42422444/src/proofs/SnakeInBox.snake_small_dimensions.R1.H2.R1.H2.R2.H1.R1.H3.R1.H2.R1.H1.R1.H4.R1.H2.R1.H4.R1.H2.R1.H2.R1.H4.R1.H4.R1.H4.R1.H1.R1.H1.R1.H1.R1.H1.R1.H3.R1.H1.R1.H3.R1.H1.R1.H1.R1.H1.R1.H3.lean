import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 720657309608706068) (lf 57349)) (node (lf 11476983971) (lf 15301640216) (lf 891820485338775620) (lf 11476983971)) (node (lf 927851487757353094) (lf 1026926275271098432) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 138001460625470) (lf 7315742765) (lf 7315742765))) (node (node (lf 109960827576452) (lf 10469212171) (lf 7453223278585886048278) (lf 109960827576452)) (node (lf 24741897609229) (lf 136349911810076) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1144030862041235540) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 7231817306008113594376) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 105562445267008) (lf 882793494874718240) (lf 12013707411)) (node (lf 12550824099) (lf 139649520484396) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 1130512367248523272) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 7969885227341442498568) (lf 3318163) (lf 3318163))) (node (node (lf 981886983818403978) (lf 139647305891946) (lf 1071957877524906022) (lf 981886983818403978)) (node (lf 175926223028272) (lf 136347495776310) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1103492969715548186) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 747674510937079820) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3391859) (lf 7305658332095684329492) (lf 1204359)) (node (lf 94569074278532) (lf 8486276978811053899804) (lf 111057654382666) (lf 94569074278532)) (node (lf 48933703852101) (lf 13422477384) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718415) (lf 138003608223824) (lf 17114718415) (lf 17114718415))) (node (node (lf 95118293082253) (lf 1026915282369413164) (lf 8191210135125922136086) (lf 95118293082253)) (node (lf 130304007577741) (lf 11543167020) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 126458467762266) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 828752500516749320) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108525670547) (lf 14227767307) (lf 765702101975515172) (lf 117108525670547)) (node (lf 16644571321) (lf 1026922976333217846) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825608357357961290) (lf 134702523580428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186389) (lf 11543085080) (lf 999890383721447462) (lf 103914386186389)) (node (lf 869298094524989600) (lf 900822187169611834) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522881) (lf 999900281742016524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 999900282278887444) (lf 2483200005)) (node (lf 2617548809) (lf 837755298369716252) (lf 2617548809) (lf 2617548809)) (node (lf 118760746303684) (lf 9150611991234194735176) (lf 118760746303684) (lf 118760746303684)) (node (lf 1007699) (lf 5534689829625983565832) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 125351036895243) (lf 7231844337501482516506) (lf 1433739)) (node (lf 7449468971) (lf 8412580083304722071596) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429617172) (lf 136354877866086) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2056429) (lf 747672311913824264) (lf 2056429) (lf 2056429))) (node (node (lf 84023517438318590189256710) (lf 14630469643) (lf 1071957877390688292) (lf 84023517438318590189256710)) (node (lf 9224227824150620029098) (lf 1026930672914726966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 1130500273425743892) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 6272568601973985820684) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 12482723864) (lf 891809488611885104) (lf 2214846491)) (node (lf 1613893) (lf 126456320278586) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 8191327223218675843084) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 109960223064088) (lf 6125012669280108625942) (lf 581639)) (node (lf 58827831861283) (lf 116558702215196) (lf 58827831861283) (lf 58827831861283)) (node (lf 5033730061) (lf 981901274113589332) (lf 5033730061) (lf 5033730061)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 12483354682) (lf 6493992592248802672672) (lf 5436219409)) (node (lf 4362477615) (lf 8486457131592242069548) (lf 4362477615) (lf 4362477615)) (node (lf 52232775720983) (lf 1103466580228128776) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 101164197216264) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454868) (lf 1138794) (lf 828755801064947750) (lf 10330573015638421454868)) (node (lf 34638576148527) (lf 14630469686) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357382577569822) (lf 1130512368188047382) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408169) (lf 828750301761896460) (lf 3408169) (lf 3408169))) (node (node (lf 106113677893777) (lf 1026937269984591896) (lf 972886383511928902) (lf 106113677893777)) (node (lf 125908377182341) (lf 8412670166292385923136) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032805) (lf 1130514568956166192) (lf 8121032805) (lf 8121032805)) (node (lf 3490135) (lf 6493947549655459119124) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 6493992585651732906004) (lf 155659)) (node (lf 15235113123) (lf 17046683672) (lf 999906875724660804) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1116998268758081600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941733) (lf 1130512371275055172) (lf 1941733) (lf 1941733))) (node (node (lf 352267) (lf 1035913685531148316) (lf 828753600967917590) (lf 352267)) (node (lf 11068532859376786292748) (lf 9150611967044938924060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 1144034160575987798) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 6051252706886319079432) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 13422878792) (lf 999887085186564128) (lf 14161207443)) (node (lf 20669939732) (lf 9371972904725949218860) (lf 20669939732) (lf 20669939732)) (node (lf 14564360392) (lf 1130525561388253192) (lf 14564360392) (lf 14564360392)) (node (lf 3547567) (lf 909801896888844296) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 837755296490422296) (lf 882796791798988838) (lf 18143888236565)) (node (lf 106115691421873) (lf 8043645209526441345082) (lf 106115691421873) (lf 106115691421873)) (node (lf 1035953273856082082) (lf 137999044902938) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408183) (lf 7453250294686092181516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3252619) (lf 747678908983590932) (lf 1335435)) (node (lf 125355869642884) (lf 837755296490635292) (lf 118754235842640) (lf 125355869642884)) (node (lf 48933166948361) (lf 119860189937736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712428351662) (lf 1130534363252768862) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774704907479523466) (lf 1116987274916986924) (lf 8191246163922941165590) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 1116987273641377836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 1026940568922259546) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 8191093033839028895752) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747794) (lf 1035944471588290644) (lf 7305703376888051138596) (lf 116558702747794)) (node (lf 34638576050203) (lf 1144016568389681206) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439179) (lf 1130514566540247052) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 105557411676184) (lf 972878685991010346) (lf 88521223348365)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 7305793435686459179020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 882786896194338836) (lf 11074084997)) (node (lf 7046750217) (lf 7379562406379015110684) (lf 7046750217) (lf 7046750217)) (node (lf 1663051) (lf 9371981927318366765128) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 6124985639985762959368) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 9329000502) (lf 828752501724708890) (lf 1695919)) (node (lf 11879702699) (lf 7822320301741961707564) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 139654620758136) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 8191120055436793167880) (lf 2007261) (lf 2007261))) (node (node (lf 1237126) (lf 119856096428122) (lf 7969876235535350530084) (lf 1237126)) (node (lf 9224227823600260169882) (lf 1026937269984591926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1130512368053829652) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 105558888153112) (lf 909831590682116158) (lf 2080595991)) (node (lf 5704851525) (lf 1026922976736215098) (lf 5704851525) (lf 5704851525)) (node (lf 1108016365720846502) (lf 1130534359494672422) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260753) (lf 6124994653782087483412) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 1105944) (lf 693636812966674454) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 9150539909450900865052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285802479684) (lf 126458065109076) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1728691) (lf 7010438362724686807048) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1026922978950807610) (lf 828753601639006240) (lf 10805715081)) (node (lf 12953460911) (lf 11543429164) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 1103472077786349576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388927) (lf 7453340364479616499720) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 16644137080) (lf 792724799251415078) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 1144034160575987766) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17047478490) (lf 137998776467478) (lf 17047478490) (lf 17047478490)) (node (lf 3260715) (lf 7453205258689818394636) (lf 3260715) (lf 3260715))) (node (node (lf 105563922071696) (lf 1144030862041055256) (lf 111063023091786) (lf 105563922071696)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 134703329247300) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473755) (lf 7305604288900155785236) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 738671708118220820) (lf 548899)) (node (lf 368677) (lf 1144040757645852696) (lf 8781560015069509140550) (lf 368677)) (node (lf 57729259987013) (lf 8043735289215570313288) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324327) (lf 138001997496390) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 900814492534374444) (lf 8191102048734865047574) (lf 1400971)) (node (lf 97318390292621) (lf 1116978477548781596) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416017) (lf 16643981398) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 7231844327605877866504) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 109960223342664) (lf 7305658340891777351716) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1144008871808679980) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006204616) (lf 666609718919331852) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 999873890375827464) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 1026906483658555416) (lf 8191246172719034187814) (lf 51129505521677)) (node (lf 106115557171377) (lf 864793390150582330) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568226422340206628) (lf 1130496975696117792) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473723) (lf 8781415867995595816972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3449251) (lf 7010555462912068419604) (lf 1597603)) (node (lf 6912663591) (lf 85767678771228) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 9150566955237920948296) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973843120) (lf 5903588682303826657288) (lf 15973843120) (lf 15973843120))) (node (node (lf 385055) (lf 116557292929078) (lf 8191327228716233981974) (lf 385055)) (node (lf 8707709976289488437388) (lf 8043618180232095678508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 1117012562409242714) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 828753600028393480) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 1106006) (lf 792723701350400036) (lf 1237015)) (node (lf 11585104751532957843482) (lf 12885426230) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245066907) (lf 1130534357749841932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 7453151215494289850380) (lf 3211543) (lf 3211543))) (node (node (lf 103914386137229) (lf 125351036895256) (lf 891813893100847152) (lf 103914386137229)) (node (lf 13624713411) (lf 102261695627322) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1130525563267301412) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 7453376395475658784780) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 891794097059708948) (lf 13221601413)) (node (lf 7046832137) (lf 8412580074508629049372) (lf 7046832137) (lf 7046832137)) (node (lf 113263322349706) (lf 981901273039814740) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 7305577260705321746440) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 900822189115768890) (lf 882806692369694746) (lf 2214731789)) (node (lf 11745452199) (lf 8412616112101741101100) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1144039658134257764) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 792708306576998408) (lf 1810621) (lf 1810621))) (node (node (lf 18143619768329) (lf 15301640199) (lf 891802891542118436) (lf 18143619768329)) (node (lf 12953559213) (lf 1144030862041055286) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 1130491477466808342) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 7305604284502109274124) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 1144019866924613656) (lf 104465953521726) (lf 6375596055)) (node (lf 6778691653) (lf 9371981919621785370682) (lf 6778691653) (lf 6778691653)) (node (lf 9076870067985174806694) (lf 1130512369530224682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 7010438369321756573716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899086345) (lf 126453166161944) (lf 7010483406417541988374) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 1035913683047989276) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 7969669054559328321544) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 102263910383674) (lf 747685506053357600) (lf 1204243)) (node (lf 12953460881) (lf 119858310889516) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 1130496974085505032) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555360443678910) (lf 7305793433487435923464) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85232590957989897477251082) (lf 1035953267949748324) (lf 855785095410728998) (lf 85232590957989897477251082)) (node (lf 140200551866543) (lf 16643981366) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 1130494776270176282) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 7453223273088327909388) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 126450683002904) (lf 12348883024) (lf 2885984291)) (node (lf 56630687899719) (lf 8412697187890150195264) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609034) (lf 16443179088) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244383) (lf 6051252713483388846100) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 6272640663966070390804) (lf 1204357)) (node (lf 6778363941) (lf 7822194192156302082076) (lf 8191327255104513048646) (lf 6778363941)) (node (lf 44535120453641) (lf 954873079279550536) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 138002265931850) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1946263557) (lf 11543830572) (lf 101165136740374) (lf 1946263557)) (node (lf 130303739125901) (lf 864785690750533676) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 136347495776342) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 8191075019440519381000) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704458261) (lf 116557561380948) (lf 747687705076613156) (lf 5704458261)) (node (lf 16644571321) (lf 954865381221548086) (lf 16644571321) (lf 16644571321)) (node (lf 51133398212635) (lf 1130491476795719692) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 999873891047030792) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 94561624227864) (lf 972868784883367974) (lf 88521223397525)) (node (lf 869299194305118384) (lf 8043681238323460374586) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681093) (lf 1130514567882424352) (lf 130307497681093) (lf 130307497681093)) (node (lf 3350935) (lf 855785093665898508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 882806691967041556) (lf 2483101701)) (node (lf 126455045701766) (lf 85769020948508) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502125765) (lf 136352864600136) (lf 119310502125765) (lf 119310502125765)) (node (lf 974947) (lf 7010393326728413020168) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 119856096297014) (lf 6125039693076896153626) (lf 1187979)) (node (lf 4228259887) (lf 9150422824656682041388) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 15301689444) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 7453232278088559411208) (lf 1007725) (lf 1007725))) (node (node (lf 47830836387863) (lf 126453166162006) (lf 909828290805055524) (lf 47830836387863)) (node (lf 105015911276715) (lf 1116998268757737526) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 738671711003901972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 666609717644263436) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939732) (lf 864793387331960856) (lf 855780693203468336) (lf 8117414157133615939732)) (node (lf 14161600707) (lf 981886980462428218) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 134702523793446) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195211) (lf 8191264172823892541452) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 85771235328024) (lf 81370840432660) (lf 1105927)) (node (lf 1400875) (lf 8486403079600620503068) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 1117009263874195540) (lf 5436432453) (lf 5436432453)) (node (lf 2023651) (lf 666607518621007880) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 102263910219834) (lf 882790194729222170) (lf 3288473609)) (node (lf 16040452263) (lf 9371846803936382615596) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 1103458883646619656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227967) (lf 855785093397463048) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48930482233365) (lf 15436144742) (lf 90166933454884) (lf 48930482233365)) (node (lf 35738356244535) (lf 126450683002934) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 1130500273559961622) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211559) (lf 8781343810401557757964) (lf 3211559) (lf 3211559))) (node (node (lf 35736342700049) (lf 109958276907032) (lf 107764488208452) (lf 35736342700049)) (node (lf 125908377182403) (lf 109964048269376) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 138000118644778) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 675621314945531924) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900799099506311300) (lf 954848892238331932) (lf 720658410730946582) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 9371927859933582409756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 1035944469642133588) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 5903651732698609958920) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 900825483422728203) (lf 972878685319921696) (lf 3422773267)) (node (lf 483379) (lf 125355869110316) (lf 483379) (lf 483379)) (node (lf 48934106505241) (lf 138001058430984) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 8191237149027105013768) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 1117019160754192486) (lf 101166210482214) (lf 120409073885339)) (node (lf 139650863194286) (lf 1117018059967332406) (lf 139650863194286) (lf 139650863194286)) (node (lf 6913024035) (lf 138001058578458) (lf 6913024035) (lf 6913024035)) (node (lf 3326257) (lf 6494001588452941152268) (lf 3326257) (lf 3326257))) (node (node (lf 11208532131) (lf 14630469656) (lf 999903577860980798) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 126456722931776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176132714901618730) (lf 138004682702958) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3506533) (lf 7969714097152671875092) (lf 90117)) (node (lf 12013854883) (lf 15435874328) (lf 909834882237677636) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 9371972915721065496640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893029) (lf 1130525565012131902) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 10470121500) (lf 7969732112650693017622) (lf 1138699)) (node (lf 59926403964941) (lf 139648446742556) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893198023) (lf 9372062998708729348180) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 693629114774667272) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1116998270033264704) (lf 8191246169420499304480) (lf 14161191059)) (node (lf 12550824083) (lf 8486529189186280128556) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 1130514566271811592) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1144050654123114616) (lf 8191210143922015158310) (lf 8043618171440365453450)) (node (lf 175926223028256) (lf 139646433312822) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1130514567479771162) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 828755799320117260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3424627) (lf 747678907372978196) (lf 1335431)) (node (lf 125355869642914) (lf 774704904928591900) (lf 8191327257303536304202) (lf 125355869642914)) (node (lf 57729796874309) (lf 1026930672914841672) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718383) (lf 16845176912) (lf 17114718383) (lf 17114718383))) (node (node (lf 6346382602072256233604) (lf 1035922481624170540) (lf 855766399552307222) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1026915279751790636) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 14630600794) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 7305649318299359805448) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670533) (lf 14228217940) (lf 7969759141945038684196) (lf 117108525670533)) (node (lf 1531963) (lf 1035930175722176566) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 101164466003980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230805) (lf 1026915279751708696) (lf 7969786166841337839658) (lf 121506572230805)) (node (lf 1597507) (lf 9150485882748046737466) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 134702523777060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 101164465848332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 101165002719252) (lf 4630683653)) (node (lf 7046750245) (lf 8043618171436002656284) (lf 7046750245) (lf 7046750245)) (node (lf 110514207752328) (lf 9371972920119112007752) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007667) (lf 5682263782215928414216) (lf 1007667) (lf 1007667))) (node (node (lf 1695883) (lf 126452897726518) (lf 7305631313796454940698) (lf 1695883)) (node (lf 4228243495) (lf 8486367059599694495788) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237843) (lf 139653412798566) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056413) (lf 8781397851398063046664) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279781031942) (lf 14630871130) (lf 8191210142822503530532) (lf 84023517546408279781031942)) (node (lf 9224227824150620029082) (lf 109958276907062) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761947) (lf 134702523645972) (lf 761947) (lf 761947)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 102261695397912) (lf 891809490222497840) (lf 2214846487)) (node (lf 4899512387) (lf 12483117114) (lf 4899512387) (lf 4899512387)) (node (lf 131407143297191) (lf 137999850012710) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539277) (lf 5682272796012252938260) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122439) (lf 116557561364504) (lf 828747003898052630) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8412670146501176623132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6241738765) (lf 9150566961834990714964) (lf 6241738765) (lf 6241738765)) (node (lf 2056371) (lf 6272568599774962565128) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 12482723851) (lf 7969732118148251156512) (lf 9731940489)) (node (lf 4362477613) (lf 954857686116761644) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 1130488177992351752) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902398014) (lf 972878683709308936) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573011789929414664) (lf 16643981319) (lf 828759099599880230) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 1026940568519524406) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 1130514567211335702) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457321) (lf 7010483400919983849484) (lf 3457321) (lf 3457321))) (node (node (lf 105563922071696) (lf 1035944469373550616) (lf 999907981276201030) (lf 105563922071696)) (node (lf 1026937276696404162) (lf 8486457142587358347328) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258185) (lf 138000521101360) (lf 7047258185) (lf 7047258185)) (node (lf 3359067) (lf 828747003763834900) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 828752501322055700) (lf 286731)) (node (lf 8338730055520019054755) (lf 125351439925272) (lf 107759119499332) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1144019866924957760) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 1103500669115629636) (lf 1941677) (lf 1941677))) (node (node (lf 614411) (lf 85771235967004) (lf 7305658333195195957270) (lf 614411)) (node (lf 11068532857727317475340) (lf 9371972895929856196636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 15301640278) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 6125039683181291503624) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 13422362635) (lf 6494001601647080685604) (lf 12013756563)) (node (lf 169328146415636) (lf 1035922479409578028) (lf 169328146415636) (lf 169328146415636)) (node (lf 16644776148) (lf 137997836943368) (lf 16644776148) (lf 16644776148)) (node (lf 3383707) (lf 8191264170624869285896) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 85767678558232) (lf 7969876236634862157862) (lf 18143888236557)) (node (lf 106115691389105) (lf 105565599039546) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1130534358689366042) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 7969759128750899150860) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3375481) (lf 6494019607249497178132) (lf 1597579)) (node (lf 1368103) (lf 864776894657511452) (lf 122052770775120) (lf 1368103)) (node (lf 57729259970569) (lf 8412697192288196706376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960177) (lf 5460866824533992112136) (lf 16040960177) (lf 16040960177))) (node (node (lf 774704907278172292) (lf 1144008871808172043) (lf 891795196571336726) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 1144008871808253996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981901281160872082) (lf 9150612001129799385178) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1040507) (lf 738665112659066888) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 116557561544788) (lf 7453277329477995986980) (lf 116558232961156)) (node (lf 32439015923739) (lf 900825483422728246) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 137998105182220) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 7010429357724455305228) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682645) (lf 116553870131224) (lf 891806191687614506) (lf 121506840682645)) (node (lf 5570650179) (lf 9371900854828492554298) (lf 5570650179) (lf 5570650179)) (node (lf 65428391796839) (lf 1130511269615927332) (lf 65428391796839) (lf 65428391796839)) (node (lf 3227975) (lf 7453367388276404027404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 882786897804951572) (lf 13221568645)) (node (lf 3288637449) (lf 864776896133988380) (lf 3288637449) (lf 3288637449)) (node (lf 7181393995) (lf 1117002666804592712) (lf 7181393995) (lf 7181393995)) (node (lf 13651140118577370775602) (lf 6493920521460625080328) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 927837190414745734) (lf 136348770959414) (lf 828753601236353050) (lf 927837190414745734)) (node (lf 11879702695) (lf 900814489246040108) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 9150621013826612281444) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 828759097586614280) (lf 2007229) (lf 2007229))) (node (node (lf 18143619768341) (lf 1117012563684425818) (lf 8191237164420267802660) (lf 18143619768341)) (node (lf 12953559227) (lf 1035944469373550646) (lf 12953559227) (lf 12953559227)) (node (lf 761885) (lf 1130514567077117972) (lf 761885) (lf 761885)) (node (lf 3490077) (lf 828747003226963980) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 981890277923356696) (lf 104465953325118) (lf 4228112411)) (node (lf 6778593349) (lf 9371972912422530613306) (lf 6778593349) (lf 6778593349)) (node (lf 1071983720075411622) (lf 138001058709546) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293521) (lf 6272568606372032331796) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 196619) (lf 6051252714582900473878) (lf 1122313)) (node (lf 102816082665643) (lf 9371900838335818137628) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285399777292) (lf 14227947604) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 9224480056518695862450) (lf 7305586267904576503816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 1035930177937129530) (lf 747685504442744864) (lf 11879456905)) (node (lf 106114751766673) (lf 1026915279752052780) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 1130493675550572552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310257855) (lf 8191210127429340741640) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738740763) (lf 17046683655) (lf 7969786164642314584102) (lf 50031738740763)) (node (lf 106115691405487) (lf 15301640246) (lf 106115691405487) (lf 106115691405487)) (node (lf 139652943790286) (lf 1130534358420930582) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309867) (lf 720652911562194956) (lf 3309867) (lf 3309867))) (node (node (lf 12886220944) (lf 119852807929880) (lf 111063023288394) (lf 12886220944)) (node (lf 1026937276495052932) (lf 12885606464) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076801099) (lf 134703463465030) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490139) (lf 7453178241490100633620) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 7969732111551181389844) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 139646433312792) (lf 972886377069412422) (lf 6778363941)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 1130525565549002822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1663115) (lf 954857688331354156) (lf 747680008495218710) (lf 1663115)) (node (lf 130304007577771) (lf 1144000075715657756) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513254010252492816) (lf 17046683734) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 66528440295513) (lf 7305631303900850290696) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704425491) (lf 1117002667811340360) (lf 747687703466000420) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 9372062976718496792620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 74773770665992) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875818004) (lf 1035913683047514136) (lf 891803992664358950) (lf 10478164982626875818004)) (node (lf 106115557171361) (lf 9150449853951027707962) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134550210374361710628) (lf 134702523744288) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506491) (lf 7453277316283856453644) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7969786154746709934100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 10469425180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 125357748158536) (lf 57730333745161) (lf 57730333745161)) (node (lf 1949872) (lf 6051162634893771505672) (lf 1949872) (lf 1949872))) (node (node (lf 647199) (lf 116557561364534) (lf 972859989864153110) (lf 647199)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 1144034160576118874) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089211) (lf 7010510420318724866056) (lf 2089211) (lf 2089211))) (node (node (lf 30238247673875) (lf 704523) (lf 855785095276511268) (lf 30238247673875)) (node (lf 11585104749883086422042) (lf 1026926274868150326) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 1130485979774369812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 666609716033650700) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 126450682740760) (lf 101166881570864) (lf 121506572181645)) (node (lf 14161584323) (lf 1116994970223034426) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 134701181108260) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 891789697402585100) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 909808493958610964) (lf 11074183301)) (node (lf 1333122667527847972) (lf 864776897476165660) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 119860593516682) (lf 14227783764) (lf 119860593516682) (lf 119860593516682)) (node (lf 2007251) (lf 666607517010395144) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 954865381221548043) (lf 101165405175834) (lf 3288473613)) (node (lf 12819226795) (lf 8486403088396713525292) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 1144040757645885542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1126034063100707004) (lf 7969786148149640167432) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 48930482233367) (lf 15301927012) (lf 891802893152731172) (lf 48930482233367)) (node (lf 12953559197) (lf 119852807929910) (lf 12953559197) (lf 12953559197)) (node (lf 121510666338460) (lf 1130493676490096662) (lf 121510666338460) (lf 121510666338460)) (node (lf 3244321) (lf 7453178237092054122508) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 954873077803057176) (lf 1071961177267748926) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 1116994970223198266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 1130514568553513002) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 675621313334919188) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899151881) (lf 85771235541020) (lf 720658409120333846) (lf 4899151881)) (node (lf 783720904639398026) (lf 85769021210652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1026937270387376212) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8191029983444245594120) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 792721502327144480) (lf 1543675923)) (node (lf 864788446912544912) (lf 8486484153190006341676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 1103478674856214536) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443547838) (lf 7453367386077380771848) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85232590957989897410068490) (lf 125351439925259) (lf 882806693175001126) (lf 85232590957989897410068490)) (node (lf 105565935583406) (lf 17046683702) (lf 105565935583406) (lf 105565935583406)) (node (lf 6913040483) (lf 1103475377529241626) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 738667310071709708) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 7114244120) (lf 118759604682840) (lf 2886000675)) (node (lf 56630687883331) (lf 981890278997311552) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261609002) (lf 134704671424600) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277151) (lf 6125039689778361270292) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 6494001592850987663380) (lf 1335429)) (node (lf 6778298373) (lf 774704903586414620) (lf 972886378143219782) (lf 6778298373)) (node (lf 57730333745223) (lf 9150539933640156676168) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718439) (lf 1130525565817438282) (lf 17114718439) (lf 17114718439))) (node (node (lf 3020136461) (lf 11543085067) (lf 972878684648833046) (lf 3020136461)) (node (lf 103915728511141) (lf 900814488306368556) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 139646433312854) (lf 6107619411) (lf 6107619411)) (node (lf 206716307046488) (lf 720650714149552136) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5704491029) (lf 981901276328181844) (lf 828755800930730020) (lf 5704491029)) (node (lf 16644571321) (lf 102260353220662) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905995) (lf 1130493675819008012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 900814488306286616) (lf 91266445082662) (lf 88521223397517)) (node (lf 869299194305118368) (lf 109963645616186) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 125909316706469) (lf 137999447359520) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 882806691430170636) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 891813891221798932) (lf 4630585349)) (node (lf 126455515504774) (lf 1116978477548355612) (lf 126455515504774) (lf 126455515504774)) (node (lf 110514274869385) (lf 139651399532616) (lf 110514274869385) (lf 110514274869385)) (node (lf 974931) (lf 7453115184498247565320) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 1105974) (lf 6272613645666841002010) (lf 1187975)) (node (lf 7449485359) (lf 7822284272944942678060) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429731908) (lf 136354743648356) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007709) (lf 747672310303211528) (lf 1007709) (lf 1007709))) (node (node (lf 47832447000599) (lf 136348770959446) (lf 101166076264484) (lf 47832447000599)) (node (lf 105015911276699) (lf 109956934729782) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1130493676355878932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 8781316788803793485836) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 900822184887795736) (lf 7305793455477668479024) (lf 8117414157133615939724)) (node (lf 15235342531) (lf 9150566947541339553850) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118569510) (lf 138001058676774) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342667) (lf 909804097522712588) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 94567328481304) (lf 972858890352525332) (lf 73735)) (node (lf 58826892337187) (lf 900805694495195164) (lf 58826892337187) (lf 58826892337187)) (node (lf 6241787979) (lf 119860995244116) (lf 6241787979) (lf 6241787979)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 981886979388424203) (lf 882790196339834906) (lf 5435957257)) (node (lf 16040583343) (lf 954857684774584364) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834291348) (lf 1130480481410842632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975096895) (lf 882806691161735176) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48929945329673) (lf 15435874315) (lf 8191327236412815376420) (lf 48929945329673)) (node (lf 69823350956091) (lf 7114244150) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938719) (lf 134702523662358) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227943) (lf 6051252709085342334988) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 1117002666804314136) (lf 999906881764573252) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 9371846814931498893376) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 1130534359763107882) (lf 8121032807) (lf 8121032807)) (node (lf 3359063) (lf 6051225691885624573972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900799099506311300) (lf 85771235803164) (lf 6125057705276382412822) (lf 900799099506311300)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 6125012661583527231496) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 105558888153099) (lf 101165808025632) (lf 5570256915)) (node (lf 417827) (lf 126455380754476) (lf 417827) (lf 417827)) (node (lf 66526426882073) (lf 1103486371437723656) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 882780300735184904) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1144040758518464614) (lf 972878685722574886) (lf 120409073868947)) (node (lf 139650796044462) (lf 1144039658134208566) (lf 139650796044462) (lf 139650796044462)) (node (lf 7181459523) (lf 1130507970409906202) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 828753600296828940) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1026940568519524376) (lf 891820483728162884) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 12885770304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 1130511271360757822) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 7231844334202947633172) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 720657311219318804) (lf 155653)) (node (lf 15235080355) (lf 868376) (lf 909834883848290372) (lf 15235080355)) (node (lf 1035937878814244998) (lf 9150620994035402981440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 138001460822078) (lf 7315693613) (lf 7315693613))) (node (node (lf 106507) (lf 1026906483658555403) (lf 738672809240461334) (lf 106507)) (node (lf 26941055082509) (lf 8486529180390187106332) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 14630469718) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 8191047997842755108872) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 109960223178824) (lf 891800694129475616) (lf 10403111059)) (node (lf 102266595197074) (lf 1026915280154820652) (lf 102266595197074) (lf 102266595197074)) (node (lf 136903762026697) (lf 137997836746760) (lf 136903762026697) (lf 136903762026697)) (node (lf 3449251) (lf 891787499989942280) (lf 3449251) (lf 3449251))) (node (node (lf 981886983751221386) (lf 774704900767711256) (lf 855775195645329446) (lf 981886983751221386)) (node (lf 175926222913568) (lf 1144050653250650166) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 137999044706330) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 7010528436916257636364) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3473779) (lf 7969741118750436147220) (lf 1597575)) (node (lf 125355399856260) (lf 9150359765465805717532) (lf 999910174930747466) (lf 125355399856260)) (node (lf 44535120437257) (lf 1035937872303800392) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452495) (lf 138004682096720) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 702640716170477700) (lf 94565113888779) (lf 7969876227838769135638) (lf 702640716170477700)) (node (lf 130303739076749) (lf 1035922479140749356) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 136354072559706) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 738665111048454152) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85771907383428) (lf 1026937269984591883) (lf 765702103586127908) (lf 85771907383428)) (node (lf 34638576115755) (lf 102261695397942) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584816600607743361050) (lf 1130507969470382092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186381) (lf 1035922479140667416) (lf 792726999885283370) (lf 103914386186381)) (node (lf 4765294659) (lf 9371846811632964010042) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 101166076616740) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178821) (lf 7453340366678639755276) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 7453340371076686266388) (lf 9463472261)) (node (lf 3288653833) (lf 102265050841116) (lf 3288653833) (lf 3288653833)) (node (lf 118760746303624) (lf 1035937872572366920) (lf 118760746303624) (lf 118760746303624)) (node (lf 811091) (lf 5903624711100845686792) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 126453166161974) (lf 7453205266386399789082) (lf 1433735)) (node (lf 7449468967) (lf 864785693569187884) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 16643981418) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 7010528434717234380808) (lf 2056381) (lf 2056381))) (node (node (lf 10134634630) (lf 1026940568519524363) (lf 7305793448880598712356) (lf 10134634630)) (node (lf 9224227824150619963546) (lf 1144024264971190326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 138001058529300) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 6051225687487578062860) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 1144016568389681176) (lf 96764003221552) (lf 4228128799)) (node (lf 46734143692867) (lf 136351925076026) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805189808295) (lf 1130525563401519142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 5903633724897170210836) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 9060401176) (lf 7010456384819777716246) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436383245) (lf 9371927890719907987540) (lf 5436383245) (lf 5436383245)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 12483387450) (lf 738678306798600224) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9150539918246993887276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 1103469878763061256) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544365527102) (lf 999900281473581064) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330573015638421438472) (lf 16644104312) (lf 7010555472807673069606) (lf 10330573015638421438472)) (node (lf 69823216705583) (lf 1035947767908483126) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612367) (lf 137998776270870) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195179) (lf 7231844329804901122060) (lf 3195179) (lf 3195179))) (node (node (lf 10805805200) (lf 116555346771992) (lf 108864000032838) (lf 10805805200)) (node (lf 954873085387358340) (lf 954868681233039424) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032777) (lf 1130525564072607792) (lf 8121032777) (lf 8121032777)) (node (lf 3391835) (lf 7010456383720266088468) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 7010501419716539875348) (lf 548875)) (node (lf 1351717) (lf 1117018059967332376) (lf 972885278631592004) (lf 1351717)) (node (lf 44535120453701) (lf 9372062987713613070400) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 1130525565414785092) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 1116978478823964700) (lf 747680006884605974) (lf 1155211)) (node (lf 11068532859376786243596) (lf 1035913683316555804) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 15435874390) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 6493974564656153624584) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 828753601907441700) (lf 14161240211)) (node (lf 20669825044) (lf 9150620983040286703660) (lf 20669825044) (lf 20669825044)) (node (lf 136354006204616) (lf 1130534357481406472) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 909801898499457032) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 981870486713761816) (lf 7453376409769309945894) (lf 15944730714125)) (node (lf 106115691389089) (lf 8412580091001303466042) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139018789) (lf 1130493677161185312) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 8191120057635816423436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3408249) (lf 828755799856988180) (lf 1335443)) (node (lf 6912532515) (lf 900805692213346332) (lf 999917871512141912) (lf 6912532515)) (node (lf 57730333810761) (lf 8486484168583169130568) (lf 57730333810761) (lf 57730333810761)) (node (lf 1949932) (lf 5534653800828964536328) (lf 1949932) (lf 1949932))) (node (node (lf 385035) (lf 102263909990454) (lf 972859988790345750) (lf 385035)) (node (lf 8707709976289488486540) (lf 7379535393577343860780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 1035947768177016922) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 6272640657369000624136) (lf 1007723) (lf 1007723))) (node (node (lf 954848892909928580) (lf 1144030862041055243) (lf 792723699739787300) (lf 954848892909928580)) (node (lf 11585104751532957909034) (lf 954868679756480566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 121510733373595) (lf 1130525561656688652) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 7231790286609372577804) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 5771804696) (lf 909820590197129258) (lf 103914654638221)) (node (lf 6644392003) (lf 981886979388653626) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 1130514568150859812) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 882782498147827724) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 891794095449096212) (lf 10000375941)) (node (lf 7046832165) (lf 8043645193033766928412) (lf 7046832165) (lf 7046832165)) (node (lf 58829979607107) (lf 1144024264971468872) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 828743704423596040) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 139646432886795) (lf 828755800259641370) (lf 1187857)) (node (lf 12819243183) (lf 8043681230626878980140) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 9371981942711529554020) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 7010555456314998652936) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 1144034161180262490) (lf 882795693897973796) (lf 13745439023113)) (node (lf 12685107373) (lf 116555346772022) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 972858891627593748) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 7010456379322219577356) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 12885426200) (lf 972881985465417790) (lf 6375596059)) (node (lf 4899512325) (lf 1035930175990972474) (lf 4899512325) (lf 4899512325)) (node (lf 1108012517094375590) (lf 1130507971483648042) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342673) (lf 6493929535256949604372) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1677795333) (lf 1138712) (lf 6125039690877872898070) (lf 1677795333)) (node (lf 102815948431523) (lf 10469687324) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 7453160220494521352200) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 1035930178205564986) (lf 7969741125347505913888) (lf 11879587985)) (node (lf 12953460909) (lf 1035922479141011500) (lf 12953460909) (lf 12953460909)) (node (lf 103367511405016791359471638) (lf 1130494775062216712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140203773386943) (lf 855758702970912776) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85231410240267290920763402) (lf 17046757502) (lf 8191147093527231856678) (lf 85231410240267290920763402)) (node (lf 140200686117051) (lf 15435874358) (lf 140200686117051) (lf 140200686117051)) (node (lf 17047478478) (lf 1130491477735243802) (lf 17047478478) (lf 17047478478)) (node (lf 3375405) (lf 6125057699778824273932) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 704536) (lf 118759604551760) (lf 1335331)) (node (lf 1026937276696404100) (lf 1026926274868330560) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030076604459) (lf 111063023444042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 693635711844433940) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 8191093040436098662420) (lf 1106053)) (node (lf 827429) (lf 774704901438930972) (lf 999907975236288582) (lf 827429)) (node (lf 48933703852103) (lf 8412670170690432434248) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 138001997692998) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 981879286095626284) (lf 7969786155846221561878) (lf 1155085)) (node (lf 95119232770189) (lf 9372062967922403770396) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1035953265466703958) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 720650712538939400) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1946361877) (lf 1117002668079775816) (lf 7969741127546529169444) (lf 1946361877)) (node (lf 11437512780695877238806) (lf 864793387331960886) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189267) (lf 1103466580496564236) (lf 52233044189267) (lf 52233044189267)) (node (lf 3326217) (lf 8191327221019652587528) (lf 3326217) (lf 3326217))) (node (node (lf 10478164980977407000588) (lf 85769020735512) (lf 909818391173873702) (lf 10478164980977407000588)) (node (lf 106115557105825) (lf 7822320309438543102010) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134568224772871192612) (lf 138001058627616) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522875) (lf 7969786150348663422988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3506553) (lf 792714905257377812) (lf 872488965)) (node (lf 95668720124038) (lf 1026906483658768412) (lf 95668720124038) (lf 95668720124038)) (node (lf 99135754527523827993837576) (lf 126457259802696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1933488) (lf 6124949611188743929864) (lf 1933488) (lf 1933488))) (node (node (lf 647215) (lf 9060401206) (lf 999881587628425238) (lf 647215)) (node (lf 3288719403) (lf 8412553061706957799468) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076821) (lf 9372063002007264231514) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056411) (lf 7231871349203642138632) (lf 2056411) (lf 2056411))) (node (node (lf 47830433718291) (lf 1138774) (lf 882806693040783396) (lf 47830433718291)) (node (lf 105016045559979) (lf 1035933474257109046) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956933029675210) (lf 1130488178797658132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 7969660049559096819724) (lf 3277079) (lf 3277079))) (node (node (lf 6936696433977169445004) (lf 7113981976) (lf 972878686393663536) (lf 6936696433977169445004)) (node (lf 15235326147) (lf 119859250413626) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 1130534359360454692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457353) (lf 891789699013197836) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 9060139019) (lf 8191264177221939052564) (lf 13221666949)) (node (lf 1333122666856742920) (lf 109961632350236) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 119860392116362) (lf 1026937269984608340) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007219) (lf 7969660047360073564168) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 954865384912748602) (lf 972878684917268506) (lf 5435957261)) (node (lf 16040452267) (lf 900814490588217388) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 9372063008604333998182) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 8191147077034557440008) (lf 2089087) (lf 2089087))) (node (node (lf 48929945346057) (lf 15301640203) (lf 8191264186018032074788) (lf 48929945346057)) (node (lf 12684992669) (lf 704566) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 693631313797922828) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 13422362648) (lf 891820490707484740) (lf 1318945)) (node (lf 117111478853827) (lf 1144016568390074426) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 138000118448170) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 7969669061156398088212) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760533807327459983364) (lf 837755301926486044) (lf 7969714098252183502870) (lf 79791760533807327459983364)) (node (lf 837765199746654346) (lf 1116978477548617756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 675614717875765256) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 1144016568389681163) (lf 855785095008075808) (lf 1812111379)) (node (lf 1466419) (lf 981879283881033772) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 1130500272620437512) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555359906676926) (lf 882780299124572168) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 102814874558611) (lf 1117018061242564708) (lf 891813892429758502) (lf 102814874558611)) (node (lf 139650863194298) (lf 1035953265466703926) (lf 139650863194298) (lf 139650863194298)) (node (lf 7181475939) (lf 1130496975293464602) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 7969732107153134878732) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 136347495612440) (lf 122058139566174) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 9371927879724791709760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261412394) (lf 134705074077790) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 828753600833699860) (lf 1597573)) (node (lf 125905692565667) (lf 94568469331996) (lf 999907975907491910) (lf 125905692565667)) (node (lf 48933166964745) (lf 9371900862525073948744) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911055) (lf 138002266128458) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 11543863340) (lf 999900282413105174) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 954857684640120876) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1144050653250650198) (lf 6107586627) (lf 6107586627)) (node (lf 136905775325369) (lf 6125057697579801018376) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5704425477) (lf 14227767303) (lf 7231889378995314442276) (lf 5704425477)) (node (lf 2031801) (lf 981886979388424246) (lf 2031801) (lf 2031801)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 5682263784414951669772) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682651) (lf 954857684640038936) (lf 8191327237512327004198) (lf 121506840682651)) (node (lf 869299194305052832) (lf 8412616119798322495546) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307497435301) (lf 1130525562998865952) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 909828289194442764) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 101165002522644) (lf 1409392645)) (node (lf 1035923583015338118) (lf 7379535384781250838556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 8486529204579442917448) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 8190984947447971807240) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 442379) (lf 828750302701420570) (lf 1433745)) (node (lf 3154468903) (lf 864785692227010604) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429731860) (lf 139653278580836) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 893021) (lf 7969741112153366380552) (lf 893021) (lf 893021))) (node (node (lf 47832447049751) (lf 139646433148939) (lf 972878685588357156) (lf 47832447049751)) (node (lf 105015911211163) (lf 981894675969933366) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1130494775867523092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 5682272791614206427148) (lf 3162395) (lf 3162395))) (node (node (lf 8117414155484147122316) (lf 954865381221548056) (lf 882802289357127728) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 9371927876426256826426) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 1130507971215212582) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440973) (lf 8781559983183671934988) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 9328574488) (lf 999880488116797460) (lf 188423)) (node (lf 58827831877675) (lf 9371846795140289593372) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315529803) (lf 8412697198885266473044) (lf 7315529803) (lf 7315529803)) (node (lf 2023603) (lf 5903633718300100444168) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 981886982677020730) (lf 84669375315994) (lf 3288604689)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1130484879457419272) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 891813890416492552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233353) (lf 1106026) (lf 972867686445547556) (lf 48930482233353)) (node (lf 35738356211743) (lf 136347495612470) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418639) (lf 138001058545686) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 6125039685380314759180) (lf 3260711) (lf 3260711))) (node (node (lf 10625473221738958618640) (lf 116554004594712) (lf 107764488405060) (lf 10625473221738958618640)) (node (lf 117111478853765) (lf 954868679890862144) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274569) (lf 138001058758704) (lf 7047274569) (lf 7047274569)) (node (lf 3408215) (lf 6125012668180596998164) (lf 3408215) (lf 3408215)))) (node (node (node (lf 109960357789828) (lf 981870490002604060) (lf 6493992586751244533782) (lf 109960357789828)) (node (lf 26941055131685) (lf 126454307012636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 9371981933915436531796) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 828747002958528520) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 12886007872) (lf 7305793446681575456800) (lf 10134659219)) (node (lf 417811) (lf 11543593004) (lf 417811) (lf 417811)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 7453376393276635529224) (lf 3227907) (lf 3227907))) (node (node (lf 837755303000948874) (lf 136348770959466) (lf 999900283486847014) (lf 837755303000948874)) (node (lf 1581121) (lf 126450951569462) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 1130511268944838682) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 7010510422517748121612) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 1035947767908483096) (lf 7969885260326791331908) (lf 12013838499)) (node (lf 113812943986883) (lf 136352327729216) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742821) (lf 1130512370872401982) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 7305631310497920057364) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 6125057704176870785044) (lf 548869)) (node (lf 12013887651) (lf 16643981336) (lf 972885277557784644) (lf 12013887651)) (node (lf 1035941177416278150) (lf 9371981922920320254016) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 892973) (lf 1130534361105285182) (lf 892973) (lf 892973))) (node (node (lf 221195) (lf 1026906486276390940) (lf 6494001593950499291158) (lf 221195)) (node (lf 11068532859376786292772) (lf 1026906484061798428) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 1035947767908483158) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 693629116385280008) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 13422362631) (lf 87967910199328) (lf 12013723795)) (node (lf 20669939748) (lf 9150611975841031946284) (lf 20669939748) (lf 20669939748)) (node (lf 136354006204616) (lf 1130522262853320712) (lf 136354006204616) (lf 136354006204616)) (node (lf 3514795) (lf 8781541966586139164680) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 85765531074584) (lf 7305793449980110340134) (lf 1286173)) (node (lf 106115691421881) (lf 7379562422871689527354) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 1130525562596212762) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 7305676342096147333132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3506547) (lf 8191102047635353419796) (lf 1204363)) (node (lf 1026915284114751620) (lf 9371720694350722990108) (lf 999917870841004112) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 109958277021768) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452463) (lf 138003608305758) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774698310208405636) (lf 94567328989228) (lf 882787997316579350) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 94565113970732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 139652607492186) (lf 14698569923) (lf 14698569923)) (node (lf 136905573990584) (lf 7969732104954111623176) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954848892909928580) (lf 1026937272601968724) (lf 828759099465662500) (lf 954848892909928580)) (node (lf 34638576115739) (lf 1116994970222805046) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350171) (lf 1130512367516958732) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 6493920523659648335884) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 102258474139672) (lf 909828291207708714) (lf 121506572230797)) (node (lf 5570601027) (lf 116560715481146) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820014244) (lf 138001058660388) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162439) (lf 855760901994168332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 7453367392674450538516) (lf 10000343173)) (node (lf 7046832167) (lf 837755299711893532) (lf 7046832167) (lf 7046832167)) (node (lf 118760746287240) (lf 9150620998433449492552) (lf 118760746287240) (lf 118760746287240)) (node (lf 811059) (lf 6051198663690790535176) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 9060565046) (lf 720660608143589402) (lf 1695879)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 17046683754) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 7305676339897124077576) (lf 2007277) (lf 2007277))) (node (node (lf 10134634630) (lf 1035947770391609434) (lf 882795692287361060) (lf 10134634630)) (node (lf 9224218816401005428890) (lf 14227767350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761941) (lf 1130507970007253012) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 6375612447) (lf 954868679756480536) (lf 891817192172601406) (lf 6375612447)) (node (lf 5704818755) (lf 139650460008506) (lf 5704818755) (lf 5704818755)) (node (lf 1108016365720846534) (lf 137999850209318) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 6051207677487115059220) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 119856096296984) (lf 8191048005539336503318) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 954848890023739420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6241689613) (lf 125358553464916) (lf 6241689613) (lf 6241689613)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1026922976333217803) (lf 6494001599448057430048) (lf 11879456909)) (node (lf 11879702701) (lf 9371900847131911159852) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1130491476527284232) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388959) (lf 101164197412872) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 16643981323) (lf 7305703377987562766374) (lf 1269787)) (node (lf 69823216672815) (lf 1117012562409111606) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967062734) (lf 1130525562327777302) (lf 14967062734) (lf 14967062734)) (node (lf 3244331) (lf 7305631306099873546252) (lf 3244331) (lf 3244331))) (node (node (lf 12886220956) (lf 1117009263874179096) (lf 1071965575314260038) (lf 12886220956)) (node (lf 1026930679425286276) (lf 9150539929242110165056) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030211084363) (lf 138001461477438) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440987) (lf 7231817312605183361044) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 7453223277486374420500) (lf 548883)) (node (lf 3020202019) (lf 1144039658134208536) (lf 999906876395864132) (lf 3020202019)) (node (lf 48933166964805) (lf 954873077937373256) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 1130514570432561222) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 864785690750451723) (lf 7969741119849947774998) (lf 1269899)) (node (lf 97318390292645) (lf 9371981903129110954012) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 868438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139654621749478) (lf 828750301493461000) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 7231871364596804927524) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1116987273641803820) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644776136) (lf 1103463281961631756) (lf 16644776136) (lf 16644776136)) (node (lf 3211529) (lf 972852292208951304) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 10469212184) (lf 7969885243834116915238) (lf 18143888187405)) (node (lf 106115691323553) (lf 8486367067296275890234) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134568226422340206660) (lf 1130494776672829472) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391803) (lf 765688909446594572) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3424633) (lf 828759098391920660) (lf 1597587)) (node (lf 6912598055) (lf 954848888547098652) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852041) (lf 981894677043822664) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973843120) (lf 5682227753418909384712) (lf 15973843120) (lf 15973843120))) (node (node (lf 385031) (lf 109960223064118) (lf 82470352060438) (lf 385031)) (node (lf 8707709974640019669132) (lf 7822257251347178405932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 9371981937213971415130) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 6494001586253917896712) (lf 1007707) (lf 1007707))) (node (node (lf 116558702747780) (lf 119855827861590) (lf 7969786163542802956324) (lf 116558702747780)) (node (lf 11585104751532957909018) (lf 981890277923356726) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066955) (lf 137998105378828) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682637) (lf 442392) (lf 855785096081817648) (lf 121506840682637)) (node (lf 13356277955) (lf 12482953274) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 137999715794980) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 882782499758440460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 8191246162823429537812) (lf 11074117765)) (node (lf 7046733833) (lf 105563585773596) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 9372062992111659581512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 7010429355525432049672) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 864793387331960843) (lf 7453250302382673575962) (lf 1140957193)) (node (lf 16040468655) (lf 109962706092076) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 1117018059967381604) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941693) (lf 7305703361494888349704) (lf 1941693) (lf 1941693))) (node (node (lf 48929945346069) (lf 1144034160575987723) (lf 8781532974780047196196) (lf 48929945346069)) (node (lf 12685107357) (lf 1117009263874179126) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 1130488178931875862) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 7231817308207136849932) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 1026926274868150296) (lf 999903583229689918) (lf 4228112407)) (node (lf 46734143692805) (lf 9150620990736868098106) (lf 46734143692805) (lf 46734143692805)) (node (lf 1108016365720617126) (lf 1130511270018580522) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375445) (lf 828744804740546580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1677860873) (lf 125353654517784) (lf 828750302432985110) (lf 1677860873)) (node (lf 102816082649251) (lf 1026906483659030556) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 139652204838996) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 675614716265152520) (lf 2007269) (lf 2007269))) (node (node (lf 792721505079361672) (lf 102263641948218) (lf 8191102054232423186464) (lf 792721505079361672)) (node (lf 11879686289) (lf 94565114232876) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1103475376321282056) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678942) (lf 8781505937789120135176) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85232590831888008332066826) (lf 17046683659) (lf 792724800862027814) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 868406) (lf 140200686117039) (lf 140200686117039)) (node (lf 139652943790286) (lf 1130493676758532122) (lf 139652943790286) (lf 139652943790286)) (node (lf 3391789) (lf 828752500785184780) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 125351037157400) (lf 122058139484240) (lf 2617548835)) (node (lf 1630279) (lf 119859653066816) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 138002266783818) (lf 58830516477995) (lf 58830516477995)) (node (lf 3211615) (lf 7969687075554907602964) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 738671709728833556) (lf 1138821)) (node (lf 3020201989) (lf 7379472334386467536924) (lf 108858631127110) (lf 3020201989)) (node (lf 57729796874311) (lf 8486457146985404858440) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538181550126) (lf 1130534361642156102) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1946296333) (lf 11543085063) (lf 792716004769005590) (lf 1946296333)) (node (lf 103915460059277) (lf 837764092583657516) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 125351439925334) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 7969714090555602108424) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1677893637) (lf 1144024265575612488) (lf 8191102056431446442020) (lf 1677893637)) (node (lf 1573049) (lf 900822184887795766) (lf 1573049) (lf 1573049)) (node (lf 52233044189259) (lf 1130488178260787212) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 972852293282758664) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875768844) (lf 1144000075715018776) (lf 8781559997477323096102) (lf 10478164982626875768844)) (node (lf 106115288670369) (lf 900822185827434554) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422339960868) (lf 1130507970812559392) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3309887) (lf 792710507210866700) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 855785094202769428) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1035913683047727132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99135754527527676485877768) (lf 13422641224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007735) (lf 6493884492663606050824) (lf 1007735) (lf 1007735))) (node (node (lf 81605370723245044590002182) (lf 9328836662) (lf 6051252716781923729434) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 837764095804915756) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 126459138850916) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 7305658325498614562824) (lf 2056379) (lf 2056379))) (node (node (lf 30238650343447) (lf 126452897726550) (lf 891813892295540772) (lf 30238650343447)) (node (lf 103916399583387) (lf 105560230330422) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 1130491477332590612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231))) (node (node (lf 8117288054694580748428) (lf 139646432886808) (lf 101166881767472) (lf 8117288054694580748428)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1130496976098770982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490121) (lf 7969903243938975268876) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 1105931) (lf 909808495569223700) (lf 13221798021)) (node (lf 1333122667527831560) (lf 8412616103305648078876) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 981897982089117834) (lf 116555346788436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 8191020976244990836744) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 102260353220619) (lf 8191210137324945391642) (lf 2214731785)) (node (lf 12819226791) (lf 9150485875051465343020) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 1144050653250650218) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975227999) (lf 792708308187611144) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143619751945) (lf 15301959780) (lf 999889283538616356) (lf 18143619751945)) (node (lf 1564735) (lf 125351037157430) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 1130496975025029142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326241) (lf 8191048000041778364428) (lf 3326241) (lf 3326241))) (node (node (lf 35736342732825) (lf 1026930672914726936) (lf 909834889216999492) (lf 35736342732825)) (node (lf 125907571876035) (lf 9372062984415078187066) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274597) (lf 1130525563669954602) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 8191029990041315360788) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 954848891969896476) (lf 8191075027137100775446) (lf 79174032212100)) (node (lf 837764100167843978) (lf 119857237147676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 9371972926716181774420) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8781325793804024987656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 900825487650652224) (lf 101165807829024) (lf 1812127763)) (node (lf 450611) (lf 9150566939844758159404) (lf 450611) (lf 450611)) (node (lf 66526426882121) (lf 134702523547656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 126453166194790) (lf 909828290939273254) (lf 120407060603027)) (node (lf 1144019871287689390) (lf 125351439925302) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 7181492323) (lf 1130500273828397082) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 738667311682322444) (lf 3309873) (lf 3309873))) (node (node (lf 6644129827) (lf 139646433148952) (lf 130854232637544) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 125357211287616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 16443179112) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342687) (lf 828750302298767380) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 7231871355800711905300) (lf 1138823)) (node (lf 125905692565637) (lf 8412490002516081475612) (lf 8781650087062056714310) (lf 125905692565637)) (node (lf 57729259986953) (lf 981894675970048072) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 1130534361910591562) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 1026915279751708683) (lf 101165136936982) (lf 86321394720901)) (node (lf 130304007577765) (lf 94563771793452) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586579) (lf 125358956118106) (lf 6107586579) (lf 6107586579)) (node (lf 136905708437720) (lf 6493992579054663139336) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83418980732527781374738436) (lf 14228185172) (lf 7453250307880231714852) (lf 83418980732527781374738436)) (node (lf 16644571321) (lf 12482723894) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 1130496974353940492) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 5903624713299868942348) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 94563771711512) (lf 972868785957175334) (lf 86322065875085)) (node (lf 869299194036617376) (lf 8486403096093294919738) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260036) (lf 1130534359092019232) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440961) (lf 101164465651724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 972878684514615316) (lf 2483134469)) (node (lf 3288653861) (lf 7822257242551085383708) (lf 3288653861) (lf 3288653861)) (node (lf 119310502109321) (lf 1026930673317609544) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 630578721601978376) (lf 1007715) (lf 1007715))) (node (node (lf 1695889) (lf 1138742) (lf 7010483408616565243930) (lf 1695889)) (node (lf 4228243499) (lf 105564659515436) (lf 4228243499) (lf 4228243499)) (node (lf 12544200348022960848916) (lf 15435907174) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208915397443676) (lf 8191102041038283653128) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 84022336846697872777953286) (lf 14630838362) (lf 101166076461092) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 13422362678) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1130496974890811412) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 5903633720499123699724) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615890572) (lf 981886979388424216) (lf 882802290967740464) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 125356808634426) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 1130512369261789222) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 76972793921548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 102263909990424) (lf 5903651740395191353366) (lf 319495)) (node (lf 58827831894059) (lf 954848888681562140) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436432397) (lf 8486484175180238897236) (lf 5436432397) (lf 5436432397)) (node (lf 2056419) (lf 6051207670890045292552) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 12482723847) (lf 6125057710773940551712) (lf 5436088337)) (node (lf 35737416622125) (lf 8412670155297269645356) (lf 35737416622125) (lf 35737416622125)) (node (lf 65427317923927) (lf 1130485978969063432) (lf 65427317923927) (lf 65427317923927)) (node (lf 14093884496544902529118) (lf 909828288926007304) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330320810210796666888) (lf 868363) (lf 999889284209819684) (lf 10330320810210796666888)) (node (lf 69823350956087) (lf 139646433148982) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913148743045081579550) (lf 1130507970141470742) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 6272613637970259607564) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808763408) (lf 14227767320) (lf 108863999836230) (lf 10625612834976808763408)) (node (lf 125907571875973) (lf 116561118134336) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 1130507971886301232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 6272586620770541846548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109960827576454) (lf 10470088732) (lf 828752501456273430) (lf 109960827576454)) (node (lf 26941055131661) (lf 10469851164) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1117009263874359380) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 7010456377123196321800) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 12885426187) (lf 7453367399271520305184) (lf 10403094675)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 1130511267736879112) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 891787498379329544) (lf 3260675) (lf 3260675))) (node (node (lf 981870491076804746) (lf 139647037456490) (lf 101166210678822) (lf 981870491076804746)) (node (lf 35738356162593) (lf 1144040757645852726) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130512368456482842) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7453232280287582666764) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 1144034160575987736) (lf 8191246189211708604484) (lf 15235063971)) (node (lf 127007486189767) (lf 139650862661696) (lf 127007486189767) (lf 127007486189767)) (node (lf 893035) (lf 1130514569895690302) (lf 893035) (lf 893035)) (node (lf 3424613) (lf 7453205263087864905748) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p37593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc1c5837b05b64e429f1c2ff0d520cbc3c6884d0ef6193c32f86b30d820c1c10682150b4233429f0c67b0d2e0c441238380a7bf183c317479b8f361e32417c831105d4f7639380b6a7b735ec9928d5ea7b335749928d788fa321043e853d585f20c2259bc37d0d6e2cdc9ea9262a7af1adc59b8b9098171acc35b8ab716220d8c5534b378d662cdc1ac836318152cde3598b8306b62cda9eac35f16494f4e17c8306a7a3023c35b8277279f00b498053cd8ae64f2e2e9924ea793023c35a86b7006a00dc6928d4701fe067c0c1484b909a212c97753c79aea17b46c153c589321c2a92ed25d19c54f0e2ac8d66a7834eec98d4d3781fe4c0268ccd191a6e344c0c48d169a6f063c0c58d349a3334dc6b6818d1a314efe69d814b1aa54ef63608634828b01940a253bb85b64c62939c38d24e54ee617c939ea76f1ad46e9929d1ba14ed60f985b304654ece414875aa76303640698cdaa75f08fc1228ceaa75b1d4c9d5c8290e214ea60328148a74f1ad4681929d1a014e9605e81eaa747017405b936902854e8607080b6a73f0c1c96e832ea73b21343c6539b8d6a4e660498452a72f0c1c9cad2eb0d2d4e4e04680a6a7231b043174079808e01e29c7cdc10b66383a929c83b0e311c2e32586bf24a6207a371c70b0dc54e3602780a2a71720ec3b2538989124dd29c3c051014d4e16510821915094e0e36286c3008a011c0de538188f611fc70747038f6202dc3818728a6ff1c8c05b537d816e0fdc391937b90521eaa9bcc05f00c236fa9bbc3a909ce0fea9bac6b50d6615ba9b9c02d04f14c960479324a6e34a74709536f808e01da9b3d367016d4db64148732a6d7019c03b53698e6620a439153678e4a4a1409f536581b24d8e05b87270eef0b94380c7010eed4d8604380891ae94d7e07080d91a091cbe41c872ea64702dc991870ca6bb0b5c9adc06704694d6640b8742a6af085464553558d6e1acc1c58374a6a70b341bd5351811a02929a7c1c9027d4d360cd933ea69720ec39f53498d8a1b0435b82ad0562024416981fb04f11e9e41c87a6a68f1cfc9a2c83b0e414d0e35b86b3059a0e3c1bb5341a6461d3a99fc6b70d6a4cf60478180a6771b1435b86b306ea4ce61bd82cd07414cde35b86b3071a0dda37cc0b70e3e1be43a781dca66b038c03b533381fa05123aec735102e1d72998c7510e5b20ec3964229812208a23afc7010ebd4cbe0228076a65b213c407c841101d4cae3af80b70e021c9a992c6b70d6a4c92114c2d304e9088e111801b04514ca621f807ca64f023c992c10503094c8e41c871ea6431ad423e8479263f385c94e8e1ea63b1adc35980c506f54c6e3609319059a18ba98cc6b7262f1acc1bd53158d6e1acc989c0bd06f54c4603382d7261f07e411a407d80c601f2986c6c10cbe193c024804b0b494c2e9218694a61301a41d78404a60f0074982c03104411c2e425870b107b20f435f530381d201da980c6b725ff1ad497ec08f03094bee7148e1725f312242b752458cea491297bc2db06ed1e2e30d86f08e131c243c552dda5ba1e3297ac203040a19aa979c66d0a0a1a7a978c4bd0e0f1f5c34c870710694bbe33a92e0a59b4b343c652ed86124bae416877d90821df2974c82d0d311c1641787050f3e0e02274c68307e213a2973c0c90ad94b9693d8032a5c71a04371479b8e161e6c1c14787909a1e1a970c6ab0dc51dfe3bf83830e0a1e7a96fc84b25bb21343bd52db861249f635f927d0efd4b6609d8312a5af08c418848239046192a3e9c8310fa54b5635986890de14b4e085866a8e771c1c39d52d18cda1a2c35092cf871618ca3c9c7eb0ff21e4a3f1c84d0fc54b36426882aa59703b417952c98cda1a7a963c4e90f9e1f6e42687daa58b1adc1a18345060209ca961d2bd0cd51d263a492c190621dfa95fc2f105d2032a95ec02d005e162295dc20905aa09ca95cc13b09d54ade1a986d2a56b0b4c13852b385a209ca958c66f0b3e1b3426952af8d020d7c18852ad89e24aae24b84baa553006401783e4a54f07f40fd9296a54b0d0c94b809103f60b4c13952a386da0d0a950c063253f03ac03b529d8126120c1db8456a5374a6c78784171e014a6e9458f1308363bfa94cc125005a08921a3c6b7069a0d1a94bc6b7068d4a5605f8566a52712242b352918d664a3e1a886d2a51b02fc0f2528b885a1054782528980d2100203cc06301d201e2000c007000a0004238841509c60fd40a092878f5a4a1640b8734a507030c0638032a503165c93fc6bf0ffe49f64188842a4f707f40ff866aa4f301a42418400a4ef1a242b4527580d21a7c3458408a4e703a40f152718c5a18d4167926f891a032a352c68b0d4949b607481e4a4d703a4934c06300ed499e074926580c610fc03c46a78cda1a9a351c66d0d121a8a931c6b30d6e2f52930c06301d601ea92fc8390f894976681851d1a11496e35f8381107e21043ce525986aa1b4a92bc5430d5e112c2ff852124ab1afc3f19253909a20f2928c2d504e9493e34b8591249b20b43fec8410ff9492e14392498d7e1dcc40e8844a48f1abc2a1844b0a49491634b86e1248720ac920c84d109548fe33c84fb0d3148f6086817ea477199432d85cd0b8e48e616c8234a46f19ec34c52358946129401952338d3248c631e8306a45f1ac417f8359065908f610082d10479) (ReplayFast.packedGroup 6 0x34a2a24d44928aa0b6ca278e02a8ab1acc35b944f28a70dec7015451804a032aa24c6b52886512428e93baa89f1adc1948dd70122231c16a944d84f237140fd82411b614eee9dd8dfea8971adc04882d504f200c435a848708ad512619494478a3a1ad4a2194418d6e374c04888c705aa5102a22c5cd0c51510e049848708a5510613c8dc103f609046d6543fa8163842a1ecd6b1c0e03dc19481729b974f946e545618dba1582394c729016d07d65ea826704d21b640fa543b9ace14746b154399c52147498f5409a8120afc1608dfd2816381aa04d3e51b9a3744a059408a7f750249fd5437a816384c2398e10a86b075c4e2531f8d6a4c7a70ad40b1c2a506c70854338d6a37f4701929d0a3a37faa18d3b70a3a375a9fdcdcd0582381a509d3610d6a1acc35b93fb177a05cc07b8a12a7f74fec1948d571bae1b742738562a85f05340a0542d80b605440a0542b8b5208ea9e3c661278e362aa14c5ed089d509e6a28dd694f31ad435986dd0a3a29e2a04c2bf281150969b08d751b0a07de15f93ea83eb07dc0fa86070e15502e359940aa8470afc194800f002205cc2268268a8434e6c707541f89ce4e8a9c0d3811c2e11dc70f541d8e3e02daa0dc4310925506628e941786522ed2a0ad415058a0b1c6de54159b920b0c7035371a6e2386aa09c5ed177150166b586b50cbe195c35b8269179a1d942e8883b253a1c846b1847b016d208642088210c952fd60f9832904f6098a5c4c6b50d661adca02835906be2ef2597c6b50d661adc5978bf506c62e22a08c0530249503e38888290ea6077a6dac6b50ad135de6ed93bf1b6927964f28d76a81b022404593b709ce24caa05c5c30c5150261638ddaa80f16a411b532189024c82a02c6b50d661adc5b4835b1639500e1248e04a68302dc9a081dea8031acc9a9c6b726a54e3607b81c901120ca4187816d271a4ffe9b68740a68b004c05b93450df51dae3fa876aa7fb0b3c31453fba7f6362a9dfc1fb277d4fee1948ddaa7f307ec15647b18f321ec29fbc08d0d6e0a4413a53f5a7c64fce97593d2a7e3013c14a81fb04414fbe41d93ed8e4202da9a3c329016e4d1c0b653eb816e497e249925f0e3d4fa6167862ca7cb024446353d991de0e129ebc0e705e54efe35b8091051e09da9cfc2d90c5d4e3607b813ea6770ca41314da780ce369a999c08904c54c3e06582370c3a4c36360862c8303023c36286c30d6a1adc16582f301ce060494fd30101fe06fa931c2e30709377e1ad83809b1b0b2413c48c78d6e231a3c7c8410f1d1da640b87689af3018c02393029adf0be49764d5980c6011c94f4d3585da0882699c0ed03d52ec63b587f50e3927966b789b581ce0a741794995811a039c14e938c91df20bc3cf48c784020b4413c478d8f1a045408c8a668f1b279408d89948cc31b1436186b30f1a23bc5d88d3303aa231c69a81b90cc20d8c549811513691986362878d166e4f5c1ab8d3303aa0e744638bb10d8606e451c8d1901ce34d447789b50cc2055c6714d458d6a1acc2b448c78f1a23bc5d88d33118e2dba509cd670dba35aa463d32514261b1459b93d706ae07541ce88c7260200b411a8d5527d6354c1218d68846b0b2c11a4d418d2e302e35f882d108220fa509d325061e1acc1b18c0b1a7a052c5094c0b86c61b1459b93d706ae07541ce88c70d66369c6a08c0b04224efc5094d41966e0bb49eb4d3b8f021d8e40e87629a671e3447788c7166e4f5c1ab86c50d662dbc1b18d33073a35b49928d51061e363c6d38d8d04220bb45884d3397621e3447788c7166e4f5c36286c11a7634d49929301269a34cc0168d13061e351469e8397046a0b446a08d791a7d34ee35988ef0f1a0d8c4c088c7166e4f5c35a86b71a764c94980934d030200b400c81e100ee26d46ac839719f205349ec4d599bbe337c6ac82511ad1377e36286c1029a0c3c66d8cf519da08d41688cf11af30ab413f8c0a9a771e3447789b5118e05246bc813b1a9d198646386c30c9e19844da80770092012c98684d916ee2d3410a81191a75060e00c8045037e060a5d8cd37176135e63598b5b06c6326a4bfc97f1aa2057466f497f82aa054c67348c78d6625fc1b188c6976323bc3c68b3727ae0d5c36289c31a9e26d45d88ce300c6011c03b80eb01d20e725d8c1511af235b41cb8d7704a236224dac6b3136a0d8c50949c380ca4cca477c9c31762353c35b88ef02912ec64e193251761377630785d097631ad435b8bb924c61acc5d88569278536a624c85010a824bc26d3c2cb261d270e35b8b25138604ec5d8478d8d6e1e346d393db1af6379c69b8d4713860c5c0a58da9072e365a6d4c6b70d8a1b046ef839d27d24d346d482b104222ada6d3c6b70d660dec16b82cd273e4cec6dd8ddd047e369a9cfc6b30d6e4f941ba478da73e193c32f86a90d820be4197878d109a1dec183820d042a16845bb53e38cea1a5a9cfc6a905fe4f8c106939ea6774cec6bc934326024d340168019269208829f5c08f0d6a1adc0c281810d8a1b0c016801901fe4f9c11053e9811e1b1435a86c10d6e0b741ce818503024d340168021003207841108077055a33f413c824505a236f29f3c29d037d1f9642087e4a7c74f8c17f86a9065e1e343ca884d0f461dec4298307042a1aa4971864f0cbe1b042d086b51952156464b53e58d66)) (q (ReplayFast.packedGroup 6 0x1aa435986b71b2a1b5c6e68de51bfa4a741d58dfe9b2b05c470a814694271c8441d87b9028e4f9435a86b30ade23ae13380871c52375c475845d1c351b5e39288170fe6099c2b08a1282e3051c16586b30d6e0dec0b8445d875250a222dc14726aa372a1d6c6b50d6e2ed21d5c5ed1c122ee465983ab075a0cac36b845b08ba1c2a0b8c1712619354e9f2942682e3051c9f28267010e016c35a86a90d661adc2468487091635146978dfd1ba2384c70780f986520afc5dc8bbd016e17a42f786db0e4220ec39f817101f205ca6a2c1cb039a380a697c14727ca099c043805b288e02dc693c6b50d661adc5da8ca71946097c1b28dcc94f31acc16686b706ee0e2c9a18d94828f1acc9a9814688031ad423693992701051e0a38400929b062c53c4401a89e370a07cc54b01f603e438542658f5220ec3dc414981220b2406541479a8a05240fb8147280636f20fbc6b508e611bc9b8414784ca052413381f7282a253435a929d010e072c02d80b70e4220ec3dc82670d661adc92f84011a4e0ca45de8d2f0396021c133872110761cfc194817301e201a40a3943c8803102c03483a3080134bea148d529a4f1c9440b87f30396099c69388c6929b1ad435986b71c26385c36e8bbd129a0ca46e882c91c1907de0e5808700b61ad4a2282cf00d24a7470681f70396099c04386b50d6e0b0c6e384311c3a376422f83291a5e237407380ca9b8f016c9f541f79b8e10c40fb8db69c1b1adc04882751c0b0bbc0654bf581da0792132c14904ce021c02d86b50d521acc2368bf51c0637f40e6929d091637fca0a8de5016e1c8441d873f0eca1ee4704800f00220eac1d681731c0a373419585ed1966099436b860708b61c2a692c45f1a493826a148dcd1c0b117c9fb8d249aab015c1f34d538dba386a693c5611c36375c9fb845f1a592fd60a4805b261a072c2368087090e122c7078dbf058602dc390883b0eca0b0c05f80c3010e116422f8e091a4e4fdc0288dd117ea029a0a4c08700b60fbc238841902925114a0a8d531c0607349f54d5387de0524a22941508e2021c02d81cb2891347623884929427099c35a86b7282e231a0a4c41908e2021c02d81491c0636f40e68a13282a4faa509c471010e016c2438dff14264c642d88e0494271eac4148723016e117c15e8d2527ee37320a4c47107de021c02d81cb0292505424780b71a3a284c06380c30d6a051c01784549427021c0e5805b016e1c9440b87f30e4220ec39f80c90186099c0b38a13280e4efc2738d530482355268ec72310521eac061841908e2016c35a8e0c8293072c06480c7018611c4043805b0d6e34740a480b7057e0b0c6e28db709ce09e46aa802d028d052668e848708e21c84391883b10521cfc3d5945b270e35a406381489a3b121c0e5841908e2021c02d9463016e0afc16194411b6e4fdc22f8d1ca8c7016c3908723107620a439f87ab28b60fd26b4cd690b6237142738d549ad3389c2738d68a8b7072c1338087001e0ea40b9832928814da605b93690281099e13386b50d66516c2b7546187460ea4a2e8e189b2f1acc35b81c106f6365aa2fd3431c01517635a84578126115aa2dc267091a4c32a2bc4891c21515603382cb0195514e69593f71ba9511632f86570d6651120fac76503e9502e16c940aa8a3197c32b86b3059e18a49c485cc9c2b0b2c70a544f8492388a0fac329057e021c35486b30d6e147c28c85ed03e951161679444a85712347124d7786fe2922463cddb0122231c6e482411aed381e2378e1091d7513c04381cb06524e4435a929d1c52384c23f82c100b602dc39188290f561d6c475806705963884703942b270d381e04986b51c0d23ae71482c11c26016c32f86570d6e37142e881f30b6608cc475830f0292359aa27c0db1c4151362d98bcca7ef0b249fb5449816e511e38f88390f8a515a9ddd45108ad38361fa8e07874611526f2d31b1c0d1c9e05b87270fea206430b4de18d661adc5e34267a61a1ad4a218de104ce0b3c16c8de5048a3712133cde11c421acc35b82671c1a375c9dd81cb28a54eee3598de11c361adc9dd9452a63311bc02d83a926314eee35986290b5211bc06d808700b60afc05b87210e4620ec414873f0eca1eaca1193871c26502c6e282491c4d4e1e02d931988320fda706cde10d6e02449dd42679bc2386c71082672632380a133cde1017e030c23780db2892021c02d81cb280e375c15f80b70e4220ec3b2844b08b2117c1338e0d1a5a09ec9c354078d6e4eee463944c9bc34eec16c82cf0192030428e86b508a637841228dc0a7771ad49dd93990d664eeca2494070a3a1adc6ff8377277a239498ed31d257d4eeea03851d090e4eeaa03c6b52886511c15f94550a3a0734a24808700b61acca1d8e1901ee036c23980b70e3e1c843918839107620a43e2873f0eca1eac3ad816d280e18a42d494591c1e502c6e0830f03e608caa03ce1908e6030c06380bf0916383c20c9407289e098aa2ad4490d6a511c15f94430a3a0734043805b1c32036c23980b70e3e20e43e2945528b2383ca058dc104923872a2cc47301b6515e20c8492a8ab021c28e8e1901b6073402d8473016e1c8c41487ab0e4220ec3b2873f00ca030c05f848b1c1e1064a038263289e05b40788146a80f016c0f6801103e60fdca038dc0a89f061c13d80a90136) (q (ReplayFast.packedGroup 6 0x380c6e28e291b3a38846ca805f03eb037c9f781f48ac31ad428e851b1bca17b4651451b8d6a1adca0b445b9c32037c6cc4453865214741d6444d80de339c06f8d048103012c04041f783ee0afc15e8dbc83ef29e46e64181891a5112037c06f03020b6c98d41818d6e4c5c03740f981f235aa0b8c51b0a2e1c2a037d3bd00de4c3207cc5ed1aad029e6ed85b31b6d01be03786c50d861ad435b82cf165e029c6bd8e01011e4cfc0c2802101fe07dc03793db1af61ad435b808f030a03fc6a3814d2792016c2368487091a122c6ff8e031bfa0ea450940a7859e01bc36286c30d6a1adc0538453014e01bc1b280f902e201bc033940b28aa4afc6bf80ed05de06020b8c0a702e2511403492bf080103e61f78471083251149ba80f886cb023c04680931a2e117c6c140f980de11ec9f28067165e016ca2a92bf01da0bbc0c09424814f05c4597806f0d6a1acc35b80c308da121c246847b089a029c6c2845b1c324c940c2808b1aca03c42738c89175a0d9407c444d80de123423d848b08da031c0618b2f059e016c35a86b70fe635fc04482bf264a061405b8d6101e203fc3918d4910520534399813f1a5e0c3c6df40a780de123423d848708da030c0b88b2f059e1ad435986b7014e1ee46c18e1b01120afc99281851ac603c42738c89175a03e61b193a2814f11349f2806f091a11ec23680c701862cbc167805b0d6a1adc0539325030a00b407880ff046e16a498c80f90f5a0afc40b8dd71aae34fc39a84e7285d029e03780bf01860b3c16e845908be35f468b8051014e0bb46c4824f13c91136037848d08f6121c23680c3165e0b3c35a86b7089a37043dc8d831c360b0c04488ea889b01bc246847b08da030c16786b50d6e11349928185005a09e42b082bf14f30b0c6db45618752022c20c8b2f00b603e405b872310521eac6b483f4889b01bc246847b08da2cbc6b882c301f216c46c44171965e0b3c03786c50d861ad435b81711af63804047933f030a008407f81f700de4f6c6bd86b50d6e023c0c280ff1a8e05349e4866100b611b4243848d091637fc7018a791bf905c659782cf00de1b1436186b50d6e11340b884539b0a023c99f8185004203fc0fbcb89019505c6597844d00de1b1436186b50d6e114c0b8940b1afe023c99f818528aa03fc5c441718d6a2cbc2269445253a114c0b882bf011201bca28847b03ee158470e84311b8d114e597844d02e20afc044806f00b61ad4238937508f602dc2b0871f10721f14a2c8d871c36023c2294b2f80de035c06780db1b3634ac9a68d84889b01bc246847b0916121c23680c7018605c415f808900b602dc39188290e6611345978d2f80de1ad435b8d7f030a00b411a4b2f80de016c35a86b70ac2360c70d9325030a358c07880ff09ce50bc6a5444d82e2022415f806f091a11ec236805b016e1c8441d86fb0916121c0618b2f011201bc330805b0d6a1adc6bf8dbf1c1e06140f9844d01e203fc00980371a912cbe037848d08f6121c23680c30d6a1adc2b08d831c363704475d325030a358c07888c7861e507a0b8c2cf00de1b1436186b50d6e231c47593e51baa35d40b8808f267e061407f8b2f28aa2e2607380ed037d2cbe0378d75264a355c35a86b7011e061407f8d3f029a00dc330805b090e123424587b91bae1fcc53cc44d14271064273807507ea25263d3870c8e07023c38148eb918e0b3c03788eb288a01a41f78e0d276e37546db8dd9011611bc1618431271211ec6e348eb859e030c24385610f71231e06780db28a51fce03786b50d6e35fc3818dd08f7301bc35a86b71b06374c381d37303091586037844b0cc111ee0e781d31ace4c946c340f980b6022c381931880df03e406c80db1bc601bc07c80d714f1099e6de8de50d6a197c32b85d11bfa16cc656406f81f2036c06780d91bc63804a29832901f2099c35a86b700de26fa200cb89165d0eae064837a828f0ca41878b1c81f34ef40a393e5059603e423681710ac250fc2008de508f60eaa200d32104ce36549c484008ac305c4236847707574e6c70c417188da11c423a846f263e502ca1040f9828e0b2c0b880f90396517c6cb40f9828e0b2c35986b706f603e40b8814705964f9413383ab287e38046e58dd50dae38921d5d457075637542b08e011b2a1b5e35a86b30d6e0ca436e8bbc8ac338941d5c48b1c2103e60a382cb0d661adc1bd8171028e0b2c9f2808700b603e42b093fb016e3804509808700b6051c9f282cb02e203e42b093fb075602da2b0c05b0d6618a46ea85a91c02518471182bf083e4df207cc171028e4f94043805b01f2116c9fd80b71c021c8441d87b902e2116c0a393e504ce021c6a988eb090a50ac22e8e1888b7123471040f982e2051c9f2826700b603e49fd8e01010e016c05b81710757099c35a86b30d6e0eac1948bbd0dba38921d5c725102e1fcc1338561118d03e604386b50d521acc35b84871c32380407c8dd482e3051c16586b50d6605c41d581cb1b2e4d0c2b78d4487570eac22d81470d660b2c35b837702e2099c35a83ad263a0bb44a4825d11290eae0b881471a5e0eac36b8dcb1c064e246fe4dcba7ca099c35a86b30ade365635a86b71c26375c714929d0652504c70d46d7a8164dd470943ab810e016c0b88147059634bca0480b70e4220ec3dc871f10721f149f282670d6a) (ReplayFast.packedGroup 6 0x1bc35b82cf1a0a113423780b70e4620a43ad80f9046607b40f9827919e103e6167806f0d6616a4314848b1a1616c468040a7a77a03e46c180a727ca4f1c2f78d7f08ee35ec6ba82bf00de338c9b08d851b12105c0a382631ad9051e03081c501be4faa07cc0f9014e051c0378cfd01d206046ff40f9828e029c033845301f203a40fa40f9828e114c07480a701f2019c362839900fe01dc00d845b00ce193c32f8657063a08e434f843d0b8d116e22980a700ce051c0748077003648e2229c453065203e40a3845b27211b5e0fc86a888b7029c9f2845b01ca02340378cf500ce1b1435a86c10d6e0b6435481f919d60aa413e8ab124de4972354c2d926b5116e0378cf51a061b1435a86c10d6e0ab466d827f08b62ada229c147014e4f94033806f19e203a46e98077008a012c68f84611b9d03e69868147014e01bc07c82631a0503e605381470d5203e4131c0ed0596019c229801b002e4c3a07cc5ef04c601bc68080f9075217bc0378d011a0a342c20b806106520afc07682cb27ca4d8432786b50cbe1acc36086b70dae0bcc4da827b19d616840f8933b0ece20a43d583f70b5218a4246925d0bae2eda36bc06f072e33e2354c0a7028e4f940378cf11baa1aa4022845f1a3d1aa603793e519e2114e076936a84cf02fc2b74147a77a1acc6da814684c711dc70341f7882e4df20a3c0a7028e37fc0378cfd01d606060338e0108b237ec0258076828f029c9f281471ba60ca470d86b50d6e37845da8559175d051e053818103ee03ac16593e500ce1b14361865f0cae098c0dd826707de171c0a3823684c703ac033932e8303029c9f2818127ca1b6436b85ef0d52114c13146d9857e375c28e8d268daf0b2c2368477286d114e9f286d71c42114c6ea46d7a7ca037c6c884531b391aa635b80611ba20ca446f45ef8916502a131c3271a8a4f949b0864f0d6a197c36086b7016e1c8441d87650b4217bc7108dd51b5e147413145ef8cbe193c36085a1016e1c8c41487ab0e4220ec3b2873f0e3e20e43e293e50bde1aa416593e500ce375c7139423047616a42e18e13082e0fda354c6b50d6e14743548263865207c41318213176d1aa635a8dd90926178c64f45ef8d6a1adc6d094191b6117ae04892508bcf0b54314456180c6012403d451f8912174228dc0e503d5029e05393bc8a331c9405b448f88de4e8222dc44b15610eb6022806326690d96024926a864f0124950432580be4e32133c6b50d6e099c19483251b2a1b5c52187351b3d0c9635b851d2872367469685ed0316291a133cddb1a3e36444a68dd683ef01bc36286c31a1a49746848ce70dae33c49fb81bb129a336a0c0c06f24ba146c67840a7814e4c320b8c49b24ad05ae075816a814f029c0c0848b02e1060635b8091059209e40118e0c82e3029c04882c90d6e09e49fb9445017e05ac03780f91a0505ae0118147803601da07cc06f1a0a117c66d40a78cbe195c35b80a701f24f1c0e58d451bfe36f46e68de5271217b42e88dfd04ce16cc0b58bcc81f3051c6bd80f908f5051e6a280f9a7120602053d36100de1ad435993a9028e4f1c053817100d203e467e8dff1bca17b46f381f7064a15bc1f794330f710c96244848e83ef03ac1cb81f58ac2078a07cc6b50d661adc19480f91b82358c70f830f16521b7497c8e1a81f30ca41f786b50d6e07d419281f7177203e42f6830f1b9107de1f781f50d6a1acc2b781f6864b0fbc244848f03ee365420086d7072e37e20fbc51d28760c3c6e241f586521ad435986b7163a2c9428e85ed25f505c60538147278e195c037865f0d6e17440b88cfd1bfe36f46fe8de500c603ac2d985ed0e66099a0b8c657028e197c2e880a7278e4ea435b832902e237046b18e1f271e0c3c5914171814e051c9e393a903ee4d8419486b50d6e07d4192817116390c9632b865f0ba21adc1928dc90bda2cdc6dd839717210c9635b830f1ac235ac07c944c83eb0ca435a86b703ea2ee458e85ed064a37220fac32927024de40b883251b92370c0fa8d8e864b4de40f9830f1ac235446b28d6b01f216cc06f940482e31adc22d40a7828e4f1c9d486b50d6637346e98db71aae376c18780a707de4be435a86b31bae50c436e8b68814f376c35a865f0cae1aa435986b71ba217440538b2316ca2dfc5be83270a3e146436c85eb0bce1c2a0a3d3a900de0b3c0a38d7b1b06338c6ba8d8500c603ac0b8848b06ca032a0b8cd711a9e0c3c33085ef0bd21ad435486b30d6e06046bf8d8709ce2d7c58d8b530db60c940b84147a7521fcc1d6806909164e24167814701d6032c04688b91bfe349470048b98d6a1adc19488ad11ba23c4a1d844b061e37021d6c1f726c21ad4a228181075a37fc6de8dfd1c06357c273851d16a608c430e8c86875b0604a2286b706520eb4463943b117237047078e1b061e139c58d48c78d6a1adc2008b1d175a0e5c4df813b1ab9116e2258b24875b11b41d6943b117203dc6e08e0f1c36116c46348b98d6e1474a1d8dc5061e2c7a0a3c06f0d6a1adc6768cdf19fa49740a347f3859e01bc35a8cf11b9a374c6db8d5700c603ac18787f30916032c464844b11711fce6ab86b5030237446eb84e70a3a2d4a3dcc6b519451cd60c58d308e672f340b48a8d0ac34e0c03b448f891e0fbc2b08dff1c36387c19486dd1bc1158623681f70ac2)))) (q (q (ReplayFast.packedGroup 6 0x1f9c2904d918c421bba6c7c2cd01da0e3c1794d8d8bde0a1a6c4c4730f45361e01681249b0b0e443694d7d885e01d46bdc7151adb1f342494d6b831607726b4c04d2725359e00c92689acb0b3c1794d6381da0e3c0f54d6185824dfa6afc04d26a13546073804f1aa1357619481cb02d9354e1aa860b055d354614e93929a9f0e941fa4d4b80ae0f926a4c5a90805351e24482689a8b0b6c9374d3f8912101a698c3af1a5f12249444d2d81d207aa695c2f90659349e9e992dd0659349624b8ce29a2f0c1c3be879d07010a960a0928500250a8e15282a30da534369ce883c9a170ebc9444d09875e0f92683c03107cd341633686d29a071b3c31a4d0189ce050a25bc4b7023d33fe1d7826897632ec404e4cfd8a962df267cc32b0e1533d62d4826899e3013c9a84ceda4f6089a675c48b075e100a673c66d0635338e37f877a99bf01249344cdd808a4d42155c7a10d7d0a9e15586cf054d336e376856c990f1bb416d8378976f49fc2ca4bad81ca4e4a5c8c7e30a412e2604e871b0eaa07725bec6bf0f420e0a0d6c1ad035e1b4a1dac3b5076619aa5b4c1cd0f452d9602782a527252d4e1888b378f0e1dea597c04724d12ca624c83c909752c6e2a18ab1904a4b049e94a798816143a052c04d03520292523c18703cd1b8e35586e284c70afc1314a4381124cea426c47309251176045845c909301849da447988f24dda423c6ab2489211633692749083014c94c483f8d6e4a9241dc1c3285920e6238938690631ac49dc406f80de4972414c0530441208e35592e2903b10bc945481b8d6e4a8a03ac05b00e917e635685f88beb1ab42fa45f78d5a17da2f9c6ad0be517c635685f08a431abc290416d810e05b20b7c08702dd05ce043817287ef01841fb409d810a02721fac06107e90fee03083fa87f301841fc423380be08ca0a1c05d0285050602e8140827f017409f444f8116113a36fc6ab0dbd0cb6358832c8a4b1abc29245238d5e148a199c6b106650cc63588330865f1ac419746e18d561b82372c6ab0dc92066032936e902f20c44114809906220223efc8310fbd1ece41887b28fff20c43ff47f9908220fa3b7c8410edd1d1e42087468dfb20a437e47a39072507237bc8390ded1e863d187a08f2b1e8c3ca47858f461e123bac7a30ee91d363d1874c8fd71fe43f547e18ff21f823ebc7f90fad1f063fc87c08f6f1fe43db474b8ff21d2a409c81d1025202e40e880a8f7f20743df47b5903a1ed2400c81d10011bfe42686fe901b21344064807909a201a3ccc79910351fde3cc87f68f9b1e643e647f58fea20623aac8170ea91bee41d86fa8d7f212435f4843908e1afa41fc83f0d7d209e42286be904b210c35f464b904e192a40fc8250c951bfe40f864a80271bfc00946fd8dfa004a37dc6fb00251bde37b801294270ca40e582bf06d1279607b805d269d08d60338234937f1a2c979478b8d661e2a4a6c091257523ae04892b2918f024495a46a58cda1a92055c08d0155168633785a088a3024c22844558126115211cc067047108de03382368477019c11d4279812209e2138c09104e109ce048827284eb024413a4277812209da37ac6b30de91bc635986f086871adc1a146ef8d661bba379c6b30de5135633884d48a6f1ad429b45398d6a14e229dc6b50a7514d635a8534880701a4201407f80c601fa051c08d014502a604680a88b3f19bc2cf45a78cde169a2d1c66f0b45169633785a489b719c426d44d78ce2135a269c67109a5136633884d880f7018c03d46a18cda1a821a4c6b706910d1635b834486831adc1a048b9811e48f20bfc08f02fd05f6047817c8a7b1ad429e440580d21012203c069080d07b622481ec816f024405b447b839611ea3f9c06f274d1eee34592c88f730edc93c47ab809249823cbc04b24cd08f6033823c8ee701bc686476980de34223b3c06f1a0d1d960378d048eb701bc681474380de340239fc06f19fd1cf60378cf48e6b01bc678473380de33b2392c06f19d51c8e0378ce68e4301bc66f471f80de337238cc06f19b51c460378ce28db701bc67e46d980de342a34fc15d03b9193e14585ef8f02123e40e8772836f0d4415441b5836e1b440da445b896e26aa229c4530316062479844539ed206347ff42638112072c194826302d911361bf82e4814b023407280a488131c44414875303b909a6034840884c7098c1344401a51a15b2131c7690e8507d63fa879683db500403b41858f321eea0c0c18326aa01da053c8390e7901de0c28def00ee06146f34077814e059c0c2866100ee1b141cc8180830b01dc053808f00de1ad435b81ed030a008400c93031a0633f4045933f0332061c9a6932500de33d466f93b119b6337415c805d039e00f40fa809d0e3220ec390848f1a0907d6037827b04fe4f4467841ed8d8a01dc1ce831680ef029c03b8067279e08d20a3c02f07d502de35b8d8c80ef1ad435b80a7011e02dc0c28019004203b4037814700ee33f20a3c6b50d6e023c0c28019004203b40b38661028e01dc0c1c06f19f1051e076839700ee1004037844b1a0502de05380b700de051c67e41818896100205bc0a7016e051e9508047011e1b1436186b50d6e060a07cc215249d02de0b38661264a023c03786b719da340c6738cdf0586071418780b71a1a17b467882c9279e09e205bc08b00be) (q (ReplayFast.packedGroup 6 0x4f4a7efc5670de93f467fb8fe303163ca27e6c3091f971e1441b8698914f17fc4534fc3811a005c0488029044a0aba449c8731fca0ca44494f5f811a024415682a70c1a4ed279ec5911cb720043c0491b86a2023404882ed27ed246617b81150611236617b830890cf218c46a811510cd22de7f8818b1e4122b61b18846912b4aec35f4893811a023c79e8fe490eb15d42c8415f82be0c72439c0911fbe21cc0c5818d1fe921ce7ef808d01223c940c48f5e90bb030404986b306f601da0afd401018200a49ad885d117e024c1a98d97071a01dc1cb866d011a023c0af855111aa1b4c0de81110bf60bdc184878512861abc2a186be90b7112c2f8415f9b2e07540468027002e0244014808f025606f4366853f0a9e0ab4110815f1236219c44a811904223f1c803830f2019057e47282f70172005c934885b0f061cec3eb886d1246227408c84990422057c25e81551f8d216e9ea830710e60464108885a90e70844449485f8896148242ec0c100524d6ca0088ad10e6220c42f811510b9217e46a8027002e049405c9269022a217c433816911b221d445b81e527fd236605c801724d2023c8308e5b049241a245bc30f048220c243ac08d011e39ec717830f031e39fc1c68e7890e7009c00b81252802024404788b710e621d442c82ff06121dec3c3887b05fe508a45bc8ad11aa009c00b8125018200a49ad9401117e22dca0e885e91ab024c047854d280922de45f8027002e0494060802926b602e49349401011a023c45b88d902763f247208fc3048a0e5c7e648b7917e009c00b812528020234048808f123204ec49a48ad90c62354456885d10e622cc17c83090f061f5c2a49417116d24667e58fc3071a3f42431c919022a046c431491990b2046443c48d591aa151ca0c48d5804e005c09294010122023c43188d505fe0c243bd87871232508e343813b1f960c4aa10c0b903c95066a0c88e482bf057c727830f1c913f0e7e18f1b03163f127e5cfcb06523f0aa0fc68725b1507617f808f10ce0c240b4877b1f863f749ce830f065d506617f886d06121e0c3eb8935282f125c27a84bca82b15d412e9413889617daa05c4bd28130c24a03c7850fb1365e0468027002e023c6cb81b4a80b128429d5403802e00a41104f3da7fe0c3c7e1905f031e3cf2a00c02702894ffe046808f21723f740c78f469a1b1ac46868332a7f7373c15753f78c160ab23c8c8130f2142ee41388010b1d3f7e0468091011e3d2485d818f1fbd4f6e15793b5802e00a41124e119c2217ca9d0d3db0d2d3fe635893a09fcb02340478f639fca4ed47fc818d1ec54fbe3c787889fcb3f9485f53db8e1220da9e4c2f925b54f1e1848b3706253d560c781891ea94efe40b8850a773389441253b7a4f212ea7f2cfe5031e3d329dac18903163caa9d3c2cb089d4e86300825d107a4e74196539b840e0824335538f8cd6082494b538d81120ad49ee444f83f208da132c47707520fec132844ea71303b41cb82f2a70f03dc990538184a245fa9bec0e705224e4a9bbc67d0dc14dd607680caa6e7122c2035371859209ca9b7c2c9051e07ec138484b909620aa926d24d0d2d4dae2ba8594a6d3117c9b0c4591e594d4e6059236929325241fa50a5885e1094852534f80a604aa9a6c5c3046d4d1e0e480f702d94cee1668372896f0b341794043808612da99ac09105a6032a999c0f301ee3c72997c10b25f94c8602e9368a63f07240b693ff02814c7602b8032a63707c41409332a63311fc2d683f6a62f032405f8237003601ea987c1050289231e19e88c6a61b17cc1ab825906810a86150930381ce4e4a97dd2c10f3d4be61cd81ab0da537f61ab8dfca5e315cc2c84807900e1fea097c0ff02f904a6097801902514b8e25084d2a5771d340ca52b58ffe2042959c6090c694a9630486d287db19b41aa860b0da50f8e1f1801d07d94a8e32f86d2a5334b2432c85a0a5170bdc3c28306a50f1aac93cc7d7108549d62a684a109a949be2fe8e00a4cf128426c433186b60cc292fc20d060d497630085f5907a20342fa525187b6136a922c2f706be0c4a91ec827102617da1d9c6650b42167c02b83b307c91db6406876ca473192418450ff89e64bc286bc0870112381a850c54f1c51419e1e084d29c5305e429b4e2787b64ac2712c7d30979388e33a86989c430b4c1bb4e1f8b0616040194e1d894214d2702c2e71c09386e1a686d29bf315046fc4e198c46032a477c8ef0705385e08d81949c2b1dd41454e1389e637fa708c813104d383e35f86370d313836358883d05f24e741994e0985da18c2703c2f90665380e0fd82729c03022c0448dfa9bff302c34c4dfd83aa0e6a6fdc5750bed37e624c85249bdf023407280ca9bcb00641104de3875e10e49444de180a24d426edcde10392376a6f0cde120ca074486b4de1839e072c0e990669bb707340e590a09bb3122429885669bab01742738479250e050a6e8c18f0139373e33782249b9b0ae41bf93dd03ea0da24a4c94900e9372e7b4846521fd37267de85b31f61371e00c93509b8b04140be4dc38a6222e26dfc5ad0c2936f607f819902f936de0be933d021a14d26dac051272536c631586d29b5f144c2b34da18b1219aa6cfc6cf0c5936762a886d29b370eec1dc866a9b33022415f9346872b0e543694d97825615440dd4d95902e) (ReplayFast.packedGroup 6 0x8bc123824300420054095806900c6008c1f9829f1c963944723838b0b6208947279489061e230a14fc3f3018e018c00a8023029621dc14f949d1d3e15b42b38221044a153c3069290853f031c031801500460e5c74c8e890ada159c110854f053d0fce01080150256031c0328063004639047398e651cbe21dc2b38391072e08842a793e6845f0194031806d1ce904e6010801502560194124824500da425c7ec839702ae41e2036c021002a04ac0348063027201b4828814d1e0904e6033806320520534760406d804200540958063004601b4a44822502723964755814b047e3a6c1cb8ed682730534120901680db11c401080150256018c02c88b5027604e409a88551162230c08c822f045a0fcc72c80db00da4d1283dc6a10d1644248cd949712b216c48fa4ed1920a22fc768907b00ca34d420c8063082e39d42068efb00ce3b0434e8025002a008c8429489044a0fa475584cf047e396476b814b072e3a6a842c0631a6a105c033841929363b0269ac06900ce018c0398eb71e0a090c1238ea31a6a3b3a83dc8bf00c61a84884919b0832105c78c4ed1915e01940318ed100ce421484490931cc2094412790871a6a41ea858c60d0da542160328063002a008c118890f0d1652244868225042a42141248e5e920b01a4032806322ce527c22292c910c222bc8848905027642c2a57c1190981527e8b388bf293e01a40318f150832486268bc2f71a2d52b6271907aa2cf01a4031844522254446888824b22cd52ae6718306a95308fc1208ed2a94f396c18354a5a1063a9c0a890e2a94709140ad9008a94339940a78e4aa93f44249645091a11e054487648bfa122442445f92c8a22721a449884f9121144260639108a12322fc0338931126e42448ce82492459424603380652226424445f87bb293722ec1188958a22724c427188bf126e019c03491910492487249bc06900ca018c78a8e7309c63c0a45ac937046222d2884c6890ad922fe06391130ada22fa83bc14b1ccd41be837815102ae3f3a837cff7029a41ba0a1c2330eba050a82ece6f0296394a752c021002a04aa45fc8bf10d202ec8f7869d20ba3a940f5505d90d2018c788806700ca41dc82e9090a16b02ec0f5835303c941de0a89108a0bb019485a48bf90d2444c06380bb0a0a15b4a4b88bf20ba41dc0f58397293652760318f19048e3b5282ec0c70ada008400a812b00ca018c82e8e730296395a82ec06520ba055c7eb549ba92e019482e90b5849242d283bc06500c63a6482e9076917f21a42829113018e15b4a4b8d0d117e08c445d54999dca42740a69040917f031c2b68065118622fc49b505da92e053401080150256092482e549780ce01940318021002a3afc848814d0256409a8cdc06923c545a63d08852a1d708fc76b508d8efa0c227e9c15102ae3f4a768c13b12093a960338063002a008c7528225044252248468f131d76091c1768ed0a11b019c0328073115e243c118919b211a09440a89169072e43aaa4ac6d30aa20f92a49c2471d3d444e8898f82a213019c03190efa1de3a641249108a923153c369548580ce018c8028ff304923912883d0351c96092480d50eb80ce018c74a90eb0492441a889cea5290a182431a8d35802a008c69a83169d4b019c03194912926444c1248ea4a927019c0318243049e3aeaa48c06700c63c4c8cd824122b10a7e14f9290a91f09141209126a91b18342d3548b80d2019c30d85cea91301a403394878afe1732a42c01500460892a41d2d50d120e2c35053fb8d964fea003c7130f5a10641fa800700e952063328669041551fe0858101037151f61a68342a8f7153c0df5479874a103c1fa54778aa2134aa2bc04528ad4ca60259328a8eb122c20150f3a1e609148785473817e07aaa38c0bf017a1bb4314546f8762115aa36c53125f951ae97a935aa8d314740b95467839203dc0a15465871a0e4c1a05463877e19aaa30c5332539517e15e8232a8b701541f383eb099e1112a2cc1090289515e071807aa8a70f8402985a4a8a319aca27c487077e1142a26c827102617c2a24c80d0ef5511ea2289910232298aa22c1150236278243bc115023221daa20c82d0ffa163aa1fc689259150f635b834b0da550ee30d94398d1a1bbaa1bc04700f950ce323830aa86315d42c7542f8c7618f4a05542d8cea1a52258c645096216526b4c6cf0d9a06ec6b481b8a85715fc2cf54298f82200aa13c3d707be00ca0a3c019028d5096302821305c60a32a11c35f0705507602880aaa83345848bb85ed23015056118917ea80b246c14153ff904a4aee960830685070a0c47250cd8d5a23c2834c61b0c59418e3e787db09d540b634285770e153fd61ab878b8d1a1e2a7f2c5ff28293e0e34486a09a1b1a2c35048bf82764272441c02926b5219e0618093011e196c344856d0a790a0e45f940102be22747fa88831a1a0a0c303854b0d621afc3c2886727a90a0e060808d012200a4047854502d20bfc35890cd1e96418c14186bf0f2a0cbc187935b2195343646a887d02be024c0488fe51115220e44e815f1fea220c4b0892304ba180417f808d004e005c04885491a1a3e0c0c6812720593fd6834809301224aec2a78ff4a7ef1f5c25d52bb86a602340138017011e469e09581bca0d3024c04888d51feb250c4b08fe584ba112c8d34fe38432))) (q (ReplayFast.packedGroup 6 0x2fc139803108a1539624682d50195538e2d985d112b553862448de28e931d2418454df8cba0d02a6ec2190515536e4178696a9b305e4a204e1583f24d6a700ce010432385440a476d85161db470054178232505aa6bc65b259153562eb82130c0a4bc2a69c2cb047553462eb82130c0a533e12a92f10ffa1d82a66c02d00320892a65c34306920d344a654c983f208e2a63c6670b9953161cb8d32a8bf07cca2f54c380a604b2a60c3d126d552fe279849709d94a6e20c8e52a09f413c94d51d5a52e0a3c41f481da09e3c4c40e8f1694af305408d8a56a09f413c8ea546d821a51b2a5ec06301c6351266ec0e319b9527e50f83d1143151062508536a66f161c019530b8cea4c2c36f529186f60de41a5929691d708044755111a2220914a4f50858422085450f4e9f8c160bca69acbdf09e62ff253cc2cb046d24a615c80e127d522fe27a84fb18d922d603f807d017e0074944458f8c06163a43bc6770ae6510434b486589e624c22e7c2f70e150fa6301924e8743019403183a11a6a0fa473783a111690fa60328419083e42ba1d0c3a107d2053443243e987d24212286c541093212ea1f4c5cf08164a4443b8d350742018c45f8865029a29e41f48e950996102c74f43e9804a00541f4892929121a742864a7980c64cdc391492980ce018c53c89290b623aea494c119125129e60318f1290cb34d44328a78a16b0e2c31a4a7994f24a4245fd2910816143c1d0814b1a6a2196432806c90ab1b7c92186988b9f0e842e78d35252221dc45f84cb0816215499b8e9fa16a3a7a42ac41910a952ee299817ea97308842d2549da93a4fb2a4bc6170716525aa5bc7d1097552d6255866aa5234a4469a54b383061b4a43bd4b300c621dc77054b39a6a107c20c91f0a213074427381409a6b44240348d3523ca10c48ef54b183a204fa729ce53084a10ac90b549f848244a2a4ec08903e61beaa4bc6d506f1466e93a83e4a213018c0348d351db91ede34a87b7086934d669a88688b9f052c43443a18742173c842c06900c644248428ef0a213413477d840d1e25421677f84231e09413620b9108925f1554063806500c6009401086b50e42517498084e700de24ba2e7d04d085610942e78069242d41362e783a100d2394e8fd843124013946304942a926f20cc34d486589ce21922e7c41f0832104c90583a18b9e102c0128015126e0f94267908500c6102c012801507ca133c1d08e52926f01a40318937209a466c728548d83364d4249bc9370b9d48be12e922ea9171e1418653878cf21a622e7c5cf29164a44034806300ca3c049c38e6aa917413c03491d4a5db4bb434b5337818e0314012945d266e01da948c06900c6413c94d9291082a3c4a9c3c4e112614a46034806325363c5a2cbce5b0b2d413e20e841f083248a27e5c84b27c53d9e9ca88d8917f102c45f4ea59f964f5249bc4cf1d4922fe012801507c9173e45f904f0b9e107c9488f6712b1173e036896500c6173c4ac85d9270e3c5a2e7c0c71262173c49b529187e224c2827c8bf00d2018c82793871e01413e8278069270e47f42129212a09f01b44b29291209d521631e8308a70f01b49c38964a7cf20b43be88d8a5234a449c3c4f712614a462058025002a0f94267806900c63c048ead1d5085e10c490d51d5a42610cc90b519b88624142827d19b00d2413c063905100da25942ec85cf12b1466e8cd9085883242128cdc063081601b4889850f1ca9459e299946ea213104477a50f38aea17f42c850eb8afe1682861d0eb1d811ede3db88349ecf10747b3922ca10b107c82c507b8efa0c327b3c0c70b9f390c2b645cb8b9e19642e54f51838642e276bc41d23c93b4620991d89d3f009400a8e7907cd3a6674c90c3031a3d9a74cc18f03123d4273cc66f2549393e33a86de9c871a34a454e31818e00942284e2f83924e1a6b7c82d121b1df418349059ade1a6a461c8c31c8a38ac0c58e429187230c718818d1cf1230e0c781891c5d22fe205806d0a1d22c609c8edc90ef01a40318edd082e3b9a1d0c06900c6396420b8e5080db01b405d886903d6241403388b110ee22fc0a8814d1186141447b9485099e0e84186877d0f3a0e1416e825121e5230e45f886910ee05340a8806d017607ac01080150256521245fc877116201b405d886903d624140338065117e41e4124906c917f019c0328021002a24240ab850502563f641248fc890ef22c403680bb10d207ac48280c7018a019c03280630042005445f8e751ce639842b389090a0a04ac7208247048621dc7328e5f0a9e0bcc14d89b5037d22fe43488bb027624c2458c06d017621a40f588bf116224c445a813b117522d6034806500c639d420b8e6a916301a40328431083242ac0a8910490ab01a40318e9b082e3a4a1f9c0730bba0fc478243a1841a0854108890d291a2242036c06d10d10a7e304859e845f125c274413786a20bb41d04133826e04cc9a24139883210948ea406d920a22fc33680c700d2019c0328063004200547688505088641ec34e812b0272525c2b3822f053e09440369092853f019c032829f1f92421c0ab839720d90a7e0338151029a52141cb901a845f019c031873300420054095806500463b047248e61029621dc74583530a9e0e5c3698eaf049a3a742ce8224827324147688505117e41ec34e866d0272) (q (ReplayFast.packedGroup 6 0x1ab4ae395af2b81571e2ff86ad069a1afc08d8785061a0c2410682f5055e0d1c04a8167112956fe421882707a21f04400846b2b7e35faae1c60f0c59570635f88430ff237fc3c287d7105a18ec33a869b246612ec2c68a8aab7f083404a82aeab6b1844ad155098f7613bca844c99ab6a3262addc4512b73121c31655b58c6a0a3c2d0944f0c5955561d8928308a15516254817b0a6d54de10a92f0aa5b12c425d52398d6e0db4a9b86f30a5a197440d4e258ba61a5a64cc2592a560d342248c991c4a48e2a28c3d110ed48e6a1d94512a0e48e463f8c790ae619dc2e9821507d148e6a8383d10c0648e45488b8102362364a93c7830f0a1f5c35f8641097d48e6a1d95b92a0e48e443b9554a8a350eca28952d18e55146a28954118e1514635695410bfe2a14a938b749c4b1adc33686892a1e341437783390a52514264cc25908923264add8c6699330964a9584491932389427787bb2a8a541c943c3d10c0629fc5adc11b250e326c35586bf0f0a23645ad5287892e12fc9438cc6aa8b32dc65c95418bfe5502712c2591c4a541caa28a731526125c35595c0aa8b541c08d83d10c0613043ea87d71002210c355863f2a8a1652712ccb904b229ec356811b0bfe389264cc2592a561124ae195072b6a56e466b8a9119321aac08d83d10c06125caa755b5aa0e56fc08d923919ae1aac1e8860324f349e42605239a85e1a64416877d247256d2adfca9114e62a4c33c86ab2b7d570ea9584492b85571624b93b8ab8754b412c95c32b7232eaa96cccf192e54b454355c394f632ec356811b285e17fc6ff55c187a2180c9db55bf8c0637faadec3b709061142addd50718d556e62798c8f2a0e322aadbd507197556d63e884bd0976046cada83d1150d56d635685ff0ff156ce220804b088954ae2a781792a55537ea6f86f2ab630bdc24d870aab5f13cc53655ad8cde386aad5c6ad2b5315d42fe95a7a4fe1642ad2c2f71add568e35685750bfa5132ad0c1d71401567e83d8698ab3b191c2fb559b812648d426984d50762048401955998ce2386e35b8e1aa43f184490f55978ab21482371c67f0ab21b8aa7dc09300660494a7d5593803a0ec4ac9559586a23412833c4ef20cd564e26c891781fe0492489c3a1122d24461d0891291ef0e8447b48ef86be23ba3c9c3a112210cce3c98332ab2300b401782790192115aac7c02f2b1b0074095558ba69e562697e81bcab0f0444184558586ae0c42ac1c2f70615560608c8308aaef0094abb557f89e6322a6d4c1191b5137ee2fe8dfaaafb0c846d1557b8c920c1aabcc68106be1b82abbc0c708ad4b7696e8d2aaaeb1ac49e452cd86b64f8c9668d2aaae71e4c6fc55718fae200aab5c48705aa55aaa79c83d247a1f8ca79556fa4aa37e2ab6c3bf0762167a104c20903f61682ab5c2790062115aa92d52510a155a627e8c36aacf13cc64752dfa5be1b82ab2c6992ac720b43be87d12a11558632484bca81713bca05555fa80e12f2aaecd6f0d351dfe3bf88d8aa3b1aaca8e4e25a47a3894412555b89e629ca712c6451c4955664168696aaaf19d4a6dd4db1021555608d8a8caaa715fcaa555518ab2323aaa7d279097d487e2ac921eaa9b4d6c2e5554b8d16171a90fc3f1243d5526960830caa8f1dec1835545842a3342aa1c11b0232265aaa0c577247941ee83d882ca09f1a246c8481da09e2072a9fd5351b2154f62ac8c8caa7749a422140f98bc203e2a96c4972a5954e600e8224aa6f1bcca9ac64d0da554ce243863085d70bac158502d85ee40b2703ce0725ba4f4a425c84b0d3117e62bb86110bf154c640b88110bed54be0fd85a4aa5b046c87f552b8a6e194c35a8e1aa1ff19e487f55298f0a0c22a93c11b2a3d4f9e9f3923691df23bc91b5525905e4f8aa91c6bf247a1e143238308aa434b04184551f904a4b0446c551d8ff220b49f1551b8232046c4c7523d8d5a48f2a16c6ab0ff220b4a1655198236545e2609515a80e0c32a89c2d50c5d544610082d104f1543e34486f2aa1b03fc096550b978218445e355078d5a17f4a835509a47212f2a83c5752479225608d8894aa0b1aac33a8dfeaa07302c34d54eb8cf237fa2fac6ad0be9538e18c8df2971303445c44d998396366243bc5d310ed4fee36393fa800f036c00354d981d201faa0ac5db28291a7e06b869e9bab07446ea4dbf88fe36faa65c667299553062fe94c0a97f19e4a5f54bd811a52f2826c41f209951a60e69468a6d70b349ba531f81ee4c7a6e8c03d1ba1290e15f8a42909b037c426445d88ee1172424c2c1109111e603084789b171534a6c4d83840608e26bfc5fd26d535d61af882290370d2c40d4d71810e1ad40458d83253a35fc0448d7527ca35c4a258d8b0cbe195ca71492f80c601a43a186b5018e1acc497856f0ed1433635890cc90bb1adc42e476da9d60214044889b12aa1db44af55018c1653fca8080bf01524e4ca78801d08a9540630594ff27321144a78801d015553fea7394f9272553f69cc8451094253ee1d884d89c534e642288031077a38a413b54f980360074a7bc27301921142a7ac6cd0dde1bd432d833d0a6d38064af860b0bf602140448609113638044aa54f38c8a1492a78c6cf0d9a53be0bc94ed8a6e19a494b54eb842a084444f54e9a9d24e4c05580bf29b24e62a74c01d009a499c22a54e7817a) (ReplayFast.packedGroup 6 0x50a635b854f069e34d4a9f8e28954f119c7128a532b762a9a688c46b28521652553d5d7023615242248d1107a2549c46c8aa72bbb026caee4d11abae061c5828b77013623645f4878508a21afc017801d015604b4688556582361524ab247c387a2026c3e155bb889256eaaf8c219153d57b6ae185f0ab7717fc35685490d7e1e142fa811b11b22daa91cc8d9154538961a592388a5b15dc413868910261bbc30785f08a5319dc712446788ce34d4294854714c2152c294c4671a6a294c294852d14d61aac5338a190c0256f422488271026194c53295bb14c63264228848729ed56ee22485f514cd14b652995bb14a614a42968ae30136320463982190c0e1aac35f87751bbb377414655eb8cea1aac6ff95e589de1102296ca532b7614a42338a530a5942d602780aa8a5b1124ade95f10bfe1ab4af688271026194caf285f506961adc63a8c711a0a1a2c29686a1216a0d12af2c4490bfe1ab441388130ca657d43fc884f0d7e1dd4af595bd18ea31c45f08be908a20efcaa595e5169157d622485f515bd57c62ff95ed0cea57c4af4c6ad10861f0435f8775013611acaf495f387821fe44168dff0d2e13bc2138441182957c62ff86ad0ff220b456f95ef8cea178434b55ed8d5a17fc35f877515ce31dcaf5c09b2bd30864ad195e7851a577e3078c9785ba18ca294c4671a6a294c64b85291526288caef95bb150d577e35586070432556e1e8955b1522210c41287d70ffe1654322857309762a3427787baaab71aac42188250fae1ffc2ca86452ab612ea294ca532b7614a25adc5ff2b9d14a652984671a6a325c2248b5b0bfe1ab4ade86b70892577c41388132bce0d2ca778a8b1512194c3368d05150a14a4296868b252e0d14333836b28d61732af3c6ad0bfe209c40987f9109e56f422494ef15162944544865317d22a14228868b077e171c51a95e58c1e55e2aefc4490bea287a5adcd352bbe2d6aaf1c2192bc30bdc18355df8d5a53bc53d4b5b9a6a287c513867516b620b434c84f314352d6e3fe8b5aa9df0f442ff8843104a541c3e087ff08d60a04a604d358a9e0d3ca774c9794a656ec5298d352bae046cade84492bb6026caee8cd10d56210c3e087d708d60f041e48c3f0882325c27784970979577610c83d12a4e11ac18587bf0c86209aa31c3bd28c5576eaeb8b0516220f4435588430fae12fc24b8aeea917522c35f4d3594a634d4addcc992b75573e41388130ca553de87585cb1b4e18ca92ec20d21d534d65298d348f87046c23587bd0f861f4c3a684bf1c2e12540b38536a34f2fa42284d358d5a17fc35f87850236112446c8d3516d608641864d358bea2a8a64cc031003a32625f4c0c9017e54aa329c5770c2217c22fad5c32b45119e529844904b234d45f485f50a7e194c2a5881508ce299a40acd3529f253fc8d344678d7a286453182191bf6204440a87ff0eea35fc233828a8ca7151c2fa464d869e05e429b86530da517d65298d3517d217d492e8c6b04b21124a7b864d2a0e298aa7bc2590892541c35694ff0126298c2ff8be10a9e38a41a7817903761afc06481d50f420e0c1ab92c4a4bb17d45298d3517d20964a7b88eb04b256f4224925caa47086404d828aa9ef2b8c6408c732bae0864a7b525d8d5a541c56f954124ba31c430785caa5174a2c35f4b5ba10a53022fad5cf0c9a2d6c5298d3517d223ac12c95bd0bea575c5498a23150e1aac10c86bf0eea0a1c6eec2dd0c6919362a78179287a194c29b45f584b211242fa854f2a0e29ea2fad43d0ca61934328853702f2541c2ff95410bea37745424b5b94a634d45f495232bae32e41e88b5aaa4709642249522abb3121c06555238d5a046c2ff9522abaf180c3038b04abab0864a6051a7869e05e48d355cf94a6539cae784510062574613982c92a25573e064952b85e654caa7bc6ab013652e6924828a9a6b00b401794f697d353e45f4803119330efc1d894b897d31144104928294a754ac5298be38a8e152c5304a53869a1adc049952b1932294c682852d068a2f8c8278451004a381431a4be3ab9e57341bc4a5394a60d3464c8be92876537c91c835718d631b4ae886ad17c617fc33b8d351bfd5746356834d0bfe1afc92d878505ba2d1c154925f85ee497a5f4ca5318d6294cae68c6d0d5a57442ff87f9105a2fa433a86991a6b34d45ee55d385ba18baae8c6ad0bfe1afc3fc87a10e1220b46378b4705ee0d7c9f055c79cb60c2a87fc803100a1e143eb95c10615294e1a6952b193243fca6f923906ae571cae8811b1522294c51c9567246e0bdc41688370efa1e841838381041a0b7415455d1aaca3312ae3c34d2a5643fc91c95c7149e0d3464c952b21fe537cae383570d5a17fc35f87a10f0a0e0416e82a9041a0c1c17b8a32ab8f3264ae350ffaa5643fc53f8cc502365596ab39286a1ff54ac87f86ad15022a0c33a85ff2b5e37fa943d42f2ac943fe3568449250e046c87f8cc90bfe1afc413878510260c241868647041a17c48758611198143fe08d86ad21fe19d4ab284f316aa17fca8f50ff82361ab42ff86bf0f0a0c2432490ff1925573e05e80c905ce1144156801d26a157361768634ab9708fc1c055bf8d5a37fa3bfc35f0efd4a1e64c952b089256fc9438cb8ab93210ca9383090fae570632484beab7f0d3435685ff2b8256fc65d55c18bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x37e434c8caa952349fca1847af871e18ca233ca210c16064c9cc80c908aa00c4139801d0c12089c1d883a3090e17ec94e8467198e32e4355854707a22bf410c914f228a451c88e9281082e0b0498c8dbf0beb1fd43d744678326288422a83bf2732121c94e85f52a96182c064803104e6182436785fb08922a44a76960715e2119c57d54ed993e119c65b4a918c161824a7645f5832628842a38455076218242fd929d1522331c3558ca30932331465c83d10bea4edcaf28c36952311240c9929d144217ec305860908aa0ec4a7686ad0a8e2a44a7a94ef15fd53d635685470cea53d424c94ef0aea1ab42e78aa0a9eb581c57854f1a6b61742548ccbb0a8e2a42a76c4490a8e32f435694ef160151462c1952ea4631e1491853e78a82328a55ed35b0b99119e24c86ad0aee184433e865308ce20444278817157a1b829e6ca8b150e289a410c7ff0f3d17e62ba82150b21119e2bb84990d5a1f9440788211bf2119c2fc53cb82ce096494b52e98cee37fa91cc6110cfa1b7a8d3c499276d38c6b038af69c530bdc41092e89a7315646454d358426493a5d8d53327312af61ab82f506812a46a8295eb09fa30ca546c03104e5119e12c8466950f0864ad54a2183262056adc939888cf059c17a9296843705fc1bc83448327112423385fb0d8e1b3430586092b7a064c10d943b05122a4c51088151432298c5328a2f14d208642ba93ca94432b8c6398c79169a31fc10c86852799205640a95f518e92056356943b2b76152cad1860f0dde19ccaf48ae1234e2a7210dc19318d6119c30588150326086c53044af891e204c14695df0be1086e10d86ad08ce182c40a81930c1217ec22484af14421ab4ade86090c161b3c2fd844915ce2b942a587f92a0e568caff878904b2183caa585cb0cce08ac54e834105ee1a04ac244af8d5a152c41292c11692511c46c421b8326119c35686090c1617ec224821b095e288610c854b0136209cad1848f2bcd1f0e40887ff25e112be2fd860b0c12086c3568ae70a961fe441695ee843756f42248c7715be19d42a595e88327119c304860b0d9a1b1c2fd8449043650ec1448a93032612bc5438a9128a22a32257d565199e1f0c587419388ce182c10d8a930d9a1b1c14481931442182422484af2c0e2a22257d5010892581c2574a938d9a53c4714848729e912bea1d86090d9e1b342fd8a93095d2886a1d860b089228845128b0d0a8e53c412c95409443540455e943b0c1617ec224854707a2541c43b82591a6a288255ec6090c161b3c3668a1f152705e40de81112afe4f9a44ace310c161b3c04986f529be121c31194e701950a2635b86892a1e413c3778451289e0ef429b833b0cd5064e2a481870d5a119c10d86092a02182c36786cd0bf6112442188250e964b04144811b0a9250ec91c95072b46096430794ed29be1bbc0b3836d0d12064c55e88d903ae266210dc4670c12182c2fd8449102a086c44a8a93150e288c35582190a8e556a44ac6090c1617ec44a47c38a921f0a44accb9112a046c2a495dc912b046c2a495da84371124356821b0a8e53bc44a4a53a812130244ac4670c12182c40a88950a8e17ec69c48958436119c30588152a021b3c36685fb0513026c08d85470d5a55144138895091e059ca76825911d653e4144828b025a08fc7914613892e1bfa10dc4670c1620545299509144e119c2fd832308920f442a386ad2b46209ca83861310021efca60846b08d2086c98d80d51761542652984670bf6046c1e885470d5a5722529c4670c162054b0486ad0c1217ec50f8547104a4b0442187d70236294ca848b06ac131124b0485fb0a8e1ab44138801042a5302b04c6ad0c12182c2fd8b091606151cae756078a8e1ab4a7756058b0e08d240ac6cd102a53c2692c0bf05e618ca55ec11b0d5a2b1c5618a99157a236433d857705ee3492b01c4ef287d580617b86850dfd56763be880f2b3a0c22affcadf2b6a2b82afece5b06194fa69f48634a7fb4ff431a55fb841a1682aafc4972abe2362afcc509259157de27984fd184157b607681e8aba72dc4af18afe9a73421411194471a71569610c942dab4a48da326c6b70c9950a634c882d0ffa1df46bf84b906194f9e9f38b6a9a730c343c286bf025234e2712d409282d377618683090c9218f425f858d0d2d294e08d85492afe4a1a2fac4fd0bbe50b2296c66d2879119e529844908ce50ec7129429154e17d42968a1914ce29945178a630bfe08642bb95e10f02200440985910be2174c3078a6915771a24377452d94a6119c7128aa70bea14b45718b4d2bae31cc10c809b2bc21e042478ddc8a5b389422485ff0a5a2f8455d8b2d04320bdcaf68781060d14b62ff95bd0892574c29695f58a9657d2af6c575102657b2afac6ad2b46209430792c10dde1a245a795e315c914b62ff86ad287611246388c750a9614b2a26c60f2899574e2ff86ad287656ec2a595a30c1e1bd41ab95d324b557ce10c93cb8d0a4f2aaddc5ff0d5a2b7c6388b490a96026c34288430f8257cc23551a78d0a174c6a04aa79932469a2faca5308ce50a4a1d8aa70bea288c5468a392bae2a1c1e882190ae60bdca5385948beb1124a14943b2b7617fca1d85f50d5a2a1454485470a5956ee2ff84af0beb151c2fa44af8d5a2a1451a85470aee1a1417b88250b9e37fc96084af0611) (ReplayFast.packedGroup 6 0x3b82accc54317dd551622a83b1077a15440189577003a566c2779399090e4a7435695450bfe3442aa2c3b1077a154426c811108925514305932d0cea19dc33d8cbd29ee2dfa996c55109b204441a793cd2b3e0964106932d055d55161d884490d7a5514ac2c543193d55be9cc84871c622252ab2c53f0f5e19d49e6552b8aea17f45ff94fb8cea03e2a42d23706894f3635e84d309b213bc08886992b3a20b2996c34f09a613642778111033e1a6494b882d05ea4232940c21b246f096491e514f8a8a2bc45b095f31941344641292c109a613642778111290a37fa544c74927324a0422a802f030e4e640bf83bd003a00c40649577032609cc44a8d910cba4a5c36894fa912b11540189399019209cc01780bf04361b3ca954749912a064c250854d1a2219c4a1e86090c1617ec6c586ad0e92289454482190aea32644128a0d05ee28ea3a4c895032612842a68d110ce250f430585fb0d5a48dc3a48575229e209455482f7042a28328a7c1931a2222542a68671287a17ec3a49237089212ba5bcc825141b4b043ff830b229e16523a4d2370942153429b8671287a18243058167160e026c5bc8a0d032b0bdc08a8749032948de6c58c9895c319fc2ba86110ca60fc42ea8811101216d244acd11246e064c338854d287a18242fd8d8b265a225433a95850cea153425086ad104a4b045708a34912b1534338943d112a18243058d8b151617849e6532d9a2248dc0c9932d0ce21534a1e86090c1617ec250853702ce1ab42248675104e1afc3df874d2aca55bcac2c57501f155bea6f8aa2aacb2094960867515c323645708dfe9607537c581532d8942153429b8671287a2254304860b0bf6059c3568449265a15d422484af155619ec07c44af8d5a209c2ba809b043212ba996d32d1611555e02a83e6a9db1764aab8652a46f152c0c9854d0ce250f444a86090c16362c62f87af0cea28745198219246d1f0e50e8a7d04321f0a9c2c11111b122561b68894a46f0bdc18393850f0220b440094ed0d311f0e2e987c30ca534460c9854d246e34425adc6ad19822d6c6644aa78c122a9aaa2ce512a8a20b434c955b8cea53a2aa2ce510efa203c186952f0ca6084457d552f84222c02a90cdff104a18f4a9054e98cee330a91bc609154e1824acc4d118326362c91b8c991a21443e08895089a23064c6c59237150248dc5fe8193094215346c595452a5e15d42fe910f246e112457f8219013634441e094e909b2079c503812503ae0fa47ad552f997648de88781931b1654bc91b53858a9a12849c2552f8a96153425094f8aa1357f46bf54f998be28744c78a6d043248fc41693858ffa1df46bf914f061948de0c98d8b221e48dc2ff86ad104a1ffc41792c114f64e14a76c4ef29f14e162949505246608649c2943b144d48de8879236a65b210c04d874b0f824cb291bc5ff03261ab44128843258220bc3ff874b0f8253b4a7c84ef246648dca80c219154153e62ff854d0942134c1e085e1286153d610c8b00a9db12842a6853702ce1124a6f8af89a4b032469254df81364cb62358195229f0f0408884d8a21f182c0c9854d2b3132662a58a8098ef0d7c17b9237105a20ac41b877d0f0e1e84638d5e12b964aba62fc54b14f52b8608884ef09a91ebe2a58a8287d31534250805700a613620c9c19308aa537c1f484678c1232621f4c3e908ce537c5718607032631842a186af18e608649458b4c8a2b0b8c92d44678f5e0fa40c9939908aa121c018801d28a2453c9fb8227253a4e6422a83b1090e0efcaa580c9006208dc05f801d2a764fdc139834b28a217fc82786ad089231dc5708c5f0aee19f43298467265a20441ab834105ea1452570cae1221e31c42f18c16a21f1ab4ae74c5f8a86317a28ac8170a2a316a63bcc7715ce2d4460e8c7d07960864118910e95c31ab4a7695cf18e22a1c570532d8c22194c9969376a9db31dc5438ae6a8a3182431647af8326453c70487aea23b51441394e098c124e6422a84871c123262632c65d0b9917e62fe85f898bb084414347afa29e44741f48193253a11249cc84550192121c018802f003a0efc9fb82730f5e318c6418c750a86568c308954d18f51ebe5a3867b05ee121c9fb80bf272603241a584492b721b3462e94f10cba0d0494b835702fe31943be830902221ebc0df4c658f120c4411585ca98bb4fdc2ff86ad18ba3194a6dc543288720949608dbf84220c1a632cadf15ce36fc5704c5d98ba31946df8c5ea7ef182c704524d992e496a382c7050d2d453e0c99399019202fc243862d1d3e18ca6dfc6750bfa174ca6d865294430d7c68b48158bfa4934a1844678ca64cb491c43e983260fa4304881487d3119c0c9914f08ce50ec51081932732364432e86732886575c22a8031019209cc22493f70d9e4a5c0b38dbf198a4f9c1f485d3197d0fa634b882d0fca1fe46fc863f15ea08641f44dbfa7ce32a43578dbea7ef119c88e81932732510c5f44803a7ee200aa6fc19328874e64940c4871c63182c3164a219c621824510514fa09e4e6288ec19306da510c37a4a8d86960db437a94df090e188c54684569c63119c0c98449273211540648d91209e00c432e8673144217ec367860b04e64a5c0b385470d5a36fc71895bf09e6581c5744e318a8e1ab4ab78e309b7f36fcabf8cba9b7f210c3fc87eb105a)) (q (ReplayFast.packedGroup 6 0x58dc6598c6d168e31bc6098c5b18d658bc225867b1bfe210ca8e87c129e3109ca78483fac4620fc54485a500361b345d65641ac3632949238cc4975b06e45d681bcac7f1264923563d803600c41f2563b8d5e1ab465156398c42159a624c3c9189158de2a18c5aac6b37fc31d93b6ac67588c41f85a099671ab4659562d8a8e30ec653962d09fa2e0aadcce0f0f0a56e4183553b8bfe54eab18c5ff0c0e2bf2b15c5db2c5558be2ff8c6aac5b0f2461d562b8bca305a630c6af0d5a3182b14c67b0cee2d2ab13c583044140b6add8b711982586c8168cc4ac4b0bdc33d8310ac47199c2c18a88ac431504652561f825657bab0ec2e30701586e6529619893231b2b0bcca518da150425f5615968e13f459f5613892e4edab08c08f003e57a2b07d5cf06815836b0695f72c1558366298c6d09ee304ab05cc3909e23242b04c68906da565caf2d5e525a9581e9cc95ff890a121c55d55f58a1e134aaf9c4850ad957be1a7851aabd74e4c0df55e986860d1404895ceabcf023c0488344abcb12342b355dd817207ac6cb55dbabb613ec2818c20abb7275427b89ecab9f0c041818032ab93023c04681bca58b0d3c9628345017a53fc0f581baab6f0d141a180910cba56daadfc44b13e5146e0dc851b037956ee35786ad1961383e41b8e0eab73190c31e8dfeab6f0db4962834505aa1bc2adac6790cf62d52acfc0c90acd25361a0894d0cd54cc608f933103b9565e1b686f2ab2720f43f19246ab0f328c5b786af0a864d4aabbc3b108a155be33786b70602160c3354b118bfe181c588530d8aee18449869376aa9317fc3038b0eaa8b1544952c34f0cde1adc952553f83c20e72a9dc60715e94f3624a8649279954ae3048d04aa43196c26292c8a47317649f1951d1056490428bc517247154062e685c929f3122c94454f1885a11a2a6fc6ab0ca6204c2a18826a86704447e653cdab0e1362996c54316c1487e93d8220a34f126cacb507baa921dc2659c6ab0d5e32ca827cb8119970844af04b838d5e469a5bcc57f0b452c0e3be87dc95c30ec422a4a8d8fbe1f9a545c6750cf62e0a543d5210c6e190c7e64a85a7c62436927882d0c8e243244ac63d294d0efe30188428327064c9cc84871c620efa3e1d07b0d351d362a1928b16dd0efe10d819308aa119c1ded5d719462bf465c8b6f0d5e08642a1928a8327064c2a684a10a6e059c6c5821b0ce20a2453f8afd16de28142a5874c8513182c70d421b85124e6410d86cd2b71086e144819304364e6422a83bd0762134c282848728a219c43e1860b0bf60efc94e954b209e11245458895150a56d457d8c350bc62a1a542c543194232145708c28912b15d43568a8511292a2e65e8c33191632dc90f8c9e912b559458084af84322de2144c21b032619c42a68289032615346c5821b094214dcac986712b7a114406484870f8622542fd84ae912b552c2e5858726b512be0c984a10a9a14dc10d95bd1b16564c228848728a2225433887c30c161124257474d81360652257c4a10a9a14dc0b38d8b0e9a15d4250854d1b161ab45458a8d0a9612bcad1861115f52a365368a7d15c22952545c7af160208644128a0d150b0bdc5b948958a0a49d422287bf9ab218ca3a6c6ad18be209c35f87bf10261d3444a865316062a1244aca8b29be2c223e1d43d1c362fa23bfc11503ae1dfa3a4c2cb0c5d086e3a493990436364432e943b0f8617440c986710d6e22542a8834f0da617ec30586090d5a209496095d31975225622a93990ba20ec41df802f090e11240bf88950c160d1c3188259051e16942ff8a8c912b00c46cf8a8884371d2422a83b1003a00c49cc80bf2aee4a740c9821b0aa22254acd4a8daa0e48f42bb8cca8ba3150c652421b8e924e6424385d127ee0d3422a802f01921f0c2248d1104360964adb87492732121c2e893f708aa00bc064834d0436182c1d883bf15192d6e96094328ba31d240c985d108aa0ec42a880312aee0074acd9399017e4a7444ad53b0a1d17463a487c308aa00bc9cc817f1a2200c41df8487253a112444a834b0ba22d6a940c219251549360738630a29f15646484d11994a15145404a8d8b4a0a3c31845d1951219742e894f111d60b5c1a24a89a52e0d0c16982728f871d240c98a892732121c9fb8a8d08aa00c49cc848707620ef400e8e092aee1f0c2a8959b09b213bc08893f70bfe344435695209a233444ab286752b3e1a6410c882d0efa0c2417b8aa09a2332f433a8b6b05ee3f323e1ce092732121c9fb84550062032413983b1077e0ef4017834b253a11240bf929705ea1974a7887c3090e3444366862c9a2317fc35684d918ef044496d47c38bfe317c3d78575229e1f0a544c7492aee064c544939908aa00c400e83bd076231dc6c884870dea0d5c33986b7089249342a8834f2b3654fc27785fb0c161ab468895991bfd344626c81110d5a344434c959f279a20b441b877d0f420c241c082f704fa2a82926ca4f090e1ab4adc85fb0d9a182c30494f9249931de3a4845507620ef400e803127320324544957703261124aa292810aa2566c277952b0aa2136408885fd0d5a344463b860b265a19d4ab24c77aaca19d4acf8c772a0155962a18ca6a50315d42fe858b005e1ab4ab28d110da24a02ab2c53f2aca53e412c834d043555163a481932a8a55baaced179048a) (q (ReplayFast.packedGroup 6 0x2c0e30086ad0a821d3641292c1199513ae1848b0309d5184e3098afd0c0a08643a68b6f05ee20fcb1d8ca30a864ffa41fc34f02f220fa3a6c61315fa0864671963b0c0a1d346514ce38c262bf410c896102f2153c6478b6f05ee5784343877b0f0e338c250853b258a28141ab92d899c7563437b46138c2615d42fe86ad2502582467195b12cbe2ba45aa82190d020bdc2a1844b104a1c2ca77849518a61544506565f8936156492b5659843252ae17b94aaab6315d42fe86ad15e232145b082190cfe0bdcad8965918c20c1c3c0877b10021bfc6bf84950782597c28284d2ab6314fc2a895b10e1512e62ba86ad092e1bfc3fd877b1afe12e4185565985ee209438596592b63125c62d4ce3994e338c58053cb8bfa1ab46538c932aca126c41e844b0fc64f2a940c7c10c2615d42fe86ad2b62598c9408af115d22a842a19664a50317f430987c12cc60d3c10c92810a861ab441e928b0fc62d54986c44b234d4a062fe82190d5a2d8494095e118c259843c0877b25e626fc40992410cba4c34650566586be1b8ab31cca72cc62c02ad8d5992b614f2e29293cb2a0d598e2ba86ad19c72dcc6718c92ab632ffc5f78beb166219fcad85281a5022d82b30d32d043257843c088011afe150cb2fc3cb1851338e10c82f709361a1c67195e0abcb5794a87565dacaa2092b2dc509287d56ee34382f719c54eee27792c8a4bb024c9dd461382f20d3c309883f8afa4972309c61309421f0448e46138dee15d4356854f02f20d3c41f82f5060656ecaf795b7068a04440ea835706121dec3be879d07062f7c5988beb0d0e184aac0c2f72b01596617b96552caf1254506565585ee1a1c40b525d869e05e42a7891d0cd2128492e8a88aca7059c0dc565186062a22ab0c82525b61f4cab0564f829a4252b26c3c10b292b0e3088ac2ac9715d42f95649842a591237bc6f712394e3e35b938f151124762a78179123a4282548c6ad1521591e3ba88048def128437b5645abc2396c43a5641a94e21d2654c6af0d5a32a2b1bc0e9037d56ee18083392b7558ce11885b6ac5f4b54246950e907f0d3c41f8a88ac5b2a342755623a8c6115ab0fc5d525e156361a781790a9e1bdc92e90a10a762a242b2830308a2563428d55d78bfe575ab0bc635064e110aa60cd9b04d149fe356927f298156ee96a82d504e5497600d802d24b9502608c9408ab6f06e40dd804d0255561e08c9516aaa30b64a3555458b3e015c110494d8d6e2532831c49720c513fe27f8c2109ea2752549c54f02f22a4c29c52438d32490c370553b8c1e155455d54ed890a4e6291cd23929d94c7e39687a8a60b1f8c29144ff89e213fc4f652a58a121a9a92ec12b1759413e3248dbe8def05e42a7834f0ded40b65d68051037938962aa85f10c1e2aea709d4270b3d248602b930507c92476af9853a907f006c016961e893f00b401884aa8227044c1a7849f107e15f40bc9608920f0464712483f893e044c3e0c3171f051bde33484a91512006cb0f449f869e127c08996310f82331c35686f68f8358c424f8113069e1aac37bd6230d6e1824a9596330b4214fc17a820d27fd127eaa2816702f258ecb188c61093e1bdc0b387c116c20bdc96d811913f11f0642187eb2c7d1bde63088430fd61bda24fd63b093d1bde62d92470936314a24fc8430fd631ac6518cc70932127a1e9c0bf0ad9044e1e981128afb0db4adb44df8d561ab466b43d38a9e4a921e3c48508a10476310862c82270f4c652954518c256ec2be8113198a1264aa488252582210c3f581870646259c4b18aff24ae2dc4af082f7042e083c96d8c9109be004a089c57d0932551463095bb2a92210c3eb8b83097a0444089811d0f820f0424c95492a8a3184add88252582210c3f581870646259c4b18aff2c820f1c92b8167039a1bdc0b682f5060e40b43a047c1aa8a3184add9549104a4b048278b0e8afb551463643d387a65514630953b2c76551462d87a519090f4e483857d07a51bde1a7883e8afb1bdcb1886af2a8a31843d295b515d21abc3d288430fd612649238087104a4b0441e8787030e0c8c6d4931f16aa0bdc385830725b60c542be821700be004a3d2c6791c251bdeb1895672b0d15ee30490ea893f5544291449d8d5e209496095e100820bdc42187eb0b9e15f400943d3aa8a590c3578c610816061c2c583231242247456e8c6b0896210c41287c10fd64b045a382f70cf60c241838217041e004c322849d093e48f437b82810f4a0f4c23540138d5e495c40b9247039a15ec07a801298c3151cb1b49078646061caa2925d120e3182816c20f0df9241eb188547120e586c6528cc5205a242e92b85552875241eb1d85472c621afc3c288430fd6591427e95692c2a30a456789071216112c17b867b093237e496d830724ae1c2c07a811d041e07342bd801298c3551463054f18782537e30485a698c3590cb1b8c6118da2d1c6098c5b18d619ec2258dff10861fe43e0882d29e21a5a92ed5452c5e061cb18854719660c8c42187c10fae1fac92e8b71187233244b389632c363294662964105ee0f2434092570e16112c2359617039a15f42bd803d0226004e0b69359002549762a38cb30d7e1e14b16964509fa55a4b0a8c2908960bdca6f8307186a182492e56458a8e210c3eb9353167e2d841e4850cac87181c2ff8ae2ac5f) (ReplayFast.packedGroup 6 0xd6c46852d98202040c335431b8cea0c6a68bcd1722c60924765525da5fa06d2927c54f0a6945069e9835b25b944e617c82f7163d446e0f581b4a193176c4ac50a192ca22eca0a8958a0cf08c46604e4f8a861b8a6c5c4a90a6d345e12382511d6132e6a928e4e93930d540d380cb059e0ab21b5c36b0195271e4e384f3138e14044e44c81891211125eed56718d5271e5ee84fb138d255eb05895698ef13f428189dc98af19ec9e24ae995d213cc280899e95d32b6c27d899c950b2a1427e84f315952a1656d84f715912836ab48c1909ee315a4abcc5913ce13e460d4951888a56cc93448918742224248ec27305aa0b24319490b817a0de243ad11b228217b489c483f8aea17c23b6c48724b919fe35586ad1901184e1af83808bbf0db41ce862b0de112e632e84b3862e1a82257c0170256572224ed4070a190ef63c2957a86e34c1441e431b8cfe1a045ae4301a2d21b8212dc49b107d044e1b886230de103e608980f912a6004c29f825b09de0c6c2a18c9f094205e46c592750a760c04091959a84b703e408980130a86327c1de8669002614fc08980f90c2632ec5b5867b05ea3f34088817904b657ba1dec11301f2004c18d8d8b2b090c6e07c81130026085e2a38c6680270c6c27780f9022632e43568af90c02184c65d80130cd20bd496d81112afe319c107c55109a903ee50084fb1915004e07c8113077a362c64f8cb915f2184c65d832316d61ab430086bf0f0a20f43f188250aa225544a881870cf60bdc07d92db060e1254107821700250ef618d80f90226184c65d83a7aafe319a18dc0f9022632e43568af90c02184c65d94eb191503ee17b83bd26a503e630980f90cd20bd4180830301f6331457e8b6f04320c1c3c288370966154433d896112ba50b434b84ef0bbe135426983a7186d03ee07c830306020bd433493c70aa203ec18d84ef09aa134c0888123078221d444c889d134200cc28183d5159d0c6e07d93c70aa215d435680f905ea19a418d849d15422bc468b849b15d112762ba85fd0d5a0864257942d26590c6e485831b01f64f1c2ba85fd0d5a03e417a866902260c8c3b684b915422bc424e8ae889731544833932d095d0c6e07d93c70aa203e417a866902f2428429d85652b6a50cc18d40fb8c2603e433493c70aa217f457f82f50aea1ab425785d101f219a448e86130aea1ab407d84b9194903ee3098aff16e24f1c1a781790afa324434380fa92174b6407c48758432571c6bf43bd89de31dc26a43a782460f54019425b869e05e44ab40fb81f219a42a885fd05ea15d410c8a0d10220c0c180861302260c8c0bc853b089205146fd85f104b603ea18dc55129f903ee2a885fd0aea2834408926f0d5a061c18387810ef6200437f88751afe0e9c1e084d909a6048c287831b044e102c864907f01f601749a3874126f61bf498c803b226e10f475040f981f212cc6c581130779225e35685432b25225644a859081f317f4542857529f62a142fe857512162ba433c80f8893b225c0c3849c92172a142ba86ad0966362c1a793372796086454285750bfa1ab425985512b6a493c9e285d316aa2db424d890aa7cf155492b5337896615446428679278a2d8295cc585266d2a1630984b31b1632942ba86ad0973324424d84b889674f1c57e82190c0a4ae42598cc70cea178454253c7a57256d42ba85fd01f134d62ba85fd1a69212e33a884a926f24dc2c853c584321814a55849520cf086433d82f7060e1e043c28801106e16548338698a777529c6bf538f8ffe4b0418683070222191cb2684d89b1705e41a783430ce212846c5891d0dd64e3a69ac5e11a694ae6309811319764ae42a3861315fe086466292c524fe4ae296cc66912394b1630285fd161d4ae63098c6c89674ae4259811318ce2be465c86010d5a322c3d2c5470f494ae62598613022632ea714c2192b7124de4008936896738a41a784b30afa05e4b1d92b92b6a4b146478b55190a17f42ba82f70a824f12962c4b3069e15f40bc8e29257258ec2798497258a2dbc5b085fd0a821e92962d63b1a2e15d457e93e70c0a4d4a95cd63b0c26044c6628c912c3658845b895d70aea5972714c34f096615f40bc963b0c2631ac6368add18a6316c5a385752b6a126cb2c4d178cf638a225ccb712b76574a259c6131a2e12e496286ad0bfa12cc95c52c595fa323c5b7821909e650b2259c6bb2b6a15d4259821915d22a8427984971c5112cea1484b3096a542295cc8250f4a4b0457495e316a912e63098cc515fe324410c8b71092e15d42fe86ad05ee1a1c25c85ce9a2f31ac6368bdf15ba314c9408575043219e492785d318d21e2c30d8357168e325c68b52818c0a17f45714ce38d5a4a2a5c8c50109e627b241fc687107d2c0ea0384be907f04ec41f4a938c464afca9f80ca907f58b429146f797221fea309c1130c2632e457c86ad0c021bdc5b582f7107e536c64f49578afa247237bc61302262be465c860112aa25440c3832316d61bdc64f8c8b093b1ab42a182f725b6126c343849c8def184c0898b6b1526319c2a8895702f21bdc2508d8b191614ec2b28687258a53f450082f706ae044409d93c69527184c0898af919722a4c5818c9e9527044c3098cb90d5a2be43008547107a1f6c336834f0d6e153c37b86890da62a4c2aa8c8b092e1a1c50093bb2571)))) (q (q (ReplayFast.packedGroup 6 0x6ac3048be92aed1b8612c8d2a8cfb023c04892968b6f4ffc55c8ac7161a2c3c1ad867d0aee1844370884f10a2214c3be88090f424f4cae585b68dbf2f148a08cc4893b1e7c26f80f90356552488f86bf0eea12746068b1319ae0b8c62e449d8f3e137c0d59549223e209496087f9109e359407c860911ee0ecc5f385a7041a1274927855528661b7a5f3c1ab0f3e137c1e09549223e03e4b2f882525822f9cabd93b6a23f151c6364aa79ee244ac13f911e91ef06ac55348d1a48618ca448c8f7074223444484f958a8e31ba7c5c0932ce91e7e3cf92b29eeb3dd48d18f95050244ba7bacf7504fa0a147c54f759eea09fc89152cd979e4b34a4a52ff86b60cba94fd3c100ed492ea9793d29587012403e482f81720304179479f835611ec16e8013009e18246b291a90e32492c1d98d9f1586075494f83850f3e20bca748698a53f4f647114ac381f206ec0df80ff02224bf49278555253e2b0c2f28c3a95872b0c965c2110f854a7e711867510aa20ac92094eb25c1492e0d58d6501f22ffc711882d0efa56ccb1695ef27a5362e0bb8d8aa353119c228447b819211ea6b2c6091ac9004e00992b29acb394449090ea8027004c0d5860927d24b2a66ac04b00f92a16921862e90c3144403283a12c1a21823b6c5db18691c9648988f712220e84423835f115d004e3928013009e15442a78de519a91c962a88013009e59ba38cd2431ac915ae30485a088f702fc17941ab86a60df402786090cde06ac2a8943d0da61ad438c827b05da59a49a482ad043e087403b93e504f2512cac8807d08924a74a99937905661dcc97e873d0db61fcc2b5847f1ae24ec423d93628e3319bc30483530aa21b4c35a871903c21c949e080772a66119c22b47258d6a1824174934300ee1db431647198cde0d4c94f86d283570d4c02786090cde1c940d5943d0da61ad438c82ed26920ab403b95912b151c668d4851124960d943b3873d0e322a1413f873503f609da925c7ab2cb146a61a981bb037e4bfc41441ab83560c9630495cc8357182431a96672cc61c941b2819d0356153c29f8187072e0e3c6598325150a255cafb924b174d0c966f2936f0a220c9286ac66703fa5512192cda7028a3b8c86a917b235240fc8e6909b029a0c92b33c6092b9a004ab31c72506a6013c30496672cf20bb410e96630559492e10682dd141a590c12e924aacf31c946f2934f0e4a3794b33854f009e49726f2c02d1bc9599eb33801290c3395443040138a7e004a83ac0570b3d1c961a9804f0c1219bcb349075287a1b4c94f81e10a2201fc3b387190e4a2a1414282810e7a1cd41748274a53f4a7c0dd5675876200ca83ad07503c214fc304804f06a659a48759675278a255c5428a0d0c025474b3bd5f72c5559d6b3a807f0a2247cc89e824f1dc559d63049673872e18d2b38cb9b09fa2e9a83ac04f20ea59be2a786090b42169c2c092a907ca015492e50758a7e182402783532cd2004a72ad075200639540a88fd4acdb08c4634566b81e60502b34c2ed056141d674b8e7102ae41d274bc14b029a3a5ab33c31d026d59961f285810b41598e1ce966185a609e2b2fc21115fd5976b189504acb358343b352d785f24b5a594c77d0fa24f4c5d58bbd16522e9224ecc6d187232945e283c9093a4f4a97fc02d25fd5936a2e8076abeb1544afa55d3a46a57d296ec4a12be92bd68a78ca491232244b0e88f6921f18444874af395ea184457952cda7c620dc3d0838104fa4b328dcc2d7046d013e96e91b90c12574c02782210b06167ab1dc2db0c5158b65c785d9170d335e66b8b1297cf2f9c57252458d024912b10c4e71c5d582e5eb8359170956cead995ef84222afa1c1c35b07054b768dc860925ba169aae9d1b929bd4a0e2a784a902ee4a0cae3c3c70a754a0e2a7924f0a6e11440bb9282ab77578459b9244ab672ff49f195b1905a1df49e98b8aa5bb0a7431a4be797ce2ea463f914184ba45025c9d2dd1725566e1ad8b16ab2717942ed8b9ea91f00dc03a4e078422381a765cecb1d42523c8865433a7a650caac6c4a1249d56161088252a9f708449e94109821219aaa77c0bd06ed4c0e65c94ef29f5335e66b825d17ad46e602891b926064acaab4c41708623b72a0ac35b0e094ffe56b85dd16194c2eaad8dfe95872c049858ac329de2c3c3088b0c95872b0c562530ba6162bfa921c0bd017e18a2542ca8512ad3b2ea0a8ecaa3734ffc14e92b2a30b18a43194eeda3723bb41229184a2db39d42738f04a12f425c27391c29dab3b548b682511d7d3b5612382491da9301616c8236979f19d492146e58ada123431946df8dbe1b9433e8bcf06b6301242ac67510a92e4e5c9836316714ffe02893feaacf0c84a92d17b227a0904771550b8bb6243aa7dcbfb0c222fe2a77d30b1f9653ae1ad9494a9b7112c6535495aa162f0aa19cbd30c222f3aa14c4bb0a1a125c6425415849608fc75853ff86aa182433785a10cbe1604a4a53cb862e1a9a919cee7236e09148bf4cd5a5fa4d3c0da4caf8aa248d4019812109a9313e6578c4f0bba3352657d62b246614342ed8caea4671f643eb8785106a48ca9e2ccc9278a31ba9e3cbfd17be13f45ec53c589fa30ea4e2c3591389316e629855918b54d4e4fc93378ab227b2765d163291e3b2a996c30507694c1602a812aa5bb0d7c1ad8b2691a3) (q (ReplayFast.packedGroup 6 0x31e17c832e8177104c905406d8aa24ada034c3db053d01962a484c080b305340a58e9a804b1df435882f90dfe1fe429f93cc802b22ec012896507422424498806d00d2019c0328869027600544df92f32936016426e908a802b24c445d88690276019c03280630042005448f812b02323f647e482491c810166012896500ce0194345949b21121a74847402580b2256433b90c92ab201644ac892f01760054011880f10ae009430582ed06a24fdc307895d0aee17fc2f985f104b2112c15482ad127e373c151854f26a1009642b87fd00b243244ac892f018e02ec0338025002a2264a6a89530cde18249c9949b1f02026c43f83530da6153c49f8457232a112c4ae485780b21a44033831921410d9e09d909280b30e8402c89090bc2444c7218953123e25b42bf829f10ca24c41e08e230a8e031641687d12555016642b80c500d2019c032806300b2008c2e58e430c1e25b44ae93e31972211c416835703a6203c45d88ad06be0d9c47088fd069641bc32e8341126209cc2ae916d04f60bb49b29096a0df019c03485cb0c1e1734a44866712a60d0412c906ea22717844a9909b8c1241de1ed942a9077052c41d483f8bfa20fa837c5fd2c953a3e3598e789c5f17f4a184dd181a237426c5c54f1b15243e306890e8f3f1aac3cf48f78d5623da70cc54d25c504ce02e81329b9b01749b34d8d86a64be26b2c1c51b99252612094a29077070cb35403b884a00ec03a400782a2001c20c92851076003c00289489a4b021c7174cd780924b9263dd41705f25022631c0552552049a62ec5852511313e34486ef05b6543a624c04700f5189e34686270de13036304906897d3188470c4be78c42032a5e1c2cf26e92ef61b780ca97074ff43164b1ba07e3b8c0a6909a85d702841754b13811e024c29d4af3a45a486420f8f14957f023c04680b92235272630f86329227196c32e810e92230d3c06083792c2122be071939290c316041ec859e90ab59942d346df8a822e0a288d34300ed08769a5870e83570d6c4d3404f8a8e304a009c8610026182436f90eb043a08342888e5107c20f642a883550356013caee8855099e32bc48883a1222650b4457485586aa06fc0f582ef0c66215415647258942129497e46df83561c94009804f06aa218448986df043a06ac28895dd043e1544ae9495788aa01da489c1ab0a220c6466a81830aa219bc30492590025243e2c1821d0b411c9648989110742542c39248618a22154458d4209841209e242ac61f04f1144600986090a2243ac10e821f0afe39441aa81ab009e19bc190807d03061b4c1aa92a9260a0f941d780250056153c430885515e63812430c025005618d41aa82ef051e369c2e685cb0cba18744e491d48a2306ac190801306aa013c304866f0a222184487821f00fa52ca430c51116351b960df81bb01fe4d3a288c1ab0642004c1aa804f0c1214fc2a7851110c22c4c106821f043a01f442a82dd274e2ef44ab8abf0cea1b94b3b94152ce12c4e1aa890e95e751cc92e48618c1218d40098bc3043e01f410e8af306aa06acaee86090b3e199c2c091d51626068c0ce88609787537c579c0130a2206ac190804f0c122bcc10f807d0c6a4e9cb068bbda2f63b8c12491f295e74aa4982854f0a2214fc1908355055e0ac412c823d05de01fc5de8af312ae281c5e18119207d2bce11e8af31a6606d25dec511278a559a579c511067a54945de8af3278d2f56b058c0c977b2ef48994bc398f6318c63f844b2a812ef68b88bb584823b62594d39900ed243e304890e9637004c30495ac921f16dc3c9c5830ad51c961d08725121e1e4a589d5cf006605d48ea4b0f806605d4af44af386be585255fd3c5165220b434c869b0cee313c624962a90ab0ab4a8982788dcb4f1cad88e228dbf182415782b10b4a0b9c2c182788b6f0abc15882e704f1004e2db8e51161e1824875820d002606ac42a86e501f232ccaed954917fa2afc36f8af2961f35942db485186b64b7c9e9446388c617da143c25d050d16de07c85b7199230ec66188510bca19dc9ca45b781f206ac2db95db00252c368378e8f20ee3932579cab916362bda55fcc0d16262f5c66b82e304223634a7d489184ba53eca2485f28eeb0be497f449d92421682009c775093a004c3048abf19922c445808891094213642cf85a70246589a55fc775035612745808cc91622224442a86e491ef1ac43568bd49123559410895b890a71ac45584851a4962f1a3cfc6af0d622ef23bac49d035618243ba8e5121d6083442a879f0dcb5634372847b0ad91e7e07c879f17fa1b7c57f479f81f21aac7118675105a1df43cf93d30c0e37fc2a18bb48f3f388c416877d27a62aca3bac0f9035616dc3ba80f9093a06ac009860925ba388c416877d10a21e7c47b95930b4e08349e9479fab321e7a428c853157d1dd607c81ab0eea16de2db885117f92156abb84871a492146b2f86de8eeb12741f083d901f206ac00986091c4620ac41b92410f4222443ba885111aa1284ac6853b0aaa05dc42a92ef0066160ca758e23105a1df407c93032c5a57ec9e948519c4620dc3d0882d0f1e1df407c885110a623dcac9835b07024f4c13e8d2a91ef388c416877d11ee0d6c96693d291ef58c45e18bb5178248e45cd485395660d6c5e78af30a865972428d599157e1e7e30395048eeb) (ReplayFast.packedGroup 6 0x4ce04c93c70182024404781330cce4a42099c0c100522af204cd3c70b523bf4049808d010602440479401026602646ed825f1c5a398c7398e6d057e11f41d48e6f00c203540fb4261a6f60fda12fd401026616a404680270122023c12f8e3d1d0a3b2419482bf04c21ea49c5934b26364d1c7548187031a504472b426181263c2c1d484770056005c1fb840b08220f9c77c425f89ce24d2099c5a9012602340418091011e38e47748e7f1d8a026473480971dd50266061856c812f072407b83a908ee139c28e8dd508f209943d487ad26964a14a34816f0282097c1308097013204ca9f8d40527cb024404793cca7b30244047834d06894f361a58344a78f186c06080292a993bf6060802926b63adc00b8efc9e0f3c1c2d78eb69dfb090c1128ea29d8f024476380931dfa3c1c2f6897d2aa625da9e2c031005e0c129e0c60b1a09449e2ff86ad0936112cb2a88110be136ce2a883531d1d33ee35685ff0a961fe2679c5fd2c9120567178815100a18f4a9446398bc218e2527ca4f0a8a2fba677c34d19de09b4b074cef806605ecaf44ca38a86328a674c2af19cb039c9a8430186b60c041c14ce18c0a0a34b23859499b303a42b04c759356046c4c34c5586da50124f3c5330acd1dde33d93952bc11c7610a821115f11b263238306822f19bc338821518cd034e4f68c5501a614043388c5281a7056c0ac811113ce046408b93c101a61b243658ce5037d034e1be86710cda19bc63a82150d9636cc67b8ce9071a0e5c67d80d303364fc4670912719dd034e67982b90cde19c43368c75042a33a4111827b030e3364069809d0eee1c726d9c3651b654f0633683211b2634b467b49e78232279a672c3ad19c94efe2c28a029817302c2944a5f822a297a85dc57321754ec606d803a952317f454853799502046c63649e78cda19c44f3811514d14d9e2808a0298b32f0c3164c55a6ce19b43388c5518b14d9e337866d26ca04644fa53658bc2322a9b1c61f0c5d315633786710bc23152589cb130acd4d0e9a98a08a68308549fa53318d0a58ca996c90d29a618ba69dcd3b2b0942f619f8dc3129934d62a492da9a0f19c41aa8d9c9343006c6834585981a280469a86650b0a281c85e83c1135e41a4366860b13420f444ef84d309de569285ec585140e28146068a010bc238bc40088330d2e19ec4d745859a6a161432886650c361e2ca1d868d0d6642f49818d2f0b954c0e16b946aa17b41a430589a1287e13bc5028c0d14021a3497989df13da151c1e892ab0faa20041098d7e9a6b1e2ca1d85550c363034500868d1a6a281ca1f954b0b9213bc1f7848913da26bc343930325124bcc4ef854707a242f2981c2d700624d6a69aca0522de26846068a0113da19e469a516f8c1641a231cc2150c71446630685a0978712345e141ad8cde06b43068db4a18744648618eaaa233446412282412261446688c824b22dd4bfe02d805d00c239aa97cc6cd0d9e06ea011c0310052008c00d834f2c1d4b1e33886b50a9a1b4a908c0f303864cc28e3c6cd0da20ab24acc55112b122be02288ae8def085455a45418a8212642ba83d10b1e112c37b51b780aa134a85ed2ab092e4b1a7a5c36305fe0cb242fc49b10bd3d1e7a390bd1e95465e07f81030a6d46362a884d89e8f063c7a54c07831e06247a34b8fa38e16c48b84b35980e2e3c1b18b34a2d30b5413c512784b2059c194834517514306860913f236e08fc8bf50c1a18209341219162a183449c123910ca0072ef43794ffd8796163a7fdd16928453d967b2918d0b5a465a7b2c5b10b5e48427a7cf4f031a06247b24f4f9e9e063c8604fdd9fba3cba7b0cf611e453fbe00e807a9fd33cd47f7818b20053f9e7f3818b1ff53f767fe818b1fd13d867ee818b1fe53d2e7b081891e9542f60c690bca5df08541088aa2a43f012490f497592ea086445452e3910e228414088729107220c06552e1848a3e0296fc03900e9425696f815d02a2425296fd2e11cc922b696f815d11594b860a98ed2a5bf3a9c0a98e5ea5bb00d404e52cd81ee05ba92ec353037549669cd8270a2cf12148b3524b89ee19e42f2869525d636fa82cc5132495414682c841920a1492e242946e9fb305447ec52398a2605fa916c433083a42aa80cc2c3057e406290cc2b9268141960e290648e234cfc38851a3806a01d28cac0731cb1448e00c9122865f0bfc197422780ae00cc1ec82269e9302240438f48a257166c1135123805e0f9a88dc031005e4cb2889c14b1e514326024822504424286306859ea12f037c0ee508da99a0512845ca33046229f2100c20105a24d6a837c0470255390e24183b704d1373e5ff8a8303ae2822680c3b1078d06de30581b69973340c1ce490d85b208ea44ac119211918e6486863911292436486869692db186c2e3422780ae089a4b2cb372bc125769df92e091771ad445d47ef8abe05bc9a587ee92b348d426949538da21352062c4f3018a388a49fc6812b7524c62d985af23c924be3018cce923f4bd411c421d806e03d40c480d702de087403a490988fa51e247ec47109c651e237fc1d11a0116f62de86ff062923862a694408b7708c42dd48bb8a9e3412456c1512105226610a93ba90ff1834a1546ff89ca1bfa434d1f323c216c48bd486586b2031a42bc17909830d3c1a143a1851203e2151c11b11b1))) (q (ReplayFast.packedGroup 6 0x22de93488b38cda0c8467b48a7806200749fd48a3801e0fd244ec89d227e45fc1208ee6913b227412482431d412276886824f1d61225e4c9811914c9222e44588971c6e091c71a4897849209447bc488b9f2e4b8471f48899a2e48ca0d5c1ab1351221e86a82229107220c86f82491d11220e12782431d1521ee1ad835f163d11e688384791cb2091481445f5821605f223cc479048e39220fbd0c310f617d40fb487d86be566a43dd0c3049a093c1218eae90f3180ca9148738c061fe2438c419081a3bea42ec0eb01012166075807e8bd3015407e812a895f046cae092da88a717fc44b43498cf652aa1a2c6650cb625b212fc49709e612f20f5c0930122023c1a283490da219a429d4097823634d200fc1eb003e2284046808f11aa025c0da885c803f007c2578017004e061c09281eb04be23544a1844b12c1097e049808d011e114c44190c5031e3d4a00fc01f03d617a442c8d97069e4334046808f036a044412f88e5113a0be430392da90b3216427d887a90870234047855124b917a625788d503d6007c046808f0bd2210c0da887d11161abc2ff95b925d208342bd8888908707ac00f8027002e0444092825f108517a60f5808d011e17a40da825f0222007c421c845150d17a600f85e1110d12be0f5801f011a009c00b808f025606d443184af10b221e42809286895f005c013812b10e207ac046808f036a218c00f88731106228c25789610d5a17a43fc884325b6209441687d705ee4b046ee88b29147023c0f5808d002e009c09581b510c63fa400f86910a1521c6438801f03d6005c013812b011a023c0da886312c2228c42c850110f1228e44188730c121ab42f4884325b620943eb864905ee4b04186820d0b4e0f0425f88b29107024c046808f08a63faa438c1eb011a023c00b8027025606d4431801f10e224ac2ff8a8690e34a1c00f486f822a2a1a257c86f0a02249a180c6af0d6223720f5c0b903d607941808883095e21c4450c5431285220e05c81eb12362112438c0b903d6246c0148017044221c4866801f110608442f08ab111d1220e866857b003e176c1088ab111d921c600f85e10bb622842bd88a290cf02340488d52908b181c45344af895e5082291cffb1ae912be2a7802711aa02e425781ea803f007c4b444af86a612ba04bc8d5004e005c095401f812e030c015801f04d111e612482512035007e061802b012e4a2404b80c3003e02340158027002e0244014808f0a3234343148845137e057c94b95e91bc604ac333838d071606d429188630442168c23c485d8a96151c43c45198d1612ca23cc4790a311fc632e86670b8d18a61a8834b0505026620f8e52812f026404b89688c3322dc7ed40c19eb642dc0c68ff0812f025c30c8316812f007c06180b90182220c049808d0106009c048808f1f0634343508867028a15bc314824922c245f484491771ef6432c8ba91810b5a025a30cd405003e030c05c80c11106005c0488029011e4f941b692910cba1a841c58523044217d61248251049e442a291c08d002e024401482a70fe20892180c91b01f1099624d852284bf0d546cb4133831a3d7204cc09910e204cc42e866f0186030400f80b91106521c2e586190d161a3430785f5119625f447984df060218249f8857b05fe17fc08882f305361b4c29f92da826721c404c8133018202e400b80910052023c179860927e250141c492970442199c2d0413390e20994048808f026650149ec836d068e0e2c12f865d0d4225e2099c0990c1a099406180c1118a12cc34481330c52097c76348c5811a0244465897906321a1411888c505ee4f641a68357055e0c441068964918b03041b98029046e232c48188f312f20d645c748939d323f723f8c08d012218343f846198182024404794870c321a349484871a566026212fc0c1018618a401482371e0e16c412f47f1869a0ab23d4c0c105060dca30cc65d298d17d62e58091011e0d24a658c648603232c4c1868101820234047837b280223cc9f88903060207540da889311191466046808f036a024c80790470b1a4b8c7984479811a4da40468f3308c2412204cc09904cb02e400b926883ef524c74e409981323bf40138017005207dc12f85b1118a21c40a2822504ca04ec1218e5e84bf03040618629018200a411b80931d72024412f41f7818200a411b8093012207dc23c8eb904bf097c76185ad12ed11e636a8093004e02442d88971118a09940a285e310e204ec7318e6d1cee0af423b83a90bda18642fa931884cb16c449c41f783ee16c449c85b1118a024c0468027028a21c409d8e2d1cda117c73741f7804e0304014823703ee051473041f7818200a411b80931d7211dc0468e35011e39ec0488ead0daa0184061808301ee07240fb8ebf0dda3acc15f83290ace144c0b993590a32035475d41f7811e39ec0e480931d720ea423b802b002e139c28e85630fe24dec1fa840b08220f9c75a4133818200a411b802702661a244bc8145127616c42d68e611d86139c3738ebe826719740608029046e02440479291069204cc4648977130223c42d883631d6504cea0080c1005208dc06180910c5204cc0fb825f0b6223144bd836311d9097e75685ed1d8507de76285ed1ddd04ce0608029046e024c7748e6d1d723d9418788c481330304048808f278e0264099865d2521) (q (ReplayFast.packedGroup 6 0x2cc236848909063cdc7988f3303a2022c6cb93a309c23cd415e840508724d8215ec0b309123cdc9d48f1b08da07447998d970072120c798808b00ba1ca43e680bf00320ffc03d8e2b28363ce2059c02f251202cc71582bd1e4614bc4f4c76b1e4d14be0168a43059634d215ec0b3027f374471540b381661cdc3e6856f087610f478f8f331e5a3cd4365852f1e4e290c68b8bb881674ea478d89e91e5604fc05981c314863c7c793856f1c560af41228f22857b0b5c15e413f93d23cac9d48f1b01e200bc0108027027e343c1348e2b02a23c7c79c936b1a2527a69d48f1b01e200bc01081cf027e09a46878e2b02a23c7c7998f3913d2290c689c2491e46170c3194d0f8ade10f46ea8f1e94874ea478d805d007200bc68782cb059a0b247918f2b1e4a073c0448a43066a4dfa3aec75d28bd343e9d48f1b007203c40108027019633dc06680ed1e6638ac78f8151038604fc6e6928500061c4c6fa42bda7523c6c0168d131a1e07440e48f371e3a376408582bd046d34d669a934d1e7533d616580ae94874ecc67a945e8ed7094479c47458e8a07d43b581f3061e290c1718a129afb09146be42e585ca3cca5e8c51308ad1d062df8f388dfb05cc23b85130b8b115c79845bf848e09247938cf71c550cd66cb8f32857b16fc2e2866a816b0c8c13c403980720acc057c02d26b502b620c8bd51c5500e61598021004e00b479182b7057a3c9c79280391c0a09ca01ccf23057a3c94159802d04f20b1479d84871e62122c79783a9091a3cdc0108f33057a3c9415b8f2705863cac05a80af015a03c40178019004e0c8cae7833d066a3c74a34874126f6475479081ef0dfa00e47158bd517a1350e0e38d428c2f0de436a86169adb0b1427385b31ad937d603a84311e7137ce23a82c726fd37c67978df10b5a3ce26f8cf2f074a11c42058b8b87ee4dec3e3884c957b3cb479783a508e20184049840b1b2e12145c58f3b157a3c7c221806301d633dca2a8149059a3c8c7928f2b0b6607141308c64971712141678cf7088514be6cb852f12863cba297c40b0a5e213479b452f876e102c2778d131a1e111c55884751e76513c94e8b8b0a5e3c8446285c124f6432268bc48b059e345c67b4be785b6018c075838b1a2e2f9c1bc4deb81ae057403a4de985660aec67b8f269bbb21647934ddb887a1ee26eac1531e6937461248f389b2f036c06f8d969b474e6c13c40d981ba03646cbcf1f0ade38aa6c9c4e707f135f69348e2a9647121479b45ed9b4e3c822b7cf3906ca2c8c79041438b520b4479282cb1e4e0b6479d805d05664e343fa861701921b5436e856d1e6d002e1688f2501120b2c79382d91e76017415980c901c211d439493ed0f324d2c30a86170bda1b5436e8f311e6e15bc28985331e3a4ccc19481728013002400581429adb08cc3ae94669ab709347934109828a041c0844d538716321a6a1c47327d534d623a8f329a4303ac7938f39048e093479193111e41345e00f8f3899ef018c07580ca99cf071415c87a298cb022415f937e93d311c4237847308ea3cbc7988f371e76024c7218bc313d23c9a601c3b526392f562068f2d0096102c03e4bd187ee2f2e2d88f38977311d479d4b9381d63c9c5c5c24d1e712cd694480bf00f52c8e1268f27157b53147944ab181c2124a543c43b010129962388f3293d3170c494cf230ef3091c79c42e59e7200362388061082e0944123824d1c563c8c790836526223c7c79581c505ca4c64006892885cb1de4532824d1e42094471583651e3e091c79193111e56071407082bb05ca09ec238806126f64dfc04489e894cb0944123824d1c563c8c790836526223c7c1bf8f2a93d323ac7924779882e03842388d6d0ef1274623f944f1e75271679c8243064e3c824dbd61d25f636fa4c2cbe90c6126064c08ef70832481a4c0c40d08263c3a453c6ad114d25ee30389a292ef3d1c7e84971966a2f441ac8b7e92db2dec6018359179525964b28b3306c62e324b2c35f06b62c824b0cb3506be0d6c5914939835627144e841ab835626da493cb9317a921ee43d8b3106c62e2a46ec15502b605747e248b7aa8627a2459c8b3022a046450c48b3933a046c4c248a78d5e1ac45dc471ba6d24122365c6cb20a6118479946cb88ca081622c8f30822f00c4102856b07d5034e17688a7116619b41768321022e0bb46c980d31be61e5c1d6893881a71c6c6a18063116e034c0a28d5b09c613846f58df509121b2a38dc8b712c1045e45388b70ce20bb4459906f05da19b418c8d4304f6249c69088a7116619bc6f8871b1ab6259446e908d022d1c6e6e8871b0eaa063c0e1814b212d259667383ad265224e649c8d2108ca37c24b0c67120dd250e2388415092524d600e8402924f229c17683ad116523c600d935091d337cc33686710a15229e453866d05da0c8447448a7924e0bb44a18961124e23c414788a705da24d423289398cda24e24b0c2ed0cda0c846f849438cda0c846904939864237a249ac66f0ce224ae02b83ea825b015409648f185da23c2493c2ed053a23c6336957c8d9719bc36582ef0c1638140a4808d27b522de45b82ed0cda0c8433794cd1b4623a61278df691cb122c31648dd8cda538a464c0db1af9045e6d18d43022e034a45bc01905de0bb445b41178cde19b408b84f3042a32ea462c48b04d1) (ReplayFast.packedGroup 6 0x9c7978f39001a3c9c42c80111e6a009c7978f39001a3c9c2b78f1f087e3cb46f88f37157a1b2a008c03912b6009c7978f39082e365c23f8061003e15bc4a187c70f9a4dec1fb83f9075213747988f37002212146f487288073009c7978f39001a3c9c07584171b2e11fc307801f0b96515401c803b1e5a10fc79a89430f8e4dec1fb83f9075213745918f308077009c797860f0b9600e479c801f001a3c9c07594550ade3c7c6f88f37090a1b2a01ccf39001a3772013c027017e120c7998f3100720ffc04093688073009caef84832b86182c3048afb196e32fc10985750d963382013cf39003e018c00480271e4e091c1268f231e4201240fc8033075e0eec86440279e72007c0759455138a3c8a010c487059e33da008cf1f038e070479b813f1e39002e2388bd515610026017800b1e5e00ec78e800908da11f423b80ad1e6d002619a93a91e3602bc79180091e6e00ec78e8021004e00440e181cf1e3e3cac2b78e2b007209147939375071e51ca01cc0bd019215b42b3836f02ee07a2008c0af1e4600447958039059a1de47934039816a4ea478d80af1e463ca40088f2b00163cbc0048f3700ba00e4394879917961de47938d530716185c79d4011a7523c6c0578f2300123cdc18780d900223cec24680af1e46009c3a04011815e3c8c0058f2f27523c6c02e80390b6602d49bf937b27661de41198f27002207bc1fb8f211e6610641938e2a815b02b479840d981b23c9c05e80af1e4600646be40d9815e3c8c0058f2f27523c6c02e8039059e0b2479d8f250b660224995945e815f002479b80af05a23c9416c8f3b011200e41658f2701b24ea478d805d05ae3cac0e78729030a567c01d8f1d00163cbc289853308ba3cc20a1c48d19b504fe24289e6816b002479b803b1e3a00bc0458f3101671214056c53308ad002601680091e464d7479580091e4633d479380d927523c6c0e8802d0472050c9ad4009a7523c6c004830f01663caa004c00b1e5e02b479d85b327523c6c0e884e7007203c419a8009274502ce3bc8f2700163cbc0568f3b0b6602cc2aa8f2907160de455d831e8167002c79793a91e3603c416482cd1e4a3cac187875d0dfd02b63bc8f2727523c6c0e8800b1e5e139c01d8f1d007203c41678335015a4e8c059830f1e3e3cac1c780ed06e605d40f140ad80763c74017802d0112022c79280ad1e6102ce3bc8f27066a4ea478d81d100163cbc273803901e24c849d1815122260c3c7158be71e5502b6243827902f6115a01dc00b1e5e4ea478d805d0072021c0e4803b1e4604fc79380b501b216a40568f3709ce11f439487b11b260fec20583a51e5a091466a8e2a815b04fc05a803b2752059c489800b1e5e02b423b8f3113a21732056c16d1e7602cc79586ed004e04fc79381f30042036405680cb27523c6c0e4808700ba00e407893ed26960dec19181730a26099a059c13f1e4e00ec79193a91e360c3c059413f82da3cec01d8f2327523c6c0e4808700163cbc01c80f10042009c1678335015a032c67b80ed1c563c7c799815108e23ca4b108dcd1e6e0c3c6a98f2a815b05b479d93a91e360724043800b1e5e017401c846d090e12343948f311e6e3ccc3d880ac816b05b479d93a91e360724043800b1e5e017401c8f2701b204fc39487b1016a121c2468f311e6e3ccc056c3a909ce02b41fa40b580163cbc9d48f1b02da3cec79381f3016a00ec791830f1e5607d479b84e7004e008406580d9039200e4043805d027e1ca43fb802f24861b542b185130a3a17120fac027004251c4065413fa7523c6c01d8f23016a0c3c7958f2703e605b479d800b1e5e0084013846d08fa032ca388f36816b002c7978a651e4e02cc79580d902da3cec9d48f1b0392021c0058f2f007203c401080272746139c79b94711a8902ce0f980d9005a07d4059813f016a3c920fac00b14ca3cba0f9c0d902da3cec01d8f2327523c6c0e4800b1e5e03c401780c905b60b547958f25061e0ca43a286fd016505b60058f2f03ea05b4064800b1e5e00ec79193a91e36072407882c9059a3c9479581f306520c3c6b688491e6e1d649a58daf02e505b619a800b1e5e05b40fac2e51e4d05b69d48f1b00763c8c0b68f29061e3cac0058f2f08fe072401c808700ba4f743fa85b3292d05b60058f2f08fe4ea478d81c90072021c02e87290f624f743af803b1e4616cc0788dcd04661de400881ef1e4e0fdc790840b00e61eac715403b807600b411c413fa7523c6c04381c901e200e402e93dd03ea4fb49a58d6506d205b478f837d148d02ce9d48f1b010e0724078803900ba4f740fa93ed269635741948a13030e35941be81e71e3d00ee9d4800b02ce00ec16c80ae8077244c3f885c70cca043a005c03b1e46002c09f403b801638ac016823513d1002e01d85a901664ea478d802d0ade3c7c0e1858500163caa2c2c5850076008401383ff1a423ce406582cd05ae3c9c521c2471e4516160178019166914be05f928880170c3c791935b00163cca15ec5850ad900ee017826927523c6c01c80f1005e00b4064846d0912120c11b8f371e623ccc79181d10116365c01d9321080a3c6c687813e80773ccc6cb93a91e36017423684891e6e074401c84831e62022c3d1870d016600bc09d84e1080a3cd421c843d1e5a00ec71540b3a7523c6c01c80f1005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe464b42c3858628fc08c89888587046c08a89bc857f0b0c15f9160870706241c1496592ca25b269ac65d0caa198c3348da2820f041c0a24d21a446489c22f8fc09a2f05f429d4d138cf619d45af4d0f86361a1c5c240d18382034204ac551012908760e0821c9287037c4a14871882e21c267ec3532a7d0a1e300828699eb17849a04c59805a3162175c35305d533b62a48e168ca309149c043c38ca20f0a010c093004107fe0ff912a99c3033c8d141b785da06da484c4dd1211244601589109773182c5dc4cdb8a9a387266bc0851e91018e0318cd699671abca794b0f869e2c3a2dbc60b0b6d325e2fe964098ef180c93f4c5980324a0a5f3c5fd2c892f5630294dc9797053c74b4911802e24425dcc3512cd115f61a5857c97271824a7b464d8a9e19325c8c3af077213625c5c34b2bd12cd6111822503f6471a591c0e51bc12c6e072948c95eb014c97240d181a235aa55ec1250252015470c4a8d84fe4b72532c05107620f9a393c3890da5074e0e986dd0e4d2606304861d07fe53da16ac2d51302107420a840f1de90b5616a8a650852108477f4a65a3f610bc77842d585aa47f2458c8b123bd0f0e32c86670cbe0f0a523c12302424ae2521c2d70475174e2e98c448743153c1d04a138c16341a40dc359127116ee2ee85ba8a6319a432d95970a62206a4ffd2fd2b6d27a634292d693c708dc9d385830b41274617892b2938b15946c849b98c160bb43ac96688daf1a2caa994870dae43aa4b5c44719fe1112410d4d51042498a2ddc68707e216ea49cc2ff283d24d62a2816906e124a60889652917f15cc99848998cde42c244bc60b251d21de2ee823123250b5616a921287d31ad425083e919d90b961a882e490df46e411e834080cb046c032452990ee0f04294882d004a20aa42fc09b0a96492414645878b0e09e2424c4f718ed202662c863489ff13fc60989df09f2314a3f0cde529851f7e9e28d9a8fbb080411d82d706811ef6afe92f08f6743a484481511d611e6633d8d408aaf0db42ab95968f2308543b5c8270d7e20043c2876a8ef3181410c87fd0efa1dae36485908ebf15440df81b5069e1c923aed2bf01691d6611182250c164fe2325c48d0ad917ce376848d2c75001e23880068be3070c0ee421d82ae08722adc5d30cee4e5a2abc39b07322f0c37844ed9b364a22274c897023604544f144918a925462235c35906c62f6a234c0b903d10cb62f98791065910d62f3963b06810f3630185ff19a1078e1a881e2826b03fc0bf409599261d6404a8cc90a0a30ea04accc71506153429f86d109de02542348ca70bfe32cc225849b08d6156c2ab8cc30aee0fc434181350a4a059c0b48bc716e604ec27687dd0fc2203c2fb8259252e0bd432543c39b36101209ac68307e215dc4b7896b0bfe1f9c3f487b30fbe202440984ed0be217dc09a82c100e6177421a84370b720f0c1e68491293911ae24d885f0fce1f7c2748cc288d313bc4ff93431422126c42f8a8d09d102566638a830996153429f86cd0bfe50aca6d8cbd07961d74234846b012a026c580858f0c5a079c30e93991b9e372a3aec5750f7a1ffc2f18ffc8eb3331c2a68a830eb24d0c4ff817113ed1d662ff853f09de21ba3a2cdcf03ce43e23a0c60715ed1bfe243946e8dfb2bd466446178c2e1bf4746824121cd1bf6125823f1d15185e8708e89048a437a2f6c60b1ad1171688b82491d5116fe1b6962e8b670f4444c458f8c1657322c2c3d10b1d15be0eb8cfc83730d540dc45638c1618d222ec02f003a04921d2c8bf074a140462940678126019c16c95d8889f4d9c634427d8126121406540af815e3e5c7bb827d1f1d0fee3678398874b22fc6484335866a281a1b4cb1b06d23f3c0ad8e6686d305540a78e4c866b2e444ef42e585da0e6216ac981084a3c02168c6070136152ca5c428187b6135c332829e84cf183c9fb426184ba3d2a119c60f192e0e02102c4f303e507d62f08b6a83e7125c1e88547097507be17b8895105a48fa0f1c60b258d06ae1938634830b178465e4177869e1adc3388d9c82e70b6c065416d82522c32008c0dd002103660d5893906be0d8c4dc40b586a60e72057c0af234a0a0489840af850a09fc89240ad81be362201dc0511f15003620587b880130034004876b1c550036793800d1e71009e1008da7055d00360048e2b0492093c2f68f2280174bd411b400980c63ce400f80091e76009c01d800b1e4e0b3c30e80ca80173ccc01d80270b52003479780091e763ce400f806308e2105c49482d90196121c0058f310f8e0ea4130403b9e7202f40758f2700763c8c1268e151e4100ee79c80bf017a007c2df40279e72007c0138f23007602f405f85be807700347978f39004e3c8c2d880091e76007c2b78f1f00c624a479382cf00423ccc0658f3108e2105c24683a917163cda01cc04b24d1009e004890d1e75003679c80091e76345c793800d049a3c82006c0271e72002479d8d171e4e003405e844f1485009e79c80091e76345c79385c3148500360048f3b1a2e3c9c2458f39003e018c06582d91485002679c801f00c6002400685af0b5a3c8c7978f33004e3c8402481f900660ebc1db82051e59009e5c98f39001a16a42d68f2f0b5e3c8c00f802708763cb4365848328aa356a013c07b262e24d2006c00d1e65004615d937e801b) (ReplayFast.packedGroup 6 0x24e4acb470b9b8605fc181894c8c7719e46a0404f809e304a102c0e70151013e31d9603009e18ec102870b14ad308e2eb953694af013c78e8c2314ae125c41f93b8840b30cc027820501f23c74305860320d21e442eb8c34899317fc2258577246d005600a84c8874b00541d24cef802a3872657c0151ce512a600a84a8894f00542534557802a155a57ac01515e9312e00a8dce988f00546ae4b8b802a2e2a620c0151ab5291e00a8a4690130054404427d802a09f23aec0150eb900ee00a803a980700546014173802a05ca4c2c015130930fe00a8cee987b005470f4c2b802a400a113c015044d256600a8958983f0054b074bbd802a2ef25f4c01517d12f0e00a8bc2961f0054587436b802a0daa60dc015195d2a4e00a8a9298330054ae74c15802a57a2608c015284d052600a8148981f00549ba4c0b802a4cd25d1c01526d52e7600a8e04972b00546f74ad7802a3512564c015257d2a4600a9270819700540654033802a00ca506c015247518eeb06804f0c7630ca49cd6390de120fe2ff8c3e8fd318143f4481faa2a505a40bc1d707091fa610c8e2c8e17308424b8c370bfa1c2a102d65b04091c2e1e88f1d2c064eda36fce2915951a4e9c38c20840b08146094619a49a02a2102c20518661864b06863b87a2180c78e93b70c7637fc61c420598660814027960d07a21a4a102c2051866153c359860b06aa1b4c1f1960d0a0e0f447054693959e181478e8825276e49e43ff8219096118662a48a548ba71e1c49c45399b6e14e22d5c2150ae60bdcb0095468a83396ca6a452184f245a416986f0893341a4616432b8aee1482102c2050932304460a8c1906564f9c22585430c322aea290c2ff0d0a205c6ca88111c491266102854709320f442908541185e16ac61687bb20d21e2c277860b06ae2b342e984bb0c923fe22e9c7d5100257522d5c541185e0f442a385d7152115061e886031e4514865cc883f1741126661584990a4250ec2aa9257187d148661584990a8e30f461f85770a424f9c55d4521889617fc78e944c8657126c60742059e3a0cac6158c111862180c2a388250fa6081460f432b972a150c5ce86030656306460d844b0aea48f412e8ac91746182c8348c1686570caca1d855509320f4430185431e3a150422586930a421fa483488130c163f9456b45419896283436f432b89323c742a085d31896311c2ba844b0c06150c91e95a308a60cac2d5870a8c33183cad145d38c063c7434985d28a8312641e886030a863c74605844b0aea150471786190aaa1fec400860f0dde1f8c40686732c7e17dc195881e98173c7485d8c448c33112c30c4ba39e3a302a5cec543172a3c7460a8c41093230fc2ff844b08a6495c2aa943b187a19dc2bb8cf92a812e565ce8ba317322e541e886031e361b7a41fc44b0a860f4424c943f09de14343ea87cf10261f8c41f953b0a413c9607093448d2715d4225849907a2151c9db8a9108a6541c3498cf89e47580c36f4585a41e481428e90da83e71614ab881f29e430db43c54f1f81d207da78ec6ad186d3c6e5cb84f317293c5628792749e17501cac14ea582323a9242dc5ff10b53c1e8ad8f15048246722efc34b0bbe50f277ec11525d93bbe80d8e4b04824022275c13b05ee13aa774c54d24cd3b26b2790329d8f398411f8e5e8c2f185c84a815d02a622b411f8e609d8b090484348839106439474d824121e13b0e23883f49d731834683490785ee241a757c35505513ab6356925a9d4317fc6a04e9d838e077274cc4cf260922e61258ebc90e3128445c433f8cd60cfc92c455786960db4af38556817721c478980bb242d29b62ac816914d91fc6333865d0cc619a42e695510fe134d61698d3490e34a6c4388f048613549c18486430c92553a5d6c10d17593a5e9648e8d8cb2168a742c55109b5389e32c865b0a0a389a264c67125b2132457a4b37966e0c5273fc58303f2168230cce2f256a20fa060c0c10c3139ee73d818d0316400273dc00903123daa73bca7714da15645414e73811e032a060c0c1031e06247a24e6f836a03e497e452f875e10ec2974e6d810a022c7a9447f88fe0fe2734c34d0681344e33c8d12874b48d426c4335874a0cd2254c6b50cd6129e25484a70065399e23a8492825b530c09685a49cc71aac3588bd69c1b180c7064e53a2da3c62720ce41038207248364e419ea2418271ec15521d938de71b81c90386073c85f4e379c6e07040e590709c6f419482f4e2d8a92046ca454e2b890e1142087c17b0952043a70ec09129c92da60438b689c2f2cfc5b683f116a9384e8908f7304fe44b22c9c573042a164a69ccd39197937de9f986949beb0db46f8c34b068137a60c98cda9bbb44d412191729bb31aac9454dd5a3ee24c48bf4dd1891a18c26e7c6f117861bca6e6c3752395372e0da947b264d36be04482b526fd3676aed8c389b2f08642ad4d93811202147c34d5d8c1a357448794269b131214980802f28b935f632e86670b91333e9628b070c02333a6b6c6cf0af60a6c31a45938bae164a432c35515011e6e1ac879b10c935ae43e8ba49ad319dc2ed8696947b0c8487c49bb947a04544dd4d6582a639026aecd5d0b3d22deaa188b7022a29aa6aece1f043e169a6adc90f1c2528a6514811b1631354e9209376937b401402c90788beb17d4961817c92db)) (q (ReplayFast.packedGroup 6 0xb442f0874d08a71ac4356879b1e422f22168cb771e361ab441292c109de3ca463c85e125de28d41688307061a4f4c12c864905ea0444590927506962d8c94b816708a53ca635685e125de38b451a4f1ba5de56e23cdc5e10f3531e62f08b4896ef17845bb4bcd8d621ab45e64b418cf219ec5ac4b0b8c0e17fc58547f98fa21fe479486ad18f128b678d82a8942f152408d8a528edb3a3c00943e98eda0fa450b85e50afe4464348820d167e3674a164a178bca285a1f4c69107d2303400985e51c3a15ec1068e05168228b270ec6070bfe2b525a0cf1d251528b678e8b43153628b4300885f90be0b749594ad18a9629721f4c5e507d203e470e8e0516823c7493e85e119962b425a0c5e50bc22d027b5c34d0c16307c15682e706f1026604c904d1de2108c77f4f65aad23b8420f91de9ebb478420f8ee29eb739fc1104f299e5258d27a9d42d16a13ca632084ba9adf35bc3248f2896bf2d7c2a48a8296bf344c34c882d0fa24aaca168b5e9adf35bc7114f5186f60e727a4c67b05ee04642808fcc9e8f23146a386ee9e8b039c6af4f3b841a56e279cc57f290e0ebca804cd38d561ab466946938b46169c3328692988318346204ea5870e1b4a547c5db151d276e00c83e11d4a2184337801f0b3e199432f865913b53cde090918c9e6b2c446ff4f339e4e2542796c5471e5930162ed8cc28e9308dc60287489e63018c60884429e5f231422147078d3220b43be957b0e0d3cb62ed8c6897571ac45d547078e0e12ea795c4f31e56323c2ff8e2c9e5756bc5304f299c46541441694b72c853c9e462862c9e4729f40eb8a028edb17943b64f1f878e064a78dccf105593a9600f85a70b423a261f08c3c9c53199c7144e73958633542d34e5b825240fc2ed84e89c5343542d04e258f564aca709d2bd25b1382e00e88c49bbf507445784468dc70d6c3714ccd8bc233326cbc5e10bb632da197c32f18cd34e669c8c9e9ad723842428d16999b176c666444f8bb6113a68bc4a10a9a345c07f853a99eb0bc431a4c5d803e2b249b180ca93730d444dc4c458d22143a613c5e118bd309600f8b9d0ac52e5e74f8a90967b2cf42f08c66970f31bc59ec5e12afd2cee367862e965712242b64acba13205447704aa78b9617242448c5c947b46dc26a4a178bc230ca4edcaf509b1266e30e891f87fe172a197ca01065e2efa43ec60710bd208e9e992fb1bbd0e9609083a48f371aac3568cd08d271b3426945bf8a96285a294c36b183d12660a5921088d71b3431743e987d2013c61d43e9973633d4619433398521564610432f8a023a920dec36324824e744118555037a0cba195c5230f3615540dec16711c105a60b48b2b02d211ac5c341699ad60d6443e8b44809f013c24c89db0d1219c4359816906960db49f285bf02264b543c5823b2c1215340f183e90bbe36c478f80ca82d3013c24c89db037a05a41958223280a1a244e28ac90d660ccc30d92d10f150cce2a684a10ce2247c2fa81f70a7650dca7e416989323e0c0de832b02d21264b03804f13b61a2461982230ce24ea44cd82112bc60bdc3c0877b10021e1ca6a83330aea4eec29492d50f16183c6169127184914a6359836f04520e2c2949303047650ec94983448a5307dca2b8aa708b2384a0b4cb17153628b47058b3d16762d0c17c825d02d10cae027849913b6182c83481e318661a4c301832a837b013c3598a1301f2013c33889db0d6612643448a13280a088c29484a1138a06f4564943703ee4c0c3c5891e93372a6c4cd8acd15962b5410a813b08964202294c6b3009e284c2a88c331e3a2e6c5678c2918422cfc61b871d05f21a1c29449db8f8212624ecc77d29f50cae78e8c3518522cfc6108c370a86112c24d832a8d272c5c78e8b9717322e7c2adc49b0b5514a612e85750c0a3f9422588112cae54c224ccc390d2612641b6878b18662cfc61a82f7042a156a24ccc330c06276c6198693009e12645cd8acf18522cfc4ec8219094215340b3938f0a7620442248dfb186d126602781e30c162e64294849893b30bfc567821913b23fd441849db8a862cfc33d8f1d1b3a37fa4eccacf1b2e30d2199c9d9184e31147fa941e80db19c403641698896126c0b483330a491a4e3498a3d13b5387e50980f8907f180c41f45298ae619dc2944a3d8d26275c36fc6030c711a4e3498bd903ae061c0f38d9d0a1e28f2349c6df1c0a013c3598a13186603e461c86b3142636745678b9b1c3e20b43494e1f8efa3f8a62bc57518ad1b7e52a86b3009e284c36f8e1d8c06181c56846df9b3a013c61986b314263c743fc882d187248fc36f4abda32e2af26fdc25d1bf5382e5168545167938162a58a549bdf3e8c8f88dcf88ca47726d0c1bf00a20a826aec1e10ace33bc0bc93cc9a8b22b46a290e302aa41aa6a2c8ad1d1133e6a368d4498570e3c62544eb893613aa313c6271856117c22c8f9a9857475c2328f9c8c4f3e7c8f4846123b106f634486b306a61544338918d037a33e40df41bda31a448c4d083530aa2572433881e11aba06f461586890d664bf42b28caf177a189c6cad11b060a3682615c6890ce21acc55d8c2b2bfe18946a292bd25a5357634486b319f3014467c4d5b8f522ef26a2ccdb25f933e688d83e689d71a1c275451ba61e146a609d3c509d9295e2b286f4929b2fa4378493986da) (q (ReplayFast.packedGroup 6 0x4bc6b5479b804e35023a2c14d21651a6628591f28c2756d46a045e78d9a1b0433592d917590fa60a4834087733d24500418580620ee4506410f821e2d1a08bc2f7142d017e33c867b16ad009e2f383e9004e06142f38027022e182c1f4805f023a1d1443083db0e0e09a4b0b405f8bce556c08b858f004e182c1f4840b003e1d14623886107b6243c38380190472079c3cd82dd05ce0c9c4da84470fe213bc1ba869900be20dc54787af0f42184c5ff47f1851e00647b5479b87b62184319924324d23cba383c3db29bd149e35b8e1e889f19a432e946b1af9009e01381170c160fa4348801f0b1e0c642f38745188e243c00c802f0472316422a879b019204741bc8b0f0e0e113c4da85272396472422f8f98889f03241bc94df089e149c8e69171226610fc5da479b984a045a3a2cd970bcf045c38385e70c3a1fc2383c563022d179e718811686d319ec33b8b74821f13cc5aa4027822e009c05f8c24804f043c08b83e9004e113c348811707d2043c2c78319004e0da202fc6910632149c5e7884b21ea3e648b891cb01be021402f82c51a85009e064860b0c3a266c3198d9f26b623c4013410f822e1e6c08743698a16396a087c11707d21a4400f885f188e179c00c831f24d204a4383882306060d5c9d4810f0d22142c19a874506d24d0c4254707822e217c1f485e7003e311c00c87f926a21c1a42fc85f0d220c7c59e850b0bc204a4a23903e90bf163c08b4823869a00bc00c8c1f04d6032a3fcc44f180a045c2938bcf0c1e18cc3f8c01f1739149e2ed85268e0f15ec1068e51078223dc3f882dd0e0e1fe47958c6e8ff32d7c7a947f19392182c1048d6d05591c1e47b8be30e0e271c7958823174d1c1e6898707285a2d1a2f3c01f188e0064305835105da4fdc9a882ad18ba179a3cdc60b003e2e744c2452792c225c20dec6550fe106163cd8d96822f0fa408b8185037a365c33886b30c1201a41ed811d0cce1964a6f94c12c2d06f608b81bd1e5a113c11980f90bb6217a0dec1bd17c6149c08b89652566039c3fc49658a4e045c5f180a90ff3113c08b82330d3220b40c281bd0c12047434891a90632176c5858dff0ff237b42308d228fc3224c2d881339ec2301c09990b88a4f06f429380f9030a1acc2e4854f0a7e045c119844f0bb6229c3f04527830a007c0de8609023a27445de866f12ca15f4a1e85530a4e2fa437a4965822e113c2ed8be30466217e5e687e1961637fa119c677168106161f48185037a1e6c119811718091ebe2ed8b7e8f37182400f855100d20f6c4ed86651e6e30f2119c117089e08ca140d53d194108ce08b8f2d2cb906f608b8d96830b06141f4879b050213bc0de81170f5e08ca3cdc1bd022e33320dec185022e0fa40de84ef1b2e0a0603483db0502160c41494de837b1e6c1f4818507b6537c0348583022e1f8429f81bc8fc318244ed82208f37045c61381bc83eb1ab46634185830a045c0fa8be304650b460bd965084672c4498585db19a507d608b8be3037b54142ed8b0a830b113c08bc3e905a2045c07c8ae315dd045e1f481172136061416880f911ee154442f936509f626bc5008c571409061616880f907d2045c84d95d711ee15443cd8233030a07d433d8699105a1e3c41581bd1e96328c12e885e846707d433d8699105a1df43f08bbf18ae08ca08bc1170f160b4407c861b07d22b8c51c4117822e15ec10682d101f228d429f8f9518c2098435a942d05ee2ba42e4887b136e271a2e4c6090cde4ada08bcb3d022d0ffe6658ac084c3151c5a34233843250b49e98b24822f061416880f9022e25945e78e23105a20dc3c787a10466289c42f8b3104c22fea08bc01f05a203e41bd8a3518c214fc1f486910446172430e83ff133618cc11a801b022e142c22045c986a61a4400f8ac901962d8c2b6861f2b7a14d432d8665160a17225b1c3530d22007c56480cb0c3e172c582c2d715570c741cc4a3595560b4407c8a3515df186c3c58a3986e60b343194a3595560b4407c88f715de58c451a857b041a271c57482e30d7e496c3c295e1147128d651a8b8695570fa45718aab0c12007c16880f906f6260462e4aef955615ec16880f91ca2344c10683c111ee35bc79a4ae3803e1acc34690690c361e2c363863315920ffc4cd834526050dee05e80bf03c20dec3ae4aababae0b4407c88f7167a1e6a539c54b1465184e3098381070a0d64a1a4a3990f62dca0e9c48103a528d659e9504944f17845c649658bc2259242fc5e115f11f862f08ab48a530d2c29447a587fe159a229d28115be180463942d187d20b4484d8c0d1ca215ec1e0941d041a1f845f184528cff151c2a58a2e88a7114c33f87a52c86338c57147a58f4a289c0628a1a8f4b0bdc151811b142e13cca9385ff15dd19fe5558a9d153e13cc6b744538f4a332ca168785258219fc2798a3508a629ca33fd6430cfe1afa3d2c85f145e28e451886ad0c021e9242fca352c862d34356885e946b046c04d800888a71ab4300882485a3309caeb82d1146a114c2f08a1f160a2b0467d82f70f121e7441693e106ae0d7c3c58b0888a70b4451a85e1143e114c17b92db022a268a51ac5e115450b4634882d10632088c1f48b6309de377c51a8ccb04221e146d286be946b088c2f092ef146a026c7b74b639c1e1e146658f1a8f3737fc33d8f1a85a3) (ReplayFast.packedGroup 6 0x8fc7244b2594322c9421484211e252c9677d842f24152c7685690a51ce1286650c8b1d0846109478b4b1d9e1e10ac9144b158aa20f8a02cc0591ce92c2e9d78732826703041208132960b42bc21290a691df23bc8f94a2b94563ac2450c8a11b392bbe199839e9143576c4504ac5a2f605548444aa59d6e103c75a4a99953216bc2d891e6953345d42d69180952f2a5c75d842923112a5e21784211d6929468c7918b081a4662515d175083245e250cd20d240e10c477b427385d20e2c1398df0939f08d49ae839c917322e4a548ea7048a44ba45cd16b117244524d4c9a9048a3b224d4d025029a423a4d3c7b9030124de75e918b084a4662480c9011d7924168e7909d061e45f2480d18b0826463a199c0bd03c9077e1998c3a806b00dc01a80088177035c0ef4099813202ea477ced71dcd22c63b2873f081a1d0a3f8c7f1116210c42118eda91633b9c21291dc90cf3d944334139916204e47688ee09143281c27c8c9090cf3b9c8f8841923c920de69f9373157520d612e8ae4827304e42068eda8ff3479c8c085b123ed1fc68f88ee1085647623b0c76104ad1f0e35a854f11311ede2528cf88eeb150c2a58a768e0b152c50c4699894205941d8853a8a374efc50443838eea0e0c9ea450385b21bc2280d3d3163912d62a38c6a8933191425f43ff8122023415743a58aee184499843858c163f0a1aec8d511410c7e06d8074827b0d7409e831282cb1284ae388e0804b0594502802509f6323c0b2c165135e00940b284fb16a9064607c8ba682cb06440b2867b004a009c34b882d0efa0c7c4c782a313bd0c7e35683ff07090646012850102ca19ec0138191074a29820c8c0250cf61ab40138697105a1df40c8831f07ff14fc2ff8798874b0bdc77e4165804e00940b283a50cf61a5c416877d0d5a23642ff8799096a277a1d2c0270aa20e1633d8697105a1df43fe86ad09de236408884db2bb61fc41ed80fa82cb009c01281650cf61a5c41b87a110561e1c416877d05ee578446c814f02b20c5411f8384863f140c27d8c2109de4e14928419189f619ec34b882d0efa1ff435684ef1916236408887f082cb273401284fb17d500960128b6f004a28140b28025004e19ec34a882d0efa246453f416583220594013867b0d2a20ac3c3882d0efa009418f80270932332c3fc431f81f20646013867b0d2a20b43be80250d225784ac0820d0322219c1d28c6a8323009c33d8695105a1df40b29581004a06440208c728323009c33d8695105a1df4415878715c61264020835f19a10596013867b0d2a20b43be802502ca332c5624165804a2404013867b0d2a20b43be869102ca30041d2958117c90596013867b0d2a20b43be8041842a5782012c0270d5a010401289a90d3620b441b876f0f4205944cc860105c6498ca81831f130e0644108828c863f0104012802702ca266434d882d0efa03e4a7d89a682cb009c02080250d3620b41ff8cfb130d0096013869900820c7c012869b106e1e8441a873b105a1df428d8a1503ae205c08a816506191a66012831f0082009c5158a99022a4b2a012c31f008217fc012451b8d3620dc3d088330ec61a62012c705004e03e4012869b106e1e8441987630a361a6617192630422095c0ab87c28a372a744828a96804b009c28d80f90e0a1a6c41b87a110661d8c416877d004a1f0c9e98a9705c61a6493140258d3620ac416820d04221c1c2bd8aa5152e2a6c33b857700e6009454f83c107e21eda382ca99004e1a6c416877d29f603e458a451b8a361a6c4168833106e1ff43be87630f424bbc8798aa305c6498c186869982ae095a28dc51b16650c7e020869907fe009c348831f03ce43ec0eb8a3282cb092c0b2469980822cc21ffc5ff0d22010434c802706aa57741d2826107fd1a6602085ff0c722daa28dc5750bfa085449b44998cf65784382823f2c490ee603f9457286e58da020c02707721a4418f8041093107be09181211879010602087070d2215ec304831f0a3644f40f7932d22f5146e02087071889126601386910d310e961aa85510eda1c1c62383db121e087c1d243b9841a1dda0f7c241047e3b8c42c91b483b309148d740418d220c7c013851b0082079c53d90fa8083010428d83b918cd01060f7851b004e0104013867b0d2a20b43be871d2bc1010633d8695105a1df4af088d9008212b40c3882b0f0e2b8c65e924511de12640ec8a0083df009c33d8695105a1df40f7851b14a2273a28dc0270cf61a5441687fd0bf10ffe356950283df009c33d8695105a1ff43be81ef0bf20ffa0f7c355004e1a4418f8b05139e2fb40f785510a362bba582c02719e507be0f78bec95df04ec84f490582322412528c91914a12ba60278c1c83df07bc5f04ae38d66284a560c3f123552ade3038ab694f729ecad08bf695270db46ad4a8f81c2399a546c6791a1d28e60678a8c800f035c0034a35805e3162513c04f1885278e0438e6c93b70ce469a49c7a706006499f86c50d861adc35a8045008e5622257c549095d26d619e90bc926b1ac449a49718d5a38424aec6ab12b925961a98a928fdf07343f749618596278a478c0dd19cd02b60e380ac835b03940d6485f8a8e31da425d3d9187d208eaf38c1e8a37270c28d47f986b22ada3f8c5fd1c5e184c1e0853f09b51ebe907921d08263c62097cd1708a2)))) (q (q (ReplayFast.packedGroup 6 0x10345edce7b218e39ec7aa8fec96432c841cd45118c1219bc1ca86b50a212ec67218cda975715dc4b84a8995121b4429d4b7b8d561abc64443c387864c242cf4b779d1207ba3afc75f23192d6e225915496432fd41cc4ab58c0a2ad2587c04f17b52c2e22e8b9095eb518c22a4af187ce135a574c573176d200e3558baa8c7f367c1a044b1896218fc32088030b292b9e2a38adc917f0f4445f4ab58d56086455a4abd8a8e2f7a494c77d0f1e24a255ac82516b6569a551d339073529ae244848b0de9295e07f9304946f287c57a4a238cae54d250fc0312a7124a69ea8929018d285e111805e93c30c7417249d7a5e2354c3fd44bf87a212fa4dac09b2849178633d85e1272a01024bdc05f0049259604d844b1f7522fe1e58c16879327841e489d6900f0f2c40348738432026c7bb481f8232207a423c58b14451a662eb88be8c73153434c41658a9a05922fcc6b300d917d671392f289fb49a41d68049009636ac35a801d08aa36b42308d1a89774cfc2fa43fb891a357219bc33713690cfe9e8833e83a70b1c0e943a781be350a1b4c62112c906de2a68abd24e904de4598605288d017e0db8027026e017c305891b05d62fa49fb405f80ca29ac0328027026e017c07c8bbf01f61c746fb432f89fa12ea09bc137065e0194535432f80ca06dc1b4806518be0cbc33d8aa325de2c843038852865f01941d38c5f1a82309c19743a7980e1a5c17c882d0efa36fc50b87c286d30db462f86910f16575c1b485f907f60e9a2fcc369195235021fdc67106da4f941a5854d258e295c18e83fa874f0e9c34a882d0efa307450f43cda6e2208a197c6b1156906de01381b700ca32f41e68638836f06dc51b860b05da0cbc50981e3176201dc1ab93df108d0cbe19793e3105a1ff435585f90a8e21ca2fcc5f918d50cbe51b81b715ce25ec0328675065d25ee0db8a370c1601944bd85270cea319c64f8da9140106de51b81378d2206dc5dc831d026e0b9494680e518152b9e17681b71772284c2939511075a2c2c39e4aab817a3d42535d5d70c7128de01380650dbe28dc9f1882d0efa1c74af08b6a946f2dec2948b0894470f441e58ae8943f2b7c50f82a31545285e50f8919154528561a98aaa92f705e432687990aaa19547e583570981253622888a7a78a518a3e1c60312f51e661a98b768e0b0d543e1467f8d561ab464d41ef8cca07bc8c6463d8d220cd2288ce090a2104b696c812c8c33405c81a824b1cb108ce6e8856c83eb19bc95185a0821f0f7c1eb8b0e80cb0194054c58f004901960328025021e0d4c34880a8821f15ec0878c6100ca03e445380272c6208ca087c0650a9e009435a85c881531544383876c80cb1864013857b00ca58a4054867f169a1ab475040a98af600940548bb919ba0bb43c9810e815315ec30c80652c52009c0548c1f0e0902a630c86090af61e4c11c80652c86009ca8e80a90c1200942b589d1023a19643cc40a9815229ac5738c3f18f9043e11c869115e10196032861903ea043a032c57b0f2608e4012869100ca0bb45dc8cdd15e112ee08d84ba80cb18640fa867f0af6009ca788064897750bcab1869480cb019441686950c7a19dc50b8a3680cb1df43e880650976413c50a41f58af61e4c11c802503ea009c33d8697105a1df417b92ed0236332c4a682ed177233740fb494d8bfe288a0fac02503ea18242b589d129be047432c8de117721e6654993f1129907d630c8be303ea009c3cc4b0382362c0c1514c3f8462084404d8f6c8c331c1c30c4afd81d60ac230cc619004a1a445dc81b705da515c1008af1863a3b2a539c4cb1b091866013857b2c622bf42778af1184e18dc33b867b14e61862613c697105a1df46658dbf14e6190c6a04afd984e009c34d882d143a33ec57e4c27ac62009c34d92eb1839309666592eb1ad1307e9ca8cca95e32874550854b0cf63d9c3cc81110d5e49d45784c1d8422332c53995b8825f117409746198f322db2294c2110eed09be1378528815302a49218618980f181c55a4ab78bfe2ada2e2c5c5049e090c75f4c058132110c0274c018c36171a52bc6b3159236c452b491fa2223adc11f8ece8c4b189448f47a5a9a602d22e3c68d28721e942e3492f8bfe24ba119c2331a810b4e30580bd05ce0b4c5164bff87e221da235cbe9159211aa5fdcc8f09f628125fbd2fd20592fb6640896a97cb3d3c7f3800897c33f4c82e4503846e46e42814bcf9126107c4614bcd86b22ae22f5c6b10d5a2f4a114c5eb04521bc25e4c5650a692eee0a68008976b05447e343b5876a52d25bac547174d21ee43d8b7496bf2d7c5404bada0a239625c6c6ab0d5e32d209ac13515112e1e09a9296937b0de41a04059937a016472c4b7fa6e618b24e9ccdb2685201e4e983d113ad16d606483788b2315cc2da88070b2120d663f883517512dde35a94908963209c93c93b7100212c25bacbc717fe0d645b944a9803a00c404984a927312d8e67482a891e722a412e88f296bf075c5fe4b418d5e1ac45dd41f58d5607d2140c28119852ca6675881c952f1ad45944937952e24da3a2d05b0e8a3c5a165c2cb28d526264c48363132d04ce09988c2964b529412090909433147478649bd937a055c7ec442d903a3424213cb25143210cc213842d1de92c165828e74967b08c44c9471b8d961c6c8234b339c8e) (q (ReplayFast.packedGroup 6 0x3ac405c8c0f09512af605686670cba19a405e8db904f609fc55e4b6988b245da55ec33f22c125b67588ae719c20ad247cc15d281e37aa328d3a921110ad615a8f7a815b124c32880ac90732af480e46c7828a4222354c4e30d8d19468bc845f22ee1194680917281633dec758917903aa02c41d0875308ca45cc068c0d108be432c8b391768abf12a4758452f86ae0dfc478839f11f112a69c0916289273dec07182b581ce2222056c0ad1ef60a5e14b8b7522ed0a5e8bc80bf08ca55dc8b940e588be45da058c06b03aa2b9c9d586a8815b02c48ba917d015a45f48bb808b01ca43a4073916300c245e45738297074e458214bc0e701c602f476582951c0502b68bc847315ce033424980e521d2038c758806122f211cc57380cd0f8e1f149bd80ad01ce458c0718eb122f202fc6dc82b905760ad48b8918122c21144a73944f00620e8c254829722d220e437485a9086902c62af852f22ee0edc0588f7b01ce1942058d17d0abe14bc8bb83b701623ac4075865192da458a058c52f22ee02c457380cd16d2458c07690e90ca240740ab818f081233825b4c3b712db0aec4b64651a2f211cc57380cd1af61942558c18b219519460358ae70ca23382297d1790a5e458c073845f1ef519464e187b28a5f45e422c91730ca214bc75847f795ce45e422f8f7b01ce2ac48b1455fa2f245f4239855f1ef6038c07380e522c61fdc758805b21d245e42398ae7019a1f14056c00316d22f4c3d9400380b61f1c3e293ab015a000c03a47f795ce2ac48bc455fa2f245f423980cd017e02149d4908900ba074439487f708ca117c8b99177253a144c2af84e11bc645ea5e9d30f21952dd622f917895cf45e405f840b15ce45ec210841522e6342c8ba4ae7a2f202fc573917f0846378c8b94ae7a2f245d420b917e957b061c0c590cb01fe52ea4b6ce2b23011b1e4e190888d530da467044b5a1964c3c84443a1a1d23ac41b4c7b302ae270c80e42619cfe1aa210bcae7042e2af413d8be301f212d44258b74842f098463086b517c614fc2e486df042d098629f8be318c21ad42e482170a7e2f8c1a98c610d6a0984682911e84c331845f186c712da007c88f826105ee0e845ba8bd306ae0d8c7ca836925a92f4e25a8ae704320974693496d95ce086413d8be301f212d44b68b7495cf2b9c29f8c610d6a2f8c1f68bd3223d017e02f93d297a71b7c130821700ca2c8610685ee91630c7459044f1a02e39641209028845f13c411744a7a902129a1acc02518122e041ac8bd28d631ac435f879510a6083492d8d2b05ba0964458476d86a228b224cc55103de1db2185c30b21fe1e0c2ca87d709310e9e15a83a6973f181c4124b2981ae1be258ecb29084d2c1e51d811b169d08fe11f88b8960b00dc4644ad397a205ba4d3c13b134d00be20589792612101401781451639269e20589a712f24c24202802f028a2c124d3d3a9215522c63058eae8e6b006c6c3473381123582330c5130ad106063ae817383c2032a0b4c21504222c1a05bc01d00561adc3598cd3016e05a403b8181262a0eac0b9939082d31ad400e802f00624a74aaa88b0816f0074669818319c6007466986b70062339c39980b7134e2e7a05bc01d19a600c46718ce70e661ad432f86570d661adc9de9355016e06040f686db0e6a4a743f98169065217342d882ed0cc209745694ce78d8208d49cf935a934f197c32b822b048e17344d3873c99c7007466986d8973f2c5c1188b9e99a71acc35b807b017e4c4c54b4cd18d7e48c46a04ccda83e308265ec1e71fed2cde17b8231166e332a65ad30705b315fc34595011c2a032416c92892aa532a61188ccb05c634ea651c13b18412246300889080bf083402f432d86c60cb2425c2e3050d17be0138776850f084414385ef29f50e0e3d087850f2a0e0a10fc21f1095328607994b0993700d403a4c8f9db245c412491d0954328cc04d8aa099131824316944f090e55dc14f49899312261a640ceed19020944124916499033b341238eb298ff1824ab68451078e121c37a4c7d80c2022c23b937e98f31b3431a4c77837e06ec07f906e98e702f405f8bf698bf3c8c5fc4bf7a5921a248c24adf84222b7a252c55124ea083c74284a517ed09d607c8274948f291c8c64c5d9dbe3b9428e8e7c98b33c9c2214c57a8ea18b2613cc27082210ac74944af87a212ba622c2112915304e6099288980f02f41b94bcb86764cba451c72f0f4e139c23e88a32211247e24f927a847f301c5e58c45047e247c2718e60988b3a8c2718e5e979744441258245295925260ad894902aa3f2246ece5511ba31145e581591cb9311646e8d651c89310e50489af06be273261fcd9b1e8d301e60384e320fa3b1473246178c2e22e2578c14528b200640178af0984f43f420f8e90967b2cf44c34afd8c162bf2513d1431dd609048c145c58b8a457c78c82412341211e4238a26983f11e43a28c1f029e056c73282471cc1307e4d48ebd048e3b4a3a2c745029e056c73a42a78402534c1534c1da3063bac12491f8982f535c26b4afd875a2bf403f4c07923e44a25faca43121a4b52560d0011d2a05348394979880e101405f8fee922b34fc9b986ee8a3f123428f48f3a2ea11f48be4091818600ac134801f012225e449d8915158223cc4be4be58bba486a0f7c3db03de167a449cbe51126) (ReplayFast.packedGroup 6 0x22744ca8f7a800b018c8b9917904ea013400285e92112001c238846f22ea45dc21d809302122222003c0f122fa018c8b9800722f6008400784e322ea0ebc24482bd1a8d003e002806322e60154026803322ea003c0e490cb03325432019c0f122fa018c8b9805522f209d4010803f075e10ec244917f1d62007c06d80cb0566349486580ff033236f40f4826f0065003e003917b22f209d420580210002003c38680a5063e3ac2002c06322e6001c8bd917904ea102c010803f21d2001421d881922ea422427184710386003c3e28942801f1e9c39783f5001e0502002d0e900c645cc02a80050286062c7bd40059d6245e487480f122fa018c8b98275081603440028f7a81a3008467087130eaa0342002c1871d6203c48be800722f645e413a840b0042067c86581c1212e1d4c3a893ab269637ac002816f0a264a4c22240f1809a03c484480fd00c64c148b940f1800e03c48bd418b809a0084a868ab1131d02ee7588003909a071c06f80210f8e1f2400193ab0eaa338496f80bb1ef60b84886899522c503c6270802113d9018e01f80f121d245e403181e481e30f040038275007e03c48448819088d050e01f8d5e81e303c40528eb081e345e406f802127621c4c3aa85f1030e03c2008c03f00220ae48c08ad722e1049e758802127560ad2003d1790352001c15040f1807e11946af8f7a800f001c8b9804d007e36ec2328f7b0362067c0d982970a15001e87480f1000e050c844400784ea10e48ba843f1d62102c0268021000e139c285917d1f060b242b485130386061c0269359259a295c86540f184ea10e48ba843f1d620154874840b009a00fc093950d01e203f48658e412112001c273850b22fa3e0c2b4851306724d640b7818b1bc23dea19cceb100420b2638982b599c23dec4448d51113906a68bc8275081600fc15a9173087e10e40f291791d6245d40108187035206647bd90cb19c21c34053845f22ee3a640a180f121120724451816f20b245f215ac04d0252018e0d480628543013409442978bda341213ac275009a13fc8bd42758a1201360109179009a45ec13a89d5007e108421791731d62015403d429388e6232213ac04d00420a4c1ed8297087609d450086df140d09d635186a504ea2fb45d84297a2fe01348bd802122ea1aa4353802713e90a4e8bc91731c32110494e8b68809b01348bc40a5807e2cba026c4cf22e600fc2328f7b014a01346af90e9030e067c865829324d23ac2149c1c101be008420493b084ff56fc4f54275804215a49a1917c8207009c6604021804245e207bc129024a040c26940ad9b7236ec0568395111102b6028803f16ca0a84765402180420eb401080ad21d203dc052901c81ef03dc75841fd974618ca07bc14d0ca100869d4908903fa018c8b98f7b015a43a407b917b158a053c758901d00f245fc205843b0042358c8b84021a2ea138c00f805d01aa02140e7802122fa2f0c8c08a991be64dec23f402181aa021413a802101c909d68c08a9903a503de0fe80ad21d234cc0fe80ad21d24ea48448db9007e018c8b993291d62053480e8d6322e201747bd80d51b7607940c381991b1a432c07b827f22fa11cc6cc916105920a4c13a427f81aa00fca70917508e236648b082c904fa0392138d3b5146d081e218917e83fb00fc03191730072157a0a1c0fd1d31042e0c3926c821311d42399181178645f2056c03f015a3ac4084908902962cbc80e4109815a3ac4071c03f1ace0512058c3ad1ef502b603581d506d100fe05882971ef6038c1d082971ef6038c75880e722c600fc8be80b121d245e4573810922c202b414a8eca8213016c04483a6815b0a5c7bd80e31d62016c0739163007e45f405890e9038e45e423980ad0cce197433480cd017a36e41038271067e0ce48659171010e0dfc90c40b181d203b4444403f807e45cc8bc84650925018e2328f7a807f02b425490e900c62b9c8bc80cd01623ac407580e30096458c7bd8085007e45eca70843f22ea01842388109021607f480e81b5007a2af404e87170a5e1e8c8b882bb028646020fec43f286d042e25490e901623ac402580e31ef600fc8bd8109087e538407580ad0cce1974573810b22fe173452c94711531042e8b190e922e20e7c6bb4109830e062c0c790cb203a133ca86403f81623ac40718f7b095243a48bc803f0fee039201fc0b11d62038c7bd91790212042c01f4109a2f2042425490e9015a018c0588eb101c63dec0759163171207f4085c45f076245da031c1c3020e422201fc0e31ef602b432e8669017236e46dd803f007a443480e810100c5042625490e9015a199c32e8db91b76054c0849088816312a4874806b04fe1ecc84481c3016245ec4b687130e2a1d543e6869f021645dc15a87f7831e20e2085d17908de1fda058c4a921d21ecc84481c300d609fc02d80ad22f20334a70917508e202c4073916316ea4eac6d79161040e23c4045808722ee432c085803a91e302b403584a921d253848ba80b101ce458c02d87b32112070c8bc8471019a09fc5ba93ab1b5e458447889db22e12dd6035896c91e301ac25490e929c245d405880e722c645e4238827f00b623c4386896c8f67041c056427f895202b4333865d1b7236ec08487b283fb02b405e80b904f60a1413f910d22c207f402b8c1904e112a605e80bf01d2))) (q (ReplayFast.packedGroup 6 0x348bd917d000645dc0458005203a00fc0078eb1006e035c05980b0801f029c8c0804322e245f401f8063001e0114059ccef057d003e8be800322ee01848ba9179001e028e22c9172808b45f40539181091a010c8b881c5000645dc045803f27ba1c040728f7b011a01140598187014609ec06582cf089a458a059c1c5000645dc04587a30e9e008484b9178814f029c0728f7a8163016c05840a7801a45f40538011802245e2053c04322e20b1c0e2800d22f6000c8bb808b000a40740538eb100b600dc06b80b1a64637aa053c00722e6010c8b882c722fa003c8ba806122f2071400191770116008401f80df0df202960c38de080c7037c8bc4043801a45ec002901d004245e40218b051d61010e006917b22f200fc8be80e51ef6023456b91810022010c8ba800322ee0ea48bf931926f61f1c4a14043807e023456b9181000645dc24480a501960acc1669163151e1f2c22c87f522e618541d7843b1a9100468bd840b084210548b98d3122e900368be800d00860044072806314550296001803f297a302ca0c40118042001480e917d014a3ac401b80d700ea1c349d5803b001a45d40728f7b00a2029c84481c30021029e8be803b01ca3dec028800d22ea0084002901d014a3ac401b80d700ea1c349d5801103822f4a008c08d000645dc23b8061011600fc3d182b30022032c8b1848d23021ccc9be9160814b00ec021803f0101018ea2b8f7a808700ec205800322ee00348ba83a908ee0184002901d004200fc21f91791d6245fc06f803700ea007c093870d0f4e0fdc54c8ad722e207146328cef22c100ee8b980078006001c8bb400d800645dca709173000f11648bc4003800a407400390e9000602cc7bd4003800e43a401d9173004245e406f8003090612148ba917d00c610340e381dd030e337405d4003800645e400390e9001a001480e8043014a45d494e87b928c2144c21e90cb043a3ac2052c0a51d6222bc66e8003000e001409f81b90a9e4e62052c02122f211c40308003000e43a40498005203a00fc06582b3014a279c86540a5810e07040c48b288007001c874917901be00ec8b9802122fa071c03181dd030e337475884250005018e01d9173001a00843a993ab27623ac40318ddb22e9018e3a78043004200ec8b9875327564ec4758917d114601360719088808700ec8b9840b081a1ee48ba4007812600fc8bc804322ea120c0658021012645e4003804322ea120c72193a9211200ec8b98eb127624eac8bc8eb101b6016c01f804d22e2073c4e48109029231948b0404d85b607f2021c65108e2010c010803b22e6001c75893b10e1a1cbc9d580db00b600fc884917d027e09f486582b3010e07249bf4043800a029480e40078162001480e819f001a4c3c844813f22fa0744002901d01e60174042803b22e6008401f9179009a03540c3804308e645d424187b9195e102c21e82b32646001a021c40d08e2442427387370f62353a01dc00d000a4074010803b1ef6050c8ba9179009a03540c7818d21d2432c3cb8eb11456326c386930f2112228c0c5403b8762001480e8021007e01449a8818700863ac401b8063081645e406d80750e1e1cb401d83eb095a047c052c0f301ea12d201dc03f1b6a243c01d957700a200fc9a884851b162b82031c051007e4d446da83b11b760f9475c8a648087014401f9265001b00140858f7b014a0114078800d22e610ec031400d8336061c07883b70906003486580fd22fa0734002901d01ea45ec01080430e56029c569419b82163dec0528045007e4d42078c10b1ef60294022803f26a203f48be917b22ea13744798005203a003486580f50042061c07891730fde144c8bf86ff1532172c4f840a581fa02948be40fd81fa00741e340fd9a0245cc2428005203a003486580f502163dec8bd8021007e4d440c380430e56029c9cc8a350a2605bc0e486c6801b042c7bd803f001a45f407e81871b8e52ea07ed17922f600348be84850a6651bc8b98005203a0084987908901e6010c39587a711fa03f2006d17902163dec8bd8021035206c40cd90e9038e037c0ee87570f9a003442641b182163dec66e80a48353042c7bd80a5030e3372085c005203a042c05990e88217001480e810b033f432c0c6804c8217042c052818b827e45f20a0c03f150d042e085804c81cb001480e80b3831e0132052d17b000a4074758803700420a4c8bc40638762466c94e400d882a00348ba404da2f2062c8bc80e5033e0ebc0a0917b22f2001480e803d004201348be847311923ac494e804b0876466a026c19f001a45e402690e900c63ac421d87b8809b067c00683af007e0294049802119c24a740598513009a432a0cfc141000a407401e917922ea11c48bd8021007e232401c8eb0828345e40a0818b88ca45ca0a0c141007e10fc0404141a2f20084758846522e60504670871508be1f348bb814322ea035468e414388721ee20a0d179040e3ac2026c005203a063407a870d0e1e029c929816f000a40740c6803f039a072c8be9171090a302c5d1804c81fb4a748ba40f192124c7c02140d1a5661eac2b540cf88be0f940288f7a814b2a1c7584063819e008467080d10e2645f43aa8e9c809b458451c916280670724010872f014e1e8c4f2934705660d84191837322e1003e21d8d30800f3ac40108ce11112) (q (ReplayFast.packedGroup 6 0x7940e9860903720d543c985a710aa01442db41dd83e208340f481dc83e318240e941e983a62e6c87585dd178107760dc803f148a046c0e98b9b03ba07a44e08e73232907a60e9860d03cb084455941dd825206e60dc8bc5173617940ee81d3163e19ec34a882d0efa497c03241dd83ba2f140dcc1d3039206e20eecb9b09ee2eba0ecc21505c61de43b041d3963e2e6c5df81cf8796180c2f182150b2e01020e6c1cd004a2f120e6cbc50bb62c7c0e68529156507365e28b1f046219ec2ed93a12c4a0d5c4f041cb963e08c434285a922722ebc09d83150f12225401f81b993822c7c5e081cd177e2ebc09d82310bae073c0e581b927ee4ea44869092839f2ebc5e08b1f17360fc44d341cd97822c7c30485f517360f0c5d783f1265a21da0e5c5f5177e14143dd92f317821a242eb887b06ea4ea485141c98f76182472886d708720ebc16c90ea838f2f044e08baf0c122e6c7398b7f07e5071601f8217103d070608c8f0b295d06e65598541008106c65548bcd158d06a6882910108263a6a0cfc505033e149c571896915fe06a465d82190ba2214c5e2419f8a0a3294282819f1a221abc41292c1150224645b841ad822a2a020cfc505033e281a0d4c60903dd067e0cf8a0110da18240f789ed0cf213bc0138695105a263c67d8a04833f27b433c84ef004e1a5441687fd140a43cc106897a832336cc0c8419b86a603e42524191832213bca1f83db1141064627784db09a603dc332860928a506361c186be83170dac012416f94520c320a4cb9d0c5d050e749814b1cd5050683a85a0827f05f44bb4127848638d208fcf771f02090471f410b8aee2242084c94711da150c42940fd803e22a4446897d12ca252a07ace53245a1074270921c81e3076476c40e5805a0b42002c3190009038e54c8dd481c307ecae840dfa9ea0844584403b842a00ea06bc169227d001600080051981034e305854f05121954069864d10ae321c31840cf86a62bba05dd063282d02ce05f80c3152102c605f80c901862e5a056c8af18ed029e1188000814b4acc1938609053e585c1dd8c588147015c1f38505125501d680a90270482395a031cbdd198900fe031803f0b1e2b72031c05f0a32018c6338b4718d2175c10a8be718d5018e03a80630a32017a03ac05f0ad619642594063968e5324b3683170001017e02f8c670dbe31b202fcc6d004e31b4032820d0eee2d1a026c60f12e1010e9f1882d0efa017a008c5770c22004201fc04318ce181401f8c6f0d56085c3a68b468087018c13d804d168e010c634404d8d1615ec0268cb480c731b45a38063164215ea031cc6d168e3094634403f98d600fc63680270422018c17c8287192e0b746338609181a31a42bb93df1121018e01f8c6d004e31ac356806317be2e9c1b6878b18d215dc5a38c6d00c62f7c1b6878b18d219dc1088ccb2cda2cdc1a4878118a6202c27285b8807f00fcb2d406398d6212c13d819114c21804356821705c6277c155881680b7009c31d403f9f06314c01f8c690c3645bc3c593a9259e2d1c5ef8add13be31ac09d805b032229840f381d7013618cc1028f3e80b7206c9f7922e807f016c6338609023a248c01f8add00c32e74959405b8b52277c6298b4727522fd42eb966d06cd011671e8e8a807f314c02286730d1631a401f8b46808b314c13d89df009a31a43418044809b4b24304857b1ca215fc1ef84391eb61732022cb4702762cda021cc530d0e00fe59b813b13bd00ee10889a2806f2ff46628aff10962f12019c23b0d1a51aa010c8c5278a5302008c60104ba0bfc196400d803e024c18c802523d6252c225897c800f33044938002800b24c43fc4003971e4742000c00d21d2001c8b98001007645e4001917708be3dec5918dbb075e014401080331d62102c002901d006e036c03a870f0e5a061c58d90cb01ea047c2568010807745e40019177014600041d7928929f24c24019917911124604000848922fa00cc75880db0b52016c00690e9000645dc045803b03a645c201dc38f287616d2019c001028200ea000d3a9000100460d683ea801f0cf4b304001a11245e4002901d01e6000c8bb91750752018400690e90116008401f845f08b23dec8b98051164636d458d8187035e432c0e4800f01b6038475891630f2e0a4414e917b22c24434271800103e20a92007c1c9000a40740799175001a43a40019177001e1cc49b6934b18fa05bc159851d22fa2e54246918105760b048b1829122c1003e0e48005203a000c8bb917508ee018400690e901160084b3584e322f61e5c7588a2b006e01d405680330e190036010803f001a071c8bc80e501be3dec00391731bc2061c0ee8753002245e40728f7b000e45cc01f8de100a24e4c1aa800f000645dc6dd83af019e0f9c2a888988023003c0728f7b22ea0044a2b8a2a8023000c8bb83a927564dec8bc80df000a40740108ec30022523c758400fa2f2000c8bb80a3008645d420580e51ef600340e38005203a00fc21c843b22f63ac4052800e8087102c0728f7b001a45e40e3800322ee008401f83a9000e45cc021917b09ba3b0c3d68755014a425a021c40b01ca3dec006917901be071c010803f087e049c3a980a503b9004600684e70099003e01b8deb275a1a7a006c00322ee00342379178801b00348be8011014e46040219171038a) (ReplayFast.packedGroup 6 0x56c4d4419198ea045408c8a2e829f3fc480981531f8d01566108c8d029e26b43428231067e0ad40c8805512f24c2449b4055829e26b4646868504620cfc15a8191184201541919437061506461ab89ad17ea08f46c189f71be20d8c0384055829e02d44d6833f11b21e044058801191a1a1411882b5184217741e0859313de01545fa89f7074a27ca02accd5135a30848cf80551c921074810405586ae117409484d100aa064409289f701fe0d8c5c58070867f053c05a898b1842044408d89dd067e06cc610433f99aa515c03f897909ae03a44388892829f308464685dd016a01cc19f834904620d7466a807f12f24ea405e80e9047629440ac814f20d90d760888351047200b40a2874486a33af40a793a91cc10d2608a8a30867f30840398c8d0bba02d419f83490e6a08e419c8ec0869301cc2ee8e58867f308466a807f286e02f411d830b067308c45aa430ba0464094210901e85a3167411140b58f7602d4646427f8a8e085430183d1061509160aa815b1f8d087612288b8839b085416841b3903a4c2421341af94861e920afd5e702bd02de50f892b088d02d62d48353016e4b2432c8689039a1b3499682d5043a0bb448d93a927ee183c13f81f7041a0ce40d381b3035e244c60f80b5188227bc4fb83570c06175c4eb433985da16a4366932d06a609fc0fb81fd238d09fe1d68cdf056108762d480b725921a2416a81cd0d9a09fc10e42d5817a02fc178918484ff16a4129d269003a3cca10ec1cd0d9a02dc31a82f1043a36d4223421d8b52073436685510c6a1a9c1c5839725921a242a78b7b265a14fc32c865d06a608742b5888305aa09fc98784c104a50b564f7803b0f86175c3b5427fa6ae22b2129c9c31b9508766f2934f1cdd073605b92c90cae1a242d483ed01f208b44a8819b8d4e4b2432b83ed06a6288c344865b045a066c00e83fd24d225aa0cdce4306a623146a3924f0c660e5c2f692fd003203fcaf540b7816e066c05b801d00fa16a4018802b18424c244ac82528337007403e881d184102de13f86a70b52308405b84050336154427f835310b23354a2b81cd043a50dc03e8ac3071a290c00d8a51036a08c44638f75153d09fe2d48c21016e10140cd85510d9a09fc94c8d4b084d09fe2d48c21016e10140cd8b1505a9066e1a985c907720fb416a83e32aae066a05bc3530d4e1ad436180b7040e0ce422a83b927520e343ad897f04fd0ce636183b90ecd033e18f8a430476534c067432f956a2a6a196c35127810c8e4808aa5085210748c3431f9486534c1cc4315823604644c54309875a01244dc42e196164a2216dcba318950b6605b964c85a3084457540fb97f61ab436f863d05a2009c07d8065041a3344aed83db00ca17ec83b80a485a3085c277802705a249d470c81110782576c5fd83db102a03ea168c2d109f6150c64242d18a8627e2167d3d500e104d60168121020204d2122c24512920b3c0a78ec6848b3bbc599824b048a401a167c94929410116022906c859308c44d542bf85ce188c31742bb85922dac15d8b3f042a0afa164c9af0bea2cfc964865b0cb21a2c5aa8e1725622db427c930917c90afe1e5860305922dbc9dd950922720afc2938a328593085c01f82c909de12c2164d43f16e60b1e35586bf176e1e1436442c182320c2215fc115135d0af61e58bb6857726bc36f8b71137e08545b685d7057628cc08a830d0f02200430192f085772dbc87988050f0a4f4c2938070818f031c0c493d4856f1adc1f681930a9e53b215ac2f716a62362159d269262650fc18e42ababfe1142153c0270d2d0a962b98041042a175c79e40f781ee136a150d25b10a61afc16e820d0f2a1b84154429d8d161a741e188668353309c0d44297a9920a9a149c547097d09ee242819284eb0d7410b426f8d9e179a12fc70b2679095e0358b2484ab0bb41394253881610b2120c549160504f6343813c845b02e41bd421d90b233f403f42078d6a02dc4ab41efa99a05fa0a4c58f0c1a07bc0a481f19ca215ec36b83af05b107be03885f50966085c32c86730d121a2c2b5887b041a07c410381ef1661081e9e9877b0f0e27a20f8cb6d198632fc2ff8dd883df2dbc5b9861110a105262c78317121e08e43068001004a07a43538f830d42197432c856b0b3e08340f7814903e221ec73481fd851e18d20a4c3750b6a0d3421a867d029107c600091d100062db46618bf9048e28820f7c439078507a68338b7083cb085c197803e83bb15dc42d41cd95862bf20e5c5ff2825071e30481ef002506e610c85750c020be412e93d327761e042478813018b2f5423085f680e301c40e381b9178a072c5df80c5213600fa062c1c703722f140e58bbf1ca20f046068bc7095a085c06241cb8bc22c7a0dcc1c700e207244df81b9175d071e5e081cd039627020dcc9c1038a08545df40c5818a2eba038c1c7178a06e4b388b9b03ca2f042ec86770d2a20ac3ed883310161ed43b1882d0fa2077410b803f11be238c5d7825f07e208bc95694bf078a0f3c07981d100e207a412a843704ae0adc11684731e4907a607988df11c601cc65087310df60becaae407187e208c42dd825504a616e415d848100e215e49a241e58372071c5e2967103ba00fc0e98c0d1ca2004c1e084911489071e0e981c703922f020e3c5a9038e074a0eec1dd041a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3436780f70bae13a40df80f9072e09dc7ba8afa81ef03d436786cd006a1a9c06d943f05aa49a400d8045005e00e412283ad032e2ee49d48b2f016a511c0df80f9072e09dc7ba8af881eb00d4a1f82d504a5036e01a8609287e036a028c045005e00e412293a900a204ec85940dba5320b5466f4051806a065c022802f0072091401a83ad17724bbc8ae4039806a0eb4035802f042e50fc16a8b2f0072337c0288bb90f8600ec03a80b70bae0d848ae914d202e08c422d40b79366284402b89a480eb26c450789a300af1aac3a6405180720a5a01ac02f006a182496492990cb2050414f80512c7a163c1104051806a4b2432c829f0c120f5c4e88f32806b00bc01a83e300a20ebc22240518d4e00bc01a83e3016e4b2432e8147260a05141f5801b00a208e45dc81f7024e09cc01f8a05140244e42d94035a752111c017804509fe109c2c78c330446085401a91490bae22fa01ac4ff042e2754619821521064524753813b108e0534197402f805e053c01a802f0aa20d4c35392c92a42197432c868b1446083c51e8057075a335401c8d591af20f5405c8cfd25f206bc60d82b3067a082a02bd2c90d1601d40d9805680eb00bc2a892c90d161114293819a80af1a9c01a92c90cb21a2c2b593a913422754619823903ee0e5c10a8d44806b00bc2a88353006a535c269859d14464b2201ac02f04464b2432b8a12805f00bc01a83ad1586012419385f5166a210407b952109a900d6017807500ae1a9c18781b7008a0df4964943f2a42195c34594c90202135436686d101ea53341118a1f044a0f9c0a281fb0816049c9a1815502664a7467f80bf251a3784516817f21de2f6c690838b1c6e230c06d80348267015c50f844507cd03d603a9521005e4b2432b810109aa1b3434594c9287e0c3c0db80450bea0f0c2c78de5028a049c9a189d515e603d42ee8a02824f0ad435341018e6a210426888290b3a565203ac02f2592305c32d865925622102017c30f036e0114a1f802f00ea4d0c60b810102661a4c10a9343024e126c4fd4133a2b6452c7548429088e2752093c21513f6495c5054075805e305c03a8101965e356405e80bf0f762fda03ac02f0d2601d44e18d450202185c176871c82031eec09340758d4e1cd422e804513860e5c199928d26b61eec134823e805f50fc353830f036e01143368323064a0e441cb838b067e1eec01783dd19ca01d40d58133022213440928d85020203fc2fd83430f3e1dd49e4807082670c8c3538325067e0e5c01783dd19ca011418781b7287e1eec2fa8391071601d410e81550266059c9a183c10eea0d243f382bb02b61e04400826513f6164c4fe4349a5821ffc0ad89b10b2626ca0adcccb00820bb44d141559322265c4c68993130e1aac2ad4075a61e270c0838343026639dc51389891e0e01d40ad908b06a100be3dd8325067e0c8ca1f830f036e4c240aa802f28b22bc426a86cd2531055635383250716081c336845d09a2555c6c285990ad500be02286a7043a00bc9a189d502aa280c1f8823123210cfe3dd94d2864b0c9496495210d16290c11d823906661cd44a9839c864b07dc191d43f00721eec16a430f864615341874323a9ae0c242698639061f49dc96443099b8628f448b84d4856b23741cb8c1e824f06bc39a8238823f047c0938e3304923db2093c24f024d0a5e66f8e9684cf39241218e46805f011435388b9072e3c1c9a1828103be23741f88073026200bc78042578bae13a2122c4f5007d06ae3b4876709c21c820aec85300e1055659f84f9135d053ea6b9476816b088c7ea901302764bba02ac20128c901163dd814f0d4e02d40d58045041a05741188197299a0514a64884102aa015446e8351072e0ad202ac1550356011411180b510820cfc02a898b023626e44ee83dd182d05560a780b503560114106815d0462065ca6681450446532442095831c9240947e4878102aa202c4f782670d3105764d6834916ae180c0ae41978612088a0a7c1ab008a088c18486a7016a06ac022884113e229c408a94cd028a532446e839708f101160d5833f016a4ea4192814f022201145388b59192a23642a582150f061d2ca1f8bb905aa2bb4597809b115a065a022c14f022206ac0228b570c0608540aec5d70f7901160a78045165e3564639404584621a9c05a814f0e6a08e419f81ab064a4ea40ae832300890576456815d1d7a054c730415d80d6092c0ae88b9072e095a0aec15502ba41b41cb9086829f1a9c05a833f03564ea4192814f071a0c3c1c98397048a29bc5ab81150462002404d8aeb052e0ac469e86cd0659091610a85d706ba28c4118860306c209148ae435d8bae085408a9016861f29c45ac8c95022a08540048fc7201a026c1878aed052e401a0a7c0b5067e06ac19293a906ba29c464a8115042a053a1b0c5d7299d0d7605a833f03560c949d488dd00d60d741a48115046229bca688bb914350d760a781cd042a0a5c5ab82311fe640940a98fc8864b262c4f889ef0bae2ee4439899e83574b2432c856b0d4e0c946f281452992083402a80b50bea04a4a1f833f0c1206ac1ae82dd072e23744c5899f0cfe21f21aec12908f2222c60f88b30136262a10ec8dd072e087219fc0b5067e01446f08ce518e50cfe1d6844700a90c8e1cb81f6806b00d447c430b847a360c5218df0856b) (q (ReplayFast.packedGroup 6 0x18ba085c10b0b1e065ca028609023a27440cd86b308d617220cdc19b0bea32920cdc6090cde1acc2a98e79194a3e0c6c28d02832f1824337943d01f2154c49c865900d1042e3378c31181a1a24a288c2d0c1e163c6178acd02162e641b6834b01f215f412f959682b712ac337891f1e61053e012814d01f618242c7897b01c2083401388871bea1a6c416877d01d9053636f8c9e82675784280412f920e2d82079d1f128ae3e8c66a8dce813b020c0e180f310764c84398936d24a61d4c04e82df03b503b689c830681b71594564408ba7e2196c1cd839901da022c06d82e918fe03d437a853d0c4232ba07ac565181d036e346831f00021a240f4868d0dbe32dc1188b6a8117022c1cc85550dea0e6c07693f117d1022e346831f00021a240f4868d063e0b9434480db01ea000411886df16d6182404540f58d121a3466086df16da1a343448cc10cb20bdc57d8ccb24961e0c61a87d7196e3a3c034829f0a7e00fc1e084f32851036e18f80db19822bb45ac82110bdd036e19c800081a7029c5ae408b80021a3432c859f01a629ac07186e70115034e2b38cff011747d42d891e281130c8409481e701b603d2043c12f025102161c681e68107034c041837d0049020e06980830cf619d4042408381060a9c06940858106034c36f88cd118230346b4895a810723fc416813302b61dbc04280890106078c043889f2bae08441454087901e1dbc042808924de0532041c78f0e8e020c36f80d28107034c041808701160214044814f124a33b4442854f02f23804a1e8d150c9a19546c08d73090a215ca7f818b052a0baa0adc82d0fca203c06986df010e02244a28973248e19140e5414fa1ae239a0a6cbd5114904ce099858f01a618240a3814d01c201920a6c0d3004e022c04491ac828f119c78f413380e2053c41640d3917a034c04380850299034e4408967028e034c07c813282ab046401f413382aa04cc0698087011201c40ad833106b61e3c3ce838105c6226a0adc0870112381c455415581a6223c46780870112381a0a7c78f21ad04ce33686b30d1204ccaff894c8267034c3448087011602240998229219d04ce06981330d6619b40d281a71c021b4a099c6890116021404482291f11034e04580850112034c099815b032e05547c489e3029e313c381414f833a034c0aa8085011602247c4815b029e3e94a778c0a829f022c0aa808501a6053c7de819703363ee20a7c0d3010a022c0aa815b13c64bdc7d2819d02664c9c7a181971f72053c27384e11f623edc6f18fab034606ac43f8d388347278c042808b1a520d549b993c1087a068c9a18bbb1c7506ae042808b01123e242e18f7f1f7616347b8936f048e3e4a0cec13302b6034c0aa89e3011602140448f8901921c0a0aac15b0266067406495ff090e0ddc0aa81aa833b065c0ad813301a619b40428089033a347c66b81ab036e1a24a878bcb2c4506de042808925ee3e14044808519ae4c9c7a08f8d253a364c273814e8357065c0ad8abb06ea021406980891f22065c55d8f8d03363e120cec19702b604ccab58abb1c4205560aa81971576034c04380851eae3d647a6819b8dba25ba0cbc13302b6034ca7692770cda022c0428d2913c64bf4997946d005a19ac2b38085011602247c480c9091a12242c381ab12b5056e0ad819702664e64069808500120d54a3981bf0aa200fc08c886a82b7034c0cb813306aa066ca3981bf0a7e021c04580891282056c4af419b81a6021404589e301123e2419e8fa50d6e0d5404193c1173a06747c98f6906fe23fa0cbc6b701a6065c0cd89e28357372411b8f7e832f1adc09980d306aa065c22a819b03761544ac7419b83460fb20cbd4732731053e47d893d06b6235a069c14f1ae2034c2a783ec81a7034c0cb814f1ae2021c0458089033606ac68382992c0e433a0d5c217010e02240db81ab1c1a236a0d5c08701161abc0d58df8836f021c0448e0d11a506ae3f583be833725540698197029e243c344808701160224b038521219d034e0a781970142020c043808b0112034c3059607219e0a444c24197829e065c30580870116022415b90cf052218d20cbc3550c1622ec0a78d711426021c045819711ea253c4968df90fda1e5486b419786aa182c45d814f1ae2284c043808b011223fc4a08071007e55cc198415b8bfe32ca0a7c1a7029e0fb20aad59125f9053e6b893cf0d6a1adc0a7800f04f201dc0649398829f35c4992808b0112355c6e9940d1b12375a0a3c14712ce21ac4a0815506a6053c2a2888082ab2504499886b117a04ec0aa893312821adc3598d7112de15a499393c282ab05547008d0482ab24cc24d802f09de021c045853f0a4a1fb43ca90d700e2056c45e86892b2e15540aa415b92de22f4499853f005e13bc043855902ab096c435414f810e021445e81951101051e043808512ce051c44088bd029b152c0ca886a828f04cc44d8087011203e470380708267153c35a83ec824f182c4c2410997c22b02080c0a7119503de18c862681eb4de47fb40db96be281a05ac57f1801014613a8301003e01941068d410cee0422022c6bf25b61e1417c830d04222ae201cc61b0c6500d618d8a8d193900be3dd8035287e00bc03f885911a100be06d8051287e1a9c01a83ad032e2ee4022802f007209149d482d5165e49a405a801b01ea) (ReplayFast.packedGroup 6 0x1400581050cce01a2082c34d121e15b4244848d172621ba044c64b28a1002e0068005165602243068b830186002a044c64b0b95002e002800d07a618345484005801a0d342c7860d000a1684850800b00d2022479c865d0d1604141d7928929f20324319810f851e26f2082c319000200941a6867d0b9618745ce8105048e46cc8d884171871041607988888113001400580690c1a16841a6858f07860094044810510c2043c0fe84b90681048e8c882491e05043e18c85072c1a21a46604105869a18340a085a103fa208a044c58f001a16d4b1d945080d3243c11c860d028242841a6890f26ba08041a08823075e06f2005c00521420f5c30685a1001a0d342c7800b00d2087c169837880d3002c00280690245002e002860d069a42841eb81410b1e00344888c19188e05d494b826b121e043c2c78378800b183433380051cd207f432c8005025a1adc337857f0cca199c734826b025e002c054947d069a19f4623817b01fe0414006858f0e0e022437e8319120a2c1c820412f8b0215fc2028667000a39a413586590cca1adc2c7866f001600942598cc1187232445ff8b70825b199c002947d069a19f432c800d02ea311c5bb95f900250016006858f0b6a199c2bf86590d6e19bca60857f001a0d3433384350cfa19642c7860d0c5e0bbc4b0818b09660012006c60d0b1e04b408e8635173a1f04006412d8c1a41a430682bf121e19bc144870526b60d34963853f0b1e1f040128319198204b4053812f169e2c1c35685ff2ac104be0538b80824719bc2a98288823f009c30940fd95c6005207bc35f05ee1e843c2870918e1034e7d38f7d049238e2044c34d0d6e154c9e04003841600940448c0d025a047c069800306ae082c07b83c10112005410b81230fa24aac0978b2d153a03f45a64123823e000c1ab820b004a02243ce8123025f08c400087c10631048e3e08aa92c3a2ce208fc20b004a30343e08cc081a7082c6068089004a1f0406940fd85c6180475640d38632070a001c20b01ee034c3048e290112303400a86b30cde048c09780f9028e07aca0e80030786318c1d9963d255257441a086d10a6a20240d086891806220c08f8165184203f40c78bad0bba32320d0c025046d0596091812f028e0594001c20b181a182408e800282cb303407b83c1025e03e400a803f0416125c0b282170112009409692ab0f9e1f6c09181470c1238a4359866f076658f4ae883410da214d42aa82370d1219ac2b8822f1e3a580459f416596da090453e412f981a022410580d30f82009418c8cc1191e00041ac81b104622ce44258b26825b13bca1f82368247082c0698089024615ac32c86f10de6188c94a82f303ed048e105802501ee182471480150d6619bc6f2859b048a0ed2090c7d90f0a0b3a080c11d01962fa431782cd0de103f65188a4b143604bc53840f78c12167c32c8c0d0b4e4c1c7a38571041a034c31684430132183c6108f1d186a2cfc11880e38d060bdcaf087810ef6202c3c385bc81a71824071859f0cb2034a071c04b25424aca069c6b30cde169c2cf8665243d02462b080810b4502263048e7f181a1d22001c7c10632009400a8609265a3304001865b0cb20a7c67f80e30dce0242001c7c1004a182499683191982040406980892a92005410b86f10c1e188c95980e719ee03dc4b583c107ae0f7c67f84ef000603f42f583591756584c41a40fd8de618243788809002a1acc07c8c1901fa075c096950d299503f6987814528b200b454440898c124cb401280150632330408080fd180e03e404440fd8c1212dc4c24091a49e022202dc321004a05140eb4015a566094c3048861002a41dc1ed87071e8e585a00ac60910c20474228825f002a016c2a684a10a76336c287830880b7005410286090c5a186c12f877500a2143c58e80eb189101466108f1d1c3a016c61c40158c12094c316861b10c2097c359855102ee3a3c048812302420684287926102ca06cc70e8051187a15ac00a859e8123024430480e701fa06d2073cd5101ce36d42d340fd84be182408e886108a2024413280fd040a126478a8177034a4c9c3db827703ae2174afa42058c12047412f886108a24a240488265040a09dc07e8c390c1204749f48cf710cd09de0138269a3e23e8c22f91ea81fb023446a884504ea03f403280fb1e7502463048253023a18b430d825f04160b6c46a884508d205dc028c05101210996105825f064103f604781b501f9097e10587c084b7107c2088ef8846f0c6411b42538416009432c86090b4209163468689047f0c64a64823783d2000210ec165041f37940be420b8c12082c67a8be90c59082e047857d28090826064836f0c463f7a0fdccd10c6e190c9cb412d8cde04b2041c0830df1078e041872883b7020c9bf41d7961a281a0e5c3d1042a180c13f86470c921654ab882928387034c66041b78696221c1a041ab8b6a15b20d3c5d70b2104ce09987c08347181410c8f3d2bc104ce36a81332bc906764fc81d717dd066e344943b0c362a9a0a7cda3093e09e2099cca706da02d410a8133029e186c968414f8c060f2c0a74133900a1e14099414f9afe587c656412f8bba32a205acca7029e02d40278ca50d124bcc085c217190a00fc09789f8816b042c61480b50c124cb43e08cc10632029c5b34197921e1824104916905ce))) (q (ReplayFast.packedGroup 6 0x30cca6a88050f0a53ec58b8051001630cca6a88050f0a084c18685d70a7e026c35b852d1a0a0d3c2a58a4903b220840ab89d4818b0144062800b1865031635e82a481371b3c36686c100a2034c06a858b009e0314a7a8ad901362c3c626884b174a275407c8a5d136a045483d40c5818a08542fd8f1d104a522c9608111060e191c5db83d10782035410a92c1060e0bd42c58223009e1b3436085fb00a219b401f938f1dd2035c32d856903be116457a915481af035410a858b0446013c774856903be455a062c0d5042a026c5678c3717b238148a080f91735026e36780510d821b349e086cf0d9a1b0402880d3018a2b5404d858b009e03145a18c4d2bc60bdc340877b0f0e0c4c65189d48137162c02780c506ae2d0c62695e306c61e045d0848f01f2296c70289d5013621e40ca825902ce4f32062c6cd0d8217ec02880d700160cb4619821513aa30cc2ba8f1d05f24f4c9dd92bb0ef61dc44088787018a2a6c12e8bd508c62e7a062cc330aea013c071825d0189038e17c8ad906c6333206bc0510d9a1b041968b9b01f2014436686c1065a17ec5678b3f1c0a3c743a640d58d9e014436086cd2781034ea958c3280a3034c6198051187202cc0098e0480a3014406980071865034e36f8c38816f44c442c8eaa80c7018c059c0890049018e03186890145018e03186891975018e03186890d1a330430182a4816316ac35c82a480c71a243468cc10ae6018c5a78b5d0117175c0f9406381f61a2403186890116028e003800281171ab4344868d1982085c65d82150bae56a2019c02106da0d2c019959701160db41a58021116100ce010836d069600cc1fd86f10117022c50a403386da0d2c4584021804219b435986892b2e24e4298855706da4b541fd8333006649b41cb800b0b1e088c0fb4021801602cc05880211a7e013ca6c80990d1200bc33686b313420f8c89184c51b2902467c18091072e2fd4a6c81f6804300bc05886890cda1acc5fa94051f060e3496a962f004202dc1b28a1f0146110a05bc689185607dc0748be88167543c1c68f8281631e2c1c68d0c814b1abc1b840958446035a044c58f00060222045c3970115024666c8a1f28ea355460240898b1e285a036c0f310cd018635988a708ad0046983821c8017002c001808927520414304806103924cb4959800b01ce17d4008852d0a220254094806d1bca02440528001027e2cf2052c6090cde3614644929e81230044048409586a61b940fa4091820a182429680610bea024410b803f18f601c2048c1050c1214b403081c9265a17d410b800b256632340488a9f0422181c0ae40918c1219bc05382311b0a32240f68dc08023002c0e480030122002c3048e29020a01840e485f5042e00bc27792b30cde514430780110ad6169c3c9865907821a8412a806d0f3200fc89c942914a61f5408c8813140a27e40ee8a0280db002c3048e29020a4acc03085f50f2615ac32c86a104aa00bc2d383c109de085c01f91392a36294a008c0612566041430481c9265a17d410b802f09de002c001820d064e3794052934f078200446c7838b07562c3407c8a05131e17fc2488001059202da008c061020a072405283c10bea002c6f2934f0c12030c95980e1260e0c9c106945109161b0c714932d005e000c16e866f1be200443cc815b0d3a085c277806d29320a040539587016101b6502807126860a1c48289988023182403092b3020a002c0708e291be2072405283c10bea37949a78327041a5144243848b0c1e11b499680e7081600bc277800305ba4a340be8011140a263c038828709222672008c217021200440c88aa10011004602c8e3725fe00440368009203203540f1845f0f9a41544268ffe80db22dc27483630fc229044838a3e802323dc0698f6300da22dc3c688b309d200442bb823101c62902036c45f2089018608292b302460e4430480b300c2002c0018b3f13aa38a4739802f05d219bc0e4850918424cb4963813b0292077c6c2806d183a13342658095223a0d8c9d48df113763f5a091d2b3020a018459f82e91a1a08ec0538c34816700bc1c4838b0d424a9432c8a230996167a030c1050c1239cc0178061053a1a82030c6090016018405981c918ad02ce08292b30cde182473980b3029236141c8800b005e000c36b932d0a124b1c265934302461eba059c105256604bc1c580b2825f182473981c916fe219a059c12f020a00bc6448cdb001618249598e73029201b407381c916fe38a417480030cde4e246c284cd099644749d48df100b24cf45e78e7704b602ca0a4c18326aa081a097c105025b1424017412384b6048a082c5192566002ca2880030e3102ce78190a902a2440a058cc5b16a102463048b8280d300bc9e54061803a4c1c4308854801700140a44007921e18340038261046a18ca003c58f000a0c64012866f00160dd449391d1003e001c034898100c101a62bf858f063201a40488c8e80d30c648e8800105de091c8d7400786ea249c6f380070d1e1f7c034400b8b1e0c640008025001650ec0f44069800233041ba8927000e474446285af23a5002e005860d016615b2005cc0d000a065c034860d00160ffc154811d173901a63068069223219642c786d10cca02c468182ef023a2c4c08040b18ada02c411940698536340a005c58f0f82009411f4005801a) (q (ReplayFast.packedGroup 6 0x4401a4045802201120cfc011033d00de008803684ef00446604169802205a2138c0112c3509be00886fc84d7004473142698022333a132c01126f1097e008886484b700444934255802225d2129c0112c31091600884de84830044aa4423f8022453a11bc0110ba108d60088d108467004464c422f8022232a10fc011127508760088902842700444c1420b80222d72102c011176507f60088c9083f700445fe41f580222a020f9c011144907c60088ae483db004457f41eb80222b1a0f4c011115107960088b7083c700445eb41df802232720eec011199107660088b84836f0044641416f80222c9a0a3c0111751047e0088a9481f7004453a40e1802228ea06ec01114d102ce008892e80db004466240659b16010a013c4a10085008e10082391486008a012d5e127a605ba008c0250b1e037401380650d220044a01806080230374013806500da02cc07080110eea06da036c0dd004e426c0364027804a163c06e811f01662a2c03280fb041a085c0138df703f6051c55b411f8d5a085c013811f0bfe547208fc0b31622085c08f41b791ee556cb18879a828f03e4070c02501ba009c3048065216a03840db814725660e2c13441cf9dd2010a0daca470205066e0e78a1282cf14d4021414991c2010a060c7b929f2336c55d8d3881330264027409188161a2448a800b17ea1f04048858f018102463e08689122a002c35980910722520c42c814909963012048c00b0c6617cc0488cb881fb58bc31092ce81831c74111840b0d12543cacb8357071a0e2c03881f710620eb4994943702ce03040da80fd143904e634486b303361e2ca1d861b05ae04e40b28345091205320e9c00b196d003e156800f0369073e17693bc832f065c83741b1a3b6475c28e90d081fb073c07e8423081a3ed48a98285238503f607e81b1082e3ebc142914c839f073c0e98411237a451c1428fac83a747148ac82851f7d073e7d991c1050a45420e4c48b02f5071e23c8251049a4c4472341c380160f8a0d8d145050a3ea20d2c00b04450686740851d1de503f68df84172375018607e81c680a30144030419d80a2229a0a7c051029d065e0288e12832b01443ef418b80a230fa0bdc051182505de028889682eb0144138416b80a20b2a0b2c051089d058e028826e82bb0144752415b80a2177a0a8c0510975053602884ec829301446d8413f80a2446a09ec051066d04e602893028267014470d412f80a23612091c0512879045602892f482170144a35410580a249ea081c0510cd503a6a45951f25dd038eaf88b5681ab085456f40a98fe2013a044cda71cfe08049ad8221017a1db2036c0dd0d22013c03680b3002602242bf80b31092009c34d88331016079453f8a8314fa0e945194089804a037403680d501ba1a4403680b30026013c30480a90b4a083442480270166556c34a882d0efa0222054c0dd00da1a44003860909390226af081e5146501b606e80a90c1202242bf857b1ca2009401394031bca089c0fc80d11e7218b42e080510db2013c31a806d14e62072044c0dd0c1221840548015009e01940128c57017602242b0859b0131022606e8609015200543488065004a03844308c57004e004c2cf80d10db218d416e8089036e00443ba80712c6254745808287198d0226028838b0e4e022426591f281770bc4542408981ba013c27780bb0111037636f897b041a17bc5b540bb9c4a0192044c8ef1eba106c2198edc8087010c0278b610112073c64f40b58272013a021c08916c2010c06e802f0a0a327c20580b5017627ac6288119039502ee17b80bb26a6316c08c827e81771a0410b8043005e13bc01f89f9027602ea06ecbef190a022464f80dd13f22d8409d8215127d0376044804301d2329a044c00b0087038c6528089194e009c021858f01ba03ce07c807081db180c16340e780a20a2206ec0e700160374074c133193d037653b8b6101ba067465380e90efe4d0c29140e981ba272c06e80e700162fc40998ca70d56293c5f985fd149a045410a948a81cf0374071c02519490376071814d01c603745b38cab1a2232c402092c10d5a17f441240e381c6014406e8d110b1e2bdc3048b670e82039c2a9943d16821d32073c58f15ee1d0400a8b8d0e99038e4bd820d0bde2d8206ec0dd009e00bc2778c8514ee2d844fc8115123204ec3c1873b00e6058a06ec02f0a0a042a06bc01d25410356728857b0b1e248204dc16b14f10146028809a81a7546c01f40c58b62040a04dc8e90cda19c419a40518cda0c72027c051018a026c02781f11865013e02880d3042a162c4ea802f1842142406a804f18762cfc07681d30ef60d8c2e940d598420144069802f09de013c04d852d02ee15340ef8b3f14aa30a408a84ea81070d7c3c4879d109e4abca0f813d070235d4abc82c501ba157404140d380a21464062cc3500a2002c61985d7018a3c7441f8790818b034c06280d50a8602d206ac04f0a7e026c02886b51a0a0d54568404f80a2002c02740c581a603145a28003009d034e06986bd00a203540058c3301c6035c61182150ff62014920880d0f0a0c344dd80510a7e1af41f686b517422e6428b865281af01440058c3305f21af406b40e380a2002c61986bd155a0be406bc215294e308a06ac0d30d6e14fc04d80510cda0a24682834f0b7d034e06280510016) (ReplayFast.packedGroup 6 0x16e314815e80a3002c03040398006461201ac58b100d00ce33181648023000c00840138006004a00bd4d316761f72001c003002d00a60d4804e802b220c02c801502ae052c72f82431cc10056133824f1769003600580068007000c305800d0c5a18d43108b9c8007000c0318689002a09a40148033033e143a019c0350006018c32e865b0a9a37a401986eb0dce18cc6cf80eb07d100d6014803500061a240318015007209a432d8051033e15346f480330dce18cc56494d300b501460018063002a197401a8051080e30140438de913421bac373891d0c7d021e0018689078200d413b8063002a0a0402785d500da1ab413480f9046a42ea028c0030cba196c07c86210c6618b4366803308f615f46fa817f005a2472019c27b179100a601a8029006606cc02740338006196c0318029006618b436684d50d1203e41198d9f00da00d413b865d17da37a402184c9170d00ce01a862100a100a601a80030d12018c00a80390052000c031865b0d9a13543df86cf0006018c32e80f90dce1ba46f48343026a05fa014d3e90c5a18d43108cf6800700d40018029010e1b34019815a810f0c5c350809504ee175c14040298226047431a8087105e33dc01a80290cd202e404380030f82016a043c63506da565c17893e51521016e1118319113900a601a86b3031600a448e8df50006088c01a85030f8205a418c9137227e031400040298052044c01a823b0006016c37795971b22021c31a8cf7062e088c44e40878006088c01a8113047618ac18b90c080b7000c089802901f2016c1b686ed0c6657b423d8cf7006200b400d80350d66062c0a28c0528b626841f592f30375016e07c86f1010e1b3c02d40878062006c1a0813d1829016e31a800302260d2c17980eb00522024018802d006a1acc0c58145180a516c07a81ba80a325ac58e804e801b00341a683848073007c13b806d050207a41178577034500ae18285890205005e01c86890d420c5c01c8689006a00bc00b92f3009e02443504021844613c438e8e470492401a00bc039025a00e43448f8301fa005c028802f0d6608240a78021280a010c00580350ace579456480cb0dde0e1c050863504461b3401583ad2652065c056933d00b602bc2c288b30d95016e38d8257288d00ae077802b283a02ac705844280571b3404f89ff257a51fc0b1401780721a240058035138a016c05180b301b64bcc0158a350a9e005c043802115920d4c0d782230eba02b45de863301de1bb404f84a7249d021e3e08038802f005c141812b157d00ae01c80db0d124bcc059800b010e039400b802b011a007c43183eb20ae0024230904a81cb039c01c80f501ca18cc37687c1004232e2072c0390d12271431580e525a903d65488cf50f81039e01c80b301461a244e286f30a721ea40728c7881b700e434492c900721a2405189c501b64b543d4863301cb2b2499d40db806a00e43448509094202cc66d86ed0c46271446a800b0a9a14ec0a881810f8102e635981150a0502ce34486b3033a0aaa051c0390143163c3e0405b80721a24114858f0965010617c82f702dd00e60518281042a0a04301803504ee00e43c088010bae4bc201cc28100824f4c0b7403580721a3430d8035290612ca01ac2dd0f160d5c01a827500da1ab42ff8c5524b6087201ac0350f1650ec30d916f00b60bc406d8a930b8e5814312405b8f1650ec83482cd00b64a5474f405b806a45bc606861b0f1650ec6cf8281059a0b741ab868d01ea159467b822302d24f5c02d822900da0a04050806d0782110cade832110e9016e03680e50632051489d8f6f03ae1194887403585ba50ec0278035181a016c06d8565173a04e414081690f160d5c03683cb014335fc40287a1070207ea02dcc0d009e010c35790690bf6182c09c806d02d208dc1408575057900d630d862d04ea007c06180b90f16182c3048a930f8201b414082552b55003e0cd858f0c160d34007803500da00140598ae301420aa41578b6319ba3d1400c805a81430d3430592c701ce14fc35b8ae3050217f410681010cd2197418180a107820f2c027819f02ea135a080c34d024d02ce0b880358202163c1a6860b001e07bc15482e7006a26f40d586690676064c29e4035820201b400282810aea1ab4059858f069a182c00781ef05520b9c1ab89bd04e2085c17a81d503b200d42e74101869a182c00781ef05520bbc1ff810083df083403680050502217c01f41d5808609bc129803512b906ee18c81d6824f07bc94b400f8336003c148833d03aa00141a681bb0b1e0d5c036853f01660b7435681268203018c08041d5800a02cc00782dd00da0d5c2c786ad0466049e92d81fa814315d42fe86ad176d013630e8632801f01b400282810aea17f412c800f04660134036400f80da001414085750bfa09b412c834d0336182c00782b10142049c0088217009b0134319400f852a0894029800e8337158c2c78d32824f0d547af812682e30044119806d000e0a042fe86ad104a061c0fe81710942153410a938e830f15546f4826e82e3010c041c17100d900460cd806d000e0a042fe852703f607f40cd835503ba096c727804303ca096c2a8818705ee0044038832b03aa24a404140118022258a140c011197502560088094835b00440d6427f80222f120ebc01103ad09e60088a06806b)))) (q (q (ReplayFast.packedGroup 6 0x48ac0578f1080a300b433080050a0a02d43dc8199025605e2026c04d1df23c440278f02809b013407580f523fd013690480fd24290106002855106a601042fc8d050a5a00bc28283b90db2056c3dc8de3075601da020c005009a0104360855106a600bc26795c92782149c0308db5037e18cc30e861f02e50136002800b009901060028041005e133c2a88353072e3682026c005005e14144d0912300821a7436084c50a4e04fc0154041800a00bc2828d0d261215441a983b9001b0104072800d23c901060728edc806f0014343813b05ee00bc2778119112a1ce43c481611bfa0c4a00fcd0d0009004699b8a08801f3b64899824b235d003607391de800f002c002c00d000e0012006c00f03f6000c0ee81ed0c0e1aac0f6800d04661afc3d08827091e007ca4582e324c60a340c781f4801b00440068087004e00dc0288004806f023c04940118482004401b818b046500de00186af0d7e00dc0ef80f7041500de0018127010500460088005001a00dc001821303be049c028849b126a047a01bc00303c500462a1827f0d5e0014006835b0dc6087c020805101f5001600280370022003201bc005031601c414081ed037201b2002c233000a0a04301821510a5001601b8003000a09ac1198281001a078c1028603104a20f43f1813d00a64c3403640418d7e1e5441292c1018e2df201bc1ed02721aac01b826904660a04006804101f6209c412883d091e4b043f1821900a60c1c02691a70ab24c3417e82fb08c202941318bd4809b08640764041850208cc09c86ab04d2209c247800f136a07ea01bc00303ba00dc00781fb0d5608cc1348514806f1aac134800f03d607cc2b78278801f000c007402d804e021c0cc81e10292027c973827c802719848f7400f801a163c0078013005a05a411180370d6e01b40c3804100be4b9c33080270ada013432e86670216147a02fcb5b008901361a5856d0c3a266c02688eb06820e2c43a4041abe6086a01bc037046602c403d826b0082510a01bc58f002605a4140806d031602c403d807129f60be412e87812776068c40984611bf500b60098281018a004c2c7822302d2143c450915c8027003c304800d0b1e15ec84d80131ca215fc0688861033e0504058807b011237941108f390c5a00b432d861d2aee00dc093866100be3b5416e80e08163163c120407b8b1e07b2029c087004e4e3a01bc08702f9003e2c78037001a003c03d94031bca014c028812480f700dc00687070026182400781110006067c0f686070466311200fc21103d9003e00794030195003e01b8003001a18240cf801f01620f6c1f08e290ad6160c05d874900f618d444e8273001d032e01b800d000618240cf801f01620f6c0098de5044e07fc068802d001f00dc00680030c12067c00f80b107b6004c0078634805b0d2c091802d010d003e36c800d0c12218402f8087004e003c288812f1b8a075a058c00d0c1221840e7805f80da028409386610896489200fc277001a007c028805f29be08341208279035a054202fc00d07b6032a022c027029d00de14082770bae163c0b48277050201b464b86490161003600681930b1e085c022818b006e059c0a34037806e046413c4037800601140c5826b042e00342c78036808b04a413282170326142c19a8d4d00be57140fe403783260112006c193001a085c01f82c104f100360fd800301ba062c0068147036e0be41ad8037136e07c201bc003036e0d6c0c982170d61003601b83d1001a0a0201bc0dd031600da06ec3c101ba00fc00181dd0d5607d40f681930fd238b4140820d29bd0376119800303260014135810d036e051c0c680dc821b000c002826b0c1608cc0c9807102fe05d408d835b04be0a82051c10d0145048609084bc82cf059c42941a3a9f60844327417d82fa027a070c21110fa08cc3a680e082f3131c0cc815f029d05c601d913a825706c40758c5c81cb04ac07281011dc104ae0958ee6808705e481c400f813e0f1c0214005800a0a0403685fd048a003c11988250fa605c40fa84af007d05d60ba81b6833f1abc13580870245067686e922b0a3a4882016c02d24724a9a0cdcf090a3a3c420cbc00311a1064e2ff806c814b1abc35f83bd0149024e049809e816302c40f2418b81f2003e0018005050201b42ba818b011a02441a78603001e0d0c0088669042e027c22494848317077403680050502180c2a186ab24aa112c8d381fc82bf057c8f4418181fe48e20bfc2332ae900d601a83c882f3393407e903a82eb046c08f416fa88e031436c40b7816e456407a915282cf08440f841659e322864743414381ce04040a14163a132052c87b415fa3de1474869415b8e8604043b241038d16521caa9857f037a0984360952102050546119948a829f021c0b3413d842a0a0209cc00303b904d606580c503a504b62eb8b56825703d48f84127847e077208ec40b07e9044e20583f8809f10340274101882e013a07ec413009d03d620c804e81df107402740eb884a013a073c431009d039620f804e81b710a4027407380e6013a065c5dd009d03162f1804e8173108c02740b38822013a057c42b009d02b6207804e81570fc402740a38a2612aa050c51308a9010e29b8042813f14ec02140958a56010a048c179008502362a78042810f153402140638d6a010a030c0030459) (q (ReplayFast.packedGroup 6 0x140068217005e13bc01d87c300ea072c1e8952c808b0014005858f00764f4c0794039801a035201bc0050d76190c320940b005d007600f8037001a0074274819100aa029a00ec059000a00dc006812900a640ec017801f009e007402280030262139c82083d3080205b421f8cdf0b1e00e438e900a80b300dc006812927523f3a02ac01f019d014e002802f003e00dc0068129009e007421e8e4d20860944124902f29a60002027c005008a013424b801f006e00bc277800d042e12f43ec8785059e0d2c18f8001167a0a8c4d740458b1e0014022800d009e00dc0948adb04220694805404f808a00dc0068a5f13b9011601b8315000a00dc00681290016163c11181cd201500760228cd500fe01f481c903d017e00740278403207501464d18aeb18f61bda022c0731c99010620180b48073001474686a0806f0014686800b00060d4c00686a1042e4ea42c78673006e1f0c01c8045009a0104501404d801a00fa022c00500162802020c005005e13bc2b9808a8073003410b899f13ba27dc64689ef0d5608641e88ae8806f00142c78d0d00160c7c1118037191a029c071812d227d00de0028d0d063e00042c7800b0446003401b92ef227e207c2298b4b169216c42d781a6806f088c00680370276035483f403397a2057a016c06b0c32071c1279008804f1b3c36880268057009c2fd800d042e0644001860b116e015c4594027800a0054006802f02ba04bc29695950a1201c4013805b001a04a423c802b005a1864128824d1c8d00b6a6482231bca07e4608942a805711e410090351c9640c4815824f065240241078fe0804f00340c882c311660bfc00188b70d020d8c640822b062227643c44015801a1adc35980630cc2009c09480150ed21c4438f82c314da22da00ac005004e4cfc32b86a10d820034094802f002a197c21f83ad0b3e00ac68c802d26aa4c549a4908509f900b603186c500ee0e7406b80a0805749cc9468a96804f1b0c362800d004e0eb44e3926b18ed009e00280150cae1a849d480630d66198400686d90ed21c8400880270e46052c38f958f005634dc037402b8142018a013c0630d6619843b481d100ba0e341cb86db00ee1cf415c844926be1fcc23e84e703b64dec08e8113074616b4b2684870ee5005636286b30d6e00ac013801500f5009e002800d0252002c013402b90b201fca6c8aaa804f00340b7871e802b1b0c1f786c507721fcc224929e801b163c9d48005002a00bc282800d19aa1a74262802d004e02141cb928d0666016c16c802b021607da013c0050006009c00a802f001a1a74002850519aa133c26280330f72378c1d794e1008a030c064803900220164062800b018100e63b4802b02161712019c00519aa040c111871d0066280406291531d5603d48ac403380e6016408481431c8d009e2c78027000a00bc2828015001a132c29682d106964c2434e84c500660b741c580390e3a04d405b403987b20f84ab783cc806700140178015099614b4168830b000a00bc282801519aa07da015cde5020a089a013c0050016001400a802f0a0a003466a93090d3a01ec09f84c522462684015400d800a0054017850519aa3434984800c802b00140178505002a50dc03e807f10b222d400d80bd017e009c26c8a0d0071009e002802f0a0a005442c8c78802b00140178505002a1a740544015800a00bc2828015005a1b441a5804101321ee424480451b6e01b200ac0050d42009c3669673000a00bc01384c30a0a01540418005005e141404c8087002a000c3304015800a01340178505251200c400e86cd10c2089402a814d020e05ec26680872b2e00cc00a80791e3203ac9074015802a0042026c005005e1b3428288e5013100ce084801100a5009e002802d005e141402880990f720b842448045004e01b40c084d8804f0014017802d251a14142518027098e21c40198d2f013100ce002806d0f7257fc019804d02120042028c9c328b21362020c05502f60262019c03301ce02e40808ef08067018477d804f1e0900b6002802f0a0a15441a9805107721a74020802d1086017c03380330112013c0758f048113485c07e8f128067001401785050082014434e855106a60ee401688430065019e77d920b01ea00cc900405f800a00b4421802f0a0a15441a9805107721a74020805f00ce039c08080331de1020e08a89ce80cf3bd4124824f04a246248a38da72379017e002802f0a0a01042a8835300a20ee401688430d3a02bc05980b91dfe00ce29387b900aa07240ca817b1a5e1014064804500da00cc39281b480ab1b6439f80b90ec900b6001800500a20e3402d81e1005e14142a8835307721a74020802d0cc2017c02a81bd00f606d433285cd2a9608040338df10e4a01b203dc15b0db10156002805f005a198401785050aa20d4c1dc80410f7201b4002802f00a21a7402085510a0a066426c8b910cca19a439280552a0101b6036807900f6020c057819b1d05020e901851d21b101ee07380b9034101e603c80e701723be203ccf11015e4822036c1650b0a03ac0ce402d808200b40e7406181d603d4900405f800a01441c6802f0a0a081c1cb8005005e14142a883530772002c9e08633044624340fb4051800a0d4c7c180511546163c07c4051800a154402086a10cb613647c1802f0a0a01e40284053a412) (ReplayFast.packedGroup 5 0x3646e6402b805647b4017802d23bd00be017803312f23b82019c02f005647b406d930923b100be002802b0f7500b607780ad1dc233548ec402b800a002c01691d90056009c01a402d800a070c015c009005640f4013801f005a477c01780b528ae34b47cf90f7031e1d7c4f680ab132500be002801f005a477c015903d004e3e0c072801328ae012c040879724c23e7c06683d321ee46cc01e818f23de052423e8a03261e02ac04e90988027009c008801280570014015802f1a1a00b2017c0052b1e3434202802a805b00143dc80271a7e20dc4e991ee8057477ca1b80e4804f00ac0138ee0805700b487b802f23da054c0ac802b213100be002802f005a14147c1803702c640f4023906f2b1e04a493480ff017e0f4c0198064806f001401785051386055481e402f805a50dc03e903d003205140b1402d801234b2013c009005a43dc9d2802f004e46ca017c0091a6500b60358157159600ae4e1903c804f01acace824b1c2a44ea012c6a70009008666a9437039d0076002850500d100560048316801b0024094944519790026002802f001a13bc004801d002a124401f4015801a00dc0108a67000a003401b80210016298c00e801505ee00249dd4021800a007400a8009001a085c01b802f09de07044c74015802a007600280090016163c01d4015800a00dc00681910012085c01784ef2a2e00fa004c005003a0bb40058015064e0eb400680370252034c38e80210011007600e8003000a00541d6800d006e04a445b80090016163c06f822300431194808401d800a003410b80370d5600740c8800b0b1e013a00ec00500161aac17b804d001a085c01b858f0c6a17ec3a68097293d00561e0800d0042009401f80050056007401b8027002a12540068217005e13bc06981208057007401b8027002a19a4100800d06164a5c6f88185014600b404a802a805b003401b8129262200b430c81c71c9500560028037005e007400a869d01060ccc0854025800a00741008037004e00bc00a869d0716369c0b594d3092a19a45bc8341007200140068217006e00bc27782ed008a00943c187d701a612f2022c00d042e085410880508073003410b803700060bb4401803908a649f40124021801a011401f8005001a085c01b81290006002c1768021026e22cc0c880572a85011600680370252034c23c403b800a00dc01784ef25de00e408b9084806f0014005803b0b1e003410b8045023200dc027d5d701d10116002800d0b1e002c22980390006085c07c88f710a62abc3a68b188077003401f80050016000c017801509de01143c0878310021f5c01d8177011a14341e88a008077))) (q (ReplayFast.packedGroup 4 0x3c04d80011bde377412184651edd003e0018009001e006c11c90c0801f065c9344009800e0eb40248223064e0d543ac4003804a00240178027003e000ca2b943700fe01f401080bd003248e411d897721160002001c009003e003c05e823b0002009c001800700660044586801704460bbc01d80f08023009401780bf080e133c05a400f804a0024017800f099e02a2007c0070006007c0048025005e009c586800f00022cf400b820d143e088c202860b005604cc04384cb19e2004433080430052063c7d0402b80e200d40158831206e062487a4017913a003e0138b0d0006007c52194d3121a532411c800f0406005c01a4009800e002201cca4329a653240074009803e009c09480d31fee002401c85d7208500f65b5955f191500260048c5e80770024621400597ea001201cc00914f500de9528004806b002406c40338012242a017c505000900b60048bf8805700241ba40278012079a00ec0091399004e0048b30801b00245f5400b800a0024019913b005e00ac01380030016007401682150026024453d800d132100ce00280090006002c35082230cba00b4305834d27d2043c31a402f805e0014013800b044605c2017c01f006647c4017834d068e08f40008247048646cc8ea913a8067001432e86a0805f000c016c009004e) (q (ReplayFast.packedGroup 2 0x1c01e4005920e004428d8005141100066468b550002003a008c001120e280a006c00d005a00740098c7b014e008c038400f992632345aa8005800a029a000c23106be00e4000400b8006002400381830016088c509803680170024003889d047608e4064803113420102004c0030012009400583ad2652) (ReplayFast.packedGroup 1 0x152752007c001800900160094017821709de00fc0068001000a26bc0aa81c5042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37593 : (runProg 6 (evenMask 217) (s37593,get4 s37593 0) p37593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h48 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R Z7077 u104 104),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4883 u48 48) u76 76) u112 112),(R Z7801 u116 116),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),(R Z5639 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2781 62),(R Z6584 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4095 u48 48) u112 112),Z7209,(R (R Z193 u76 76) u84 84)⟩,⟨Z1082,(R (R Z5040 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5785 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z6771,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4456 u117 117),(R Z7466 u116 116),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5297 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,Z6004,Z2258,Z2258⟩,⟨Z3326,Z6865,Z3326,Z3326⟩⟩,⟨⟨(R Z649 u79 79),(R Z4720 u117 117),(R Z7596 u28 28),(R Z649 u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5504 u91 91) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6270,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z6969 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,Z7100,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4932,(R (R Z7835 u104 104) u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1829,Z1829⟩,⟨(R u120 Z2859 120),(R Z6680 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z287,Z4232,Z7262,Z287⟩,⟨Z1118,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1118,Z1118⟩,⟨(R u121 Z2115 121),(R (R Z5818 u48 48) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6796 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4563 u48 48) u112 112),(R Z7507 u104 104),Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5425 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2316,(R Z6062 u28 28),Z2316,Z2316⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨Z684,(R (R (R Z4777 u48 48) u76 76) u112 112),(R Z7630 u116 116),Z684⟩,⟨(R Z1658 u128 128),(R Z5528 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2608 u116 116),Z6356,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3619,(R Z6998 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7134 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z4970 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5696,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2943 57),Z6731,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4347 u91 91),Z7299,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5241,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u58 58),(R (R Z5845 u48 48) u112 112),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3197 126),(R Z6816 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z515,(R (R Z4623 u48 48) u112 112),(R Z7530 u28 28),Z515⟩,⟨Z1495,(R Z5448 u91 91),Z1495,Z1495⟩,⟨(R u62 Z2354 62),Z6128,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,Z6905,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4819 u48 48) u76 76) u112 112),(R Z7713 u104 104),(R u7 Z707 7)⟩,⟨Z1712,(R (R Z5567 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2656,Z6428,Z2656,Z2656⟩,⟨Z3677,Z7031,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u76 76),Z7175,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R (R Z5014 u48 48) u112 112),Z1041,Z1041⟩,⟨(R u38 Z1931 38),(R Z5764 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2959 121),Z6751,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4394 u48 48) u112 112),Z7400,(R u7 Z344 7)⟩,⟨(R u20 Z1187 20),Z5272,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2196,Z5966,Z2196,Z2196⟩,⟨(R Z3233 u64 64),(R (R Z6843 u28 28) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4660 u48 48) u112 112) u117 117),(R Z7568 u28 28),(R Z569 u28 28)⟩,⟨Z1564,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1564,Z1564⟩,⟨(R Z2425 u48 48),Z6208,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3509,(R Z6936 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z798,(R Z4862 u76 76),(R Z7750 u28 28),Z798⟩,⟨Z1758,Z5611,Z1758,Z1758⟩,⟨(R u20 Z2681 20),Z6512,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3722,Z7057,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,Z7084,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4888 u48 48) u76 76) u112 112),(R Z7809 u104 104),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R Z5648 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6604,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4104,(R Z7217 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),Z5045,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5795 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z6779,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4486 u48 48) u112 112),(R Z7486 u116 116),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5302,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6020,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3339,(R Z6869 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z653,(R Z4737 u76 76),(R Z7607 u104 104),Z653⟩,⟨Z1634,Z5513,Z1634,Z1634⟩,⟨(R Z2556 u117 117),(R Z6288 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7105 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4952 u91 91),(R (R Z7844 u104 104) u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5680 u48 48) u112 112),Z1833,Z1833⟩,⟨(R Z2877 u117 117),Z6708,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4248,Z7275,(R Z297 u102 102)⟩,⟨Z1124,(R Z5220 u91 91),Z1124,Z1124⟩,⟨(R u121 Z2128 121),(R Z5824 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,Z6803,Z3124,Z3124⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4570,Z7515,(R (R Z489 u76 76) u90 90)⟩,⟨Z1461,(R Z5430 u91 91),Z1461,Z1461⟩,⟨Z2326,Z6080,Z2326,Z2326⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z689,(R (R Z4800 u76 76) u91 91),(R Z7648 u28 28),Z689⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6368,Z2613,Z2613⟩,⟨Z3644,Z7009,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R Z7147 u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z980 20),Z4979,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6735,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4356 u91 91) u117 117),(R Z7310 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5248,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R (R Z5852 u48 48) u112 112),Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z6826,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),(R Z4636 u117 117),Z7542,(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1499,(R Z5467 u91 91),Z1499,Z1499⟩,⟨(R u62 Z2367 62),Z6144,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4829 u76 76) u107 107),(R Z7735 u28 28),(R u7 Z716 7)⟩,⟨(R u38 Z1723 38),(R Z5573 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2661 u116 116),Z6448,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3692,Z7040,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7186 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5019,Z1049,Z1049⟩,⟨(R u38 Z1945 38),(R (R Z5769 u48 48) u112 112),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2963 121),Z6755,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4400,(R Z7413 u28 28),(R u71 Z365 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨Z3255,Z6850,Z3255,Z3255⟩⟩,⟨⟨Z609,(R (R Z4668 u48 48) u112 112),(R Z7583 u104 104),Z609⟩,⟨Z1574,(R Z5487 u91 91),Z1574,Z1574⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),(R Z6228 u116 116),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3522,Z6940,Z3522,Z3522⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z4867 u76 76),(R (R Z7754 u28 28) u104 104),(R (R Z808 u79 79) u112 112)⟩,⟨Z1762,Z5616,Z1762,Z1762⟩,⟨Z2729,(R Z6538 u28 28),Z2729,Z2729⟩,⟨Z3738,Z7061,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R Z7090 u104 104),(R u1 Z17 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4897 u76 76),Z7822,(R u26 (R u20 Z875 20) 26)⟩,⟨Z1821,Z5664,Z1821,Z1821⟩,⟨Z2836,(R Z6636 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4206,Z7224,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5052 u117 117),Z1105,Z1105⟩,⟨(R u38 Z2043 38),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3071,Z6785,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4498 u117 117),Z7494,Z440⟩,⟨(R Z1363 u28 28),(R Z5309 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6031,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3353,(R Z6875 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z667,(R Z4745 u76 76),Z7615,Z667⟩,⟨Z1643,(R Z5517 u117 117),Z1643,Z1643⟩,⟨(R Z2582 u58 58),Z6304,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3594,Z6981,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7119,(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R (R Z4957 u91 91) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,Z5685,Z1837,Z1837⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6716,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4330 u91 91),Z7287,(R u7 Z314 7)⟩,⟨Z1128,Z5227,Z1128,Z1128⟩,⟨Z2145,(R Z5833 u117 117),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z7520 u116 116),Z493⟩,⟨(R Z1471 u30 30),(R (R (R Z5436 u48 48) u91 91) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2334,Z6100,Z2334,Z2334⟩,⟨Z3424,Z6895,Z3424,Z3424⟩⟩,⟨⟨Z695,(R (R Z4807 u76 76) u91 91),(R Z7690 u28 28),Z695⟩,⟨(R u65 Z1692 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6392,Z2623,Z2623⟩,⟨Z3651,Z7016,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R Z7156 u116 116),(R u65 Z68 65)⟩,⟨(R u20 Z989 20),Z4985,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5753 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2951 121),Z6741,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4374,(R Z7354 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5252,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z5859 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3209 126),(R Z6834 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z551,(R (R Z4649 u48 48) u112 112),(R Z7547 u104 104),Z551⟩,⟨(R u126 Z1541 126),(R Z5472 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z6176,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z6925,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),(R Z4837 u76 76),(R (R Z7739 u28 28) u116 116),(R u7 Z723 7)⟩,⟨(R u38 Z1729 38),Z5580,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2665,Z6468,Z2665,Z2665⟩,⟨Z3708,Z7044,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4032 u76 76),Z7193,(R u20 Z160 20)⟩,⟨Z1070,(R Z5024 u107 107),Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6760,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R Z4408 u117 117),(R Z7421 u116 116),Z387⟩,⟨(R u120 Z1228 120),(R (R Z5285 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2244,Z5984,Z2244,Z2244⟩,⟨(R Z3259 u128 128),Z6856,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z623,Z4676,(R Z7588 u28 28),Z623⟩,⟨Z1594,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1594,Z1594⟩,⟨Z2507,Z6244,Z2507,Z2507⟩,⟨Z3530,Z6953,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4871 u76 76) u107 107),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z817 1)⟩,⟨Z1773,Z5626,Z1773,Z1773⟩,⟨Z2740,(R (R Z6550 u28 28) u104 104),Z2740,Z2740⟩,⟨Z3753,Z7068,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,Z7095,(R u65 Z21 65)⟩,⟨(R u26 Z882 26),Z4927,Z7827,(R u26 Z882 26)⟩,⟨Z1825,(R Z5668 u117 117),Z1825,Z1825⟩,⟨Z2851,(R Z6656 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4226 u48 48) u112 112),(R (R Z7252 u28 28) u104 104),(R u38 Z265 38)⟩,⟨Z1112,(R Z5209 u91 91),Z1112,Z1112⟩,⟨(R u57 Z2089 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6790,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4556 u107 107),(R Z7499 u116 116),(R u26 Z456 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5421 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2304,Z6044,Z2304,Z2304⟩,⟨Z3373,(R Z6881 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z679,(R (R Z4769 u76 76) u91 91),(R Z7623 u104 104),Z679⟩,⟨(R Z1654 u128 128),Z5524,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2592,Z6328,Z2592,Z2592⟩,⟨Z3613,(R Z6992 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7129 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4962 u91 91) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1846,(R (R Z5691 u48 48) u112 112),Z1846,Z1846⟩,⟨(R u57 Z2939 57),Z6722,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4340 u91 91),Z7294,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5233,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2154,(R (R (R Z5839 u48 48) u112 112) u117 117),Z2154,Z2154⟩,⟨(R u62 Z3181 62),Z6812,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z500,(R Z4604 u107 107),(R Z7525 u28 28),Z500⟩,⟨Z1484,(R Z5441 u91 91),Z1484,Z1484⟩,⟨Z2345,Z6115,Z2345,Z2345⟩,⟨Z3433,(R Z6899 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z701,(R Z4813 u76 76),(R Z7703 u116 116),Z701⟩,⟨(R u65 Z1700 65),(R Z5562 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R Z6410 u28 28),Z2637,Z2637⟩,⟨Z3663,Z7024,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u76 76),(R (R Z7165 u104 104) u116 116),Z88⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨(R u38 Z1925 38),(R Z5759 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2955 121),(R Z6746 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4388 u107 107),(R Z7372 u104 104),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5257,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨Z3229,(R Z6839 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z559,(R (R Z4654 u48 48) u112 112),(R (R Z7559 u104 104) u116 116),Z559⟩,⟨Z1554,(R (R Z5476 u91 91) u107 107),Z1554,Z1554⟩,⟨Z2413,Z6192,Z2413,Z2413⟩,⟨Z3500,Z6931,Z3500,Z3500⟩⟩,⟨⟨Z775,(R (R Z4845 u76 76) u117 117),(R (R Z7743 u28 28) u104 104),Z775⟩,⟨Z1746,(R (R Z5591 u48 48) u112 112),Z1746,Z1746⟩,⟨Z2674,(R Z6488 u116 116),Z2674,Z2674⟩,⟨Z3715,(R Z7051 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4084,(R Z7200 u116 116),(R Z189 u76 76)⟩,⟨(R Z1075 u117 117),Z5035,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5779 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6764,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4423,(R Z7449 u28 28),(R u1 Z404 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5292 u48 48) u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2251,(R Z5992 u28 28),Z2251,Z2251⟩,⟨Z3318,Z6860,Z3318,Z3318⟩⟩,⟨⟨Z635,Z4704,(R (R Z7592 u28 28) u104 104),Z635⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5497 u91 91),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u57 Z2522 57),(R Z6256 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3551,Z6960,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7794 u116 116),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z5633 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2745,(R Z6568 u28 28),Z2745,Z2745⟩,⟨Z3763,Z7073,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,Z7078,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4884 u48 48) u76 76) u112 112),(R Z7803 u104 104),(R u65 Z851 65)⟩,⟨Z1814,Z5642,Z1814,Z1814⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6592,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z194,(R (R Z4096 u48 48) u112 112),Z7211,Z194⟩,⟨Z1086,(R (R Z5041 u48 48) u112 112),Z1086,Z1086⟩,⟨(R u71 Z2016 71),Z5788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),(R Z6774 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4464,Z7471,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z6008,Z2262,Z2262⟩,⟨Z3328,Z6866,Z3328,Z3328⟩⟩,⟨⟨Z650,Z4732,Z7602,Z650⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5505 u91 91) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6272,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z6972 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7102 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4933 u117 117),Z7837,(R (R Z912 u84 84) u90 90)⟩,⟨Z1830,(R Z5674 u107 107),Z1830,Z1830⟩,⟨(R u120 Z2860 120),(R (R Z6684 u104 104) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z294,Z4236,(R Z7263 u116 116),Z294⟩,⟨Z1119,(R Z5216 u91 91),Z1119,Z1119⟩,⟨(R u121 Z2117 121),(R (R (R Z5819 u48 48) u112 112) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),Z6799,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z484,(R (R Z4564 u48 48) u112 112),Z7508,Z484⟩,⟨Z1447,(R Z5426 u91 91),Z1447,Z1447⟩,⟨Z2318,(R Z6063 u28 28),Z2318,Z2318⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨Z685,(R Z4778 u76 76),Z7639,Z685⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R Z2610 u116 116),(R Z6362 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3620,(R (R Z6999 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R (R Z7135 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),Z4971,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5697,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2944 57),Z6732,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4350 u91 91),Z7300,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5242,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2163,(R (R Z5846 u48 48) u112 112),Z2163,Z2163⟩,⟨(R u126 Z3198 126),Z6817,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z519,(R (R Z4624 u48 48) u112 112),Z7536,Z519⟩,⟨Z1496,(R (R Z5450 u91 91) u117 117),Z1496,Z1496⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6130 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4822 u76 76) u117 117),(R Z7716 u116 116),(R u7 Z710 7)⟩,⟨(R u38 Z1713 38),(R (R (R Z5568 u48 48) u112 112) u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2658,(R Z6432 u104 104),Z2658,Z2658⟩,⟨Z3679,Z7037,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u76 76),(R Z7178 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5015,Z1044,Z1044⟩,⟨(R u38 Z1933 38),Z5766,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2960 121),Z6752,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4395 u48 48) u112 112),Z7407,(R u71 Z361 71)⟩,⟨(R u20 Z1193 20),(R Z5273 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨(R Z3234 u64 64),(R Z6844 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4665 u48 48) u112 112),(R Z7578 u28 28),(R Z570 u28 28)⟩,⟨Z1566,(R Z5482 u91 91),Z1566,Z1566⟩,⟨Z2427,Z6212,Z2427,Z2427⟩,⟨Z3512,Z6937,Z3512,Z3512⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4863 u76 76),(R Z7751 u28 28),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1759 u102 102),Z5612,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u20 Z2682 20),(R Z6516 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3733,(R Z7058 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R Z7085 u28 28),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4890 u76 76) u117 117),(R (R Z7810 u104 104) u116 116),Z859⟩,⟨Z1818,(R Z5649 u117 117),Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6614,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4108 u117 117),Z7220,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),Z5046,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z6780,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4487 u48 48) u112 112),Z7490,(R u65 Z430 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5303 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6024 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3341,Z6871,Z3341,Z3341⟩⟩,⟨⟨Z654,(R (R Z4742 u76 76) u107 107),Z7608,Z654⟩,⟨Z1637,(R (R Z5514 u48 48) u112 112),Z1637,Z1637⟩,⟨Z2560,Z6292,Z2560,Z2560⟩,⟨Z3579,Z6978,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7107,(R u65 Z30 65)⟩,⟨Z917,(R Z4953 u91 91),(R (R Z7846 u104 104) u116 116),Z917⟩,⟨Z1834,Z5681,Z1834,Z1834⟩,⟨(R u120 Z2908 120),Z6713,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4251,(R Z7276 u116 116),(R Z298 u102 102)⟩,⟨Z1125,(R Z5221 u91 91),Z1125,Z1125⟩,⟨(R Z2131 u107 107),Z5826,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6804 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4576 u117 117),Z7516,(R (R Z490 u76 76) u90 90)⟩,⟨Z1464,(R Z5431 u91 91),Z1464,Z1464⟩,⟨Z2328,(R Z6084 u104 104),Z2328,Z2328⟩,⟨Z3412,Z6892,Z3412,Z3412⟩⟩,⟨⟨Z691,(R (R Z4803 u76 76) u91 91),(R Z7671 u116 116),Z691⟩,⟨(R u1 Z1677 1),Z5550,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2618,Z6372,Z2618,Z2618⟩,⟨Z3645,Z7010,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R Z7150 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R Z4982 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u38 Z1879 38),(R Z5703 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6737,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4364 u91 91),(R Z7322 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),(R Z5249 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z5855,Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R Z6829 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z547,Z4644,Z7543,Z547⟩,⟨(R u126 Z1530 126),(R Z5468 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6148,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3456,(R Z6922 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R Z4830 u76 76),(R (R Z7736 u28 28) u104 104),(R u7 Z719 7)⟩,⟨(R u38 Z1724 38),Z5576,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2662 u116 116),(R Z6456 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3694,Z7041,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4023 u48 48) u76 76) u112 112),Z7188,Z141⟩,⟨Z1051,Z5020,Z1051,Z1051⟩,⟨(R u38 Z1949 38),(R (R (R Z5770 u48 48) u112 112) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2964 121),Z6757,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4402,(R Z7418 u104 104),(R u71 Z366 71)⟩,⟨Z1222,(R Z5279 u107 107),Z1222,Z1222⟩,⟨Z2212,Z5976,Z2212,Z2212⟩,⟨Z3256,Z6853,Z3256,Z3256⟩⟩,⟨⟨Z615,(R (R Z4669 u48 48) u112 112),Z7584,Z615⟩,⟨Z1581,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1581,Z1581⟩,⟨(R (R Z2451 u79 79) u112 112),Z6232,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3524,(R Z6941 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R Z4868 u76 76) u107 107),(R (R Z7757 u28 28) u116 116),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R Z1763 u102 102),(R (R (R Z5618 u48 48) u107 107) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2731,(R Z6542 u28 28),Z2731,Z2731⟩,⟨Z3739,Z7062,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7091,(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R (R Z4900 u76 76) u117 117),(R Z7823 u104 104),(R u20 Z877 20)⟩,⟨Z1822,(R (R Z5665 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2840,Z6644,Z2840,Z2840⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,(R Z7225 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5053 u117 117),Z1106,Z1106⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R (R Z5801 u48 48) u107 107) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3079,Z6786,Z3079,Z3079⟩⟩,⟨⟨(R u26 Z450 26),Z4506,(R Z7496 u104 104),(R u26 Z450 26)⟩,⟨(R Z1364 u28 28),Z5312,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨Z3355,(R (R Z6876 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z675 u30 30),(R Z4746 u76 76),(R Z7616 u116 116),(R Z675 u30 30)⟩,⟨Z1644,Z5519,Z1644,Z1644⟩,⟨(R Z2584 u58 58),(R Z6310 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3595,Z6986,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z7124,(R u65 Z34 65)⟩,⟨Z943,(R (R (R Z4959 u48 48) u91 91) u112 112),Z943,Z943⟩,⟨Z1838,(R (R Z5687 u48 48) u112 112),Z1838,Z1838⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z6717,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4332 u91 91),(R Z7288 u116 116),(R u7 Z315 7)⟩,⟨Z1129,(R (R Z5228 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2147,(R Z5834 u117 117),Z2147,Z2147⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6809,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z496,(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z7522 u28 28),Z496⟩,⟨(R Z1472 u30 30),(R Z5437 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,Z6104,Z2336,Z2336⟩,⟨Z3425,(R Z6896 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z696,(R (R Z4808 u76 76) u91 91),(R (R Z7692 u28 28) u104 104),Z696⟩,⟨(R u65 Z1694 65),(R Z5557 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6394 u116 116),Z2632,Z2632⟩,⟨Z3654,(R Z7017 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7158 u104 104),(R u65 Z69 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4987 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5754 u48 48) u107 107) u112 112),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2952 121),(R Z6743 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4383,(R (R Z7357 u28 28) u104 104),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5253,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,(R Z5865 u117 117),Z2183,Z2183⟩,⟨(R (R u126 Z3210 126) u128 128),Z6835,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z553,(R (R Z4650 u48 48) u112 112),(R Z7550 u116 116),Z553⟩,⟨(R u126 Z1542 126),(R (R Z5473 u91 91) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6180,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3471,Z6926,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z725 7),(R Z4839 u76 76),(R Z7740 u28 28),(R u7 Z725 7)⟩,⟨Z1736,(R Z5582 u117 117),Z1736,Z1736⟩,⟨Z2668,Z6472,Z2668,Z2668⟩,⟨Z3710,(R Z7048 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4064 u91 91),(R Z7197 u104 104),(R u20 Z161 20)⟩,⟨(R Z1072 u117 117),(R (R Z5025 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5775 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6761,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R Z7442 u116 116),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),Z5287,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2245,Z5986,Z2245,Z2245⟩,⟨(R Z3260 u128 128),Z6857,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z625,(R Z4679 u117 117),(R Z7589 u28 28),Z625⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R (R Z5493 u48 48) u91 91) u112 112),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u57 Z2509 57),Z6246,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6954 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z7764 u28 28) u116 116),(R u1 Z823 1)⟩,⟨Z1779,(R Z5628 u117 117),Z1779,Z1779⟩,⟨Z2741,(R Z6554 u28 28),Z2741,Z2741⟩,⟨Z3754,Z7069,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,Z7096,(R u65 Z22 65)⟩,⟨(R u26 Z884 26),(R Z4928 u107 107),(R Z7828 u116 116),(R u26 Z884 26)⟩,⟨Z1826,Z5670,Z1826,Z1826⟩,⟨(R u120 Z2856 120),Z6664,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4227 u48 48) u112 112),(R Z7253 u28 28),(R u38 Z267 38)⟩,⟨Z1113,(R Z5210 u91 91),Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R (R Z5813 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6791 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4560,(R Z7502 u28 28),(R u26 Z459 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5422 u91 91) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2306,Z6048,Z2306,Z2306⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨Z680,(R Z4772 u76 76),(R (R Z7625 u104 104) u116 116),Z680⟩,⟨(R Z1655 u128 128),(R (R Z5525 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2596,(R Z6332 u104 104),Z2596,Z2596⟩,⟨Z3614,(R Z6993 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R Z7130 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4964 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1848,(R (R Z5692 u48 48) u112 112),Z1848,Z1848⟩,⟨(R u57 Z2940 57),Z6725,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7295,(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5237,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u58 58),(R (R Z5841 u48 48) u112 112),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 Z3182 62),(R Z6813 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z503,(R Z4616 u107 107),(R (R Z7526 u28 28) u104 104),Z503⟩,⟨Z1485,(R (R Z5445 u91 91) u107 107),Z1485,Z1485⟩,⟨Z2346,Z6116,Z2346,Z2346⟩,⟨Z3437,Z6900,Z3437,Z3437⟩⟩,⟨⟨Z702,(R Z4814 u76 76),Z7705,Z702⟩,⟨(R u65 Z1701 65),Z5564,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2638,(R Z6412 u28 28),Z2638,Z2638⟩,⟨Z3670,(R Z7025 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u76 76),(R Z7168 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,(R Z4998 u117 117),Z1030,Z1030⟩,⟨(R u38 Z1926 38),(R (R Z5761 u48 48) u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4391,(R Z7375 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5268 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2188,Z5956,Z2188,Z2188⟩,⟨Z3230,(R Z6840 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z561,(R (R Z4655 u48 48) u112 112),Z7561,Z561⟩,⟨Z1557,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1557,Z1557⟩,⟨Z2414,(R Z6194 u28 28),Z2414,Z2414⟩,⟨Z3501,Z6932,Z3501,Z3501⟩⟩,⟨⟨Z779,(R Z4847 u76 76),(R Z7745 u28 28),Z779⟩,⟨Z1752,Z5597,Z1752,Z1752⟩,⟨(R u20 Z2675 20),Z6492,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3716,Z7054,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4088 u107 107),Z7202,(R Z190 u84 84)⟩,⟨Z1076,(R (R Z5036 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6766,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4435 u107 107),(R (R Z7451 u28 28) u116 116),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5293 u48 48) u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2252,Z5994,Z2252,Z2252⟩,⟨Z3319,(R Z6861 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z644,Z4708,(R Z7593 u28 28),Z644⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5498 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u57 Z2524 57),Z6260,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,(R Z6961 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R Z4877 u76 76),(R Z7798 u104 104),(R u65 Z843 65)⟩,⟨Z1791,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1791,Z1791⟩,⟨Z2772,Z6572,Z2772,Z2772⟩,⟨Z3775,Z7074,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R Z7080 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R Z7806 u116 116),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),Z5645,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6596 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R Z7213 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5042,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6776,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4478 u107 107),(R Z7472 u116 116),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5299 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2282,(R Z6012 u104 104),Z2282,Z2282⟩,⟨Z3333,(R Z6867 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z651 u79 79),(R Z4734 u76 76),(R Z7603 u116 116),(R Z651 u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5508 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6276 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z6973,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,Z7103,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4935,(R Z7840 u116 116),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,(R Z5675 u107 107),Z1831,Z1831⟩,⟨Z2868,(R Z6688 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z295 u102 102),(R Z4239 u117 117),Z7268,(R Z295 u102 102)⟩,⟨Z1121,(R Z5217 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2119 121),(R (R Z5821 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3121 u116 116),(R Z6801 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4567,(R Z7510 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨Z1458,(R (R Z5427 u91 91) u117 117),Z1458,Z1458⟩,⟨Z2320,Z6068,Z2320,Z2320⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨Z686,(R Z4779 u76 76),(R Z7641 u116 116),Z686⟩,⟨(R u1 Z1663 1),Z5531,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6363 u28 28),Z2611,Z2611⟩,⟨Z3632,Z7003,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7139,(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R (R Z4972 u48 48) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5698 u117 117),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z6733,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4352 u91 91),Z7301,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5243 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R (R (R Z5848 u48 48) u112 112) u117 117),Z2164,Z2164⟩,⟨(R u126 Z3199 126),Z6820,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4627,Z7539,(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1497,(R Z5453 u91 91),Z1497,Z1497⟩,⟨(R u62 Z2358 62),(R Z6132 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z6918,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R Z4825 u76 76),(R (R Z7725 u104 104) u116 116),(R u7 Z713 7)⟩,⟨Z1714,(R (R Z5570 u48 48) u112 112),Z1714,Z1714⟩,⟨Z2659,Z6440,Z2659,Z2659⟩,⟨Z3689,Z7038,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4014 u76 76) u107 107),Z7179,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5016,Z1046,Z1046⟩,⟨(R u38 Z1937 38),Z5767,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4396 u48 48) u112 112),(R Z7409 u116 116),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),Z5275,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨(R Z3235 u64 64),(R Z6845 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4666 u48 48) u112 112),Z7579,(R Z572 u28 28)⟩,⟨Z1568,(R Z5483 u91 91),Z1568,Z1568⟩,⟨Z2441,(R Z6216 u104 104),Z2441,Z2441⟩,⟨Z3519,Z6938,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z4864 u76 76) u117 117),(R (R Z7752 u28 28) u116 116),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R Z1760 u102 102),(R Z5613 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u20 Z2686 20),Z6524,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3735,Z7059,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7086,(R u1 Z14 1)⟩,⟨Z864,(R Z4892 u76 76),(R Z7813 u116 116),Z864⟩,⟨Z1819,Z5652,Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z6620,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R Z7222 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5047 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z6782,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R Z7491 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5305,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6028,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3351,(R Z6872 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z657,(R Z4743 u76 76),Z7612,Z657⟩,⟨Z1638,Z5515,Z1638,Z1638⟩,⟨Z2576,Z6296,Z2576,Z2576⟩,⟨Z3589,Z6979,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7108 u28 28),(R u65 Z31 65)⟩,⟨(R u20 Z921 20),(R Z4954 u91 91),(R Z7849 u116 116),(R u20 Z921 20)⟩,⟨Z1835,Z5682,Z1835,Z1835⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6714,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4316 u91 91),(R Z7283 u104 104),(R u7 Z309 7)⟩,⟨Z1126,Z5223,Z1126,Z1126⟩,⟨Z2136,(R Z5828 u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6806,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4587,(R Z7517 u104 104),(R Z491 u90 90)⟩,⟨(R Z1469 u30 30),(R Z5433 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2330,Z6092,Z2330,Z2330⟩,⟨Z3413,Z6893,Z3413,Z3413⟩⟩,⟨⟨Z692,(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z7676 u116 116),Z692⟩,⟨(R u1 Z1678 1),(R Z5551 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,Z6380,Z2619,Z2619⟩,⟨Z3647,(R Z7011 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R Z7153 u104 104),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),Z4983,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1888,(R Z5704 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2949 121),(R Z6738 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R Z4367 u91 91),(R Z7333 u28 28),Z334⟩,⟨(R u71 Z1163 71),Z5250,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,Z5856,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z6830,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,Z4646,(R Z7544 u116 116),Z548⟩,⟨(R u126 Z1535 126),(R (R Z5469 u91 91) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6155,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,Z6923,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4831 u48 48) u76 76) u112 112),(R Z7737 u28 28),(R u7 Z720 7)⟩,⟨(R u38 Z1725 38),(R Z5577 u117 117),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2663 u116 116),Z6460,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3696,Z7042,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4024 u48 48) u76 76) u112 112),Z7189,(R u20 Z155 20)⟩,⟨Z1054,(R (R (R Z5022 u48 48) u107 107) u112 112),Z1054,Z1054⟩,⟨Z1977,(R (R Z5772 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6758,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4404,Z7419,(R u71 Z368 71)⟩,⟨(R u120 Z1223 120),(R Z5280 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2213,Z5980,Z2213,Z2213⟩,⟨Z3257,(R Z6854 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z620,(R (R Z4670 u48 48) u112 112),Z7585,Z620⟩,⟨Z1583,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1583,Z1583⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6236,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3527,Z6946,Z3527,Z3527⟩⟩,⟨⟨Z811,(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R (R Z7759 u28 28) u104 104),Z811⟩,⟨(R Z1764 u102 102),(R Z5619 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2735,(R Z6547 u28 28),Z2735,Z2735⟩,⟨Z3741,(R Z7063 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,Z7092,(R u65 Z19 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4922 u91 91),(R Z7824 u104 104),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R Z2848 u56 56),(R Z6648 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z247,Z4224,Z7244,Z247⟩,⟨Z1108,Z5056,Z1108,Z1108⟩,⟨Z2083,(R Z5802 u107 107),Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6788 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z452 26),Z4508,Z7497,(R u26 Z452 26)⟩,⟨(R Z1365 u28 28),(R Z5418 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2296,Z6038,Z2296,Z2296⟩,⟨Z3359,Z6878,Z3359,Z3359⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4747 u76 76) u117 117),(R Z7621 u116 116),(R Z677 u30 30)⟩,⟨Z1646,Z5522,Z1646,Z1646⟩,⟨(R Z2585 u58 58),(R Z6312 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3596,Z6988,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7126 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4960 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1842,(R (R Z5688 u48 48) u112 112),Z1842,Z1842⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6718,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4334 u91 91) u107 107),(R Z7290 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5229,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2149,Z5837,Z2149,Z2149⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6810,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z497,(R (R (R Z4596 u48 48) u107 107) u112 112),(R Z7523 u28 28),Z497⟩,⟨Z1475,(R Z5438 u91 91),Z1475,Z1475⟩,⟨Z2342,Z6108,Z2342,Z2342⟩,⟨Z3427,Z6897,Z3427,Z3427⟩⟩,⟨⟨Z699,(R (R (R Z4809 u76 76) u91 91) u117 117),(R Z7693 u28 28),Z699⟩,⟨(R u65 Z1695 65),(R (R Z5559 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,Z6400,Z2634,Z2634⟩,⟨Z3656,(R Z7020 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3915 u91 91),Z7160,(R u65 Z70 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z4995 u48 48) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5755 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2953 121),Z6744,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4384,(R Z7358 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5254 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,Z5868,Z2185,Z2185⟩,⟨Z3211,Z6836,Z3211,Z3211⟩⟩,⟨⟨Z555,(R (R Z4651 u48 48) u112 112),Z7554,Z555⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5474 u48 48) u91 91) u107 107) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3472,(R Z6927 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z758,(R (R (R Z4842 u48 48) u76 76) u112 112),(R Z7741 u28 28),Z758⟩,⟨Z1740,(R Z5583 u117 117),Z1740,Z1740⟩,⟨Z2669,(R Z6476 u104 104),Z2669,Z2669⟩,⟨Z3712,Z7049,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z163,Z4068,Z7198,Z163⟩,⟨(R Z1073 u117 117),(R Z5027 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z6762 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4419,(R Z7444 u28 28),(R u1 Z392 1)⟩,⟨Z1235,(R Z5288 u117 117),Z1235,Z1235⟩,⟨Z2246,Z5988,Z2246,Z2246⟩,⟨(R Z3261 u128 128),(R Z6858 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z631,Z4688,(R Z7590 u28 28),Z631⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5494 u91 91),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u57 Z2512 57),Z6248,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z6955,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4874 u76 76) u107 107),(R (R Z7766 u28 28) u116 116),(R u1 Z828 1)⟩,⟨Z1787,Z5631,Z1787,Z1787⟩,⟨Z2743,(R Z6558 u28 28),Z2743,Z2743⟩,⟨Z3756,Z7070,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7097 u28 28),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4930 u48 48) u112 112),(R Z7830 u116 116),Z897⟩,⟨Z1827,Z5671,Z1827,Z1827⟩,⟨(R u120 Z2857 120),(R Z6668 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z268,(R (R Z4228 u48 48) u112 112),(R Z7254 u28 28),Z268⟩,⟨Z1114,(R Z5212 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2100 57),(R Z5816 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3107,Z6793,Z3107,Z3107⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4561 u48 48) u112 112),Z7504,(R u26 Z460 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5423 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3378,Z6885,Z3378,Z3378⟩⟩,⟨⟨Z682,(R Z4774 u76 76),Z7627,Z682⟩,⟨(R Z1656 u128 128),Z5526,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2605,Z6340,Z2605,Z2605⟩,⟨Z3615,(R Z6995 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R (R Z7132 u28 28) u104 104),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),Z4967,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u57 Z2941 57),Z6728,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4343 u48 48) u91 91) u112 112),(R Z7297 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5238 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u58 58),(R (R Z5842 u48 48) u112 112),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3191 62),Z6814,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z512,(R Z4619 u107 107),(R Z7527 u28 28),Z512⟩,⟨Z1487,(R Z5446 u91 91),Z1487,Z1487⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨Z3441,Z6901,Z3441,Z3441⟩⟩,⟨⟨Z703,(R Z4816 u76 76),(R Z7707 u104 104),Z703⟩,⟨(R u65 Z1703 65),Z5565,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6416,Z2639,Z2639⟩,⟨Z3674,Z7026,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3992 u76 76) u91 91),(R Z7170 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5001,Z1032,Z1032⟩,⟨(R u38 Z1927 38),Z5762,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z2957 121),Z6749,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4392,(R (R Z7390 u104 104) u116 116),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5270 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2194,Z5960,Z2194,Z2194⟩,⟨Z3231,(R Z6841 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z564,(R (R (R Z4658 u48 48) u112 112) u117 117),(R Z7562 u116 116),Z564⟩,⟨Z1559,(R (R Z5479 u91 91) u107 107),Z1559,Z1559⟩,⟨Z2418,(R Z6196 u28 28),Z2418,Z2418⟩,⟨Z3503,Z6933,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4859 u76 76) u107 107),(R (R Z7746 u28 28) u116 116),(R Z780 u48 48)⟩,⟨Z1753,(R Z5608 u107 107),Z1753,Z1753⟩,⟨(R u20 Z2676 20),(R Z6496 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3718,Z7055,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4092,Z7204,(R (R Z191 u76 76) u84 84)⟩,⟨Z1077,(R (R Z5037 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5782,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z6769 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4442 u48 48) u112 112),Z7461,(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨Z3321,Z6863,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u79 79),(R Z4716 u117 117),(R Z7594 u28 28),(R Z646 u79 79)⟩,⟨Z1606,(R (R Z5499 u91 91) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2525 57),Z6264,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z6962,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z4878 u76 76),Z7799,(R u65 Z845 65)⟩,⟨Z1792,(R (R Z5636 u48 48) u112 112),Z1792,Z1792⟩,⟨(R u62 Z2777 62),Z6576,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,Z7075,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,Z7082,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z7808 u104 104),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),Z5646,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6600,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4100,Z7216,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5043 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5791 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z6777 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4485 u48 48) u112 112),(R (R Z7481 u104 104) u116 116),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5301,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6016,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3337,Z6868,Z3337,Z3337⟩⟩,⟨⟨Z652,(R (R Z4736 u76 76) u91 91),Z7605,Z652⟩,⟨Z1633,Z5509,Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6284,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6975,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,Z7104,(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z4936,(R Z7843 u104 104),(R Z915 u90 90)⟩,⟨Z1832,(R (R Z5676 u107 107) u117 117),Z1832,Z1832⟩,⟨Z2869,(R Z6704 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R Z296 u102 102),(R Z4240 u117 117),(R Z7270 u116 116),(R Z296 u102 102)⟩,⟨Z1123,(R (R Z5218 u91 91) u117 117),Z1123,Z1123⟩,⟨(R u121 Z2126 121),(R (R Z5822 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6802,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z4568,(R Z7512 u28 28),(R Z488 u76 76)⟩,⟨Z1459,(R Z5429 u91 91),Z1459,Z1459⟩,⟨Z2325,Z6076,Z2325,Z2325⟩,⟨Z3388,Z6890,Z3388,Z3388⟩⟩,⟨⟨Z687,(R (R Z4799 u76 76) u91 91),(R Z7646 u28 28),Z687⟩,⟨(R u1 Z1668 1),(R (R Z5544 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2612 u116 116),(R Z6364 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3642,(R Z7007 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z7146,(R u65 Z63 65)⟩,⟨(R u20 Z977 20),(R Z4975 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5700,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),Z6734,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4354 u91 91) u117 117),(R Z7302 u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R (R (R Z5849 u48 48) u112 112) u117 117),Z2166,Z2166⟩,⟨(R u126 Z3204 126),Z6822,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4632,(R Z7541 u104 104),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1498,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1498,Z1498⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6136,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z714 7),(R Z4828 u76 76),(R Z7734 u28 28),(R u7 Z714 7)⟩,⟨(R u38 Z1717 38),(R (R Z5571 u48 48) u112 112),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R Z2660 u116 116),(R Z6444 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,Z7039,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4020 u76 76),Z7185,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5017 u117 117),Z1047,Z1047⟩,⟨(R u38 Z1942 38),(R (R Z5768 u48 48) u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4399,Z7412,(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),Z5276,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2207,Z5972,Z2207,Z2207⟩,⟨Z3254,(R (R Z6846 u28 28) u116 116),Z3254,Z3254⟩⟩,⟨⟨Z599,(R (R Z4667 u48 48) u112 112),Z7581,Z599⟩,⟨Z1571,(R Z5486 u91 91),Z1571,Z1571⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6224,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3521,Z6939,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z4866 u76 76),(R Z7753 u28 28),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨(R Z1761 u102 102),Z5615,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2722,(R Z6536 u28 28),Z2722,Z2722⟩,⟨Z3737,Z7060,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z7089,(R u1 Z16 1)⟩,⟨(R u26 Z869 26),(R Z4893 u76 76),(R Z7815 u116 116),(R u26 Z869 26)⟩,⟨Z1820,(R Z5663 u107 107),Z1820,Z1820⟩,⟨Z2825,Z6632,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,Z7223,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5050,Z1103,Z1103⟩,⟨(R Z2024 u104 104),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z6783 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z436,Z4494,Z7493,Z436⟩,⟨Z1358,(R Z5308 u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6030,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3352,(R Z6874 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z663,(R (R (R Z4744 u48 48) u76 76) u112 112),Z7614,Z663⟩,⟨Z1640,Z5516,Z1640,Z1640⟩,⟨(R Z2581 u58 58),Z6300,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3591,(R Z6980 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R Z7118 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z924 20),(R Z4956 u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1836,(R Z5683 u117 117),Z1836,Z1836⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6715,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4322 u91 91),(R (R Z7285 u104 104) u116 116),(R u7 Z312 7)⟩,⟨Z1127,Z5225,Z1127,Z1127⟩,⟨Z2140,Z5831,Z2140,Z2140⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6807,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4590 u107 107),Z7518,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),(R Z5435 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2332,(R Z6096 u116 116),Z2332,Z2332⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨Z693,(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),(R Z7688 u28 28),Z693⟩,⟨(R u65 Z1689 65),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R Z6384 u104 104),Z2620,Z2620⟩,⟨Z3649,(R Z7014 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7155,(R u65 Z67 65)⟩,⟨(R u20 Z986 20),(R (R Z4984 u48 48) u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6739,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4371,Z7337,(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R Z5251 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,(R Z5858 u117 117),Z2177,Z2177⟩,⟨(R u126 Z3208 126),Z6832,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z550,Z4647,Z7545,Z550⟩,⟨(R u126 Z1536 126),(R Z5471 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),Z6172,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,Z6924,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R Z4832 u76 76),(R Z7738 u28 28),(R u7 Z722 7)⟩,⟨Z1727,Z5579,Z1727,Z1727⟩,⟨(R Z2664 u116 116),Z6464,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3707,(R Z7043 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4028 u76 76),(R Z7192 u28 28),(R u20 Z158 20)⟩,⟨Z1060,(R Z5023 u107 107),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R (R Z5773 u48 48) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4406 u117 117),Z7420,(R Z386 u104 104)⟩,⟨(R u120 Z1224 120),(R (R Z5281 u107 107) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R Z3258 u128 128),Z6855,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z621,(R (R Z4671 u48 48) u112 112),(R Z7586 u116 116),Z621⟩,⟨Z1588,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u117 117),Z1588,Z1588⟩,⟨(R (R Z2453 u79 79) u107 107),Z6240,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3528,(R Z6949 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4870 u76 76) u107 107),(R (R Z7760 u28 28) u104 104),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5625 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2738,(R Z6548 u28 28),Z2738,Z2738⟩,⟨Z3752,Z7064,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7093 u116 116),(R u65 Z20 65)⟩,⟨(R u26 Z881 26),Z4925,(R (R Z7825 u104 104) u116 116),(R u26 Z881 26)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R Z2850 u56 56),Z6652,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4225 u48 48) u112 112),(R Z7246 u116 116),(R u38 Z262 38)⟩,⟨Z1110,(R Z5208 u91 91),Z1110,Z1110⟩,⟨(R u57 Z2086 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6789,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z454 26),Z4510,Z7498,(R u26 Z454 26)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5419 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2297,Z6040,Z2297,Z2297⟩,⟨Z3372,(R Z6879 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z678 u30 30),(R Z4750 u76 76),Z7622,(R Z678 u30 30)⟩,⟨Z1649,(R Z5523 u107 107),Z1649,Z1649⟩,⟨(R Z2586 u58 58),Z6316,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3611,(R Z6990 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R Z7128 u28 28),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4961 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1843,(R (R (R Z5689 u48 48) u112 112) u117 117),Z1843,Z1843⟩,⟨(R u57 Z2938 57),Z6720,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4336 u91 91) u107 107),Z7293,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5231 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R (R Z5838 u48 48) u112 112),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6811,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z499,(R Z4602 u107 107),(R Z7524 u28 28),Z499⟩,⟨Z1481,(R (R Z5439 u91 91) u117 117),Z1481,Z1481⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨Z3430,Z6898,Z3430,Z3430⟩⟩,⟨⟨Z700,(R (R Z4812 u76 76) u91 91),(R (R Z7695 u28 28) u116 116),Z700⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6404,Z2635,Z2635⟩,⟨Z3658,Z7023,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3947 u48 48) u112 112),(R Z7161 u116 116),(R u65 Z71 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z4996,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1923 u117 117),(R (R Z5757 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),Z6745,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4387 u107 107),Z7367,(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5256,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,(R Z5871 u117 117),Z2186,Z2186⟩,⟨Z3228,(R Z6837 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z557,(R (R Z4652 u48 48) u112 112),(R Z7558 u104 104),Z557⟩,⟨Z1553,(R (R Z5475 u91 91) u107 107),Z1553,Z1553⟩,⟨Z2412,Z6188,Z2412,Z2412⟩,⟨Z3475,Z6929,Z3475,Z3475⟩⟩,⟨⟨Z770,(R Z4843 u76 76),(R Z7742 u28 28),Z770⟩,⟨Z1741,Z5586,Z1741,Z1741⟩,⟨(R u20 Z2670 20),Z6484,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3713,Z7050,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4082,Z7199,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R (R Z5029 u48 48) u112 112),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),Z5778,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6763,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4422,(R (R Z7448 u28 28) u104 104),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5290,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2250,(R Z5990 u28 28),Z2250,Z2250⟩,⟨Z3317,Z6859,Z3317,Z3317⟩⟩,⟨⟨Z632,(R Z4696 u117 117),(R Z7591 u28 28),Z632⟩,⟨(R Z1603 u79 79),(R (R Z5495 u91 91) u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u57 Z2518 57),Z6252,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z6957 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4875 u76 76) u107 107),(R (R Z7768 u28 28) u116 116),(R u1 Z830 1)⟩,⟨Z1788,(R (R Z5632 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2744,(R (R Z6562 u28 28) u116 116),Z2744,Z2744⟩,⟨Z3757,(R Z7072 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z7099,(R u65 Z24 65)⟩,⟨Z909,Z4931,Z7831,Z909⟩,⟨Z1828,(R Z5672 u107 107),Z1828,Z1828⟩,⟨(R u120 Z2858 120),Z6672,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z284,Z4231,(R (R Z7255 u28 28) u116 116),Z284⟩,⟨Z1115,(R (R Z5213 u91 91) u107 107),Z1115,Z1115⟩,⟨(R u57 Z2102 57),(R (R Z5817 u48 48) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6795,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4562 u48 48) u112 112),Z7506,Z462⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5424 u48 48) u91 91) u112 112),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2313,Z6056,Z2313,Z2313⟩,⟨Z3382,Z6886,Z3382,Z3382⟩⟩,⟨⟨Z683,(R (R Z4775 u76 76) u107 107),(R Z7628 u116 116),Z683⟩,⟨(R Z1657 u128 128),Z5527,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2607 u116 116),Z6348,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3616,(R (R Z6996 u28 28) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7133 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),Z4969,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1859,(R Z5694 u117 117),Z1859,Z1859⟩,⟨(R u57 Z2942 57),(R Z6729 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4344 u48 48) u91 91) u112 112),Z7298,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R (R Z5240 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u58 58),(R (R (R Z5843 u48 48) u112 112) u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6815,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4622 u48 48) u112 112),(R (R Z7529 u28 28) u116 116),Z514⟩,⟨Z1490,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1490,Z1490⟩,⟨Z2348,Z6124,Z2348,Z2348⟩,⟨Z3443,Z6902,Z3443,Z3443⟩⟩,⟨⟨Z704,(R Z4818 u76 76),(R Z7710 u116 116),Z704⟩,⟨(R u65 Z1704 65),(R (R Z5566 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z6424,Z2655,Z2655⟩,⟨Z3675,(R (R Z7029 u104 104) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u76 76),Z7173,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z5012 u107 107),Z1038,Z1038⟩,⟨(R u38 Z1928 38),Z5763,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2958 121),Z6750,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4393 u48 48) u112 112),Z7398,(R u7 Z343 7)⟩,⟨Z1184,Z5271,Z1184,Z1184⟩,⟨Z2195,Z5964,Z2195,Z2195⟩,⟨(R Z3232 u64 64),(R Z6842 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z567 u28 28),(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z7564 u116 116),(R Z567 u28 28)⟩,⟨Z1560,(R (R Z5480 u91 91) u107 107),Z1560,Z1560⟩,⟨(R Z2423 u48 48),Z6200,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3505,Z6934,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R Z4861 u48 48) u76 76) u112 112),(R (R Z7749 u28 28) u104 104),(R Z783 u48 48)⟩,⟨Z1754,(R (R Z5610 u48 48) u112 112),Z1754,Z1754⟩,⟨Z2680,Z6500,Z2680,Z2680⟩,⟨Z3719,Z7056,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4094 u48 48) u112 112),(R Z7205 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1079,(R (R (R Z5038 u48 48) u112 112) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5784 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z6770,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4443 u48 48) u112 112),Z7462,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z5296 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,Z6000,Z2257,Z2257⟩,⟨Z3323,(R Z6864 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z647 u79 79),(R Z4718 u117 117),(R (R Z7595 u28 28) u116 116),(R Z647 u79 79)⟩,⟨Z1614,(R Z5502 u91 91),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6268,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6965,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R Z4882 u76 76),Z7800,(R u65 Z847 65)⟩,⟨Z1797,(R (R Z5637 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6580,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3778,Z7076,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37593 ok37593)
