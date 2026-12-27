import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s36762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 8560181059691454447664) (lf 90117)) (node (lf 11208532131) (lf 1008926169741606936) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 1026943867457142880) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136904835899593) (lf 8191102047635353419796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000833945388945089052676) (lf 864776899690758172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1116978477548781596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1044925281758674980) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410180968632) (lf 6494019608349008805910) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 102261695610938) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 5682263784414951669772) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522841) (lf 7305649331493499338784) (lf 3522841) (lf 3522841))) (node (node (lf 86322065875085) (lf 918820090991050776) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 1035937872303800392) (lf 13356277955) (lf 13356277955)) (node (lf 106993846205060452603936802) (lf 7674638245168773726220) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3227975) (lf 7674728330355460833316) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 3539321) (lf 118760544862278) (lf 1204359)) (node (lf 827429) (lf 8412490002516081475612) (lf 827429) (lf 827429)) (node (lf 120410416439491) (lf 134704671064076) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927759) (lf 118759605043220) (lf 7449927759) (lf 7449927759))) (node (node (lf 647185) (lf 864785695783780396) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 900814489246040108) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 1103478677137915946) (lf 123709085573325) (lf 123709085573325)) (node (lf 1810621) (lf 7674728322658879438870) (lf 1810621) (lf 1810621))) (node (node (lf 17044108140563) (lf 123154362794068) (lf 17044108140563) (lf 17044108140563)) (node (lf 11946737814) (lf 7527172407557188288576) (lf 11946737814) (lf 11946737814)) (node (lf 1008927827197264028) (lf 6051207673089068548108) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3277089) (lf 8560081971703559094304) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615890572) (lf 1026915279751708696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926090784102505085681668) (lf 1026932871938080844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 6124994653782087483412) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178833) (lf 8560081975002093977638) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 102263641554968) (lf 972886384317087812) (lf 2483134469)) (node (lf 1324114368627269666) (lf 8043681221830785957916) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 121510062301387) (lf 118757188919316) (lf 121510062301387) (lf 121510062301387)) (node (lf 974947) (lf 7674755343157132083220) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1116987273641295883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1116987273641623596) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 134704134553680) (lf 5704933395) (lf 5704933395)) (node (lf 3227907) (lf 6272613645666841002010) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 136348502523990) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559227) (lf 1035933474257272896) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 7674539165976971395084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 828753601907441700) (lf 3506477) (lf 3506477))) (node (node (lf 14966579355) (lf 981890277923356696) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1026940568519524436) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 7674539170375017906196) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440987) (lf 7674737338654227218470) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598041) (lf 119856096296984) (lf 598041) (lf 598041)) (node (lf 58827831877675) (lf 1026906483659030556) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 1103472079396962336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134155586912434) (lf 7305631311597431685142) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14027202705) (lf 1116994971229945914) (lf 14027202705) (lf 14027202705)) (node (lf 4362477615) (lf 864793388674187322) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038389123694614) (lf 118760544362566) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293453) (lf 7453232287984164061210) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 1117015861950873696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 9150620994035402981440) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 972867688861040652) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244351) (lf 828759099465662500) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454623) (lf 981896874993221656) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436416071) (lf 1035951066443415638) (lf 5436416071) (lf 5436416071)) (node (lf 7047274597) (lf 6272631656766815633428) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 7674737340853250474026) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 8560226095687728234544) (lf 155659)) (node (lf 11476983971) (lf 1117012562409111576) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766045380) (lf 1117018059967381604) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136355080077512) (lf 7453250299084138692628) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112711552868493) (lf 85771235803164) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 8412553061706957799468) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 134702523793446) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 7231916392896497319958) (lf 1007707) (lf 1007707))) (node (node (lf 46731190542357) (lf 1008916276754251848) (lf 46731190542357) (lf 46731190542357)) (node (lf 20669939748) (lf 1116994970223034426) (lf 20669939748) (lf 20669939748)) (node (lf 120410684874907) (lf 6272559594774731063308) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 6494001599448057430048) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 1008892084880637976) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8486484168583169130568) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 891813890684928012) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 8560181053094384680996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 3391869) (lf 936859785516154954) (lf 1335435)) (node (lf 125905692565667) (lf 837755299711893532) (lf 125905692565667) (lf 125905692565667)) (node (lf 981896882577490058) (lf 1103466581033435156) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040911023) (lf 1044916484390240276) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302673) (lf 94567328809004) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 9150485875051465343020) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 134701986070576) (lf 123709085556881) (lf 123709085556881)) (node (lf 2097390) (lf 972886381230080022) (lf 2097390) (lf 2097390))) (node (node (lf 1252047977422454807) (lf 126450682986507) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 34638576115755) (lf 8265042170506912530496) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909938767) (lf 7231799293808627335180) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 891800691847708704) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 918836583665713176) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311491) (lf 1117004865827684428) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 7231799298206673846292) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342673) (lf 891813892429758502) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 105557411430411) (lf 8191291225207982391364) (lf 11074117765)) (node (lf 1035923583015338118) (lf 918820091528314908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1103473178237517846) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007699) (lf 8560226080294565445652) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 864793392365174842) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 134705745166440) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 1008926172627337306) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 1008911876090413120) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457250336) (lf 6272613637970259607564) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 7674593222366639472676) (lf 3424565) (lf 3424565))) (node (node (lf 35736342732825) (lf 105560230330392) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736550504854519879) (lf 1035951066443415636) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407277777063) (lf 6125039689778361270292) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162463) (lf 8560226090190170095654) (lf 3162463) (lf 3162463)))) (node (node (node (lf 221195) (lf 126452897726488) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8265123215508996046876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 134704671227936) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 6125057705276382412822) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 105562176651328) (lf 1812111379) (lf 1812111379)) (node (lf 532529) (lf 900822185827434554) (lf 532529) (lf 532529)) (node (lf 16644833497) (lf 118761215451216) (lf 16644833497) (lf 16644833497)) (node (lf 3244303) (lf 765696603209416730) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 125351439925259) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 918844282260521032) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 828753600296828940) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408193) (lf 7453277329477995986980) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454609) (lf 5772050456) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047094345) (lf 126450951569494) (lf 7047094345) (lf 7047094345)) (node (lf 860263) (lf 7453223277486374420500) (lf 860263) (lf 860263)) (node (lf 3539301) (lf 891813893100847152) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 127555697705022) (lf 548883)) (node (lf 15235113123) (lf 1117015860944044056) (lf 15235113123) (lf 15235113123)) (node (lf 58829174300739) (lf 134703731400778) (lf 58829174300739) (lf 58829174300739)) (node (lf 13355992209000575549482) (lf 7305703368091958116372) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 112711552966797) (lf 1026906486007955484) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 7527136367765052981292) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1103490771497566246) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 8191147084731138834454) (lf 2105581) (lf 2105581))) (node (node (lf 83418980732527781374738436) (lf 1117002667811340360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606375) (lf 9150566947541339553850) (lf 12416606375) (lf 12416606375)) (node (lf 990912328639266970) (lf 7231790286609372577804) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391773) (lf 7674593220167616217120) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 1116978477548142616) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1008916274808094792) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339076) (lf 7305793435686459179020) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260747) (lf 8781695104366632828964) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 3506557) (lf 1044949475108126800) (lf 1597603)) (node (lf 1026915284114751620) (lf 864776896133988380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 1103472078591655956) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449747505) (lf 972885281584218132) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433739) (lf 1008900880973791243) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 1103496269726875696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105593) (lf 972888580253368342) (lf 2105593) (lf 2105593))) (node (node (lf 18143619768341) (lf 136348770959444) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 918839882737614912) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 8559964867118130970636) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 972886381901168672) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 1008908577555300376) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 8559964871516177481748) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473749) (lf 999900283486847014) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 112159246352408) (lf 7674755370644922777670) (lf 13221798021)) (node (lf 860199) (lf 981870486714220572) (lf 860199) (lf 860199)) (node (lf 130306155323589) (lf 1103490770423824406) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 6125012669280108625942) (lf 679987) (lf 679987))) (node (node (lf 663569) (lf 102263641784378) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 186922681647124) (lf 1103490773510832196) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 6125057707475405668378) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 1117012562409111563) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244511) (lf 1116998268757917760) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212065) (lf 7453205258689818394636) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 8781397866791225835556) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293657) (lf 109956934729752) (lf 53330676293657) (lf 53330676293657)) (node (lf 927851487757353094) (lf 1117018059967332436) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127008828350631) (lf 7231844334202947633172) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 792726997066711082) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1269899) (lf 136348770959384) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 9150566931048665137180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 7674584207470803320854) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 981890280943468608) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 9150485882748046737466) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794139) (lf 134705074339934) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 936849887898239002) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 1117019159478976523) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901280) (lf 1008916274136907848) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9445746397715736690848) (lf 8560036924712169029644) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522881) (lf 8560081973902582349860) (lf 3522881) (lf 3522881))) (node (node (lf 8265006124671624773776) (lf 126450682986520) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128106595147973) (lf 8486511200076538052698) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032805) (lf 8560027921910960783380) (lf 8121032805) (lf 8121032805)) (node (lf 3359083) (lf 1044936280431722544) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 118760410644548) (lf 1138821)) (node (lf 6778298403) (lf 136347495776280) (lf 6778298403) (lf 6778298403)) (node (lf 99740291233317385788735498) (lf 1103473177566429196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 8560081965106489327636) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 1116978477548142603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 8265006130714777223212) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 118758396878886) (lf 6510223437) (lf 6510223437)) (node (lf 2007261) (lf 118759605059606) (lf 2007261) (lf 2007261))) (node (node (lf 10000416900) (lf 1117004867103031372) (lf 10000416900) (lf 10000416900)) (node (lf 12349489318) (lf 1026922976736215098) (lf 12349489318) (lf 12349489318)) (node (lf 14832853149) (lf 972858892767887372) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 7231916398394055458848) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 918828887084204056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 9150611991234194735176) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474425541) (lf 8560181039900245147660) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440973) (lf 828759099599880230) (lf 3440973) (lf 3440973)))) (node (node (node (lf 172037) (lf 85770966892568) (lf 999906875724562494) (lf 172037)) (node (lf 1368103) (lf 864776897476165660) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 1103489670777962516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317522141232) (lf 7674737328758622568468) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1695879) (lf 1035922479140667403) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 981879282807242796) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1044931878828441648) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 1044953870872936470) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261025489527685140) (lf 126452897726550) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103366643826842) (lf 105558888316992) (lf 103366643826842) (lf 103366643826842)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 999917875270238240) (lf 3375405) (lf 3375405))) (node (node (lf 10805829787) (lf 1116994970222805016) (lf 10805829787) (lf 10805829787)) (node (lf 1026930679425286276) (lf 123151745466452) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 6272586620770541846548) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 7305793449980110340134) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 9328820248) (lf 8191291228506517274698) (lf 1630343)) (node (lf 860209) (lf 85769021194268) (lf 860209) (lf 860209)) (node (lf 121509793800333) (lf 765696607303057434) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 6125039690877872898070) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1008908580172857402) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 9150620983040286703660) (lf 1450033) (lf 1450033)) (node (lf 65427317907527) (lf 1103509465208782916) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178765) (lf 6494001596149522546714) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 1035951068658057312) (lf 102815008776339) (lf 102815008776339)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 6125057699778824273932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 7453250307880231714852) (lf 3506491) (lf 3506491))) (node (node (lf 87046201075363972919820304) (lf 1035937872303685656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 1026940568519524438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044962122311188646) (lf 972865490374623252) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3514795) (lf 972874287944171562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143965709) (lf 837755301658050588) (lf 42333143965709) (lf 42333143965709)) (node (lf 837765199679471754) (lf 9150593952646429409308) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185273) (lf 7231871356900223533078) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 1035933474257109003) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 102260353433658) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844702937114) (lf 134706148081774) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227927) (lf 972886381498515482) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 774704900767711256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 1117002666804412488) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 8560054939110678544396) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 936849888569327652) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 123151745466392) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 1026940568922259546) (lf 119311039013061) (lf 119311039013061)) (node (lf 860233) (lf 7305658332095684329492) (lf 860233) (lf 860233)) (node (lf 3506539) (lf 7674728336952530599984) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 8781541988576371720240) (lf 155653)) (node (lf 11476967587) (lf 1026940568519524376) (lf 11476967587) (lf 11476967587)) (node (lf 1044949476249747652) (lf 9150621011627589025888) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093924) (lf 8560036929110215540756) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017446539126980612) (lf 85770967351324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 837764094328520748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1103512761596231716) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410180837560) (lf 7305676347593705472022) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1116994970223018042) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 5903624713299868942348) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 7674584212968361459744) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 85767544340504) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 109958277021768) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 972874285930905612) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 8560172045895129923620) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 3187075) (lf 999907981276201030) (lf 1335431)) (node (lf 3020201989) (lf 774704904928591900) (lf 3020201989) (lf 3020201989)) (node (lf 8043708269824413548682) (lf 1044912087619141644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 1044936278552674324) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961593105864873607178) (lf 900814492534374444) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 103915728511117) (lf 8043681230626878980140) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 1103492970789290026) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153055660864929980) (lf 972885281718435862) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 47830836387863) (lf 123154631229524) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 900825484228100160) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 6124994649384040972300) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 891813892027105312) (lf 3326241) (lf 3326241))) (node (node (lf 1302559) (lf 1116987273641295896) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 112157300260940) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 6272568606372032331796) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211601) (lf 8781442903887011250214) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 102258473893899) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 11745419427) (lf 8486403079600620503068) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323595) (lf 1103509461987557396) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 972888580119150612) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 114361558327376) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 136347495612427) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 105560230494272) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818512) (lf 972862191302819852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 7231871364596804927524) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 1008911876090232856) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 119853881704532) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 972862191839690772) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473755) (lf 972886382303821862) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188989885655154692) (lf 123154362794008) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 58827831894059) (lf 1035913683047989276) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132620) (lf 792721503602212896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 7674566193072293806102) (lf 2040053) (lf 2040053))) (node (node (lf 936845490254913676) (lf 1116994970222805003) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4362477613) (lf 864793388808405050) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930377) (lf 1103509465343000646) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326221) (lf 7674593216869081333786) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539944263818) (lf 1117015860944044043) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 1116998268758081600) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441489) (lf 8560027917512914272268) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277119) (lf 792723698531827748) (lf 3277119) (lf 3277119))) (node (node (lf 106113677893777) (lf 1008918473160097816) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028807) (lf 1117015860944044118) (lf 7047028807) (lf 7047028807)) (node (lf 7047274597) (lf 6493992585651732906004) (lf 7047274597) (lf 7047274597)) (node (lf 3424613) (lf 972886382572257322) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 999917876343980080) (lf 286731)) (node (lf 12013854883) (lf 1026943867054456856) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1117019159479009382) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7674611227969055965204) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 837764095804915756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 101166210834470) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 7305703369191469744150) (lf 1007675) (lf 1007675))) (node (node (lf 5704458261) (lf 1026930675263766600) (lf 5704458261) (lf 5704458261)) (node (lf 20669939732) (lf 8265123232001670463546) (lf 20669939732) (lf 20669939732)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 828753601639006240) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638229) (lf 1026906483658555416) (lf 103914654638229) (lf 103914654638229)) (node (lf 14161600707) (lf 981894677043822664) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 909828289194442764) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 972891879727824932) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1044946176573243466) (lf 1597579)) (node (lf 125905692565637) (lf 9150422815860589019164) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 693635714730115092) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 7305793440084505690132) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 94567328825388) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 918828887621337132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 1103489672657010736) (lf 123709085524113) (lf 123709085524113)) (node (lf 2097374) (lf 8191246163922941165590) (lf 2097374) (lf 2097374))) (node (node (lf 1252047977422446610) (lf 7114227723) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 34638576050203) (lf 8486403099391829803072) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 7305586270103599759372) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 7305793446681575456800) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 102260219002904) (lf 6375612447) (lf 6375612447)) (node (lf 125907840344261) (lf 8265123241897275113548) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 7305586274501646270484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 105562444922904) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 3288653861) (lf 918820091662532636) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849485) (lf 1103478675795738646) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007667) (lf 1044953870738718740) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 102263641767994) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 8412697176895033917484) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 134706147819630) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 7674566195271317061658) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 1026940568519524363) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1026926274868330560) (lf 12684992669) (lf 12684992669)) (node (lf 193520556703776) (lf 828750301761896460) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473717) (lf 972868789983297572) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777241) (lf 1116998268757737496) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511682) (lf 123152416637012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608413863) (lf 6272613642368306118676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211615) (lf 999917875672891430) (lf 3211615) (lf 3211615)))) (node (node (node (lf 352267) (lf 7113736203) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1103509462792863776) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 6272631657866327261206) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 105558753935371) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 8043681238323460374586) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644776136) (lf 1103509466014089296) (lf 16644776136) (lf 16644776136)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1117018059967332363) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 9150503904843137646664) (lf 141300197695649) (lf 141300197695649)) (node (lf 8302034753247350751392) (lf 747674508118507532) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440961) (lf 7674638258362913259556) (lf 3440961) (lf 3440961))) (node (node (lf 864779649745649808) (lf 119852807913496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12101532530700077023300) (lf 1117019159478976598) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121032805) (lf 7674584206371291693076) (lf 8121032805) (lf 8121032805)) (node (lf 3359079) (lf 909828291610361904) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 891820490707484740) (lf 548899)) (node (lf 8338730055520019054755) (lf 125351439925272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1103463281961631756) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355992209000575352874) (lf 7453277320681902964756) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 6346382602072256233604) (lf 1035913683047514123) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 864785692092792876) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 1103492970520854566) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 882806692101259286) (lf 2105565) (lf 2105565))) (node (node (lf 85771907383428) (lf 1117002668079775816) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416606359) (lf 8412724206189379584058) (lf 12416606359) (lf 12416606359)) (node (lf 999919527894007962) (lf 7305577262904345001996) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 972868789714862112) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 837764092583575576) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 9150593976835685220424) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 7453376395475658784780) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342667) (lf 6494019617145101828134) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 122060287705182) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 8043645193033766928412) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1103473178103300116) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047094321) (lf 8191237155624174780436) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695883) (lf 1008900883859898412) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 8412634126500250615852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 134704671359024) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105569) (lf 972891878788300822) (lf 2105569) (lf 2105569))) (node (node (lf 1677910037) (lf 119852807929867) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 918839882871832640) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195679) (lf 6051225687487578062860) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 8560181050895361425440) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 1026922976333217816) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649893058) (lf 9150611993433217990732) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1044936279760633894) (lf 3490133) (lf 3490133)))) (node (node (node (lf 882795696851353733) (lf 112155286503435) (lf 972891882009526342) (lf 882795696851353733)) (node (lf 401445) (lf 1008892084881096732) (lf 401445) (lf 401445)) (node (lf 114912724033677) (lf 1103496267982045206) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651140118577370775602) (lf 7231817313704694988822) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3288604689) (lf 102260353220619) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 8412724198492798189612) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1103496271069052996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 6493992588950267789338) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 1117012563684425818) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893935505438) (lf 8265123235300205346880) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025179345) (lf 7674566187574735667212) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 6494019616045590200356) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293649) (lf 981894675969933336) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486430125394151096454) (lf 1117019159478976596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 7305631310497920057364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 7305703380186586021930) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1400971) (lf 774704906874748956) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 8412724189696705167388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 792723702625468452) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 972867689532129302) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013707411) (lf 1008911878707740736) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 8412634134196832010298) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 122060287205470) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 1044936278955327514) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 1117019160754192486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620096835744) (lf 1026930672914825288) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9445746396616225063072) (lf 6494019602851450667020) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 7114227736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119311039013063) (lf 1008926170412744794) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258185) (lf 6272640663966070390804) (lf 7047258185) (lf 7047258185)) (node (lf 3391851) (lf 936845484885524528) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1044942878038360132) (lf 1204357)) (node (lf 368677) (lf 7084324429206577840156) (lf 368677) (lf 368677)) (node (lf 113813212455107) (lf 1103478675124649996) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 882806691967041556) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 8412580083304722071596) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 1103503965637296166) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 1044936278686892054) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 9060401236) (lf 85771907383428) (lf 85771907383428)) (node (lf 12349489302) (lf 9150611983537613340730) (lf 12349489302) (lf 12349489302)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 7305703374689027883040) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939732) (lf 94563637493784) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55530505183301) (lf 1035937872572366920) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474425509) (lf 8781559983183671934988) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457357) (lf 7305703377987562766374) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 85763786211339) (lf 127557845188670) (lf 303109)) (node (lf 3154436131) (lf 9150449837458353291292) (lf 3154436131) (lf 3154436131)) (node (lf 1495237412451287052) (lf 1103490770289606676) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657385142991847472) (lf 972886381095862292) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1433759) (lf 94567060553772) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1008900880974118956) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1103512762401538096) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 1071975468637208598) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 126450683002891) (lf 1269787) (lf 1269787)) (node (lf 103366643761306) (lf 981890277923520576) (lf 103366643761306) (lf 103366643761306)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 1044953871544025120) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 900825483422728216) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878448541828) (lf 125351037157460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490135) (lf 7674728331454972461094) (lf 3490135) (lf 3490135)))) (node (node (node (lf 204805) (lf 9060401176) (lf 999917878491463760) (lf 204805)) (node (lf 1333122667527847972) (lf 1116978477548601372) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 130305886822541) (lf 909811795379175450) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 1035930175722176523) (lf 14026940557) (lf 14026940557)) (node (lf 3288719405) (lf 1116987273641803820) (lf 3288719405) (lf 3288719405)) (node (lf 52232641372183) (lf 1103512763743715396) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 1035951066443415563) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 8486511185782886891584) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 6493992581253686394892) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 7674611236765148987428) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919787536) (lf 109958276907032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 1035947767908483158) (lf 1646665) (lf 1646665)) (node (lf 1071984270166769830) (lf 8191075026037589147668) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3539297) (lf 8560081977201117233194) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42333143932933) (lf 837755296490422283) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 1026906484061798428) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1103496268921569316) (lf 7449731143) (lf 7449731143)) (node (lf 141303956054201) (lf 7674593214670058078230) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 105562176831552) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 981886979388637242) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 1103509466953613406) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277079) (lf 1044953871141371930) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 837755296490422296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 981894675970048072) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 828759097855049740) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 118759605174308) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 125351037157400) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035269) (lf 9150612001129799385178) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 7453232284685629177876) (lf 136904835916005) (lf 136904835916005)) (node (lf 3285391) (lf 972885283463266352) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 8560199074089963962416) (lf 286725)) (node (lf 12013838499) (lf 1035947767908483096) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296258756) (lf 1117015860944126048) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108541542600) (lf 6494019607249497178132) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293082253) (lf 85767544340491) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 837764094462738476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 1103475378334548006) (lf 16040730831) (lf 16040730831)) (node (lf 1121530463204868280) (lf 972870988067061782) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5704425491) (lf 109960223178824) (lf 5704425491) (lf 5704425491)) (node (lf 12550824099) (lf 1008908577555529786) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 6051198665889813790732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 972867690203217952) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 85767678558232) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 1117002666804428872) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8560081960708442816524) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7674737337554715590692) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1044943977549987910) (lf 1597575)) (node (lf 6778363941) (lf 9150359765465805717532) (lf 6778363941) (lf 6778363941)) (node (lf 927853687049044106) (lf 1103512759985618956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 891794094777942036) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 94567060373548) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 8486403088396713525292) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 134702523875376) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936159) (lf 8560172038198548529174) (lf 17248936159) (lf 17248936159))) (node (node (lf 1252017190694215698) (lf 125353386082388) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16644571321) (lf 900825484362317888) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 6272568601973985820684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 936849888300892192) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 864793387331960856) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342723) (lf 1117004865827668044) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108474179749) (lf 6493929535256949604372) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244369) (lf 101166210334758) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 102263909990424) (lf 7674755369545411149892) (lf 4630683653)) (node (lf 15503515811) (lf 900805694495195164) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 1103469879702585366) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 8560199058696801173524) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 864793392096739386) (lf 139277) (lf 139277)) (node (lf 7449468971) (lf 1035922479141011500) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 16443441336) (lf 6107586627) (lf 6107586627)) (node (lf 3293443) (lf 7231844337501482516506) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 136348770959446) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1116998268757901376) (lf 12685107357) (lf 12685107357)) (node (lf 193520556818464) (lf 8559982881516640485388) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 7305658340891777351716) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1026926274868150296) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419458) (lf 1117012562409111636) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 128108608643271) (lf 8559982885914686996500) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490139) (lf 8560181054193896308774) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 123154631229464) (lf 1138699) (lf 1138699)) (node (lf 58827831861283) (lf 85769021210652) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 134702523744288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 972865490508840982) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 401453) (lf 8043645209526441345082) (lf 401453) (lf 401453)) (node (lf 136354476007624) (lf 1103512763877933126) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162383) (lf 8781397861293667696666) (lf 3162383) (lf 3162383))) (node (node (lf 8043618171440365453450) (lf 1117015862219309152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171361) (lf 918844280918343752) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709622460577) (lf 6272640659568023879692) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309887) (lf 7231916400593078714404) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938193) (lf 1026932871938015256) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416069) (lf 1035953265466703958) (lf 5436416069) (lf 5436416069)) (node (lf 8121032807) (lf 828752501322055700) (lf 8121032807) (lf 8121032807)) (node (lf 3457381) (lf 1044953872215113770) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 1044953872617766960) (lf 548875)) (node (lf 15235080355) (lf 1035951066443415576) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 134701986570288) (lf 58829174317131) (lf 58829174317131)) (node (lf 58830516477995) (lf 972870987932844052) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112710479093893) (lf 1008892087498440732) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 9150422824656682041388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 134701314981926) (lf 14966972615) (lf 14966972615)) (node (lf 3113082) (lf 7674638250666331865110) (lf 3113082) (lf 3113082))) (node (node (lf 5704491029) (lf 109960223342664) (lf 5704491029) (lf 5704491029)) (node (lf 169328146415636) (lf 8412697184591615311930) (lf 169328146415636) (lf 169328146415636)) (node (lf 999920078253867162) (lf 828743704692031500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 7231871362397781671968) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682645) (lf 1035913683047514136) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 9150566955237920948296) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 936849886958714892) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 8560226089090658467876) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 3441021) (lf 118761215950928) (lf 1335443)) (node (lf 94569074278532) (lf 7379562406379015110684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1103469879568367636) (lf 1679437) (lf 1679437)) (node (lf 7449944145) (lf 7453367392674450538516) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695889) (lf 981879282806915083) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 918828887755554860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 1103490772168654896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17181819102) (lf 8560181045397803286550) (lf 17181819102) (lf 17181819102))) (node (node (lf 10671546515) (lf 136348502523988) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909034) (lf 900825485704495168) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913148743045081579550) (lf 7453160222693544607756) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457321) (lf 8560172043696106668064) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 102260353220632) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342661) (lf 8412697194487219961932) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 7674521155976508391444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 109960223064088) (lf 999917877686157380) (lf 11074183301)) (node (lf 319525) (lf 918820093004709916) (lf 319525) (lf 319525)) (node (lf 130305886871693) (lf 134702523662358) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 1071975468502990868) (lf 811091) (lf 811091))) (node (node (lf 270353) (lf 102260219002891) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 119860928987282) (lf 134703730999358) (lf 119860928987282) (lf 119860928987282)) (node (lf 3514795) (lf 972865490777276442) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 1035947767908483083) (lf 87421711769747) (lf 87421711769747)) (node (lf 864795044787617948) (lf 1035933474257289280) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025212121) (lf 7231844329804901122060) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506485) (lf 8191102056431446442020) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777233) (lf 918844280247222296) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007083520195) (lf 1117015860944044116) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 6493974571253223391252) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 1044953871946678310) (lf 3277151) (lf 3277151)))) (node (node (node (lf 614411) (lf 136348502523928) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 8486484144393913319452) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1044923082735419424) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 105562176667712) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 8486403096093294919738) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007624) (lf 1044949471014486096) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 7674638252865355120666) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 18143888236557) (lf 18143888236557)) (node (lf 869298094524989600) (lf 109956934828104) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9445746397716005191840) (lf 7305658327697637818380) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473729) (lf 972874287541518372) (lf 3473729) (lf 3473729))) (node (node (lf 1008894837821505680) (lf 123151745450008) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455614661) (lf 136347495776342) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258185) (lf 972867689397911572) (lf 7047258185) (lf 7047258185)) (node (lf 3424615) (lf 936849889374634032) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375481) (lf 909834889216999492) (lf 9518817198302440800260)) (node (lf 1351717) (lf 1117018059967332376) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 666609718919331852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992207350703931434) (lf 7674638249566820237332) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 7526974222789667537028) (lf 85769020735499) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 864785692227010604) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 1103496269055787046) (lf 6510223439) (lf 6510223439)) (node (lf 2105533) (lf 891813891356016662) (lf 2105533) (lf 2105533))) (node (node (lf 85771907383428) (lf 1035940071326973963) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416508055) (lf 1008908578226700346) (lf 12416508055) (lf 12416508055)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 8560036935707285307424) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 864785690750451736) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336097181763) (lf 8486529204579442917448) (lf 42336097181763) (lf 42336097181763)) (node (lf 1603336999258325028) (lf 7674737324360576057356) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 828755801064947750) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 3383707) (lf 127557845844072) (lf 1089541)) (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 792714906532446228) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337872) (lf 8560172037099036901396) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1302663) (lf 1026915282100977708) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 118759067967536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105537) (lf 8560226081394077073430) (lf 2105537) (lf 2105537))) (node (node (lf 2214797335) (lf 123154362794070) (lf 2214797335) (lf 2214797335)) (node (lf 102816351084699) (lf 918839884214009920) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 6125012663782550487052) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 972891879459389472) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 1035930175722176536) (lf 6375596055) (lf 6375596055)) (node (lf 918844288368394372) (lf 9150621000632472748108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 6051225691885624573972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 1071957877524906022) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 9060384792) (lf 8560226107782356140102) (lf 1237127)) (node (lf 7046832165) (lf 1026906483659014172) (lf 7046832165) (lf 7046832165)) (node (lf 121510062301325) (lf 134704671146006) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 7305604289999667413014) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 102263910219834) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 186922681532436) (lf 936856482887630916) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 7674584209669826576410) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 1026943869403299936) (lf 120407060603027) (lf 120407060603027)) (node (lf 1432179870104141854) (lf 981890278997311552) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 141302345490649) (lf 972865489837752332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440955) (lf 765702100767555620) (lf 3440955) (lf 3440955))) (node (node (lf 87045020344130017658339344) (lf 1008916274136809496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035937878814244998) (lf 136347495776340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071984270166999238) (lf 7453205263087864905748) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473761) (lf 7453277332776530870314) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1663115) (lf 774704900767711243) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 8486511165991677591580) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 134702523777060) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 8560027923010472411158) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161191059) (lf 1026926277217255488) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 918836585679126586) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 134705745428584) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162391) (lf 909811792090742810) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635348) (lf 136347495776267) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1153027619828400288) (lf 1035937872303784008) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 882806693040783396) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453062800) (lf 136347495596056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107132035271) (lf 9150593986731289870426) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 6494001592850987663380) (lf 8121032777) (lf 8121032777)) (node (lf 3441003) (lf 7305793455477668479024) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 909835988728627270) (lf 1335429)) (node (lf 6778363941) (lf 774704903452196892) (lf 6778363941) (lf 6778363941)) (node (lf 120410416455883) (lf 792710508485935116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 891813891221798932) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 837764098019508268) (lf 253969) (lf 253969)) (node (lf 103915728511141) (lf 9150449846254446313516) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 1103509463195516966) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941725) (lf 7305793441184017317910) (lf 1941725) (lf 1941725))) (node (node (lf 10470203524) (lf 5772050443) (lf 10470203524) (lf 10470203524)) (node (lf 101167016493206) (lf 9150620990736868098106) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101304989) (lf 8559955859918876213260) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 7674638256163890004000) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939724) (lf 981879282806915096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681093) (lf 1044953870201847820) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490125) (lf 7674638259462424887334) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 85771235328024) (lf 7453376426261984362564) (lf 565253)) (node (lf 6912532515) (lf 900805693018800156) (lf 6912532515) (lf 6912532515)) (node (lf 1495239061920055308) (lf 936830094608564244) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317119488048) (lf 8191246162823429537812) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1695903) (lf 94565113888779) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1026915279752036396) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 134703329247300) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 8560289131788860375062) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 126453166162006) (lf 32437673631771) (lf 32437673631771)) (node (lf 846779546229620890) (lf 1008911876090396736) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1008928926708908190) (lf 7305604284502109274124) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 6272640672762163413028) (lf 3440941) (lf 3440941))) (node (node (lf 14966595743) (lf 105558753935384) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878649892996) (lf 126450683002964) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 7231817312605183361044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 972885282792177702) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204817) (lf 9328836632) (lf 1044953874765250640) (lf 204817)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 936833393143447578) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 102261695397899) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 7379562422871689527354) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672326) (lf 1103496271203270726) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 7231871359099246788634) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 123154362876000) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1008911876761583680) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961617) (lf 7231862344203410636812) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162431) (lf 972870989006585892) (lf 3162431) (lf 3162431))) (node (node (lf 106113677910173) (lf 1117002666804314136) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 1117012562409111638) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 8560009907512451268628) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309923) (lf 891813892698193962) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42334217805837) (lf 837755301926486044) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 9150611967044938924060) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 134704671260708) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 972868789043773462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013756563) (lf 105560230330379) (lf 12013756563) (lf 12013756563)) (node (lf 483379) (lf 1008908577555513402) (lf 483379) (lf 483379)) (node (lf 122610379350227) (lf 1103512766159634536) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293463) (lf 6125057710773940551712) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 864776894657298456) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644342851) (lf 1008916274136924232) (lf 6644342851) (lf 6644342851)) (node (lf 6913024067) (lf 7231916387398939181068) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 1044936279626416164) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 126450683002904) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906181) (lf 9150621008329054142554) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608659657) (lf 7674593213570546450452) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375473) (lf 7674737344151785357360) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 972891880533131312) (lf 548869)) (node (lf 15235063971) (lf 119853881704472) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766045382) (lf 9150621013826612281444) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136355080093896) (lf 828755799856988180) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112710479126669) (lf 85771235786780) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 8043618180232095678508) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 1103478676869480486) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 828759098526138390) (lf 1007723) (lf 1007723))) (node (node (lf 1946361877) (lf 109960491614280) (lf 1946361877) (lf 1946361877)) (node (lf 12550824083) (lf 1035930175722405946) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 6124985642184786214924) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8560027928508030550048) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 981870486713761816) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 8265123239698251857992) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 882806691430170636) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 972886382169604132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1071965575314260038) (lf 1204363)) (node (lf 6778298373) (lf 837755298235498524) (lf 6778298373) (lf 6778298373)) (node (lf 981897982156300426) (lf 1103464382010146836) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911055) (lf 936830091722735636) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187975) (lf 94563637493771) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 900814490588217388) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 101166881923120) (lf 114912724066449) (lf 114912724066449)) (node (lf 17181819102) (lf 7674737329858134196246) (lf 17181819102) (lf 17181819102))) (node (node (lf 10256777031044749778962) (lf 125353654517844) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1531963) (lf 8043681241621995257920) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 6493929530858903093260) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 1044936279357980704) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 900822184887795736) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 1035940071327055948) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 828744804740546580) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260753) (lf 882806693175001126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000375941) (lf 105562176487448) (lf 972891881875308612) (lf 10000375941)) (node (lf 15503581351) (lf 9150485866255372320796) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849541) (lf 1103472078725873686) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007715) (lf 972891878654083092) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 1116987273641639980) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 14497022075) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 1008926169741606923) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 981890277923536960) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 6051252709085342334988) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 7453232293481722200100) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293663) (lf 1035933474257109016) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736546106405347394) (lf 1026943867054456916) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407277777095) (lf 6051252713483388846100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539291) (lf 972891879862042662) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106507) (lf 125353386082328) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1116978477548617756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 936836691678330912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 900825487650652224) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 9150449853951027707962) (lf 4362477613) (lf 4362477613)) (node (lf 15034163400) (lf 118760812798026) (lf 15034163400) (lf 15034163400)) (node (lf 3211535) (lf 6494019610548032061466) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 1035953265466703883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 8043699260418551283784) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345375905) (lf 6494001588452941152268) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 1117004865827602456) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047028805) (lf 1117018059967332438) (lf 7047028805) (lf 7047028805)) (node (lf 7047274569) (lf 7305649324896429572116) (lf 7047274569) (lf 7047274569)) (node (lf 3506533) (lf 882806693846089776) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 8781695110963702595632) (lf 286739)) (node (lf 12013887651) (lf 123152416636952) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 16443179131) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355992209000575549514) (lf 828759098391920660) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 112711552835717) (lf 1008892084880637963) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 7379562415175108132908) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1103489671985922086) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 972874286601994262) (lf 2105589) (lf 2105589))) (node (node (lf 5704425477) (lf 109958276907019) (lf 5704425477) (lf 5704425477)) (node (lf 20669825044) (lf 981886980462428218) (lf 20669825044) (lf 20669825044)) (node (lf 999920078253801626) (lf 666609714825691148) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 7305658338692754096160) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 85769020735512) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161633475) (lf 8486511190180933402696) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1044936278015803404) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 1044953871812460580) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 3473789) (lf 999913478834339920) (lf 1597587)) (node (lf 125355869642914) (lf 864776895999770652) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 720657312494387220) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944113) (lf 7674728321559367811092) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302667) (lf 1008900883591462956) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 8043699245025388494892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 1103492971191943216) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1949918) (lf 7674755344256643710998) (lf 1949918) (lf 1949918))) (node (node (lf 86871553228934) (lf 136347495596043) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957909018) (lf 9150485886046581620800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 7674521151578461880332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7674737335355692335136) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 981886979388424216) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 9150566957436944203852) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074083391570215076) (lf 972859992816402452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 118759605190694) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 109960491499544) (lf 1044953873959944260) (lf 13221666949)) (node (lf 401447) (lf 9150503880653881835548) (lf 401447) (lf 401447)) (node (lf 121510062301381) (lf 1103489670912180246) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 8560289130689348747284) (lf 811059) (lf 811059))) (node (node (lf 401425) (lf 102263910203450) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 981879283881033772) (lf 11879702695) (lf 11879702695)) (node (lf 186922681647172) (lf 134704133701694) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178761) (lf 8560009910810986151962) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 119853881704459) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 105560230510656) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025212113) (lf 7305631306099873546252) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 8560036937906308562980) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293661) (lf 109956800512024) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 125351439925332) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 828750302298767380) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 136347495104523) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 981870487788011548) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 1103473179177041956) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 7231862349700968775702) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 105558888153099) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 900822187169611834) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 1103512764549021776) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 891813891624452122) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 126450951569419) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620096901296) (lf 981894675970031688) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9445746397716005126304) (lf 7453232280287582666764) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506497) (lf 8191147092427720228900) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880453079196) (lf 125351037141016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 119310502125765) (lf 8412724223781565628506) (lf 119310502125765) (lf 119310502125765)) (node (lf 860261) (lf 8191093040436098662420) (lf 860261) (lf 860261)) (node (lf 3457383) (lf 118759605272624) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 936856486981271620) (lf 1106053)) (node (lf 3020202019) (lf 1117019159478976536) (lf 3020202019) (lf 3020202019)) (node (lf 99740291179273090748661770) (lf 693631316683603980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 972874286467776532) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 1116978478555529244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8043645201829859950636) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 134704671277094) (lf 5436448841) (lf 5436448841)) (node (lf 2007277) (lf 936849887629803542) (lf 2007277) (lf 2007277))) (node (node (lf 10470203538) (lf 112157300195339) (lf 10470203538) (lf 10470203538)) (node (lf 12013854871) (lf 9150593969139103825978) (lf 12013854871) (lf 12013854871)) (node (lf 14832853197) (lf 7674512144379207122956) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 7305676353091263610912) (lf 3490077) (lf 3490077))) (node (node (lf 6936696433977169445004) (lf 900814488306286616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46734412128323) (lf 1026930673317609544) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603338648727093284) (lf 972886380558991372) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391821) (lf 8560054953404329705510) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106501) (lf 123154362793995) (lf 1071984267011932264) (lf 106501)) (node (lf 125355869642884) (lf 8486367050803601473564) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061920104516) (lf 134702523645972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317522337840) (lf 7453376399873705295892) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 1433735) (lf 1035922481355735084) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 94563772039212) (lf 1433647) (lf 1433647)) (node (lf 1008921229187940496) (lf 1103509463866605616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 999917874599149590) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214797333) (lf 123151745466379) (lf 2214797333) (lf 2214797333)) (node (lf 103366643826858) (lf 9150503900445091135552) (lf 103366643826858) (lf 103366643826858)) (node (lf 15101321375) (lf 6272586616372495335436) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 8560226086891635212320) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 102261695397912) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1117004865827848268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 6125012668180596998164) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 1044926379994890278) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 5637341195) (lf 1044953874094161990) (lf 1368199)) (node (lf 860197) (lf 1035913683047972892) (lf 860197) (lf 860197)) (node (lf 130306155323533) (lf 1103509462121775126) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 7674539171474529533974) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 981886979388424203) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 134704671522884) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 6272640667264605274138) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 1026943867054456843) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179320012783646) (lf 9150566950839874437184) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123710025179297) (lf 8560009903114404757516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 7231889378995314442276) (lf 3473723) (lf 3473723))) (node (node (lf 87046200935750735069642768) (lf 1026930672914726936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177416278150) (lf 1008926169741606998) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071984270166999206) (lf 7674566191972782178324) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490145) (lf 7674638261661448142890) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155085) (lf 774704907143184412) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 1008892085552283676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 134701180764196) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185305) (lf 828753600967917590) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 9150503897146556252218) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696389844703002650) (lf 127557845344360) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211543) (lf 7674737332057157451802) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635340) (lf 136348770959466) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 109958277005384) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 972870987395973132) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 891813892295540772) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 119852807929880) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 8486529214475047567450) (lf 128107668906183) (lf 128107668906183)) (node (lf 991337) (lf 828753600833699860) (lf 991337) (lf 991337)) (node (lf 3457387) (lf 7453367408067613327408) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 936857586492899398) (lf 1597573)) (node (lf 303109) (lf 8264916049926136627228) (lf 303109) (lf 303109)) (node (lf 120410282221763) (lf 134702523580428) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449960551) (lf 936849887495585812) (lf 7449960551) (lf 7449960551))) (node (node (lf 385041) (lf 864785690750451723) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 1103512761730449446) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941693) (lf 7453367393773962166294) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 119852807913483) (lf 1237015) (lf 1237015)) (node (lf 12349390998) (lf 1116994970223198266) (lf 12349390998) (lf 12349390998)) (node (lf 14832738461) (lf 8781316788803793485836) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 972874287273082912) (lf 3244321) (lf 3244321))) (node (node (lf 8117414155484147122316) (lf 1008900880973791256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 1117002666804592712) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 6051207677487115059220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539277) (lf 972874287675736102) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 94560952975371) (lf 7674737355146901635140) (lf 1409392645)) (node (lf 6912598055) (lf 900805693153017884) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082885) (lf 134704671129620) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 8560181044298291658772) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 94565114216492) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 134703463465030) (lf 5704933443) (lf 5704933443)) (node (lf 3195139) (lf 6051252716781923729434) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397651) (lf 7114244107) (lf 32437539397651) (lf 32437539397651)) (node (lf 102816283967642) (lf 1026926274868314176) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 6494001601647080685604) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 105558888153112) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 136347495612500) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 7305604288900155785236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 8191237165519779430438) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 119852807421963) (lf 598033) (lf 598033)) (node (lf 58826892337187) (lf 1008892084881113116) (lf 58826892337187) (lf 58826892337187)) (node (lf 8117504253868195217548) (lf 134704671178778) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 7231844335302459260950) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 102263910383674) (lf 14027071633) (lf 14027071633)) (node (lf 401455) (lf 7527136375461634375738) (lf 401455) (lf 401455)) (node (lf 12618104419007622332438) (lf 134704671539270) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 7305658335394219212826) (lf 3260685) (lf 3260685))) (node (node (lf 6862900449933387776138) (lf 123152416636939) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 9150593972437638709312) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961569) (lf 7305649320498383061004) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211583) (lf 8560054952304818077732) (lf 3211583) (lf 3211583))) (node (node (lf 123705863954589) (lf 112155823800344) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528773) (lf 1026943867054456918) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 1044936280029069354) (lf 3375461) (lf 3375461)))) (node (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 9150620974244193681436) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1103509463061299236) (lf 14027448523) (lf 14027448523)) (node (lf 1153058410180968664) (lf 8191102048734865047574) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1026922976333430842) (lf 1532083) (lf 1532083)) (node (lf 122610379350219) (lf 5534689831825006821388) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 6493992592248802672672) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 900805692213133336) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1026930672914841672) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 7305703363693911605260) (lf 6913024035) (lf 6913024035)) (node (lf 3211591) (lf 936838887815757860) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 136347495612440) (lf 3422871587) (lf 3422871587)) (node (lf 128107668971721) (lf 1117012562409242714) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 972868788909555732) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408241) (lf 972886382974910512) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p36762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a541b647938ece1e4a381c8230e0547ee0738131024947e615991f781b20bda8fac02f077547ce03881c123d147c6110907aa3df06ec0605081840208ca3b1c07321011bae24685dc8147028c37587fb0ec60d528f6c6eb014547ae0708481018147a607091e7890603028f2d1390105478e0608027025d478616882f6a3bf01ac8a351dd8efa1b3a8edc06d0d92470a404c8090ee61dc41b051d9885a12c28dcc37f2371475e0278114a3ab03843c051298efe1e36412878c8f0301cc16680c0884f01d421346e9814644a409346e581461b94374882310261b3c3c091d380c6001c1e251d181b2473a215c0750855473e02b82cf018147361f2849ca2ab06bc0349154a39702b48e4c0bf05e5471e01b8082a38b02b417b51c388d60dfc8e0c3e1078d46fe2b284b48ddf1bbc05151bd826a049a8ddc0a901760bca8dcc60b083146de36987a4a36b028c37587fb0ec60d4a8d9c0a30dd61fec3b18356a2fb04d48be51b18dca028a8d7c32b06ad46b60e18320a3570fcc25a51a9809a044a8d3c03d07ce018a8d2c35905ed468e3fd87628e53028c39481daa34302ec17b5121802a028c89086be8e6f1f3c39b519f81de466a8cec0bf0969466e02a81c3025d46460d780692321465602a80ef23291de64098778a333080c158519780aa46560dd812e8f0f1d9c3c3519381de04628c8c353028a1d943e7870aa27344e4051518f80920a5c101822c8dcf1b9c0515151809a45428c6c0c500fe018c8c5c6d30db94626075812484cf0cac13351878986149427b517b817645ea8c2c06b04cd460e12d872d1039460607881a0a2ff0b8c1b0475390561d4a414c82b10521a328bec0cd034e075409286f90e3d45ee05482f6a2d303648b451798cfa0c928bbc0dd05ed45d63d487670dc50f4602c848107020f428b9c04d023145c639b87cf0dc145be06c829f05dd45b606e916b859e0bda89fc06f01b20a7c89f49f393e6041c0858a5893e727cc086898ea2d30a7c17946718ce2459e3468817105620a2396c8050e594466051911900c51b3636687b2a2cb12dc2a251639452043458047bf90561efa8b0c61d0bad457e1fa84b0a2bb0ba41ae481990362062376c6ed01451eb641587aca2b70bf4185515983ce0dca8abc2fd061145560759146a2a712140605151840208b28a2c2fd2289453e0fe85bb048145364098726a2971c7c369c8130da5452609a81d4a28f028c894812aa28b0c2487e832e8ea320d43a8514381be15940f951418612442433846db904a1b6a841c6530d1a420c405513f8092024a398c8250e6144f60d2816d2277028c04091398dca208c36c46c98f0e028c36486eea26f1ba4051513581460f1c374913390261e02898c37f09b60f2a897c075225b11fc060512ba252028a893d12701451be640986f8a2531be440986e8a24f1bac86481248deb208c37a51258146446688c86ce8e131fec3845123835a0492382c8250e091df6411877ca2432094373511f8e36075a88ec0d303aa028c394d1190e35058e03881628df71bec3fd8728a2371bd441186cea1731c74378c8250de11cae03a90b88d8f1b1c39547f390561fca11bc72b01461b1c376422f845e007411b416780e203dc0b3511990461b92401c6370d971b2c4015117849e18da88ac05907020f52889c01f006208b2413c8270d1944460388166a1fb43f43a8420b8416083433050e98692147c87446cd8d9a207a887c1cb0a8944360438466a21705040ba5109902e1d1e4158746a20f12ec26851058cd60f0426e50ff8d1a151c87f88288d07198c35c83230d05440e85e8032a2031eb487fc82b0fa143f641a8744a17f0c2c3a4c68d217e1d2287dc7130f5f206c3d747bd8f7a20d438750f98f5643de41a87bc901b194c3e0881b101943d626e87ab0f6f20d43db50f386720cec1828272a1e31c4c877c81b0e9143b6016802f0b1943ae10882d504e543a60f180870339439e1a486a28fa70b4c13944b79032206c3e944ad895a02b425b50e58d621a02871c4bb099d438600d802f0769437e24690aea1bb03cc089509d8712427286dc075090e0e2421550d986860cf286bc0a9015a14f286ac1c30a791d76411875ca1a71ad4868c3470d45433e05680bd03d9433602c83d0a1971e0c864c7fb0df5431e1e985c58b8a1982862c0b3017200ca861c59721831a343f190bf903620b285ec205040e198285dc059090e0f4285cc489085542de33e84eea16b03d426650b38a36118a858c483215f06f429e50ad805e046a3e4c8230f9142ae077811483eb146c23341ef83ea02a40f750a98c361a8a853c6630d0542962ad90a3890612d2850c0dd213f0d9c17b509d80ea121c211509b8ace158435150998ab2153c3515097837a07ac0f686bb0aa21a8a849c0750706424a84ac48100b20fb41c083d2a12710fc23f8422a1231a341ae882910561da2847c61b0cae423628f834b0d45422e32b83492113147c35150878d12103c27a90858d1a1ef4841c835104d420616a8274a0ff0824138507d8d12103c309507b8ce2164c40b87e190561f8283cc28720ef1a3439f8805105d41d632b861b20e7146c35150718d12103c27d506f894612ac060506d8cd219ca835c0ff02c141a633990678c8a0c22832c2e70c79418e3448525098613d2830c49709362ec282fc3c107d5) (ReplayFast.packedGroup 6 0x1aac29192d9129a145c28084ff122a316c96dd1b925a54b66034806d0d12421427c52d785fa0cc296ac20304e54b3e96892cf25a6245430b896f257a259a969c06d00ce4b12967c79b259d4af6036806b25794b463f792cf92de1a1c40752cd8d561aa419b82d52597124431552c990321fd2963d1670ce54b1624c8438a5870b640e28372a57f01a403392bea58301a4033834511264afe0e78176a57b15e430a52bb8d761a8a95cc4bd09f54ade3cd8714a56b01bc06b80c0a567006c11652b18a3e43a41a480c100de0672957c69f0d4211723f5c38107de43323eec5bf0fd61f72956c04b01294aae213842b070607d2954c04d04654a9624692a501814a9e06880c5019e3602952c48d037215c428281e50a79479e0de80df23cd432e26d882b219604aa951c03f018e4a8c41186f50db14a8e0b8807ea5430af41ad8352a53f199411951b5857a0d6c8da529d819210cc0218082a5370324219804322614a6628e81a0a52f00f41ef83c723bb477403152959ffe366e1ef8ffa9b27366c2dd8d92a5270b44242862aa52306fc07b815ea51f186c23245718a0a41aa2b5c5710d2615aa927c07f249e075a946c1b302494a2e0658043086a020a944c15f02c603fc285528785e602fc2585285808e0462941c0e105e53ac6278853c8b9b17343304e439c8604cc75851a1a34207aa940c4e306490e361c6838b0cc149fe2b284aca4fb0e1c1da527b89020f4a157c2a5055d49e61a582b2a4ef12f427a527581c20bda939c3f107a549c60b681d4a4df11bc3c5526d8e920c32935c55b03e549a62d28608a4cf0d8c3515265806e0f9421a806324c7462c040526185a20bba92fc2d105e547be02a91eea4bb0384258525b858a44da92cc565216d495e19581af028949561bc83c4a4a704bc01790cca4a3075c040924f8db61c72926c3870771492e24683d8a49312341eb52478de61b72922c48d2199490e0168118a4830bf4196523f886a020291ec3b90c2e42ca91dc031046548e624090cca46f0fc486652358b8e0f6290bc5a5242d1b0e09390c90d8548ce2d2867d0c1148c615482a70d45065606d819508aa0252917c381219948b633e84eaa457136c095511f8f16447a914c5530969489e0b4811aa44b0e041ec5223804608b2910c5b307b1487e1938144a43b42f411a521b891e0e041e9521986f20f1a157c457012d0aae157869f0555485e1c083f1077148560c78092a42743042ca52118b4a0ee2907c35922f9194e3dd8652a41b43dc27a51238dea448a905c6dd0df204928fdc0db08a6025a8f5c3810771479639b826886bf1a343b8835e870f0e1c1c28660a3b70124154845b012d47360d8878aa14f1ac485351c7902247063eb8542a37b037c25751b98f3a20428d8c0ef025d46361fb83d6a2ab04d489151458cfa181a89ec047232542b600f90aca263019c8f250c7818e44f241ac059218d20ce23991da84cf01ac133483181a24732417c06d237120b61639154905711d4898482580ce4632411c1a723f5206e02c91ea9027069c8de480588da47023fdc067238d1fde34591448fe3013411646138d0e184a30ac6870c29184634386108c1f1a1c30744f98d1213e227ac68909e9051603481448107019c041426980d609a20a3c069028d052e034814a80ff019c03f441780da105a0a4c0690291105603684148103019c04047ed893210da135c06b04d510660368418865b1a2c19644fb8d1213ea27bc68909ed0cc63458330865f1a2c19747e390361fb23dcc81b0f711f6640d87e28f2f20ac3cb473b90561cea388c82b0e211b0640986c08de7204c379478b904646c235ec8230d791dce411878a8ee31dcc3b8475b8ee61d6a3a7c7730e9d1d0e3b987428e5f1dcc39747198ee61c62380c7730e011f5e3ec87d68f8b1f643e247bb8fb21eea3d9c7d90f651e763ec879c8e2f1f6438b47ef900a1fda3f5c8050fdd1e6e402879a8f1320143c447e5900a1f92362c8350d891f3e41a87f08f5320d43f547678ece1ea23bdc7670ef516063e785808f9b1fec3e647218ff61c8235fc8250d7d1dde41287768d1b20cc346481190621a32407c82f0d19202e416868c8ca7204432947dd901e194a362c80b0ca516063ee8580802b1b1400a46c38d860052360c6c100291afe35f80148d7b1af400a5209865606bc1618352a24703ac8915203834a480a8c3c689230d43ae03990ea8fa701cc3e950e58cc6439286fc55721bd437602690dca14b037c852442380ea108a04dc06f0135025e03780968b5719942d5442580ea1092214c0750851092602b824884f301cc13c427180e609c2139c07304e509d60398274a0ff01cc83f427780e609da33fc6630cfd0f4e02c83d2812b01bc04a409380de024a04cc06f013104be02a812e8b5319942d445b18cca16c22d6c6650b5916be33285ae8d03198c34046858cc61a12835c07120d50586038816082bf01c40af416580e205921eac05907a90f5e02c83d6a1770e2485d52078d661a8a902c6170d45480e03480e902d60512900c45309611cfe3a58199900a1cfa0cbc1990d42065a6a8cd5102da05ac68a4d519aa205bc6ea51ff8c3611728c4c1af231142c62ad90b0a36716941db45298a5246ca8fec1bd0aae07b23b2c55703dd0f6602c83d88e4f1f3c3b243758e4e204c3b0436d86ea)) (q (ReplayFast.packedGroup 6 0x3fa2a12c017004608ca329c66b0ca64412a11c0b9014e12d2a10c05700aa0c7aa0fc10b220d4de634d9378a3a71b543c183e123a54a860d492a0a83b196c32f8212a83709e4139941985fe505e1a18338a82b06fc09754138a320682a08c7790f1d503e86283d2a81b123c1e9540b8b964d22790cf21049e3c52a04c0bd015a07caa03c449280b0e0c2115403857e032489b53238a0a4442002c32b04fe00140a28003001e4c8a002c70b0e121cdc36f8267000a01fa844c34521114c8e15c9322a80306b4075812aa7ff0e4433053fd8a0e42729fdc2c104814fe602783ba823b060408e53f7836604aa9fac34b033a4a640789110a7e7077c9ef53f18fde1f0a9f7c34126114fb69f6898b021629529f6c107021a27ba9f5c839021a2152441c1070216220a8f1c05523c54fa602b8249005203029f3c3410d454f96333866ea1a31aec86853e38af216429f0c6430c8a4e329efc51d0add456634f869122b14f762f693db873a4bca9ecc69f0d3a06740cd8047012d4eee2c193baa7af203c3cd843c877b15e41de860ea7ab46e43f653d38c3e15ec30753d18696186c04882b0a79f0e9c1d78032a3eb006c8fa53cd8096026a9e5c2d90c6d4f2610a939ea78f3e9c1ef8fa8a78b3e547d5860b1f694f0e3ec8800a78317a44b953bf8d721a029dec80b21de0c2291ec07500de00ac00c923d08bd4eee2fe85a8a77315dc84153b7a76e34bc2178d28a76f10c42198ea0a76b4c742a253b38f66133a9d8c06f004e00640388119033d4ebe1129156a75b147c23146ad8a7a1ab26ddcdcf1b7605b46864db98a2a36e29d5c8170e8e456a9d4c30b274f1d3c4108672a74b01bc03982b1055618649b753a38fca1d2a9cdc34900de01c49cd53a19b8e05b468252ffa5fe1a329cfc74922ad4e762bc85929b7301d403885310a1d35260398db91a9205b40b78dca9a9336e403780731a1205ac6a4539b8a3a079c0ce53998bbe16aa9cbc40f0c1d4e562f78592a727103c27a5391897a13429c7d38f020e043442c538f907a042c443538d89a24e2e18593898e9e1ed29c3c06f004e00640388119032d4e1600c802904594e0e2619070a7031ad4355537f8b8619829bec80f0d9618d29bdc34700de0064039802921a64de694f82b2a6ef200c4075375901e1f942c84db980de01cc0388d371d8205c46dc53738fde18429b8c0b1014a0bda9b7c019005208ca9b6c8930c214dae40786cb0c714da63458828865b1a2c196536785420bca9b2c4b508c54d8e17e90bea31700dc031918b0ff51b3636684d09a8305c40b58d40a6c302c405282f2a6bf1b2c407496f92de202a9aed2f7099d4d6e337881726b31f8441486470b2535560b78d54a6af0b4c1048248a6ab469c9a9d11b02494d461679348a69f012c04b432d84c2209c3a8832ca69b083c1088660a69701ac15c86eca69308041245347a5f60d2c04a5345815212ca9a1d12908314d060fc86bca4e70e04939533f80da11d43c54edd9dc210cc76e533d84b23eca99dc2c7036e44da99cc0dd266f06f40604e1b9c3e0f9470d5335891e0f5a999c2cd05e54cc624084b0a0d32064834532f8af241ea996c4bd09ed16562bc8594a65710c42178d10a3bb0b9c8484e858c6e3936365881c9c8747741e24e0d9c8638340998ebb0c163a12706ce0d0c163932994c0df01ae345a993c03708620202992c4f308294c8e13f807f22e24612990c1ad01d6051298fc4bd210d4c763eb8810a127424c68a531b81ce03ac680531981fa444298bc5a504654c560288032a6271acc35345898b121982988c2c303fa09041ba8354a61f0ae40fd827d04d14c062439300a257069c8958128a61b097419b530b854a0be606c809685e30be405582f08ed743bc3b5530985fe0cda983c51f01220682982c5770b254c0e35c86a2823b03c40af4117823a006c08b530187120f4a97fc71902f10ef62c887d90fe90ece1d9801f07794bf640786cb0c794bee06d8096a5f3012c224838307694bde3d98810a5eb1e6c21d52f38f5a1f842c8864d099d4bc6033806b11b54bbe28b809125db055c0cf52eb904e1f3c30952e9901e1fbc30a52e78cb616ac2d48051070a0ed2972c75521de456a971c1e706e14b7628c92dca5c31c5c40852df8fa2150a96ec1570a194b662c38032a5a31ecc967c81f0ce54b06034806d257212f44b8c7c112df1ebc268495b8756119a4a6c1d10a9524ee2c3858500651c5626884cf02060e4c0d08467038a124c2a544ff92de13fc34386b112e201b4035882710521f3c40b86150c8219ca27fc96f0e2a1f0c3f784ff12b624ec4a6853100da01ac3098c5f8c3a1a9a49dc689210a1c52494c06d00d6184a48ac3430d45077e0f281df0181236e17382888e2b1c5446d894c91f304340bc48db89fe256c29886a70c3a01b4035896f25a2184a449c7ef101d1c56034806d122913fe967853f00d213fc494894d127623e44b388db0e2a1a8c331897125824afc449815709d2317a960c7130e32206445cc68d0c7e19ca38ac06700d64b041a187151172066410d828a92cf1a2c034806b12cd24ee034806b1276236c608c68b12cf209c17e8751066124ee96784ff1252253403683410d461aac33186590cca25c419c89671276141c33485eb182219c2494c68900d201b48428915a57224a227fc06900da) (q (ReplayFast.packedGroup 6 0x3aca514def80b2008ca5e94931bde37ac82983e51c024102a49d4b900ae008c1ef83e1292530e661c94ad298e0164a628deea98f015c1f08fc7049e401aa60c24f1d1d52b66f394c707b630e46f683df299252b41278e16a95b0f6c29194ad2982366e1278d9aa993148c02b8dff1f7a52b4a6054c780b2015c7e18c3900b253161278ffe9fc709fc7f151098cde442418554c39f5e093c7f754c1a90e4e9c90354ad8d2a52b42b654bf8d761a8c1b2856c9873516ca5e83db016e029ca5f83df187238c4a119275274e434417954bf80b238eaa5ec0591c760f847235057a0820f9c82b54bb87be0f8c827493589b624d2a5cc3e107c64172a59d4b7017202dc053901924ea52cc25854a587b65292a5bd48719ad52d614e87f0a74f02e405393a6a9670d8c85482f2a963008400b811aa95f0b641278f9aa0b71aec05b83e120161564a219006a017402c82d54ad8042005c0c58112a957009400b851b076952a61a1815ea94f0d8c93a5487804a005c33283b8a74f11442585229816e029c1794f8785fe0ce2727c0b9014e110c2584de7a8b6379a71ed3a722b538ce25886170c1138ae322830a9c03523c1268f869bdf016402b8fc29bd7414c1f490569bcf37ac02c8def1c720fa471f8e2b00ae37e41ed9211049a379a6f7c0591bd638f46f685531c7537b61ed94229bd70f6c05c80a707c20f8c6f58e4b1c9248a47274deb87b637b4a1183df07c238bc6f7920b1bd537be02b824d1bf937b61ed83df07c2015c6f78ded1bfa521c7174ded8aa638c402b92111bd937be02b8e011c6648441268deea94b02e405384b0a94705b476354a18f0644cc86491370012049aa4fc5830b55527601080170a3e046aa4dc6090c0e160c2d75499816e029c304861905e5525e03490c6a92b1e3439254939f8e411ca479491849a3e2aa47c5a52551523625a8e48a9171d1c1875489816a029c0f95487a42209346f54c39804a005c33283b91871521681083e32069520e80f948187be405a908c025002e4842a19d431286551fe01080170306046a905c5a528493b1e01b920b010121460b888509a7b34f4763816f1a9d34f60b8816b1a7951f602c80551cc204cc6e9546385460bbaa22c2c72255509e30d809108cd4eae1bf8414a48f02d4010816121124442739c8170e8e0c22431c22122ad21569d5867490a3020492381108a931524739947b10a219f442a80b7014e016402b83e11f520bdca13485590aa39cc428867d0bbe015c02a831d05f6218c30085ff10ce518c4344863909a215673988510cfa51ec05a80a70042005c0f9811928e9214642a8851026604d405a947b014e07cc01080170232511242ac0b528f6029c42881f300ae015442a8e6704a2396242ac05700aa008400b8137023236c41288da090a31524a36947b0a92124c02c8863109a100c42d8855072612ec26787b10fca2142a29c34528a5214602c849308060e4c42380b7014e015c42883ab10ce0bdc2f782e91f4209342cb547b86465082428c49910a151e601e806307461ddc368547789764412715c05907c20f94715547580aa373aa39c68b276951c61f083e5202551be30c90d2a77f0c8c9df54658466518630c86a29ce71a0c7394ded9bfe09346f64e73a8de39cca28c6b10cfd39ce05b80a7002e008c739884d108e180417b823328ca0ba4a304e73816a029c0f980b7002e008ca33824d049e39cc119860128a20bdc78f546f8a921a0c05a80a703e651b402c805507c23aa409a8f30a8db126c431546b85d20d8294bc379252d51a611088f49f37016402b8f4504a63e6aa31c22128bf4c14782d3a30611201e8e088068a93517c2a48f05016e029ca34824d049e0944a35946305ee401aa31c0b7002e008c93a946304663db2a35c0b7014e0bdc8065469816e029c02b8fc728ca518c7e6825905ee3e7a782c0b528be029c0f985491e0a519ca348f3528c6094479d546980aa04d4759825128c63ae2782d45f016a029c0f98549002e008c1199467049a39ce02a8e73026a3c12a33c05700aa39f409a8f12a8c702e40539462a8cb015c00b80230466219c1108f4aa8c7180425a5461849a3db2805d2752015517e1918549214d373e6e78135026e369a6e7cdcf02663972a2ec2410df604aaa2dc021002e0462a2cc1331d2d515e05a80a703e60d240f6491b8216246aa2ac0170046185c30d8234a60f0d2c98354538a32055c0cd5451921221340e888e6a89f04d409b8daca89b50b41dc544b8a3e0ed2a24c05900ae0f8c1288fc08a93508433e8548a88702dc05382f6a873094412c8f088a930c8c2a453eb86820dca441c88327d5248610d8221116915260108017023202d405381f3287a50e4a2289210a92510c47449219196042c42045498042005c08c9445289224842a487d10fb61d1c3b8915704a60d82a24c68b02164ed443154478a321a8aa22c0571bba09446e454398042005c08c80b7014e015ca1c944511e6218c08582f705d2386670c82511be95116a2181d11082150c345931ca88723b442388c52883042ca0f943fa712456aa1ec05700aa50ee17f8320a873215449081d111d150de02c80551d2a04d4791543590d221341e0885aa867015c7cc82531e8150c6127824d1ec150be30c85b0a85b016402b942b8b061762a14c059049a3ddaa13c059049e) (ReplayFast.packedGroup 6 0x510a3ddcfdd07d604dc41c43338a2e118a153cc3907d601641ed80a7002e1a7c34a869b0d420ccc2b787bb115e05a40b58d2b07ca223469e8093054e3bbc9338c789a5701646ca8e551ded22be1f5813710720d241a580b7014e34aa446c69f00b2009400b8def1caa141c70e8d908f7730e43508695066615bc34f83eb026e040c1ed80b5004a008400b807702e220e41a281972222141c8598e9307ca0ed40b88137019a016402a8e9d207a039c0d384311d8d137626e87bb259d0cce61c83eb026e00e4199807702e222bc741849b00ae01647e08d5f049e431c14e8ffc866730e46c4833307d6040c02c8d7f032e34f46ca849b111935fe350869b0d2a1a7c6f38c7906d2369a6afc05900ae3f041268f848667016402b8e55066635b46af824f1afd357e02b80591ada1a8434d869f016e029c1b482ef049a0a746af4d8998720fac09b805928da407a199c3eb02e23954457869f026e00e405a805900423a0c24d8e9302be0d0c19988731b123f82749c05700b23f0405b80a706960d2412782ef1ff93a0e0d380cd016e029c927888d04f60d24695c2ef218e31e2457c3eb00b2015474a8ea71a56126c4574e55816a029c0108017030a52a404948af8d3e02dc02c8055004605c44468345069609c44578e831b1309fc1408d8898730f6c05c80a700b2015461c81a7034a06ac72a8eab1d2637bc29884b49d2730e40d3805500b206ac7558c5107d604dc08183db1bda42642a78fdd1b42068441c4c3987b602e40538c3909693626350869b00b2431c6c48f669b4f02dc053946298f352bc02c8f9a98730fac09b8103014e005c80e8c391d2631e49a38839016e029c02c801700464c1c179822d244531e602c83db00ae31e46488da71f8531e6749813702060f6c05c80a7049e093463c8da7107212c405b80a700b24c1c22982f32529369e2ae8da698f3016400b8023253e31e261cc3eb026e040c61c92991fba20e261cc3eb019a00e438e86db07b602e40539013187247640405223a95e3e6e7cd824d1ecd431e00b92229b1302dc053836905dd30e6350869b0d3e016405b80571b1235b41278c391afd404e05b80b5014e016402b802102d205c469e8d6d02be093c1a083432025407629f83eb026e03347ee81d6a0270bbc6bf4fdd87d63a4e0b488829c9f05c47274e6f80d607f435f4e4f818e0202719c1e70649387685983b48de71bcc3834e1182e249426f3c017004648c41164851807e031c4284da78ac61a8c6d0c0b9014e115c2584c3b8cea393431a4c3986d249d21f5c05900ae369c1f5945b1bf10fae6d38c3900b236841f58de70aba158c61d8e1d197e1a8ca58801700460d2c11694289877157402c945b1c6630ec1b48e109c67016405b92751c23093c7084de79bda0fae1f583e51b4e0164a2d8e389b4338cc1f5803d07ca369c6d08c391bce0f6c05c80b7014e016402a802329063a547278e37036a12c480e8f23085a186c22b8475019a09cc6c48fdd058244c413f82f31fd138ce1f583e71b4e38cc05b80a700b2093c126900126ce3e22719cc3907d60f946d383db00b219f4a4c8e331c8b093c7fe4e338172029c7194e378aca508a1f5cda71b4230e41ed805907d640fc1f48059202648b482143eb87b602e405384b500b236846d380571f7209441f54e298b0616a21f5cda11b4e016402a8e9d1872159479581350926404c82183eb0cfa1e244368e25903a19d26d3c0611b4d36a615d90c69b4f379c1ed8c391b420f7c1f083e31b4e36a46d5c4db10b536a605c80a700ae015401080171d26313c7508da91cf23a9433e886d096a19d428d8563102e1d1c089915b10820d14351824d28aa39ba6d3c3e107be36846f383db0172029c02a806110b6136c2588ea09b430f6c0128017076a008400b81191bce36ac23c8da71872015c7128e371b42136ca4683e31c92380c21f84530aca391468e8ddd00da031409a94451c51523661c8da7291a38daa51c24f1a1552361ed94870a3619f46d683db0c121694a4680572927093c1298ddea91b015ca1bcdf5049a378a6d6d49924cd368628d83db290e02dc02a8dad274e158c3518da1294e36926d0c05500ae093c6d04e379c4a36ac6d383db18720f8c71b83db216d499ea21836986d2499a71bc0b9014e5232712c3e11b57369c61c80591b56516c71c805907d238fc700c67d07b613aa6d5cc391bce0f6c6f6945b0aba0164a4393a70ac61a8c2b28025002e374c6d583b49bdf02d40109111068a05826d5c05900aa36ac09a80cd036a14fc29180b5085a10fc2298e371a2601b423a80371bde36fc700928902d24942700c059019a02dc053832706820d0c17a8e25236a38426f7c135019a38026d3c3db290e30e46f380b9014e016402a8025002e37bca4993a7076a10b42298da71c3a3a546c481b5286e12d2a3fc74f061d50de02c80c500aa3a542b28563286e3c8c351947f1c023bba6d3d45b29260f6c61c8de70172029c02a8da709b612d42b2947510b5527670e83e11c3d524ea49945b1c3d524e1f08059292537be02c8def2927516c70e4def87b6009400b83b50a3e113c01083e10236387a61ccc3907b6009401080171bde146c28e83b5023652726f7cdef18720f6c05c80a7095e113ca49949d80b238ec1ef8e30a92730e41ed8def0172029ca4e84ae9c03)))) (q (q (ReplayFast.packedGroup 6 0x8ec1538c7907d60f6c05c80a7004a005c6af83db07be0f8422380b5014e015428f86e103da398a370c0551c6e113c72f444787b602e405384b507b60f7c62783e307c2015402b86e11cf63ad4905867d1b5a39c41258e8c87d731e402a855904760a9c1f583db00ae00e41ef83e107c6313c6bf8c39088e508c73d8eb50cfa36b46d54447885a0f6c627805500ae1a743498517248e111c22784411cf23a946948e531d3e35f403384731b523a22223c42d07b6015c02a86e11cf63ad46978e57088e48440338e4f01d23abc6f38e70987335fc1ed8def187211543704def87b602e405384b507b60f7c62783e100aa015c3708e7b08b6499c6d5c24f1d1935fe1ed80b9014e009400b8d5f895e0ed43704d318a3e0682691d1670ce931e62ac823b054e0fac63c8d5e989f0154a438c4e98f30f8c2a9856507b6015c02a8c791a4606ac75e8e7f1afa093c7484d2380aa015c6914c7987c6159402a83db00ae31e4691ce591cce35f41278e5a98f30f8c1ef83db00ae01546bf8c791cf23a946be824f1d1131e602a805718f234c46918d7d049e349a6bfc137019a00e429f8e11085a52926afc3db054e1564370805500ae0f841f18eb51cf648441268e708dc301541ef83e11d4115666bf855904760a9c1ef83e107c637bc6af904b0cfa0f6c37080571f76093c6d58ff9209252642a68dec9aff156415383eb02660f6c70e4d5f8ab20f6c71b83eb02660a9c2ac83db1c3a0fac09982a707c60f7c6f7855901ce08ec1ed80b700ae14fc2b185530aba39840668dab1f7e093c6bf8d5e9b570fac0998dab054d398602b8f0d1e5a35f41278f1882ff05fc04a4e1d9c3a13b2700c66d09d537be2ac823b1c0237ba72ac4bd099d37be1f581331bdd39163d687d10a9538766d585489bdf0a9c1ed8025002e5134a1a4ded86d20c926f3c6d906fe4d026d3d31d0a9536862a98eb09b37141c0b04d97896a36462ae8d909b2b069c06986e89b23158c3514d89a30a1cdc9a54d7d817202dc053867d24ea526425a860905e6157433290d09abf069c0738d5f0df21c7c0eb81db02e20d6493a8d7c9aff14fc0d380cd016e029c00b8c791abe1be438f81d703b609340b4835901260bdc65592311ec9357e457928d20711b86a438cd28acf1334330455987b6357c15383e107be156482394ab00ae3f1c1f58133047636ac2b385731afe1b848034d7f80ae093c7e34567854e093c82d45599abe0fac09982a71b5635fc2a7855907be0f6c02b8d89054e357c1f581330ace36ac6bf83db07be52dc05b805718f24e9c84c8d911b2a3c4c93a824f1e3d36560998d950a6237ba6cac103032e20e46a1c17102d6350a6c8c349110535fe1ed82a707be52dc11d904d274e52aca5f8d7e8acf357c1ed82a707be52dc1f58133047615842ad8567274e52fc42d84db1afd159e6af85610ace0a9c1ef83db00ae36267de94b31b3535fe15383e1016e015c7e5824f2015357e1ed80b9014e12d415383e107be411c02b8fc729720f6c90894909a9f1f5c2a54d2b86c2152c668c7d70edd32fe32f832084770fac11d8133197e015474c4cbf87d6040c11d9475054e0f6c02a83e11c6e516263cc0b9014e480211dc05f047530e6012801708b20ed211dc2a707c60f8402c80570476520c7d69031049a482c7bc423b854e0f7c1ed80b9016e029c02b823b203232f47d3824d049e3dd47f382f324ea0a8425a855d21a108ee1ed823b116a482ca1948b5a74e521c05c80b7014e49d425884b505e6113c868423b87b60a9c1f180b9014e08ec8158823887e12c211dc2a707c60fac02a8e9b01ce0164a42803907b601b4239837f04761bdc71b88231e4d08ee02a8e9b00ae3ecc35f823b224e06cc80848af836a136c09342a7a8420a9c02c86e1115e3ffc61c88af87b622bc15386e11c6e22d49058c7898a306d409248b58dc2016402b88b51f8a093c80048b587d25122457c2a700b20f6c45790571c6e2232457c059054e22bc7008732915f1b8402c83db017202dc05380231c6e4a544578da10962185c30d827318a222d4452839d2081314602c8fe31b2d22be6f6855b0ac20f6c02c8c511c6e52fc4574c5187b6496466f4c3980b2015c61c48af8dc2016402b88af252a30e61278fc2915f1594a44488d911a0f941f39054911b40fc1f490428f770a748634733a0820f9482946e186ce510a0c7c18f0d450e561f38cd0854f0fac02c8057054e3c3c3dd8f1b072a48a414f8732872b016402b8f0f0072353c06283950dc21b7403f827b218e1cce1268f008dc3016402a8e6101ce040ca3e86f9251a3ca21cac0591a9e015473080e700ae3c3c081947d007202dc05a80a7004205a469e815f064e3ca40d982c7251a1bf412687271e020d4c1ac82ef04f60a3c78b805700b23c3c0fe82c1018a019c1ed8025002e461439987370d821b8412687fb04a23c0421683951e6646cc79547bb854e016402b824f1e1d0a9e61c82a700b2015c3dd8e451f811eee1ed805900ae0f941f48c790f76093c7dc92111f891eee02c8ff524224002153c2a707d6016408180b7014e015c3dd88af111a32fc7d48d8928e2147494c942923b64aec8b7488d87b60fac7ee88af07ca0fa43dd888d00b20154012801718a23a747548ead0cfa512c6d648af9fba30e41f5805900aa3a9c446c0e7241e) (ReplayFast.packedGroup 6 0xc32988d3e12621529632884d2a93311fc212549180ee0ad2a46c74d0e9e1ecc346864909a5402e80584d2a90f4bdc26a548585fe1622a41c389090e1092a3ece89055951d634385792182164aa36c10d258151560549454a1f743ec8835463839e07245055251a4a219caa2fc42b08fe119a82bd057146951660e7898ea8ab0584056802f085551362f585ed173d512e0e7849b0a95512635886aaa88b08ec473490d84762432a1cd49b0b6150d61668278a69702ec05e934a99a333441b052df8f7e4b7aa19c13b25ad50a6017801f02311c5638a8674894f129c06054278cc61adc3515423864a31d2a0ac7cf0ff9500e1c8842a8e2b147c40b881f0f5a1f5c38a53fb892618d29fac6b50d4d4f962c185dca6c71a2c9b153a78f661f9a9cac48b05aa4d2a9bcd3f109f522b6413911b21ee22b29b3c391070616a2108c211040616aa9a5c279006210aa9a3c5e527c94d061d593baa6470c6c98ec1bf01ee0582988c6732607205c97fc7470f5a404a977c65109a14bae9c484d09ce739cc33a4e2b9052202c40b90ef1c5619ba974c1cf02f54b4682684d09c5317ec71452cfa5ee134a95dc7f3256f1ffc31a52a58af23a4a932d0ef061d4946a458816a49f0434085897ca3e31dac1b045f18be247c2923c01f046548fe0dc8372a47b008c05b8278a4530bb415a52238cc64c0a90ac0bb03e512de25b8674a1fb4b5c87e9156a4230f042de520f821a441a905c39d21c5391608681cf1c8a441a900c3ab0b5d47661d68466a3a70ec411585aea36708846f851af821a1a3488d874f0c9e0c2a8c2d0ef061545be0dc80c0a2cf0ec4233514f821604344c4511b8d0e4ba2865c63f105141fe17492fca0b70b3417b505783962712826d389061d41260e78174a08308241698278a07b04340e78dd8a0730fd480ec5dd0c053f8e3438fe2a0271344805c65106153f8e2bc92e89fc3043497f4fdd8cd24b1a7e2c5e128bd3f0e28e93f4800b0af40024fc180b24a927dfc69726f13ef606891d29e4350e47904fb980ce500a7cdc1b326213e160da90ca9e570b0c8d7483381a220ca741c65d1d0537ae2498dea9e5352ec82b4f198a3648f278bc0cb247d3c4e07093309e1b0d149774f0181964992133c2c304cd20be239882e9def0b148a74825806e20923eac5190fa934be0288d2e98f311ac63c4eef8382366a2acc0d90ab1393e01f8e4e9d9b147ca134ec785a2428275ec0f728293ace2f093049d47036c9a342af81b60aba3fdc0c50ff53a761a083389abf1ad43544c5d8382357a62cc1c10ae106560238194982f1ac4354493f85a641fa456c64d09f51f560ab850e8f3f01a403592d68f33124416a80c08e8312343f544399d661e643cd879f0e3222b4034806d0a461d0421c84f9129e3a8c44a8eef0faa148c4568e9d085a01a403384990a8e203c0e28c59127e305c9ec80db18b93a8e456806900ce05e4086892a921f12642a14799915a01a403685230e8210e427c894f1dee3a7221cc8ad1d3a1a74348806900da019c3e187c70f361c64969843912be124c3cc8573038a079c487493f915a3a740ab8531127e4b4c4af47418e823b344568e9d112a3a8c344894f0a623b1a751c8ad1d3a1a74348806900da019c346880f0e321e6c0bb92bf087207144af84930f3215ca3a0c8ad1d3a01b403387411d463164407879b08760e7c4954c5980d2019c03586890d16253c46e815718b20a6c60b47419d9a22b474e88bd25e21d040cc879d1d7a3bde9698eef8a62257a766c8ad11f924fe3cd893e9d8f257c96992b7257d3af64a78689101d3ace34886aa9d571a2c407493f901e1a2c46e490f82ee2252435c22505151e664568e9d12561e6448784e312ea21ac755893e8f3301b40338497073210e43cc87af21c624fa755c66925a2507a751c61912d1255e0f393de915b3a74751869100da01ac75592bd0c26185430e864d0d4e22b42918687101e421c3cd894b25a614c44ab48ad8d221a9c29186870c32203c843879b115a4b4c29888b09d571a1c4494ea38d0e01b403592eb00da019c0359077051218c4407879b08713a76348806d00d63a7430b89170d0e224c7514ea7a0ee0a2274ece9d0d2225a4343889300da01ac751c6131d4318743544e9d9d463a8430d8e9d122d3a8e0358067044a0a2c39e90ef0e860c24325868c9d4322f474ed2bd0af21fd43ec8e929d2b0bfc18c4e9384424e52748c5e3043a4c12744c02d003608ca372c6e5000200347214e8386720cfc1a190ea9cff035c90a4e7b8cba176273cc63d1c9a19d2730d11b00c5397e06d80989caf122c729c2d50c5538de0fe93fa9c3b1acc3554e11a05640dc3058fde9aab0e7c2ca4d439a8635547664def8bda179c2fa8c069bd70f844464de78b0617526d6d4b91bd536ae2fc85f7173136a65e9839f176935fe2f085ed0bd62e725cacb990bca2e526bed3c30c6d357e07f93229a5f0a3c2d28d29840608c263cc37b085e1052627c5c728191f4e10487d2852b169402882310c120a5414c86771b221a8c22784ac9443086c1108a20987301d402a8317041619841c88032916b082c370c2cf0491156614884478096024a1f5c37908da10d4021928b22621b74091913307890a9e0f690d103d508ee02a823b00ae15641538e7d07b60f8475983df1d4622d4a60423b8ab2)) (q (ReplayFast.packedGroup 6 0x58ce1c180329b5f39946ec81351b5d58c6004878a824f039c0934e65826604dc732562f8c1609a2b04c41f08b9431628c84cb02aa4314abb8510a18b1464b04850d084a0554862562d82a21432b15d6210cc158a601c8062ac33086c87e5431ac3250c47a0562785fa0cb2b12c21b22ad588e07d8660ac430c04b1051fb809647eab0cc2532c3158861818032ac3f0b5c124561d9fca40ec1958efaac373fc41278fb2a75b02449d65619a8623e62b0bc04f0231585628e9426ac2703cc07a8660ac2317ec2ec495b8a3e256ab07c3030631583612c82511f31582e28f928eac131464285560783e6065ab02c67d202d580e24b92fc83bf077c06080851f85239e11d82e911cd5806265850ca917522c3ff4b67893612645b355ff85d24dda955c2d10d51106e85992ab08361caa451c23b114557f65da840f17f957ee192831eabf315a42b9853503bd57de3348670abdb0e7caf655f580320464a9352118c3e4842ac7d58f104d57ce35b84e32be317fc33f55ef868a053c19c55ed873a2daa55bc4bd156d57aea908bc517ba52cc50453e3897a4f8aa8ed51d066d128625484a101814fc630793f109f13c160ab83389c4b38942c945959e0a165262fc52318bd45d68ba849cabd31dcc36c4e258fca3892af3c5232bcb18743574d8985723622a6ad4d51015578e9c484d2abc3563c3a255dfaa260302906d20d0fbd577617f94f11d2935f62f782e91afa4e72a7ec7e129f9576e35886ab2b8214f2aecc4e728a13ace3ec8eb2abaf04ec0cd55d58932369aae9c10b25df202c85f87af25dd0c3617d830caba315e430854e18d0e5382753c2e71d4d573e11295cd9e0a4e72404c8090c79572e17395c9905253f63ff94fd182d2fe6344868717f1353e0e88d4ea56f4f7495b55c785aa305a9b9c80f0af24dcaae2c10b137d570e29195ad038a4ed2ae0c6b1182e56fe24886aaab7b14e420e850ea487007492155bb891214f2253c48b27fe10aa24fc49f094d56e69f8860eab6f103c21b55b589324bf2ad9c38d07b156c61cf93b2ab5f125c21b52f5a5ea1f0aad6c19b250a0672ad5c5a900a208b2ad4c60128a1569e30e95a58a4653da356c0bf05aa1ab2ad1c5f705d239e2ad0c4910a791ab635a86acab3f187460b559d83a2566ea60868cab330b9431b559788fe109aacac4990bee0b9473c5593a1ee04ecaaa559185ce4ddaac7d0f709ed56363e087af1ca9562e1738ab8ab13555c025819eab0f0e649ae5585893218e2ac1d3cf0b5156061c9935caaff00b401884ccaafb0ebc2d6538b8a4651223fec10b27151ea63d487fcaaf70b8c31b5579842a0a3297fc54325fe1f42abbc489084955d60ab83451f0d55ce1cc90e2aae30414890556f8d0e20a2ab6c5230a8555ae0859390aad3080ca8f55678d7a1dd41d15565842a16b2ab1c5830b59558629186aaaabf07441b0555daa6213d2aadc52309e955663cd87b0a65b421499655578336067c06b8096aaab12f48385553803a00c41da55518cca160c33048b991721d3caa7c3090c961914963554d8c960c22aa5c6070b5155261d485aeaa8f1a243438bc2a2cf147c30b808d22cd551628f8617003e02341d8945ea6cb0b94143491180de01d405280b326c92416486823b0d0e24147ee8910aa8712ec9ae554184762132a9fd529066d54f606f910caa7704bc18f52dfa30e149496f5539884e54de244848b29ed54d62bd861f0c2154ce19c833b00e654a2a98c523270154be0388073067554b624890aeaa57029405781f3270d546e1a28f8702a60d147c3951b029e04baa94c305060e00caa93c07100de067aa92c1f3033943ce19d807321e5419624d9064aa47066c0cf80d703e55486344868717fd545620795149173208445c545fa8be1192a8fc2cd04e543ce35a90f30676547616a86a8aa370bfca788320a1d70cdc8758660a173044485c81d6aa33197c18d551787061092a8ac52525be418aa89c1e306e5539e17f94e6aa23086c184550f8bb2175ca86c48f21994d0630b9340aa1742f41165509827613ea144c0770511541e30b8e28aa0b1d2c3f28e92aa07097498455018bd653b6112935ba9da4d6aa6bc68929ad53fe414876906c153f630e8636a97352e49f754fb83964ed2a7cc383085153de35886a68beb17ac2fa8b96a30b461431f864b275153d60e58174a7471c4c38c90ef0d1a192c1855305a7464c12a79c4c309e953c63e98336a9df093c7d65185a58e202c3229184a9db191473954eb8cc653a617f8660a9cf04bc1904ab789862adaa72c2ff067d4f8e2618bbea7674f8c9d987e6a9c712f425d8bdca21b147c88654e1a1824f8aa6fc39f073a2da2a6ec10b09a149460859250a0cf1d3c8334ff99ff2093c7dd54db873a133aa6cc0510771535e25e935ca5e70e7c97954d5a1de419aa69c02d04e551d61129474a9a3035c04954cf8caa1752a66cd1309b6346aa52c10d294a1652a65c25d27dd532617f93ef06461f4c18c52eb89764baaa63c7a910294b662d885ab07624b62a62d3a3061d53063b8917ea97f08542d554bd817607aaa59d4b3102152ee085897ea9731f4c74a54b7a1de1ebc977830ca9671ecca0f538ba716507aa58c04901354ffe1c793fea8ff51fc34654af844a0c3aa56c3411f0d52ae0869310a953012404a54a58fce1fa43a787b3294a) (q (ReplayFast.packedGroup 6 0x5a1602492faad030a4c178520d897a15e41cf8591081e483287ad0e3097643d2761c4c3272534e6b408ec31a715a0e30b85b0ad0305c469c567f8352035437755bfab7e18aa762c2d504f1353624083d69a7734ec0b7816b1a9934ee69d81711d8936de6db8d129b93352c6834dc39a32370c0b68dd89b7f36f40b68dd09b6f374c0b68dbe9a9736dc0b68dc89a73352c0b58d389d8705bc7614dc59bba34740b68dc4acfb17dcb3e4ecf82e205bc7674909921218f2b3ec5ef0bd2301ab3dc24f1ae159e601d80629cfb093c73e5677826a3a3ab3ac20b049159ce85e92a8ace303ac0a3566f86920672b23d34d04e158462448507280955de2789576ab4b39241f08e3eaaef1224a025489834e04d44ac54578cda1822394c2bd0e5150b61f683d0a7cb0dfc23983c6a75300dc03152eb815202f425852bb80fa268a95bc78127dd48ae0e0815ea29701ac0348d369523167c548512d82da0104040477b8ef61b8a53ac6190b5128de53a898d03a228da88cc6b70ae540ce2c185fb0b55400ea9181bb03352ac6243838907b126fe4df81d1039e26124dfc9bf039628c2556c3832aed2a7e23e84710a8526664cc85f715692a46028823493332ab455585df153e4efc75b8a9113322ac40e8941f0f5a1f443588ffd8d56148c2a24a9f8bf22a7a7fac24504593f2e32d850d0a220e44abb4fc58912108a7d1c42f0c69088e11191569e734aec3074f0f80a235da75bc6b709c619fa745d38b2769399610a82b49cbb0154a9980f7006539662798eda9c4b09b4a8d4191837201c406f912c831f06440c74da58c360bc24aec5cb24e5250601c80e902d6033449cc1472c8e018a496c3112b652496239837f0789246e07481a5028d23460da922a914b04dc09a8da490b7126487f483789364ada1b5c36b109a250441b885b0bbe19d440b87471236456ca1e88d0906f0dac42d884d1282015c02a8321106e0bec49c866712b921369c5854890834bac8ad436b816a029c1b585230a9221340f984e9114a50f442048a580aa008400b8f38909b0dac29180b5017214f44268549287a210445288e120da205c3d6941f11952296a1e884100ae015419086590d6a510449680b5014e01548368e8b102e3994085874728ae07b48ab85190442086c35189250c322292420c86d1d6e2102426c36b0a4638921b5d381109a08fc1b581d1287a2314a2088e886d70dac05380b503e6213402c8021002e3c3c1b580a7016a07cc72c884d1f46015472e8251064a19f47334f0f89b604cc08c8dd29cb3016402b80551cb2136c7874fa3a70202d405380550042005c0f98f39823236ba745c6691c79213611d884d287a210417e8e8b1d6e21b4a2895a90bfe219c4348f1b84423f1275bc68b1fb93a2ea2484e886d715241b5886d20da50f440b88410e8e455c2748057049a3f2a726c34f06b90dae05a80a700aa38948198eb7026a3ce40f9836b0d5538962a484e892c311b489340ed81da039c268432f85fa0cba4aec91b2751256606681d52296018a4aac3df209524d605a802127ce1a8c1a4815e9213393433748f38d160bf436246cd8d9a19ba41bc05900ae01542ec865d064108fe11f823b121223cc4b085f7126a17f44aa822112ba20dc9ce493591e625842fb823f00b2015c2ec942d0aea38944aa48f38476242411f805900aa005c011854911b217fc4aa82330bde088473a89351f1123662c1805900ae584241bc7e90e9e455ca1e88d8847f08fc310c0b9016e18aa11fcd5f00ae016411f93e512aa176c11d89090bfe59bc4b0423f91e60ba405380b705ee20dc4ac85e92ce2188474589610c0e199c339881d0d9608fa745d5a50a9118864ac80a7016e0bdc02b88f305d23e8c30f895c847f08ec17485e92ce2016402a823f2ce63ffc745900307fe52241fe86211ffa3c6c7fa80d1034e04d401e9118ace716ec31b567180b2015c80790010b763e82b37c5f712ba15e4712c2211c4959b62e9961e9f7b11b47de4f2b835e3caab2bc1312cd9590e35a9656ac170244b0555bd8a2e56f24abc6bb12ad474e30d91d29e270fd478956018a3258028dac6192c850a561fd829488c306a48da445f88c21a7422f566d834e049a721c3e5007a018a409c1351f7a0f8486488130022000c72151f1a3e2456ab35c2ed05d60302b34c04f21c20452b33c37305da43cab32d0e12c2d598e31486a8acc304348ad510b809e0ed2878d10b21e2456ab2fc6a905aa547419d80fd02c1597620e850aacb70dbcb2cc2d12671456635986a905a24562b2bc34106e159560e785449d3338840998e98aca70ad415982eb04f148a60429228aca3012c02781969b0701c40378d82ac9f01bc03a8464ac9b01c403a8510ac0f01c403780a5015e581ab25c08708c500160648004ac9316c42d585850769591e38286d0a5330d240f39298ac8b12f426956438b0e08a42d54211842209e290ac0ab242959060dc9110ac7f06840ce80f122e558f601981532a6558ee1308286ac673df46c782811fbd54960e08196843f087c8ab4fd984ba490219ec07100e60cf27aec6950341360e05280af2a4935de03a96329ac335847ec8d8305023db26b0cd6104fa0a0c6bb4d619ac209fc7ae560182aa5802b1cc2cd04e158de02885a89e2f010c78b5635840609daad5c65d040a56aa959c02d2565) (ReplayFast.packedGroup 6 0x1cc014807105de08b46b98ed31ece356c7a98f69062a11cc1bf80c5006e39b4a728f6311be06b4075889d0586097c8904d738162029400c802905de34d6116813e86bb177c9df413f84a2096412b8f3e8243048409f834906ba54bc472435d92ee1a1c12b939e827f240c090897704b2094405880a500ea01bc0328073005201c4a7288e5027e0bbc46182611f263f547e98d731fa209241f1847306fe03141a8834f0b6644d209fc0b1014a0bdc1a5806f00e60ac430c96ba824301cc038812129ca2392090c89b12ee095c12c8251016200a42ef812104925aec2c18de7027e0d7469a88c31adb58ec39e90ef22ad34d6332802b003218641a390d10b52146c9c083b521321534203435d9206455c3a2874721ee1da469a835d0d6636e4355894512a635ae2918d65898613da1aec32b06b934d687e81411b72254a09fc9650c3a1a2c2fc8913101e4d043659585123104f634581cf29fd048644d813d027e0484037802700e601c476b8d651e7a05bc8d48df2827f01d4037802700e23d1c6b78ee102de46a46fd413d80de009c0388d6d1dbe3d140b791a91bf1048603780710bbe0f8c0908d35065635aa090c37f08e6182c132826104c602bc032802700e2031401b813d1dca3b64768813f2262020c36e86d30d824ea4090812f1ca104fe03a8071085a10c476e8ee32d6a167c2ec9292827b04f409f91209223185c48883ab2c9d36de343939e9a7b34f46db56c985ce09847e856c780de01cc6848d0504fa342ab62c07300e25392b61c16d03ad5b0603980712d795afe039807106860ceab5ec34106755aee2f7896cad7301d40378db912a6103c48c84a521655ade17b82aaad6b00ac00c83baa5b3185c96c56b38c2e16a2aefc34b2bbd5ac61a196b104de54fab58c03302ba54cab57c41d0a5e142ab56c3350cc15aae34392c6ad3f1994b4f56a7ad4e33aab54ca110932279ab53c3e119c55a960689296ad47141c85756a181a2033c65841ffa39e175a0fcc1f903fe0c2291dc05124760ee2569c22104362b4a2cbc2210b2d5a7e14f822ead3b193c184569b8cca198c30445978b2e1fa43a7954d2185577eb3595dead33079c2b656978efa1dd2b4ac4490775596e22992acac87037415a560581a2390aae7ca79021a2f328f5c66523d555e61128a14a993042c52d49e9930a04344f45379a7e2103c83e864d26f14fc620793f086630bf41308330a7674e04b2c8d5ea6cf4d9c2124fa3837a4e02676d5c12892305c1a086b519d9397619a8c5921d533b6b2d96429387187c7d193d290cb1a2c848423f847e282c1108a0f047e282c2f788650af24e743ef87e90f9e1d3c8ab89b113864c2412e86110c3a305c6af8324938708fc50585ef10ca0d0c1a0899f13860c9417394fc90cb219411f8a0b19da284433186b121ca177c1108e5d0d46283c9ce87e90e9e282c110915713620d0ca64899f045e0bc44e182e71ec13976507823f141633b450890e5044217fc4ea85df273a1f9c3d989ed073a39729d7c21d273945861c78503085533b611f8a0b061b17ac1864865847e282c432861b133e283c67685ef2b9d33b6432861b0d3e1a5c34882fb05fa26c4a8d86ab1f0e4c24a8e8c59269a09ca4c4d605208d219611f8a0b13c627b41cf89f90bde12ec11f8a0b2766283a396d0ef275d0c36110935a847f08fc4c49341061a5764508430d847e4d044ea85f91312160c30b949f042a19d440b881d0f5a1cb4365969704b618dc11c9160847f08fc508830d0d0e283a186d2c70cd227e211fc23f13c626242c18c1713f218744f684bb141e1a1c9b5830d133e4d744078393086a0664abc85ac861b27e425d85830c3256042d4423f861a08fc2fc89d4861b33b44ea823f8b0608fc432898905d2270c33282e5133e18648da90d30b52527c9e78393042a27b472e87b50f5e1d3c1868a012b471a24405430d8a32132c8a7830d0cc1397672a84d5140214648a74ced9312278c1ed8497095a33b49af8e5c9cf318642d54e5d87b612b44f18497131218d430e8c1707b613b482e49898cca177c2fe85fb13aa284473c8675102e20743d687bf0d96262425c8e5d05ca0ba4b4b899f1386278c86984970c6a18749fa852309fa280427a840f141d39762fd8a110bbe17f433a881d0d96275472e89e32a33125c31e4e5d931212e42fd8a110bbe17f473c8675102e1eb472e86b5211627b48a784d09cbb270c4c485fb142221942ef85830bfa39e433a88210ee2205c3a3832513da13bcb4c8fef05fa0bc44d891d31d2a0d0c9849519048a0a3c72e83a9293526262fd8a110bbe160c2fe8e790cea20843b888170f5a1d1c332866105f6568c4f1969713125a544e189ed2d3354441b0899f061607140819307229d26264c489ecad2b434ca88899e9313145c28f8a012d2a2622b4bc66505ca0ba44cf89c30d6a434c8468517131227b45009695897a043426855a38bf628442ef85fd0cea207436589d5092e568c31a89c32d2718746af4e7993aa177c30c8617133e278c17284971cf159662489658a423070419c4fa18bce48427a7cf4f049e09347b84f4f9e9e094c7d041d98a820762b48c0cf057247b2b47c69d0d3e0672b46c0310052008c00e83452a7d5a2e10092a8a173039c0d390b8ad13145428e8160ad0f1a7435082b0a8230dec20b94110745))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac8408d131faa0922840c0dd1a0604d40d380e11a2e030c1f096790da63d146874fd5806202b41ec4fd388d611b47e8cd151562344a7cdcd171f270fcc68c4f638f0643240944f5587c2345c2a98d189ea70c9c7a7c16902bd3d1e0d482bd0f153d1603582c3226d0aee15d82c11a1647546844f3f849a3cf66868ef5862a341a772c38726293b8e75f8d0c9dc346940ed4edf9d7a340276ec6311a153b668bb8ed786ce3432769c6311a3d3b461bc8d109d9318c468b4ec38c66342a75fc31519fd39b618a8d0c9ca312248b04e458c5e3472720c50721b538be85d8d149c334d5c6844dfba5ca0cba6fcc29f23f537d61f88c4e9be70d2c04281a09b770f7c1f09046961f1a1c5874d399a7236ea6edc25904a63e3a693c0cd22913486690828104fa349a690cd2104fe39b250ecb45021a28ea4cdc99b020e042c50e499b933604344bc4dcb8a3258b2587c6890d162c3a6e1c51f08b936e69958e2e9b6b36d472084331a2d36d621a842f1a2936ce6d98f53057a3d526d9c2b905863d8a6d1c42f2821359e2478d669ae719948404d67acda174c01883d890b301ac42c4d5b89d233126a8c05107753526062918a9a8f198ca114d43808e046a69ac04b0cca0e0cb4a4cd18cc60c9461b4ccd891e0f62651d35726a20aca615c04b23d5295e00883c4931b26347be824d1f65263612882571e8125c64c6810b14ad25b64b6825104b2359a4b6d67b1b092596b06961a928b56ac117493184ae094477e4903897a25c427a484b9c32212c1278e02827f04fc7a748d583a233442a248cf809e464a455c6871fb922a6345868711bd228624c854a911b043485f48819a86370a270c51d240d04862fb812083e30c9418d4121815e029401384e103e22594090895309d2223444081ed0a320d24afa488190e224c403780711142065c44081cb113522860138019023122364388965126202bc05280270032240c0f981d1023222060378071032e3764084889a824307c4440889b270e07c4440888d11ca1a24450812105b222a4461880f0332086cb1d48a983e21a242ef93c10bde25b49cf85830c3252fa090c1f11102226c05780a509c207cc1a4888d11ca0bf4344806f00e60484b4382ab2a4e0854081926c824302bc05284e103e6048400c80291abe59b469a48a183e225da446c89b068a54ba440c1f110e213844b281cb015e02940b481ed110205a44388027003201c408981071b6522064388965039602bc052816903da220427880b3004e00642798113020e14f46ed488182d201d40378027003201c476481131aa121f620795b909e921de0158027099907c609080b3005607c41ec485d87d20f9c71748598586449a425c25104b237d20f8c0b30056048486685df277e07c427080af014a07cc00c8027023201bc0388197271e216442582fd11aa233ca59884490b301bc03881970d1630ac60a8c2f02da21f2425c0af014a07cc03780710032009c08c8197271e42fa17ad2f7220d07c60f8812109c202cc05780a500ea01bc013801900e2177ca2883f30fd607cc08c845f032e5afc45088b3115622a44cc8877093239120f8c27b09c2048405880af014a177ca8d81f105ea54bc13d80b3015e009c00c80290d3e1a5433f87eb023604bc9c793bb046a5b1c42586c9850209fc6f144e1824202cc01584e1219a57cc1ec433d86820cf2270c6c90b6604841df807500e601c4440835927de4e6c472889b1946230c4bb8d5f1b724e0444688590c3a174c4a98523128a246442e81411d86130c7758ef51dc24fc43e08f9b0c821ee42704ca3910204849cd889b00e64fbc47280b300ea00ac0388d5f1b724e0430e89530a4643344a289770282130c1308eeb09ee4de4b5c87c31232185c3f795d112d92236090807500de146c30d928f21660fb442c488182421b244bb80b3005601cc03894e511ca1acc6dc8e1d12a643344a2852309862204446840f12324d04b5d488d920602c4052807500e6223446182f505ce09847ea488d8d0e22349968930911b01d4039832b0282328c44d9087069614748548918910325146dc895309861acc03a80711102217477a8ccd0282421c44d8919110f186c8464881920602c4052807311860bd4b64485dad72103c30d891890b317e448946c9824202cc01583d886bb19742ea425f8bbe0f8c446412181620294090835d04be1b2417b93a4909701cc6a48dcb1b4604d441e46c986ba029405882ef04ae096403a806f00ca0064039802900e208b46b98f611ed23b4c7b38d5b1ea6092418a847306fe0f8c06285b31cda3d8c1e381ad05861b2212fc25704b20d7405880a5003201cc01480710bbe1a54340825f10960bbc1168ed31ea60cac7b1484b8bbe1a54340825904a202bc052834b03d6217414e884b04ae09648ab874d0f66221c00c8027022621640e481071b99212e05780a503d60064013811300de01c4440884b020e37246e683151149217605780a503d60064013811304ae01bc038885d1102212c08388c9a74236d244ecd471d7e05bc6e3485d84ae455c3a687b310ba221e41e8889283e221a42ec019004e044c44e885990ba4e3c8838858913b07240838dc684bf095c12c80af014a009c00c825f2d7e0d2c4648845022607ac43e81c9020e373414e8dc684bf095c12c80b1014a01d403780650032) (ReplayFast.packedGroup 6 0x3bd61f080d108f60b1403591ed0dde43243c38ef51e7e16ec683926d19fe136c52b88d09e7f01ac162847b1dea034437686c70dde1e1c1f0942319fe49b477b8d069deb0344377878707c200342d9942319fe04bc18180fb1e7e55447448d049d7f0b14b174e618b66398468382cf05ee0bcc1a38ca30c32180c1918d0c9cc316cc2dd8d1f092220b6168862a8ec30b1c02a8cff0366343476394431a060d6409a83550ec2468c37c91a523d918be3178d1e82531b1c71b400d801a04a468b882d1a2602f41f28ef51a3100360948d1701a220b4689800d1a0e3984238846f08d6347c68d8d15038607040de838919fe3404681813522aa09448648d1d0daa37d47218d109cc3462468181291a2e034475f80690002002468081bf19fe343c09a8e6125193afe0068d071fa620b46898ebf1a3e171c6868d1907ee451275fc1291a2e03444168d13001a341c0d180bd1d7e0b2489b86d31c8634441c09236a31304a468b80d1001a341c0d181bb037233fc680931b1a1e01a41639127049e343475f8d0b1d8e347a7e9c2511a3920b60948d17001a341c0d1846d105a33fc0df81c30376343c6808d1b1a060b1c034854101aa44dc8f6878b2266468c3d083e1093a3f4c68c91891a3e48cc2d985b91a3a0ff46888db51cae5002919c3c704a20de468e83fd1a2146260948d1707c20034683882d19fe06ec68180d508da06fc68080690346343c16391370da644cc75f85bb00c6001c1e34fd3801a341c4168cff1a1e0b1c0d181bf1a0201a40948d170376340c06a83e108da44dc8998d191fa60f1c126825106f234146868d1d246634427e9c82d19fe003468381c30b6616e468e94490c0d313e1ee9254905b04a468b846d001a341c0d1882d1a06035462784db1a3607046878d0126360b1c0348135224d313e0948d17105a340c06a846d102520b60948d1708da003468381b9037a340468d8d0f01a2136c416492d88f224b468941298252343a496c47d08ea347c6278d14825324b468e800d1a0e068c05e80a901760b1c0948cff037e070c0dd8d011a36340c03480cd1fa64e3c68593f129421c6c8c454a183464cfc3c58d1508fa11e468f8d1307ea313e1c48c4ea7e30d6493a538f801a46361278d06a313076c29f909f896a424e1ff8d189fa70034683892d1a3a304c75f8d191a3e3434a5183ff25d602f405484b50176529c92f861b1b2104a64968d1d017a02a40948d19026a0ffc8df8d028253003468381a3017a02a405d8c131fa646240948d010382093c68d824d1a16136c6868d052506529c68c8d1305420fcc6cb4fd3801a341c16381a301761bf4393824f1a1649d41ac83549deb1fac6884ed1a69a09e2496c00d07db0944683405f8b960922006cee30176003475f813500c2347c6818ed1037206f410093492636346cb3685b31a26234426d84790dfe1e1c1e4400d834602ec006934926ae34147688d0904a63cfc68f806b058a342c67f8ef524ea24b468b8d031fa603440dc931b224d00361f68d1d0b6617242e58d1f1a2611ec0068cff0376340c06692971a2202d40578c13048a3cfc18b812d1dca3412006c3ed1a3a172468f85cb1a2611ec0068d1b037a017a77acd0d04a6342c1b3805f925a340a006cd1309b6347c2d981a302521bfc3c394230796017c00680112656449a1f6c0a9017609646868d0b062a33fc1f6909f1a053b466828257271e347275fcd191d7e4fc46814ebf826a33fc6868ef5017a424c75f8d1d026a33fc686867d2942344c06681a31a1e0b2c0df8d0100d244dc899918d09d60f6c1fe8ed1078d52861fb84eaa31b16cc2dd918d1a254fc675f8d1d27e2343275fcebf1a19424ea508d189d7f094468390931d7d528623d847108ee344c68b8d1528bb0fcc85d5093826a340c68690931a31508e26d83c8a127424c9f88d1ca8033cac68453f1817a02a405d90a11a1618c468b93c187fe46fa849c0a9017618bc84f8d0a925b0fb468e80cd1a1e02f46098d0d271e347c8498d130b9624b29c7c0bd01761724315509383460b2c23d909309b6346c0e08d01263601a48935093a94244ac03586e5801a34241e585b326ad0fb60668d0f034602d40578c1307da347c8c982571a0a34341009351271e0c442d985cf1a2619841f186e51a360704680931b22aa4d5437f90c91a221e1c36a8ee500c6132c0038805078e345c2399092a327096468543ed87da464a9d0c2531a090fb606683ed1a02070468d847d2656343c0d180b5015e304c12b8d051a1a080437293510622344c2e8866101fe3b9468891a726aa58c4367538f8176174c9a446e5819a068c05480bb07c6136c23c86e5057a0b0c6858d0926f30a3c17943eda6560fb4689847b26f10fb6075932b26f211c423b8d171a2a0e240d180bd26aa34441f690cca6f303ac03481a3224d4cae1658d0ea62b0af41658d0b1a3e038424291cea5ef122468d529387c203442368ebd1a0201a493685b30b920f1c68f91331a1e0b2c0d79136a4db4d4479f8d04a3d703748f751d588d60dec20b51a5801204928c9c62f1a15462e0d9800b226e451c8a6800f0481002e004800b28b9452612086fb280142a61ad878b0e361bb439383152542482467f83271a0204d48938d2701ca3d3a846c0f92c45421e0d48d0ea10318b468e4fd581c2345c7e9824d1a0e)) (q (ReplayFast.packedGroup 6 0x84013800d05a2073437080c101ba03846818d17026a2582370c14b1a3e017467f81ad00d20284689926d08d2122c24884850dde345468d8d170f0e0dfc26d83e10789052e0a58d0b019e1d920a5c6e1017e028468981011a0e017467f81ad01ca00341668d091a1e07f419591491dee1d9468d8d190e4a03443828d171b42052a3c8d1c31a291d960508d1308f6017467f81ad24da01a437787870dda1b1c0808d070b7603941ae91268dc30284689847b0202341c2dd805d19fe06b4034926d01ca051437686ef224e1b1c3c3835d8482004c03083c6828b0284689805d19fe03940108027001a030c06880c11a2e120c23f8d1b1f0a3452080c02d0202051406786e11a1505160a2835d05a60b3c6848d0f0f9a342a1aec10126550d4e24185530a7905160508d130042009c006847b08f211b468f8d1b1a2e0b5c8f48e188203017408080d1019e345c68582cf24ea0c0c18d8367019a340a080c5b31a1e040468e85c90142344c68f847b00ba33fc0d6806924da03940108027001a1bb437791470e4e1e1c26d8d1b1a321e440a28d0b23d2345c181831b0cfa470c2758d1507fa30e20a2cd0f020234742e48d1f0142344c23d87cd1a120d740508d1300ba33fc03481ad01ca49b48a38d1909b6346c37687270dce1c142308353028a340c1ac81690ec91f360508d1300ba33fc03481ad01ca49b48a38d1909b6346c37687270dce1c1492b832b241205a423083590eca340a3c8c2d328010406687813b0142344c02e8021004e00342ef810105ae1e44234846d232603023c8c05d014204ec2ef810105ae073467f81ad00d249b437687271e560d5c684835d864e4102080c35d0baa196c080472b8902345a317c5d30c5d09ae09a8d02814300bc0508481091e345c68f8d1904d60f541fb908084d702842408d171a32123c68f83cf1a1a18b49168d1c814300bc86687911a0e09ac6858d1907ee0282135c02d001a09ac167872a8f23094439ad1891a3909ae02e8cff24da00bc39a82cf059a341c6878d09036601ac135913701a2345c7c990cc8df71bec71b473580ba33fc93680e5005e0084013800d1826030440d80c301ba345c6818135034e049489390c900d2000436a8d0100c603f407f83db07d220d468e472ba28a347c2e9824884d745349108e368143096468e405d8142017468f82d71a0e0b44a51405d8e56028407b8d0100d203ec07c926d18261e4468582cf1a0e09ac02e8d0d04a2347439a85c51a251cd6006847b0dce03440668d171a0617361b391431a31017613580a10f22342c1678d0701ee340468782cd1a120cac07c833f0e5601a493687350dce173468985bb00ba26d22e6c0a1017e00bc1ec426b81ee340405087911a16343c1668d0906560b3c68381fd0e5602fc93680e5005e1cc4382826b0296182c2e64791849e3cf2395c0f71a0206bc68740a18142343a2e6c4f108563452050c0f71a0203e405091a3005a5284a0040a18142073407b8d01035e01a407d80f924da304c8f6872b08da11ac6898d150b9a2ac2395c02f01f203ec05080f71a0206bc034926d1cda341c0e691ed004e0084006872b1a36345c8f494a28e57304c23784791a2617347cd940c839b0084013800d0186034406084851a2d028607b8d01035e03e40728021004e00b40068d1f0e56030c06880c11a2e1204241847f1a26346c68a84f301421e4441794a11a1102860688d170906346c23f8d1509e6028438487cd028e14ac0b4853f039a433c681473588f611dc7e8472b9a3e03dc68081af1cda341c03480f924da0394017802d294234240fe832b0e6a09ac3058d15294e47b4384814b09e21cac35754a7805e0084013800d08d211c423d84251a2e344c24f92388e6b01a493680e50e6a1cc438486e7029611ec23b84f11a26436c68a54a184f2505c13953f18ba219828c9cd1701c2464a995c02d049149b6936932b1a3d4e3e7c28cfea4db0adc016926d04f234241618d0ea4db009c15b8021246e00bc00d802d182654a493682492527173c330526d856e00b407f926ca51b505c3e9833ea4db506ca7252379a0e48ce1638d0e85770b2468f800d090a0aea8d2c031199a0f5468f908123130fdc68c516187ea48e28a9c6032cfa34728a4c2c909b616ec8a4514588e211ec23b8d171a26345403a881a9fab0b4406082f709224e0270ccd0b05ae096468e85c926924e82008c1b301a204d48a291530d9e1b4c3be86f5024a00240088fd51a3e359c689846d100a3d142d98e18a2a703446098e431a220e1c03183db07c20fa46898d1d0b960f528a2c1b301a2000400380030076049468286ff0df24d443c385b3100a344c2e98d1f1fab11c416591369dbf343c0d98cff035e3b7a72bc00d025d30e603a84891cae347c8a28d031a2634441ed8493001a304c20191530b6616ec6839351059e473c682805326ae0924684802d1faa458461c8cfea2a70de423680d1252e0f1c09a878719fe4a4c75e8d071a020b2468780692cfd4516249800d01ba10042ab8ed703e5395e6898d1109260b442018e571cdf3b646814e5788da03446098e570b664a5c09a8cff00aa466c00d802f01f6170cb154e57807a0de423680d11cae3424687806b03520b0c89b86e70da6390c09a8cff24da466c68380e51cdd3f4e16891529deb3bd479fc1b71a1d) (q (ReplayFast.packedGroup 6 0x108c1e240a382560bac2d98d1d0c0e028c6898e612891028e09585b304d6341c1f68d17001a4c0418b848d0146123c68f40a39a363454235806d01a20d641648d0f036e028a18bc059062e03021f6c5b31a3a00340098d1f0b76344c240881b07ea0c5e01583d284d716cc0958d1d059e4d449ab826b1a2e49d4179834705661864302915307fe1a0a135c5b3025634749ab8d09001a0c5c68f82cf27d209ac6898ef51cc2346a18bc2cf27d202cc02b8fd4825704ac2d9831684d70b3c370872a825704ac02b83ec82570484005800d182609ac12882571a0e341468691cf059e0804234831102563b9468887dd1a264a5c37290a11a051f7624686ae84d7048400682d104d6030218bc25104ae341c9a88d0484d7003409080a11a2e122c68a848f1a26470c3c386d70922346c1f480d105a2094468383171cda018c67f8d0d214209aa18bc00b1826000c01e803b1a2234141008ee5062e4e3a3e6cd0b1a0a1eee16693788ddf0bcc13d8ebe8c1b4bdc68a44d98f9a057a26bc46d07ba4862194cd1f091634542488d1b07c20dfc03681f701a211a460a8239040208246828d09057209f479f86ed226e3624319873722664c3c1e283c70c1a136426b87dd0652343a370c6e1091e347c840805fa34a017a370c6e1001a4fa202ec00d091a017416786e127d101762468d0b07b200c4b0f8ed2802334343778d0b059e0b0c03586e5210e033402b800d062a004467f8d1700ba44ac42c931b00e247cc40d94cc80bb0384167800d08d245148e7805d1a3d1bbe161806b0dca421c06680570016003412c82531a1a347468283152152080467f84690dde20d403187bb1a220144409483588d2015c0058035007a3444409cd7712ba34542398d128ddf0d6c36786ef0eba1f3619392a08f770f6c1ef892d1a26346c2e592488ddf002c00686cf0daa1d7439092091a4e3d3c68046e5826a3b8a370c0dd1a0603842e6cd1708833434008c315062233fc0088d0e86ab34240d48f4480270d54009442389b6048a1e4c2d70b924fa21e1c0df090a4f021aec3811be90d5668e84851826038416890930962073411bcd0d01c249d41b4861b05e50736258851b0969052e0058e568257033468180cf1a16034468b800d0b9a3432091c12f19fd04060d5933e814303847e9405b8142016c68580591a2611cc68a80571a0e343405b80a708d2304c1268d0505e61eec15092672132110425940a180ba003400982d123d101760058029003200ac03a81211a2a34742398d130b8e0fd4a07405b80ae4632009cd0b049e3864683400b805e028468981011a02002c234847908e6108c68d400b8202340402e8cff24da03940108027001a002c68d801300b604ac68f814b092203040918d17265247cc6818d0b026a3652091c12b1a3e048c683800b1a36008401381cd1a065964a5141cd80b6002c68d81cd00260284689805d102633fa095c05b0016346c009805d19fe048c68381cd24da028411b8d1280b7004c0918d070142344c02e8cff24da04ac02d8d1f046f16ec370412b8026048c68380a11a26017467f80e5013a033c68582d1059a04ac68f8d090dfa16ec094405b8026017467f926d01ca0b546878d090366477a009c1231a0e002c68d80a11a26003468c801301a2033c0e68d171a1602fc2a982d1059a14f468f8d090b7638dca4a83c88027017467f87650142344c02e8cff24da039411b80131a3e052c373912706aa0f0c0918d0701ca08f402d86be86ab017467f926d01ca449c89b914d2266048c68380a106ba344a009c2370246341c0058d1b020234040508d1324da00842dd8355226e44cc8a6824f0482342c00991f3078e0f8468b43558016346c0808d01005e01b468a848906a9108e68a83558a0e10aa11bc2371a16048c8c642378246341c0508d1324da0b441668d1f1a1216ec0358145846e38da091c12305a63424035926d059e342c067805d19fe343c0d986ed0e4e0514681835b03660d521e4c1011a02028468984f10a0e20bc68a414582460b4c684806b24da0b3c68580cf00ba33fc68781b30dde1e4c16b8d1f017e002c68d81011a0202846898d190aae1bec8578d1509e220ba091c1230dca0284689805d19fe03941f0932b0b660f243c190c927ee343a091c6e50016346c0808d010142344c02e8cff24da00b468c8423024604d468185570df634540a288328847017467f86e50016346c0e6926d01ca108c89387658366343a37dc4892d45108e0508d1307c2002c68d81011a0200bc006806d0002345403184890a0e108c36b853d085a1d9c29f849c8dcb002c68d81cd0202340402e8cff24da03940108027001a345c8f384831a06069c09a8d190aa614f42838d1500da449a0e6c021004e003406180d10182120c68b41458b660922005cd0f0142344c072805d19fe234437f87870df2002c68381b509b649b40a291471e8a1b920a2c1011a0203fc60980cf1a160b3cb3a85b30289002e1278d0b0142344c0e68d1f0b761bec02e8cff036a136c93680e5028a002c8a346fb8142344c02e8cff01ca0b3468486fb11a11b868c58d0e839b093c685805d19fe06d40508d1309b649b407282d1039a451c0a5c1011a0200bc016806b00da342468a848b04f2057421541018202341ca51814b1a3e017467f81ad00d20284689926d01ca) (ReplayFast.packedGroup 6 0x35da001c003246e00246818003002202940068d0f057a4c542e68d0a8013004406e8d0b00060af468740038006002c6898011015a0024683800f08e211ac68f8d150712094491a8d1c801f004468b80e12945002600880091a0a04ac0058d1308de11c468d8d1f0ba60172004c0110156002c689940b1a3a080412480090c5e342a005c46d08f611e468b8d1f00b6346a004c0110156003407091451a2e347c23685d31a25000e6878011014e002c0018d07014601ac0368d091a2a08240048d111e1e3414007812b9a2e0384095400f801601ac684820900da345400880a71e1e3414007812b84a6342a091c5570df5002605180090002052c67f81b30022030c0918d0b01c2037468b8d0307ca04d49a980628247028c0348d0100d63424004814b19fe06cc008800b001a048c9948d03026a0d6c092917d0dfa05a439384d88247096468e812326ad028e0a58cff0366004406180ab0f1644dc38d91330df204ac00780a31a16344412c82531a3a3414a0593491a2616cc26b412b829633fc0d980110186002c0068d17265203846818d0b22aa0d6c2308d011ea6349a051c011014e02940058c13001e342c68683112742017e1008ee4801f004406e83688007052c67f8d0f0366004406180ad00be0934128824f1a0a347468580e11a2e028c3c59137224e1b3c8a68003001e390c03182411a220f842d992731a25028e00880e11a2e052c67f80c300d6002468481251a5e432468886d51c85017e0a58cff002204d468180dd2945004e2a990a28023028c8c680a300260b5c68f8ec90146004412c90931a39004600982d71a3e028c722801305a6342468780111a06343492c8d188027015c05180cf001a017c68b912f1a2a01b40958d1308e60dfc12c82531a3a004c6828d0d1a3e4d2418a82bf0b66343c67f81b3226e44cc1e3882b07b6346c68c8f55216d04ae02f8d1700ae003424080c10056048468e85cb07ea49ea02fc0a305b2017c7618d1c80bf028c02f81238b923b4a02fc05f1a26028c16c800d1dba092419493e880bf172c02f40a39a1604ac68e81230286345c0518d07059e172c37040a38286345c685812300b200340fe80a308e211ac68f8d1505a201d406040a39dbe073468482c100d6050c68b80d11a16028c0a241fd839a34240fe82c10286345c0688d0b024602fc234848d090e123c68d8d151a3e3cfc03586ed0e6e1bba0e6c24d0f99050e685800d025634740918481039a341c0a180590f0234240fe83f50026347c05182f104f638dc39287311d7e38ba0e6c2cf0b964fa20a1c12b1a3a048c24083f50026347c00680590f0234240e68f13085a028c135844308a2345468884770c160dec20b83c50f1d048e051812b1a3a304c68981230286004c68f82bb212612c40e682c9046e10b423d82cd1a1209ac22184511a2a344430583df082e44a41e342c986fe0de468a82c91a210b1625881cd096a186c86842bb87da04ac68e81430246344c15d8d15059234441ef8d13025634740918143057634541648d1106f2004c68f847b01460f1c89982c505ee343c68182cd019a0d52164c3fb10450b1609581431a3a048c609824d05e23414150829d2136427a15dcd130256050c0098d1f08f6048c051837f0576033468182c5078e1dfc39882f705e20b3413d8d0903fa3afa162c3db096a159468c42bb80da04ac0a180131a3e0b24689847b05ee0bc4166827b1dbe3424376860b03fa47920a1c1231a26028c0068d17057634540a18d0900e61e048e78d0700aa33fc3b292331065050e68980a31a2e0aec68a91c30f0a1b1c0a18e371a0d050e18b825d1a26028c68b82bb1a2a470c3bf878d024604ac68e800d0792473c9f78d1f00e20b14305882f1a0220cc0a188de862f0aec68a8d131a2e0c5c1f6d16b1a0d0c5e05182c11dbe20ca15dcd131a2e11b40688123001a01d48e78d07062e0fb468491e11a3e343c76f82ba87db0034a218780862f048c0068075239e341c689846d01a20c5c68f82d101821d8468743c5a29a38da18bc46d01a209346828d0d06ce340c68781a90f76342415dcf45229a3bda091cd13017e0c5c17b91c908d2028c09583c51a0e3b5c68180cd0246345c15d8d1f0922122c1f68d1b1a2a44cc036933b1a1d0aee164824d1a0a0a3c6848edf1dea20cc30641239dae340c0668469017e02e4059800b001a47a423f82bb1a3634540d5806d226e44cc415812287db004c24587911a2d0f168e486a10d3a04ac0518469017e347465183c51a2e39bc06686a10d3a002c00682450dca4a5c68883fb089e12b4b4494ad07661694b2943c5817e3b641b4c4411a050c5e05f82f3017e0c5c14982a11a1234141268d071a1a428468180111a1d0c5e05f82f704d7304c1b48d0c814709ac68385b30256347405191e11a3e16ec689831726020f1468b8f13212a120417881cd251d0f16051905b0256347405191e11a3e09ac68385bb1a2616cc18b93011a2a34241e291151a210f16305849308ee00f41f28db52822163c30240a384d6341c2d9812b1a3a028c92f8d1f0b76344c18b8c170c0d0c5e0958734814704ac68e80a3062e46246894317814604ac1358d0705d60fb42d98d1d1cc2346c18b944922a50c5e68b846d07b603440958d1d001600341268d050b4a0a3c6888d0906f201ac687933b2266)))) (q (q (ReplayFast.packedGroup 6 0x299c52d84bb068628ac345958106960d0c515868b05fa299c52d84bb068e28ec329857d148e226453c822714fa420c272821f149e1a8434d86950d3e09ac918829d05d2119485d92948ca70d2c5338a5b0afa291c10f8a4f09760d0c51582fd0d16225c44d869f1b9e387429185370a6a41dc53f93b90782194c53e90f50aea0e4caa550778d2a598c25090770181420e2ba90829b9f1a5429886aa8afb0d2c10f8a4f068628ac3458a670afa19ac53f9341213d15f61a58a6714b612ec1a18a2b05fa1a2c2be8a7d210e420a2bec34b14ce296c25d834314560bf434590830696087c527934114fe15ec540421f8696299c52d84bb068628ac17e868b11320d1c51d909b14fe19ac346880f21061dc43a786cb0afa15fc174946b0bd2087c31b90910c7a42fc06a8dcf08e20d44ab8509b8696296c533834314561a2c40887b32ae6291c84d909fa10229f284dc343069628ac345869f2792417a84ac5311c39424e40985dca11319ac9dc5087869615e454050818bde257283bc08909b31a8434f84d89d9f07040b14d57893218f26a2cecf1aae05ac6a24fdb8aea3f6a82fc5fd293d3ff63e881d11ff940e62c1826a9ebb032c7ae4fdb872609aa7e9c393042a09aa7e8c24706413f3e03782aa9f8309249ab82cf05553e6e01381129f2746d4ac14f85828257848ad4f5f80a2485a002c16f00090fb61f6810d13d53d76218846b22613d5606b81ea9ea750fc9c84f51821a4e8c6814f4f9e9e041ca644f4f93ea04344c84f3f8d16348a211c1070846194485f4f3d9bba09646e64e679bba04cc7334f1385fa3c3e11095cc9e1319741819582944f2d74513810b12f52d7608681071355283e16382c31f2927264e48b5d14ee07245074eff8cb2197c7684b678d122d9c6614efd8cba197c9a690411d8a175a77bc49b092e2eaa6fac1a51be91b1e18186c691a306944684ef588f2508a771c3492a253b7e03596909dbb031c8964ed9837a49aa72bc02d1cad3b5e1a4922892b7185c4ad46ad81761ab2002c1af00093b4e127933c9c8b01c47224ec988e64eaa761c42f23a934060708d009a171aec6854c4f88da313a75fc0e124c13a7e28a96ae952301bc8e84207840e2a42742c0c52751246e0b5891a906f1acc41b4e8180ce452a0b3c1bf02cd39be06d965a9cdb40e4304429584060a52456c68911590fae1ee83ea9cd70d14b1e4e61868e594a72bc01b218939160e08fc09c87145cb044e2f868243ca1e8d0bb07a2118a0bfc0d702fd0d5628383549c3301348814df5818e5b0a6ddc345069658e2399cdbb0e6537bea38901e9473146c30b84a5075611724e4c9c90396074451c49c9a8b2272225bc4b7221d373e17086230c6d34ae0e78d2a8c5f15dc0fe85e1274e18ba6c4cd892a3536860e88e8a9b2b0ba446a4d898c36422262fc82909361f449be8c5f0a85361632f93810a0a3a726bfc58f0c0535e635a83412ccd34be12493510b0e16aa693d16520d934961018ec49a43102491284069a3f3cdc33e8f24842709141094d1d86460b2268dc489285210aa68cc5750b21345e28d92069a2b3e1c17f93229a273a143374d11897a4e4427b8d0f8206575a084c1090d9934361c993ba9a171474b4c4d098c3624523d8c66528c11e262f3957307321ec43c4905e9a0f4e9c2c84d058bf64efa26ac10d09a9340e0868174883f145c30b841f07521192680c485096933fe03e9077051930e62c582788317062c1b281ee982b15948de4c13809e0ee240dc81b1a4234925cac0dd03e5294611094c51d2525c678581351ced25862d086048417082cb0f436f86de4e02404c1cf10112576110892d901e1a343f2874f125925061129358925b5a742c94145828a175a46fc1a703ad234609b894090b3041c0858a2e906f14d441ac6270d4d20be1d5968286df1ad41b8836f2cb21aa2230c48908c105960af81650382142a415d3b71d3d208e02794290771206e03b8d211cd60a0c7404813871a43323e6c0ab29791eee01680312aa64b641dc479192e2043408389f08ecb035c04c476188ce145c215845e8e7f1aec9f3473588ea4c92398c0bd26891cae0ce804703351c9e0268049033d13061309534897f202c3238590844f126c1ce85ed27ba20dc861935d1b4e4bf43e88a9f0432089c25f84c103a6071c17091208e4b03c40b0400b9bde002a37ec5331b951bee37d8253049a3c2237dceff049e3bf2377c93b0b591bb624c86348dcb5a249034391872210a2370c6e11f9e09347c846e184a2095c7a846c7a95a4fbc07b9357064118be1cf85908c1b160c2fe957c8b9b072408391f08b830d2c0cd45bb8bee110a26cc46708c611861c1842a889f1f4c19044438c7e348a220c6690cce2f6a211c10912dd0fb6085810714a10f2656a849915690f1603a8489266d016e02d8d851ac609f46bc41f5894a07d21b4ce970266387a1aac1c12b750ca60e09110862f0bfc98c42d387821702164c6bb06924b8a160cebd06350aee30d84b080bf015c02f4285850a1cfc184426b8c3216ba11bc61d279507f625d839f099d0736344932c8297186c9d641458cba0c620a1cebd29c904ae23781b70f15028e08b8dce80bb0d241b9405b80b63f6c1408f7080b70a0c13f8f5e80231a4c7ae400f81aa49ba006c45f0c36436c28b8466801735fc5ca40098096) (q (ReplayFast.packedGroup 6 0x148c11d86b51bd61aa430e836b06462e7a1b5c23b068218fc1b592c31a251b3634385df0bee57645cf436b8d0e2e446938b8284cf14c49c0423b8d161a1c57741ebac820682020c041050207ec03f917104cd02e606e905a816f03848e74025a11a04ba00bc01728f6009205ac57b1f41029e1bc83a080af18fc32486cc802f005c4824055821638f2011d0c91f79005e1b580250d7602dc05380b9016a0154179801710d220e200bc0b9016a015400b8883016e029c179802500431aec43440178046005c11680b7014e0bcc010823b0232015c01281e70df60d2435d80a7002e4a640f5819b10ce025c4908617126908ee0118017045a00844398113043607aa05ac025016a0084b44851d295a225c43c88830bee215202ac02500ae015411d90d110db1964190486780ae01544528135049e312211dc0250172008400b861904760a9443381192531219e44b830d112108ee01286bb0476219c434c1e700b9219e02b861b016a029c0108017012a0aaca73923c847700941a3801700464a7ca3240b9a84208ec43480b9113a219c186886c913b08eca10802510d2005c010816902260154083889d03d6367c1b381351b8d227600b8025004205a408980a700ae228c44e80950c3643441268c32913b00840b480b500ae015444e943b02bd227600b8025004205a408980b700ae008ca568279113a0aaa451c025068e05a405a80a700ae008400b869d2d12146c04a82b5113b0d9c44e40b9802e00840b48113004a0d1c05a80a700ae199430c90d111065a2428d8095056a000c1b380b8913b09346e44869802e0094010823b016a008c10a929f046618648689689295a0bbc47094ab119521362fb8d2285df1a2c9cf423b816e029c17981690042005c011822d022608ec44181ea8477005c02b80b7014e0bcc011822d027e086c49088bf0bfa22dc45d86672d5507ae02b8ddf049e378a05ccd4b049a227202cc4e30d050096a10886922f2009402c824f288607aa02cc84d016e015ca338f4b22ee094c7cf40258046009400b823310d250843008324804b0daca218025109a5084010802300b204cc47381eb1c2e46a495486210649016602b80551cfa3a3a012c84d00b202dc053805505de228c17196771e3e02e402c88a305c6029c05b82ef004600943f881eb80ae3db41268f9e8173016445182e3014e02dc177823b002e008c118890b043a3db2012c0b5014e07ac45180b705de005c01190c7004a0d1473f82711ac10096a1080b7109a02e402a802500460c9446c96150c2e1094139862b1c1a2432434c023002e21a402b80a7016e0bbc116813e91e324c4783824d1e2921a602b80b7014e0bdc426942100b201541748869064a23c4790945b114923c605a80a703e618840f5486980ae02dc05382f7284a04fa426c8f12a82213475b94212a8223d4478886700b2177c33c85ff10d20ba42bb86a90c3a18dc3ff87e11d2523d61b594212a8223d4ad4832491eb50849409540918b179446248f1864a5082476c603027d231633388c491d30e4c87148c58c3e344a423c34b01221b1630d82b48c430d2c30c9614813b027403145eb844215dca7e85928bb706ac0eb45498c3e18d202cc05911fe23b433496ab11f50166476944500b2152427195a911ea57cc47b80b7014e0bdc33585db0a6223c434484c30aee3a4c3ef86c505fa17aa2edd4450a92138cad48057002e008c11994691ede093c7a64059816e016447f852329ee02e42ed862a8bd750f446245dba88a016447f95f306d50166a22862111ee17ac02c85fd11ea23ec476946921e9016631088f70bd6016402b85db2856176430e88f50aea23b4334907b04a6344a2f5c05900ae177c2f5942b11e91886310861f11f518862d986210a464c4c33385e50cde205c3d688ed108e19b402a88e909d2441c0998ebaa2a74a4407b81bf29cd452e33083352c8d37ae1a0952f06dd25566f5895520a945267b0867d1ed9451e1d596b2a28b5234185864b0ca24b3a89ac0ff2aad34c621887fa919334c428f869f08cd227644e88c89aa7354c0b7816d1bad354e001816b1aa544c69518f248beb17d4a268c089a6701c48b7489d913a05c40b58d329b5717bc6d5512d80fa000a82cc47108fa11dc82c512b87720ed430b949e9ec710d402183dd06f2135cb4b83a29deb06d426d8f631de944a6015806f099a5a1c2874d3f80ce01b469f512786860cda887c77707453cae1bc847b22691d7e0d78f2b06561d7c3828148a207293c29e50f58cd24cba879c6b32cc53abe3308d2d89961324019482ba76e20ac69684351d5d431630d81f4949f1acc3544a4b949e3f7452550c3a4ea02fc2c850b7893218e430e94f72153148c48750a381ea46a243ec57b0c3e21f2850d1a923ae16ba22cc4592559427e0248232a1370434a3f479980e61e62843c06923990b16070925f090a0b148f05083815202f425a5077a68e4b24a9a5049a3360c82364c6c900053f4e35496590d551f9e3f381969c870e947214dcf85e23fb23f3d41302cd194e03582b9226d164607084b48afb4b8482444d38122186ca2f42278442218c2f19304843f0d2c5338a5b097615f4523821f0c8219ac53f84d314fa160c11344d394b617b41ce85910fce1ecc7a784d2844f0d2c5338a5b09760d0c515868b26ba3f4c9cf421f8696) (ReplayFast.packedGroup 6 0x32c1f54d2f859e34ba5ccc68726e51eee00e87ba81a7034c7a3400f8356003a0ecc1ab03b12ddeb5f8b9894e754bc5bb40b58cd602d251aca35131607445394a85a1c62a12964cb0f1a454b0e0848d22a56f0e1c9fc52b5873a0e6c4ef52b199ee348a954c4e920694a8690886aa821317dc345863f0c921a1c5148b01021226da611c68b0d0e2a2c6118a2900fa2bd2941c1e70a3a4a64078966ea26b1a743309613226914c61c98530a503565c201526f868a068217cc29f05f149b64ab83f91a1549ae31485d6926b070c3554159868600bc00d8b77126a09b40ac80c0a4cf549429e5261979e52ac53d525f897a4e4a299c1e10a65496605581ec8877556421d51c9a3920ab291ec0db0561190e91e8642a4af045c001523d8c92133a545c68b0d0e2a2a91bc34b0f6148ce666924b0d4d48b61d496b2a3a34d5c8e852298112118a912d2b3222608b426690bca44341249c0521996e607a41a38372a42f03ec18d5209809201340d051f9817600928f9c58328560e04a8751e99e3e1aa416b8320a1cf147435d90e6a3cf34b428551558d2245528f2c61921a1477e07a9616a3af00c48eb4d4b8c32352a8ebc02f003e444c30c91cca3ab02ac95651d184920b3c15651cf859e4a0a299c5330add3e4e07780f11f25473609085df124224ec2d44a0d946e07240e78a0ca39352a415851bda6121f4c74f51a9a1da584a8d2c10d12dd468e28a86a2a32700c400f8230a31b4d5c9a482aca317006c04b4b198d162c628c4c72b012e59ba8c2c349282545f68998f44889f0bfc22751798cda13b2227d4ad27de4c742274761875a1d828b8d3f9080545be1c0950ca2d704d474b42c185fe3a54160928ca2cb0ab484f82b0a2ab1a742b9512f9d7a3a0a887d3810922357a74fc6b305fe1aac19085371d7a04bc19f802d283505161688144884314bc2858e9f12ae1084a4c510185fe0d1487acf871d7a0c82869c2450bb1431e2488b9aa17318a431380c0a16f09bc577412b857a04aa849ccc7258d2c663438b18863b03bc18e507b85b200823eac51f0fa941be09890b8a0b712f4af1915aa02b146c2b9500386963f56048851f033914c628f85309fa70ac485e909e9f7b4d3413b4fa185fe070c0e08f93a51a0c827b7d31d06413d361a093811abe39749f74f1fab7e1aa22e6c2e90b993c5634a86a89e1b078c0ee90af002e055cb5e4d8b8aee29426c3cf0d1b1610c42178d869b17405421a8d8a9e1b36348148433202d3c2616883729e0b4444772c5371c3907ae0f5819e9d771aaca9686a89d5f4444b374e8f868a0bfcaf78f052bb51dae3b5917e83e30bfc7c38ebd03e139fe4148ffc9cfb1d8c35745278696149a735d1f9055938f675e90029c33196c32f909299db5b041918cec9c1b0434a5d4deb80ae42fa6f1c6b52702568435448a38a3a228a3ccc0d90131005e00b87989a67005c6994dc9802e3aba696c0171a59367e00b8e189aef005c7e94d4b802e3e4a693c0171e1133b600b8cec86df005c1b746ef802e1bba1e2c01707891eee00b87ba99e7005c8974009802e0022673c0171dc9028600b80a099ab005c7ea4b9b802e577a5ccc0172d612e5e00b962a9277005c49d4b91802e4ada5c5c01727652dde00b953e96e7005cb354191802e06425b4c0172cb12bbe00b8e6a954f005c6bb44a1802e1282522c0172c41077e00b81de893f005c24f4935802e54ca498c01725b1248600b93ce8f03005c3c0490d802e4ce2485c0172569241600b92b091ff005c8f348fb802e47ca060c017018123de00b906e8067005c01948f5827615f2473c13b283123860e7946a91b34134a0f48cb83920d8245fc39f139922ee0e795d4916f089484d48a3802e1accafc489d8932471a44bc017017a4bac9f9489189ba2152441d5370849215642a8b7290f30ba485b485580ae2dfca5989d69073186c86947d5802e02449838ecd2c1606440cf4643a6ba190c96346cd9d8a1aa2298c34b0122582c0cf840b2a11149e30d809105650ef62f7839f081e4834ad383bc89bb015c840423b81b612c202bc6cd00ae512429895c1182e149c11d862b06d717ecaec423b8d0e1b3402b94490a622e442918c1716ee0dac596823b05aa1374522834502ae0cea293c687172e2ddc1b58b2d00ae1ac433186cd047651242918531172213745228d8916d20ecc25694df0a4d17d61a294468bcb1ffcabd45278932335226ec649021a20e202bc687173e2ddc366823b0bea199402b85b30b062e0c29385230a6213942f286490c7e13722f2c5e510f2339a2f2c6870d120dfc9f284732685149e366868716ee17d402b85830b662e7c5c186ab1c3a1abc3488b9109ca187467985270bca42ec67087d5020621523eac58f0c9231048368817103a1eb436584cf072601141bc85a9078e177c3bf86ed221d1796343823b0faa52ac52240578d0e2e7c5bb836b165a1b3411d8b9b268e179440f80570fae040c44185230a622e44b2a8545148a0714a2948838d0e2e7c5cd85e51c3a13943038cf68beb1a1c5cf823b0c7e2e5c2fa866f00ae205c08192f316d254040868aa71e1a291243cc50329d121ce5bc95ed173121a61a292ec90cf073c45048558d0e46145cf483989a24404b2a46cd8d121b321b5c6870d124e041b5853117151b363438b8a86d7005c9c086870d9a))) (q (ReplayFast.packedGroup 6 0x1d92084cd5f221e18ac16a93ef2585014e02986b51abe4e0429182d1021217dc332866d0dde308c30c82ed287256fcaa990e12cca2e44730818f233619d46e6881f047e16e48e04b91a21e52b40a78b90984704240298d5f05a219b43778d01270217dc17981e301b219d440b90d70cda13bc6af91852852543467088288ddf1ad428e81e718451b1e8c582768423079c28e83492311042602982110b06042430c834705da0bac13592ad056601ccaa982791abe4e0466a82ff242104260298d5f0c3a1cfc16c85f702124dda2d6d61321410846029866d0b5a18641a382eb0d8e181c1598ca31cf2084432e86ef2959308e2758e2c91671ad46af879985a256fa2d6c0530b5a1e642fb866d0c0e308c69145ad80a619b49f7951f2aa6161c2d640538cca014c2c18ddb069222cc30c82ad056a09ac0459553076a0e141c0948520823b142ee48b380a6376c33686b51abe4e04887936d00420174771852309de546c0e281dd002e242c0608d6111524ed44594ddb80a6160c33287650c320d1c15682b504d6012caa983b523aa0e14a4247658e7e4b0a109c30104251cfe17f93ef295a1f4c377d1530641014e02985f70cda13bc30392b08d8f181ca1c804b2c9115ae3038e788ac3583c8cd831e80a70084029427783ce14749418eae80a719b413b8561022e014c30c869d0d7617dc33286070b5a196c7de84eb1c96397c6b0899a80a71a7c30c86bb2a5e0dcc3b2860700a61b1c377456184ee4c142d8427780424384aa986650cda09dc30c8347055a15848ea42778bee19b413b85a11bb509de2fb866d2aa61994870856b04ee4f34b34860700b613ac4cd8e4a8ad70bfc1a0873f295a4ce4b4445618d760d0439f83730ac215aa0f5c3fd03d515aea569689038206e4275856aa7230ebc1d38aee9a1f55546879390a60704349f093030cdd38ae0868e2aa79717f4ab150cf8d6a0dcc8678fa31215338602b8ce107c233a29e4c53701814f060e080c0a7734d5c1218e6aa76f3dbca0b51d59cc2475413c4d0b9a160ffc4ab53b3a6ae0cda6edc4eb1bb640322d6c6070b594eb6a8f83368a2b145428653ab804a3af48cd80bd084a143a9d4c25f080622429d3d2750a12052a059c0af014a02c405993e9027d4e8624f8466a64b18745cc4e7d80e601bc05280b12d6d09d63b182751cfa02ec992539f81763c7a961c5f725854e4e2a98e1ca71f04b41904dbf9b7e0c8272fc7651cbe15ca65aca09081e279a149c2930041326665a824f19313c1e1748f06a6030ea498047278e4e555a9bcc5e918054dce2f78bd085f3012417c534da69a1b329b6c6b52cc53c1e1728a9c9ceb17bc58d480985d2202258acf07026a39d257ac68b0d0e2a2c58a959515e94d661728d12a6a31ad41b944d38a3e134a9a3c6890d1626ba9a2c4a121654d0e30f92cea67f4ffc2324eb39d66202a99ec2d929212ece00e809290e72ecc439533b881e22b2995c31b1b7f466c3554d3b9a7636fc0014f298d161a1c58f4e5b8ec61aa26e6c4ef1b5d372e0b181c10d55273629d8dca914b22946e681331cb516e62dc89cc9bc31b246f04567870e159a5b3c4051e52224250fc1d1143d2c2e25686890d162d9c5854a1f8392287a51dd32b1476074453c4a3b93964cac51d5339817609cc19b4db5973e2dac2078b8c8dfb1bf4060482b9b6a04cc415481b8266206a90dd21b132122fe4e788bf13ad07ae1fd8572812f07ac04b80a9222141862778dac976741845e88399073a2eca830c39b073a2e924ead06113a94cae0e581c916bd486e50881cf1395271e50689c692df538c4b750278d121a2c5884f9f8d121a2c5864f37897656c2733ce6713c53cce90d8dac9ccf4cac1dc4e2d8ae615b407084830961374e03e828c9b7b09347e34db19e6e0f847994d9d9cce04dc09a8db0800b403477d8fe52076392c0028d9c9b7334f41ef8d3b0006374c0b68dbc9b6b36d46dc8e2c9ba737441ef8dd29e5b00bc1dc4ea59e5a04d475249e39f3e0f941f3905c93ab2dac24c8b92939b273424c89d48b73126c24b89e28b6f01441db45b58b6a16dc2dc90268b6b3ea42da8fb4a66f3ea41f08faca09f0b541384f9fa09e0fa48234f4b9e9609341278f6c9e973e7c1298f4aa65f174c99a532d87661cca7bbcf7707c23de2140cf411ad20a047ca532b870236b20f6c0ab017607b2994c28f2ad14c9605f9102a64700e401b800292ab03340ed425f84be2552943c0e1250d37be6f7947129014086924933529ed40668109018900f201c31e502187be408298dc5190f612afea63866e9447288c0868abe897f205c40c87e1097d447628a9206953f126437688a1121e18f454f82bf03564472298c1030a614c56039806f05654c4e2c18dc8a61f02aca5053058cda181a980c61729365a0a97bc92104d54bcea8d8afc9533072c54c52ed87ee0ff47f496a51fcd4bae1728a948173211c05c8526a49f0acca1a82b490b3493c42c89bca5c73b34553814aa5c31a1c69145498936152282bc08501812d66a50833e912f02ec44b4a35946a518c82b8b5882b3009c0ac45338a2a14ca0a2c2cf02893bf632c8efc8f7700a43dd41d981aa0762498d22d126121a628c8868a5b30e1485a4ed981be3b6272bc02f1cad48b62c2922c9a7f01a469f418d831a045a967c68726d93d1e05d965e87d7) (q (ReplayFast.packedGroup 6 0x12ecac3460b8c1618e2a07c5f92a31480630b92009cc71aec7315399842a0bba84cd0792b2208549cc4e638cca398a751c9a304c226e2154c0491d465a141549098a55f117c95791ff0336024a99ac5c72669502e235842f1061295e3b98c7888f31bd43be84db08f2295c4574f11807a018cb0280cd1e215006abf90bca7ef0b941748994a7e706f4a2453e185d24f761728a92871b0e3491949f9937e27e29e7c2a105e14bae17492eaa38b02fc8e241b9834206e40cf5073972a02ec8bb4f2d80363cb2731c61720e5229645282591b3935066eb81331cc534f66a083e11a79408e23e847b20450c768568113148a0c729dcd249266a1a9a886c0e122194eae24294f6a71f15849c05375aaf2268a375c4910dd54ce67d484791f611a062fd86809d973af48ca968e842709bc1094d538a4622726a0cd531d96354c6a08dc0a657587c60b4931a36a00cc1158930a63718049df41b983722e52970c66325c1485e90b8660a60b3e4c76652e18d62221a67bccf70ce14b4e35b8680a59b2ac46a691151b85026604c89a2a25b2e745f58bd32ae62ed204cc9e7022e3d3c04c912d13214ad6344852511394ac630f959086db1ad4940836ca55315ec967528186920dba2a4c5e70a914986365959894bf072452f52058a3e481292cc2492afe59d2923c3a90762291290ccaa708c5479e540810d17a947665e9810d14fd4756560810d144947469ae864d26e9462e04480e2a3130d1c1b74e0586324d2418d80bb025d1b2600186c9050638128c2d1b10fcd44a6016830126550db66af910f273e3c7c416925906d944264fa8bcd0396296a876c02521da04ba87ad60f2a75433e3458687136d432e17f87a986864b322a4c7a90a91431e85d83d108c9341e323864900ae536c2f68d068f531ea405a50a18c360a84526500d80e601bc1584fcf987241042ec4fcd8cb2221a7dec0731f9d3e4e048834b0a3e4c1c757819c811b147c04691d887f70fe41fd90349ef717741fb85d69e9b14e4b2e4f0d8d6a0d24af7951d2702431c35448358a7220d2757c0f12c2d399e2778e669cc32a7c6cf4e5fa852585ca2f4e5d87fa0ffc7664c21904a3082716cf8f1f9a092c8064e2b81de56b254fc031248d1e5e40f87d7103a1b2c40b879725a62a7a6edd2312c7d225e0e088968d8f084436391109ac3080c3664d27845e08da68cc45d072634625ddc26d018129860178160949b0c3402985f7149a19a4338868724c12936029830d14c252ac5dd4a4b949a1a1c52549d793ca27bc1cc89d6917f4ad445f48d982162362691c20f0d991f561a587d49a030c0c9c742138b16084a299c6bb0a6533860389128998f17f49404ca389223c325d1c6892b1d2c4e052921895eb0c1c7c94a0d86b22832433cf4d29590fb60b483ec88870c046934237888617dc6af8675103a1b2c11b44438d6a17dc221910f2702357c1a4805d1dc6077400b930915ea4db443380c095eb014c2fb84430d6a3b8c6af805d03ba443c336860301660304579c2d7027d243e9498a5888870c346af861d121e014c57a8b19088619bc338881d0d161b2c58986ed15e52c6688793811abe0d1c35a96bf27de0bfca568fa116e609b462c90cf2b7e0ad434b937f252604fa57ad381221e357c35a8ee5212a2bd47cf8d2295eb5afc9f79219002d2ace0d1853c921f0c344874a77a12a113a487c05314ee357c57a80530c3a2c6431f890f101e0bbc3658ad304361bb45594b1980a62c643384af5a702357c336834127de52b472e811727da13a461f4a8985ca33fa53bc053212a28a65fc884c921f2a24454c2e526ed1bf61cf94a488434e6c28e84210df90a4e14993ee8c8719143ff87472a21025e1a4944680a7025c2c188a904d60e4c2fb80530c851b961a5931a80a7025c2c188a904d6186482f90e100a617dc33282ff068649f41c3804b05660ad4136927505ee02a40568f870dca19b486684e519c2348a454c66d00a60c942fb80971152417c34f95dd27960e4c32148a98bee19b4029832509d6331c6914765868a4c22321c64315e9042655391e6812f025c3b2834b0c32014c336810904d6243c32e8325063104263368053115217dc04b8765069604245148a7695eb22ac6914a77864a4aa23b2c8a9012e17dc3b24a65a1ae005a454c6b31dca17dc33288a9212a4b2252cc2ff21e928a630c83fd064a3dec1268faf121f4ee48e8410980a617dc33684eb021122a617f86a923d244bc01248679152348a084c607064a40d204bc0530bee042404b863f0d0e551c3378a5917462d0c84a881f17961f5c43348ab8d161a1c5804109821217dc4558d2326061a2c3438a2891570d0c984826d1e3e1acc53288ab0cea207c3eb881d0d964c0c53b8a4d121e579c3764a65a5c22992321c675102e1eb43214a65a6062992479c4bb11e5288e1f689869167045c34389f3188104262fb80970c7e192c343866f102e44243a395111445025e33886690cce298c7158bbc80a7014c08488b30b064f2c2fe860d20be39e4a8d869d074e160c1a4866527622e5c52291df226a562404b89212756091419048b391662bd4611c2eb17231ad478f4af5821222cc30c8349055a19b4010935709d23d2a459c8b3021217dc0108765aa3619d440b90cb15ea4b1a377d381221e4e7c29e410980a604242c185fd1cf2) (ReplayFast.packedGroup 6 0x260a5b0cc430d452c7633186b11b1129fe8249448947b19949024a17ab7a2412506c3c511fe052a4e8c19f04ba50ca4e3c67d1ffd25cea82830892774fcc0f94931908e34949e84911845e0bc47b848699c1a273c0838a3c8dc31b844e8813e8fab37c41268e02883f28344e34335802e440a08cc57b268502e605c930706963f54078807112e6024408c852727a251148bd841f2612444208cc0b9260e0d2c7ea80f100e202443328119288a0ea420f960b27fe0cd49a59318823302e4983834b1faa03c40388973108e1f54aa2893b04d60ea4019826f02311f5642382cd069602e47ea89730cca055c9d38ed0823345ec88840b98c3202e4332834b09c102e64b980910a3e0d2c488940910d2046421587d522ce02e48da89311a5a05544e6819f172a07cc079930f27a102e676689730b4a02e23eac9730a3e244476c9601142d04664b98619005e007c1d4953d03e602ec08c87d490d3052c06f8868942f511405c49738a3e199441c48698296582c1d584b480172e0c5b09301163a002c53f886917a6285c60181cf12e52b660e787710e320d8499e92e8942f21a450b86190cca2f4c9808b1d0686345c88e8bb517fa1a244138c0b21ee239caaa4a17801629fc5e9886917062d846038ad923b24e8c8a28393073a36a45ce90c500ee05ec0e48a1695b3002c5c18b6114fe300c0e78bd310d24c0458e897391ce3d42434cad9001629fc5e991d910d2086c84d48698c92192c9c6400ba6022c74a8d8b6d180e4c0458e89731f9621a460585790d0e0e4ca709213001608541d683a5216e149a434cc0b17d6300c5da84991f960e4c980886916393f2e5f58c0326022c747ed8bb51f96126460588698d0e4f5c9ea8077081e2ff45e98869020645127edd60b0816302c5b68c0726022c747f1825d0ec93f2e5b68da9180d2db65f58c0316da2ed424c936526022c74a8d935904de0974605868712e6202c3d78fdb17fa14640ab8fcb1cae09ac490912c9fb71a1c408879d081e56dc7ed911a96db4d949808b1d12e62db29b2cb8316c24c0458e951b05d208549ac825d18161a1c414868d104e1da43a787cf06c20c3c18481c50206193caba93072bfa18529acd3010eca2c725f5d35917fa4c0458e83450d662fac2618f870d5604ec29184f70f821ebc5e9941f142d4d669809575163943fe35586a90a46187487f835b0c714cb6349869106960214b218df2a5c70b64ac2408d8c36127c04692e2a61b0714aea4b8397062c74980c2fd17a6285c3fe8beaa503086c177527d84364d92930c687259e193c85f525b887e0eca91fc0cd223d376e6ed822ea45b4d049b3512b8b4a0eca84bd32d11213cce79989e2a0ef2dbc0868a409d5b086c55a4531897a41b440b87ad0f7e441c29890e29d53141c7e24de186f610cc39a95e90101206e756867d1d511b2640d86c91bc13cbe035925a9b6336c41f183e91e5d419e00c802b07693ff649d96b29feb0284248856e9dff08bc56b8c7e95df55145774ad784422b5a70cd1bb247d2b5e10d8ad6970b19b49808052970353549634b7f8692199435a920496db0d147c393092aea054caa28aef04de546a577c617127655245774b258d1a419c3384ae985f6449a550c18f212d27468e2882c920f042c7fe88018e8e1eb45bf413d86464a0202ac801164a04f402a8b8315d1015609e8b8110022c944838323170a2744333805516d9241e09e8b810bd220045928d5f0c3a241c8c48aa12c4a49843a54b8386821f725bfc30b0ca253725bec2e328b52506a81907690032e0c09e8b810c3e015c2f495fe8fbb0bfc9d98a58827b015c09e908116fd17964a085e4827b04f430e87dd0bbe17ec5c2864315422df43ff88010fe6206433986411706184412e8e1915d239961a193089c332df49b487fe96fb04f430e87dd0bbe18dc09e861d0fba177c2fd8b850c862a841748b25068e0b6430c85c90c4e18a49c086b506e629640de890b15d239941774643a6b2190cacc47dd8b06199409e862716fa1f7470c82ff102655442ec87d3251a4c243b28e738d2a31643554e1995422e0c5748b7b85ca516a3eec5830c3239e42d4821504562dec3ee4b7d8b061994483922d2d66491c1d8950f172e44ac02f8a3f01fe0854a0c87dc96f7199417f927c96cb4c3483c4a3f8b0648b4b5983b12a1e3fd489547dd85de2ba23ecc22126ca1bae39e90ef0fb254443278e92827b04f46af8b24827b0ba43758aa10d5e224460b8b850fba160c5bd8ae905fa17dc02b8523149e2df409e8a3f1ce6227410a852716c91f764488583182e2dec57486190cca097482085dd0bae42ec3ee8813219a38646918eff07021abc34980bb2936440c10a8511027643f23eec8910b062dec82087dd0bb92dee448866506860bfc3578f870cc2148c09d850516f607345b646eb9122160c3328b8304f6516c57482ff0d5e3c5433087d30dd63862a2dc21b1ad93c5678a9308a8b30f849914a9b85d20b9454d544d906e3b9487980c0a88b08ac114803298a3039c6285323a646018aa21c1352c0950fe16b967506224a4aa1ec06d08e644daa1dc4351aff0f746bf54358b363a226bfc6dd0ef244cc1bc84d7074616cc6bf4b5b8bde28d251bc22104362a6a506ca37141a072c5ad54258bf639e2a11c21b15795086037807508c5504ea8d9634a823)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa547d6843505723e9a07cc2951f5a00247d8804d1e16150423783b7018600fc0b882831f4e0ae48ba8080809b00247d88319015a02a4055890b01ba35a47cc804d1bee03e4383815f04f609fc6948f951db606c4107827102de03a490f415f81f21b7405480ab015a242c6b4803702560a547d680c3251634c40418fa71f5610b4a0240f9809a37dc05480ab015a242c6b48319076e1b4c742813301f239da026c0a9015602b44858d69006e037418c865f076e0a547d680a5191203cc026815f040a367c1bb8965046608b42c785a504f63e9c21a928b0ef60e8a0afc0dd2861013606e804c825713c4095815f1db607646b4816d02de3c2c6fb80dd05b60136026943085b70c64278812b02be3b6c0ec8d6902de37dc079922683b30c64278815f1db604ac0b480d71e1605ac6fb80f31a85057e0958169063202a407e82ff02bd04ae14a8fad00123ec423783190186029c6b4806703b23c2c06e8f99006e0fac07c8e7705b659c476d8d2900fe3e9409586d885b700dc03387090dbe47b416d807e81f303e48cb43eb80123ec40db8fa4850710d48ba8f1683b300247d881ab052a3eb42a081c50632030c05481d903ae25c407c812e83b300247d881ab052a3eb42a0846f0e36034e3e4852a814f0a547d680091f6211bc06180d901ae3e6478580a71f4a0d6c15e81d918061c6a053c2951f5a00247d880d71e16150406c8f99076e030c0568e7712e2237c38f871b0da611e47888d251f5218c47d392730b8e3ed2004c3b7052a3eb41418f0b172a00247d383eb1e2200f436886db014e3c5c06940a7814e35a41418f0b0ca63b6c0b58df7063203cc23d8d428ca700247d383b7052a0a0c1f58f110d9e1dcc23d83191f5a02a407e81611dde34b2053c0091f4e0edc14a828307d63c44367877308f63c2c18c8fad015205b40538edb1f5603f40b084f118f111ee0b480091f4e0a0c7858b95076e0a547d683eb007a3c04069c9591ad203647cc835b1f4900260048fae814f05c45e9400f91a23b6a004c2831e1611ec73b81a707d60c6414a8fad01861d047d4846d001e03640258f9901a61b4c3298f95041e029c03680691f563b6c07e8008814f029c7d240d3863250c46928205262d029e1418f0b0e823ea400780d91f320a547d6846d07d60edc06986cf2862029c692447b863203e48cd43eb88f60a0e1418fa71f5e155c27484e707fa4392141c0a5015a02ac4868f990152242c6b483190cbe0edc14a8fad0186322421a8d9b1db60fac7808d4902de09ec1418df71e8203cc0268d9f243a0ddc2c7947887d7366c76d80a9015602b44858d69014a24347cc83190cba32240128e77026606b46fb8fa5057a0fac13d828304fe3d047ca941321b90fae14a8fad0c623ed418c80a90cba32240128e77006e0fac7ae8fa91f562ac42e38ed29b3702a405580ad121635a414a8fad086a02944868f991a521fec36c8faf0ee6155c86b83551a5b13c46964d298632197432f80ab191209ec13f8d289a5b31e47d54d29a2963e52692c3b71d0a35a406c8964988711ac7d54bd397a637da5cec7251db5052626e83a2814f0ff42d28890801f35a401b82951f5a11b41db80c31916071400780e30dc61b74383871f0f1e1e9416c8e850d9e029c7d38149093a37d4216843110cb3b6cb088faa8293019c14a8fad08da030c29f90d709e22e742188fab0a0e3b6c0b681a503aa05243c5834f10c92e7606180a91c9e02047648b9c814f3a1436887770d9e1df401b8435189e393c17a80a68dc71b8c7854c0b8c663e62603d1951ced003e0e283b70152003a5fed6171f4d003e3698bfc80031e943d086d3001e00040314c03a10e2ed675e8eda876f0edc7d74b9d9bee2f4c7d543b7876e02b45ce87eb1f4d2e7614a83e51f590ede14a933686a72e5437342b9852a3eb4056842d0862545c7d542958186322407080db01be3e646b48f0b00ce00dc5ce8bb504a6018c7a083db172a3b4ca6183531f524f1c1db85a5052a1b6c7ca925b05723eac23986e686a70d4c7da80e11f32036c6b48b9d176a3b4c01b80c300c60f6c99a4beb9a523e525dacbb51f5d2f4e0b4816d1db603c46cd4bb586a63ed406f8f0b01c22e545da83f3266a25925dacfa90daa1c845ce80df1e16036c6b480e11f32030c5da847326723eac2a983551f4a3b6c1ad9270976b1b3c0338bea973b037c23dcf0b01522ed21a9c0db1ad200dc06f8f0b01862e746018fb106a64f1c23d80630dc725c409b919f1bed11ee1a98fa908f6300c7d880e11f320afc06d8d6900ce037c78580c30d9e2f4c3c581a51db50d4e7d78c031f622e747d380e11f32036c6b480ad01520fcc866835321760ddc2788fab08ee10cc20a87930dc60b9494e4c0381be3c2c0d580db1ad211f40708f99057e3ebc5ce8fa71f721b4c12c8fb307fe02a460193c72862458485d8fab253609ec8894c039e162ff67428bb592e204dc5da4bd38d9e03847cc80db1ad2019c06f8f0b17a62fae0698fa497a702a405580a508f611dc7d48fab27fa141c25090d6973b3ebca168fa908f603847cc82bf01b635a403380df1e16030c1fc8b9d0dce1b6c1db9430976b46c46fb43b780a200dc76985a5076e464c13d8083085a44aa5cec0df1e162e560d281a71db62e0e75e8e76876f0edc609842d1c9e37da5b6c9ed039e) (ReplayFast.packedGroup 6 0x3b6a38ecfad1f4e013478046e38102139a2edc4f10bb63b6a36fc3ef21750ede2b283b71e1510fe21f831f182a3c2a329c0231bee05c42a083be8bb7008c6fb816f01d21b3c381852b028d17160118df71db605bc02680091f4e3c047d68faf08fe14ce2b284b28a5706bc7d243d183760c76004831c863f11fc0118df70012033418f86d50e420f440b481711ad2114604a801f08490f4623f800909660ede026853f0aa6075c0d58fb0863f03340118df7007211fc026800900c60f6c25842df9c9e35a2157c4db17050206040838104e2445441b90cc8553008c6fb804d038606f40e08e771e163b6c0b588de810314fc7d680231bee01347d38faf0552068cb0280d103021b547d5872121760fdc040846f1f62155c0e08f0b1db605ac0eb40819f6601347d696050dae1d9c29f81811f5620c4319842d1f32020484e42a99f5e3e9c29f8fad009a00240c08fab00ea121c85d8ab101820fdc0a2c14512c90606b0291b7281503ce2448fc5280e10b46b480cb09390206299917a808f15342aa92308047045c011853f009a05a40408d69031206047858edb034a011c7d380f31f5a03540eb81938e3e1b4cb0240f3808e3e9c0408d6903123c2c0c08edb034a064c01181690a7e01340048c89007a03340eb871f0da6018c1ed93c71f5e120425884571b21011e0408d6903123c2c0c08edb034a064c0238169004603cca16853f009a322406681d70e420aa47a082531f323ebc1578d90855347ec2298c891bf20a5c1548f991f2a4ce476f40f3810235a40c48f0b03023b6c0d2806902d2008c29f804d1f5a03540eb871f0e461b4c3b380f31f5211b488f93372cf204ac16f8f4105f23e62079c0811ad2062478581811db60694011853f009a05a47d680d503ae1c8c3b3871f0da6064c28e800901e659e47a091db284e04ac17c896507e249a2095c42d0892310c24e40f3870202046b481891e16060476d81a5004614fc02681691f5a03540eb87210326011c03783db0a560fa47d98faf0aaa442c7af80f31faa0edc0194081804614740b4853f00ee04ac7d3831f1e1602047d683bf07b614ac99b869107020f4488543bf818a013474283bf0daa3ec439085da8103020476d818302563e9c0118c891f5e0fe46c88451076616842d3898c81030c7c7858037018a04ac7d3802302d214fc0268df50e3e1c7436986db1d0a02041ed842d2cc914ae28e857327be1d0499b431f82d2008c0be8edb180e0c7c2948fad018a013436c86cf264e3a147d583db21764cda294c04d224504ae06280231f5e04ac73b8043072605a429f804d00123c047d685651e16237c38f871d0da61b6c74291a701024f1c7d9842d0902457a095cfaf004605a429f804d01de466c7d88f011f5a159478581ab03ae1c7c369812b1d09045674280c524c5008e01183eb022a0ffc7d74115822a3eba24ac483007a04840268009019a069ca4491a70d9e1c0c3c582b71f4a03041a781c126423b6a23dc04d1d0a25944c6913f1ad1008e0118fae877f035402680371d0a1b4436a86db0e4202049938df5085a2192000c1ab01aa01343d287a700021b4c3908e852cf225546b482dd1e8244fc7cc40079f660efc02691330da63a140318d69000e25944c688050b6a0b448b440239f5a008c08b804d092a3e9c78583eb07b605a47808d6903023b6c03481a508f512561f583fd022b439427440239f5a0fac1ed804d001212547d3804f07de3ea429491fd022a42ac7d880e51cee136c01188ae8a533eb40688fa9009a05a40c4817d1ad23b6c01b8e850d9e1b4438186db01024c9c2168fab2c2e233c0728e77035a11e40a395771f61125608b804d02d206247808d6888f703540268009007a58144ac86cf0daa0d6439081d7092a1e2c15b82e105ee3e621f5c4e71f5d057ea1e93e5056e188cadf8fb481e703d407983811912057a1dbc6df019a01a421680091e821eec76e825306ba35a47cc8fb508a64be41799059056e47b21c4c48309650ddea168fa8863f15947d7431da71e07ca16dc48b0573188c7da404d809a0c7a14ac62d1f6901360268f0b037643d2138c3ef1f5d083e168848b23dd07669b78e6082bf17141ea40f9a32e39da053c47108de3ed45b48fb0809b0c640e28faf0dc63ec409b8df712e203bc0668c890cbe19740538d69006e0bfc1808fa52c2e3e9c095815f1f524ce48fc8bb51f6206ac066816d1f4a00dc7d880f903b23e54507804c83b3019c1388ec504f63ed403f82cb2271057e0778c89025e3af40578edb02da37847d58389156242ec6cf8f7b1e823b140208f94825703bcb0b8fa7006e0f6c9e383e521763eb491c8ebd1f5642b476d81691bc103e65fe8fa5006e019c00492550efe44cc36d913700fe0af413d82f31f31029e0e281371bee44f44b8404d865601a4294875e801302940268f0b01f235a40538169001204dc6fb80470639002607c8d6901b23e640048fb1009a3c2c14a8fad0186057c7ca812b052e50c20afc1ab0a8211bc76f872105d2076a095c0f91ad203647cc80091f62013478581ab052a3eb42a0846f0632197432f80c3015632248a58edb1f4a01a41ad8728814f03e40538d6881f300247d8804d1e160a547d6854108de0edc061815f093a1e8c36d80f9006e020207cc0f91bee0134785812b015205a40b68b9c82bf)) (q (ReplayFast.packedGroup 6 0xfa08ac009022a120c0538123096904560008fab001e3ea4239837f014e3e9c0918115028a0f1c0368fad01aa0d4c2d982b70c464b2c7da4145814e00047d5800f1f520dfc239877f22661e9408a853f0aa63eb406a842f093904563bb80231bee01140008fab001204547d68483095e10b40a441158eee10bc0a440a7822a029c08a81239f4e00047d5804d0a7e154c0c08fac822b0f6c0008fab001e3ea41bf8473004637dc026800907f20ff47d68fb301aa00e403180070d9e1df437a83c70b6a3e940d48f451f2a005c0e081c31db639dc0748124814f0f6c0008fab001e3ea4239806d004637dc02680091f4e029c24183ff1f6603348d381210d9e2e543c582b7018207040e18edb1cee05ac24a40a79f4e0f6c0008fab001e3ea41bf8473009a3eb406a842f2c0a4a5c36786d30b661df43b98c79082e13c430f8fb50d4a1244559815e801f00047d5804d00121d047d3837b001e3eb406a842f014e0f6c1fb8fb301a717bca3c40a780121b8c007c48d0aa646aa000c0231bee3ebc0538f0b000235a40b8803f28ba00046b480a71e16008c6fb8171007e09fc7d380451f5e013418f842d278e0452000c0a71e16034c7d881ab001e11147d680d3024605a400784451f5a029c78580d31f62150423780d5085a0514000849c81a7034c7d480a71e16008c6fb90bb1c820f6c76d88d109e2436a091c0a71e1603540268fb1032215040eb40d3814e3c2c00784451f5a10b40118df704fe3e9c64580d31db601a407481a50246056400482b71f4a283c15e8f9905222ecc1394159804637dc0538f0b01a63b6c0d280e900d2003c2228fad089610b413f8fa719163b340cd834502463e941658a0f0ec63ed2091c3dd08da0de406a80450f1644dc890877522660e8c26b82191d65034e091800f089a112c7d78c8901a60614351855506a9034e06980090246141c7778ecf003605640494123801e11147d6827f1f4e0f7423680a71e16035421680231bee01347d88191035615040eb849d02d61e9476d9133055e313a069c00f088a3eb413f8fa707ba11b40538f0b01aa10b40118df7009a122420e8fb1032206ac2a081d7093a05a40b587a11db611e498e8e76801f029c785827f1f4e008c6fb804d0012048c7d680d5001e02f423484891f6206440d5854103ae05a40b580951db6006cb0281610d9e13c4069400f8326048c7d680a71e16008c6fb814505523ea484e93fd09e2003a154c1231f5a11b413f8fa706f2064c29180a71e1603540118df7008a102c0268c8b2c0a4a5c367877d0e06313c33582a90a7e0d5476d806901d206940b5814724061af4a7984c305fa15fc40642a9809a048c7d6827f1f4e581436a872108da064c0538f0b01aa01d40118df700120aa406082b707063b6c2838426870701a40d2816b247d064e0538f0b02463eb406a804d00123ec40d585410322075c0b48450832309fc7d3804d0325051613f8fa707b60f7485d8fa88247029c785831f1f5d029e7d78009024635a4053847f088a14ca053c27f1f4e3ebc03a804d00123eb406880f903223ea42438ab121760fdc7d981451cee029c06081a326a90b6e278842a814f002402680751f5e3eb40c88fa9090e2ac485d83f7028a39dc13f8fa72c0a1b4c05d8fad01a200247d281b305b6029c3c08f451f290b6e7d98c0b1f5905160a291ee8323013413f8fa72c0a1b3c3be86d301a2135c0c88e77052a06ec76d80690a5611b403a8009226e0adc16d80c0832311b47d780f9009a09fc7d396050d9e1bd436980d1001222bc7d8855706aa0f1476d82b700d206b489b40f9804637dc07280e701f1048e13f812307b642ec9e34123804609fc6fb81231db605bc7d38045009a045421685c48247019c7d780231bee013414a8e7701ce048c7d881b50706064415b83bf1f524ce426d80c50dd10efea2e8fae87073ebc14a8e7702463ec40da80231bee039c033827f1f4e01340048fad007e032c0b4838308de3ea424390bb1a660f6c1fb82b7224a11ea1c1c3dd08da0a0645784db0dfe1e1c92a427f9f5e008c6fb804d04fe35a436f8fa905023eb401f80cb02e205bc7858edb266e4c8c36782951cee11e40918fb0852b03dc8cb42819f5e11fc1fc843e84ff09fc7d792f907fa0fe47d68fb309160a5213fc4492a2d083e2ad84b281e7008c6fb81bb037e003c785403f807e259401f8f990e3a0a04028804d0b4a03cc412827b04fe2faa079cf5f266d00fe38e83bf04f600fc1ed93370702472c866403f8e3a0a0402880231bee03cc0748edb00e2039c73b80e51f5a032c01f804d00120454742842d08621b4c7d58383154e3aa41018fb11f2a11bc3298f0b041e3ed47d281b71e5d0a06a188281077f008c6fb80f301ce39dc0748edb037e039438e8077009a20941ed9337070243348cb91cb29ce454c1a587e681e703cc7d7428184f601dc004943126660a02079c71d1f5a008c6fb803f009a03cc7d58431022a0f6c99b83e90e823ecc1ae808129ee1392079c71d1f5a032c0118df7007e01dc02686df1f524cdca2c81150d9e1b4421686f50e061bc408883bf1e1612640798fb1115e39dc8cb8ebd01f60f4428a94f881e7008c02680cb00ee1b7c7d494590dae1d9c23683830aae03cc1aa85da877f3eb40118df70e3a0e4c32983bf1f6214fc1aa94d71236) (q (ReplayFast.packedGroup 6 0x39dc07380011f563ea41bf8473000e3c2c036804d07b64cdc1f18faf1f660f0c7da80931f6206d445786c30dee1bfc0fb878d0f0e105c1e593c50c4a1ba406780c51f3235a4148951e8127001c8528f0a802702540078e771f52001c78584db1f623ebc00983db214a4cda009c0071e16155c0de80231bee00e40008fab1f520dfc239804d00263eb406880630d9e1df43b993e51d92024c20b40139f52001c78580011f560134858801309e2114c7648d690f1e1b4c7424095804637dc01c800f1cee039c0008fab1f520dfc23980071e1601347d393c705023ec47d78557012a3eb485884f11d921e3c899877927ca0e8c2f1858f1f660ffc4484095800e3c2c0de80011f5611cc026960501a21b3c94b87731d8631e4049c61f09e256847da4013800e3c2c2ab80090711003e0118df71cee039c0008fab1f5211cc0038f0b009a0024216800f1f5a004c7d393c705023ec4241820e807f1e0c3c390c90dae027409340139cee003c7d6842d000e3c2c7d783f924fd003e21680011f56001c7858431085e35a47d3804b02fe3b6c0688493004637dc02693370072018c29486ce800f003c0098fad0a8203540008fab08ea06ac03680231bee01340039137223e1be40b4816b1db603dc009803f1ad202547d3800908b2012c0498fad0002003c2918381013e39dc0538faf1f6a1fac31880bd1f324a242ac82a314e5027e0048013007e35a404a8fa70096024c98e8b772521001e04a8fa7000e027c73b80f301ee45bc0af40f780264cdc36980131f5a03540118df7009a58a2079c013007e35a404a8fa7009601bc0078fad0a8203540d585230002008c6fb804d00121c7c0eb81db02d205ac170809308b23b6c7cc8291053e03dc98e8109283a142a04fc2b70026003c7d6854101aa06ac0268009013e3e640ac8fb5014e1be438f8ee0814f008c6fb80e7012a3e9c003800f009a029a04fc0131f5a18c404f8fb4814f22bc8b78fa8813f008c6fb80e7012a3e9c00780131f5a150406a81ab009a18cc1708fb303b60d7438f8fa90df222ba003c00f00263eb42a080011f56013400381811f4d001e00382711f51001e04a8fa7000e3eba04ac0011f56003c0098fad0a8201340c0400787b6004c01f8d69001e3eb42a080d50356013400483fd000e1c7c3d280a703ad004e00781ab00023eac0118df7009a04547d38045013e3ebc00983db07e603cc7d44013813e04547d3800f00023eac0118df7002635a406384331c9e040436c4013822a004c7d493c70221004e00980951f5d044604f80231bee04547d38045001e06ac0008fab009a03ce066943d0da6018a04ac0010012322404a40e9abd2105204ad2390716007c0178481012a4cc422a8d970d2a06140b289150125025622b82bb25f5004e00980011f5604547d3837b001e008c6fb8edb09e6246c38687930e6a0e644684013804637dc08a8fa7008a003c0008fab009a004c76d80e902d613cc07981108027033409180131cee3ebc2ae853f013e008c6fb81151f4e01140008fab001e11d40d5852300da013491f913702d21b4c98e80630a164f1c264923880273ebc091855d0ac614fc04f80231bee04547d3804500023eac0078475035601b402680091912039c83780130dd205a46b484db1f5248e4017801f0716059404a8d090125048e04f80011f5604547d3837b004637dc022800f08ea06ac0368009095a12d42168481019a44dc3bc93c7074103ce379891a813f027c0118df7022a3e9c02280011f56003c23a804d028a0f6c03186cf02563ea494b84791f5e39dc1ff812301e63ecc7cc8121014216d20a2c1151f4e05141f393c71f6612041eb85c702bd051608a8faf013e008c6fb8fa7008a013403186d50e42139c1db816910d103ce0008fab037e3964079412b87e63eba091c2bd1f49045600781ab004637dc0268115024639dc0a296570df21c7c0a482b7013e04aa0a4c00f024639dc0a280231bee039c0008fab08ea06ac036804d019a1ba20a2c4db06ed048e09183db022a00047d5800f08ea06ac036804d191203340a28edb037e05247d98faf285a064c7d484f106fe4c740b38191247e50f429f852522660f2c2d986070cee36242564193a85a3ea40a28edb032600047d58123019a0f6c08a800f08ea06ac036804d247e1b9c29f878d1d9210b42564193837e06460388009056e0304242815f9f6a05661658fa482930f8c1bb4145819a008c6fb811500023eac0078475035601b402684f312361c2438191ed0e360adc095c1d506b20b7493a8f98824704540918edb00e204ac0df80011f56003c23a81ab004637dc02680090072033403186cf0daa1df43b981010e420adc0eb80c1090a12047da8fa906fe24949f285250c4a1062095c00f004637dc0268e770072033403186cf08f20dda091c00f00023eac0118df709e6234208ac0231bee05a40b88e6f1ad1029e0b4812b2559004e2198850801f3ebc7d8800f022a4cdc7d880a70012004a08acfb1014e008c6fb804d0012045401c80cd00c61b4436d81230906154c257842d08a60b7a091c04d004637dc01c80cd00c61b3c37a81231cee039c0d3812482473ec401f8d69001e3ea402680231bee00e406680630d9e070c5ca806f00023eac239837f0efa0f1c03680090f160adc0608491057100fe0118df702e2) (ReplayFast.packedGroup 6 0x455c1848ae9134d10fe30c8e790dc2196c6978012885726ec21f861d0856107402b8619078e38a410a83930d62273c84d94d712fe1b944e9443f982e1072215c855044235f220ec9dd028b17dc02b814487374fb41ed839b073a22fc0838a488833147491b441789c656a21d1d34107450fae065932687131aec1c443dda3ae2a7a1e8d0951e090f2e2c590d2878f160ca1243c38d3e44d21dfc02719c10d8e1b193ac876f593c9d043a3a1b6331a1d0c1e719450e2e18893b2871302a45894383821a12f4ab08f8486fb138c8534379820e53d21bbc5fb2ac5011e2fd804686bb2cbc1738aa886a70d1419b431f9016451487783932aca0c3a18ec80b0436499216fce8902c10b7698180a684cb15ec9cb42638d62432a0d7c61d115105be1d393ba80f70bfc87585711f0d01e6207814121e237ec8ad81a90e961d143a687ef21ee1d4438b907109f24b5c0bc864d098a131c131826500f601e4307847d22410326375822505ce0a343a4830f02e2566a022c2250af20bf4130915721fa16543a58745008a06643f7875110d658ec3088615248203240b78433059611dc0d7913a859b1994a3742bd86820bfc15dd4f114b10ae662c96ac856f39241f28e34855f471492e42a9814e26c414a8b04854729443239080852b1ff432594b2852312ec968428f9c3e19f47234283821a029a140cce307be336213fc0cb050509c64d1810b1581099e1108bfa83e30d0c0f8421984422852107c2ef1365082e87286b106220c548f441ff85fe07dc60b912f064107dea7582ff197e03ec53f41e18d6a4faa0edc5fb0cfd075e34692fd0ee2124c1b081c5223107563448828836b4e3c894961e8363146c68441a7864a0b02023ceb721ca198c2c18c17008e28fc0d3956323e643841888566834f4acc88984cd287e543a0d2c583293e057c9124047982e160c8798eb721ca1acc33f8ee50cc6509430c8e2923e650fca24887725ce3944023934483271acc17f8191a3d21aa4adf8ebd05aa53920c0c02900324e94116417f821a45120b3c8690f220f044f44165996a28620afd6370b5505666b1824d1ae1052617f93b6828b57dc02a412b8b0a16ba093c9e72576264205bc221016d048e0f481e126da20dc060411d9e9e495a08ac66523c90446172936a802b01141be86bf002a559c2c086f70782314426f41098bee19d2079c51f069602444e8852681ab199c55f85be81a7146ca1340a7814e03cc5e440a781a6035457e80a7157604245e38619206608546db8bca81e7034c06a8afd01e62cf435886a90c3a0ba42f480f990063aaa06ac0f91792029c55d834305fe035419b40f9814e2aec1a182ff01e604245e3861901a6248caa88e2920660e1410a80f9288a0a3c07f90d8821303cc0698b3d020317bc08840f9967a034c08080f9021217ec5e3811185d24204a7e86471d25042617480d31972572207cc0d30d62198c0538abb1246177c2f785f9178e2dc430c82290456110c3d893412626148474780f88203034c08082012655040652c80f985de2bf207bc323231103ce49180d30646029c8c48aba81ab2f2c12e811881a72f2c3438bcd0bee19c43348bb8814f2f2c34380d3179a1a343a785f7014e2cf433886410c8a357c30e8309259e09f49bb40d39796029c59e8ced16f62bf2053cbcb16fa09ec9798a530d0e27b404ec1c92b3502560698095014e4d6c04e40d38442025205bc21b1341025654d80a705e2025430183251fe1025654d809d014e19d44108771012a28dc1b082f10b660c947f88fef0c120ff41fb83ff1fce3fa47f68f6308da35ec9768137026a383c89e8e86812b2a6c1178094814f17dc04e409f8bde29f204ecf07045e2b5c04ac2f1064a3d8202dcb5f180a2b545be8b16807f147c35a834916fe00fc91180972116593c7a689cd00b6078c0f380c126da180cb3e808189d233d202dc6b5007e147cb27805b01020d241b9910d01271ad495582f2807f1ad434b861b0126362432f84cb007e46ec8e5936124422e2c16780b71522025450b403f8d6a0d241b980930996197c1a4851f03c607749d892210d6a1aa485c803e812b232408e850908bd024e04990e9010e02ac35a93811dc6141c47d845e8127147cb26813d0a3e3d344e6964d01821ad4b31826716fe180cb3e805b0d520b5c41684e91c59020635a8527108e186cb058ecd1dae423c16689cd19e5016e5bf83490d6a08bc048861b2c16423c7e6841d139a3c345b98d61056101360d78f44802704fc105801304b2094c7c8403f8d6a008e16b95be8027403c12b8f7280130484037807326c2016c461400781560b440ff40019f5e001c1ed801300023eac02683f307ee0fbc7d68fb31f4e0344217837b01a5001e0118fad007e001c7858009237e3eba011c0011f56008c7d3837b009a03441f2842f09ba51e201fc0231f4e004c0008fab009a12042468fad1f620f94b02818100aa1b3c2928a5680470fac01180810025008ea1680139f5e004c0038f0b001e00047d580231bee01340049197052a03ec8fe8edb1f62144c2798a228027001c785800f037600047d580231bee01340b480391f5e03e414a8edb0026155c2b28fb11f5a4cdc0d884f301a224e2009c007063a3c2a007ce771f5200047d580231bee013401c8013001e00fc492400f8026008c6fb8039001e)))) (q (q (ReplayFast.packedGroup 6 0x1e7c421883b1b124b14429458b8b1624ca2dad2e50f3d162e42f891f288233b446b458580d201b495c906312390de604b8963128e24dc261806900da13ec3e3875b0f3e33b4154417980d2019c7f0409780d2019c2c5809702f2238c3cf87590e2e0de444c88f9125d0de60bc88e30f3e1d5c3f7837912d64af44ba437986921ad4332858082f31ad41a08d85128605e444c815725ba273419d86a9002e0e846bc417980d2019c497810d21f623e204bc09704f616140bc8379022e33b40358b5d06464e3c49f8e068b571724b0f4379812e16140bc806900ce1e7c3ac871711f20de442b417982f21346676887a82f31e7c17e875521de544204bc4390cc61ad4032809702f203dc43a417980d2019c2d5817909a21c4a2d5c107021a215a268c7af21de0194185865109a203dc4534595a20e234a2c5c06512c6162c07b88b08b171614447821b00d2019c053810d11f252dc38945858cc61ad41a485818872511a2bfc66d0129150e31a95e70a8515e62c780948ae30c3c2b1c2ef1372042c58140e980323e6a065d15b0029020e065843101d2020a2aed44f1a8115667e982ac8aab29cc530833a8a93466415a45418d3a08cc98a4113806654ac089407b80f61aa2299ca3b243514c61268f808a571a3485f874f05fa0c3c10d8a8c8a53443c9c086b50cca0d1c5b9861905620dcc06b8aa08a4f4fb410e899a8a4b077402e4515986e1a8a285d43b25151426100909e89cb2a7c6a844df95a602dc0e58a2089bb137492243f187e249120acc15904ae09446ac438d8cc60e3226ed5f12495136e17780148993045c8b988872565131e055919c898b0ecc1dc804b0d89130611089e4875b0cac00a43a59b5a44544f1437d9d1245ca0f4d48b2b3104c6085904c81a70d0c7c393090d56070453286a8816b1acc35580b5094a146c29a80d30d664054690860306fa0c447729095026207a422f845d23fe1004485822f2496007ca6891591b4a3d2a0f4c0b50d660e941d6820d148904c655884610801034e2ab80b509c6146c25282fb0cb23b9432e80252cfa180c069813103d108360588f1e81a7034c71141e98cb20c941888839045e024c09f40d381a64c143c88f1b27d904c635980ab1e3d02d605a869b1dca43b435991e8816b3b9435980b521da47a2069c22f1d363c9c7be8e23026202da05ac6b3016a14d435540b58a36129434b9421016a034c772820d0d2e1accb3e860316c2332419281e9071231ac1178c7f026e02da106c6b3018259f43018cc9064a4e046af85571e11034e252851b0d6615a429a86031a4102d625286b30cc63adc27180d3071a13143308401070e02d410684c0898b034c27190952afe4cac260c6830c3636941178f4a89770ba44e244afa92650da24ac5c7248a53da243c2d1182d11fe6368c670c66318a23ed3f3228511ee345881088ef05f408b44738c024392237c46f08e511d612682571f2d11ce4bc8995039e267a237ca1f1532286a234cb6d137911666ce883c85a7042c8a2423da2ae0aa2088d08110a903b624c880f21221b2c87f40b58cc618042c68660802b11a420e8459055242549a389ab10161ebc3dc87e3002a26a4ab989ac802b11641549095135e12f49a3844b0d620444421842d135a482c87182f513660e4c30b8e29136a02d41e091050cd6137c29180ed0d4e187416985bd047a0052234c44b08b20aa420b89b3212a4d1c8404459935a26ac867845912f612ec8d24459936e116423489b488b326b4225846f1366305c30e84730c3238a44d5839308b111ce343899326be0444376847313524d0420e446f8d0e112c088846f13524b844c990c1275d11ce24d811105ca18f2237c1111e6e26aa234c46f135e26b4261852508e626cc234887d135111ce23789af135a1494261844b108a152443e841d135218041d5882f25c255149598ffc88df11bc4d6446988964b84234899288df1464343844b0d6204442379237132611cc5bf92b1134911ce4d584bb0d0e04444d48829104e4d743ff87cf138511be22586b10cc626cc2378993110e26a431789aa88df26cc234d475022326ac4d690cf02220aa423483932a8511a62ef844b08d23adc20e4469935a17bc4d990cf1356112c2f39411136a541c4d44111935626b42f789b3219e112c2fc85e9083a26d49a089a90932305c30e845907264eec30c811113251166867954288af1264ada863f121111361748d56889726e44d68669089642544d785f70cde2064ad1444b93720aa422589b3135a19a44d584e9089a0c94849445580a6114610a88b8889b41b42fb94ab12f60d645bf87971351112e4dc89ad0cd226ac25d8673102e1eb490781fd12f626a42fb94ed13260d2c048861b0a621c544d79095055111162f08e912786566221fd0ef20d1107620e89da88574244177868d05b208543ad8fd90559107621f8445083a10ac4cb82e500ae177c9df89bb04362df483c89a71016097417f90ef066e0c3c1a28868888b10ac4cb841d00ae56643ff87e1275e215422589d91a0a1112225c42b132e56643ff87f3083a015c26089a719da1116ac889ba8857107442780f7085510feacf841c8857224421585df13760ba420e80570bf6276430f9376885726ec174841d0cc610ac4ec85e90af6187c31b87ff0fc21d1c3f9861104ba4a9442a843f042a) (ReplayFast.packedGroup 6 0x7b403b968f0276055c10bca09270627fa0f6c09713961cf4a65828a82f3279c4d1873d0e26025c4e58991024e374c0bd82d9038a07820b8c9a30e7a286410a82e52c75051e8ab8014812f025c0a38a14812f025c504868902e205e440590ef03da032c04b8a090d1205c40bc80b9132207b4a3f82150d1a1864332834315b2345c50841ed81723d3a0bcc1710c32286404b8a090d1221c44f381652b46209c41490ef0f9e1ffc9e9800b05d2503c4ee905f27760854114857128fe4e447a741719432268c0b88b7b002905c64d182e7012e2824344821b0d1a51fc83c87710e861d3c12e917f051a0c240b8899102ef0bec1a94147812e2824344908081af223432891a4812f27d484a8a1106b213a406b80972aea112a04bc9f5012e21044ff4097812e28544fa8f4f020a043408781470172268c5be8a18828f42543458097142a28444f38a1926d21f443ff8147134618641a5842b2d5205d6450889d06b6148c0b9d5e50c71051e032868b10161ebc346875b05de27d417e84f106620cb410b8351028e27fc38390e3072e1b0204bc09713ce27d41cf91451e9e55d41108562812f025c50c40d7932207bc08b903c812f163c343868d0e9e1d6c04b9575002a15c4065821526ea040c0794097a12a1a1c346874f0e3227d41ac89910a663d3c45b81750196239c4d1406d83da23fa035c69f08b65a3c75781a080d30bfc98487651ce60cfa033c5830cca02fc314824724d617742fe881280cb035c40b873b00ca019c03588db00d255bc45e40698f7e1d4c388806900da019c3cf956f1256237495c88f92832253c0ab889480cb025c084817300ca0c3404b4065902e05dc40b81790ea61e7c40e86cb11ba199404b85f700ca0d0417f93ef295a1ad46af93812a3a1874adf95990b0622f478682b882ef1fcc0bb41798fe625a40bbd693125105ce04b88fd0d0e3f7447740d78212025e0b9829b012e05cc06b87130f5e23ac90788ee82e705e406b817700d2019c41f81c9020e05cc38b876f28d505e610d82e700ce01ac14240d782ee035c04b806700d621d443f817904360a16142864b09a105e606b809710fe05dc171887482ef0de40bb817906c6025c164838f021a51b42da88d6871f247c05388eb0b0a1ef495f437982ee05e41b180d700d201b4445888525721f1c3ad879f10f60b2635880d282ef01a403681770e1e43dc3a8837902f21ac41b1866301ae1e7c46b83431e8e34547c386ab1d3e3164a1f86a882ef0d8c06b806900ce0a6c0bb888b11f2247a14dc0d7012e01a4033829b10fd05de06b806900ce0e3c0bb82c90392215a1c7c8850b7a20ea1bcd2b909f6130c48e436392ce05e433180d7212a1ac41b182a906863e1c98482ff0d56057415c826d0d5229fc2e78f1e86c70de44b3809706c6231c46692bf021a1c4c3d7859486c710e40bc86b10cc60d0c1b1437992ce05e433180d710f61ac41a1843906c724541aacf870a021aaa14dc8f911d505e64ba8179012e240406b88990d0e204438b92bf212a258a0bcc951125e035c44c806900ce23e4034806d0e1e43dc1b140d781ae01b4034829b0e7243dc0bc836312a10a6e06b829b1182025c978890085370a6c84a80d712a20d543e187ef12ea035c0b4821f05364af44b586650c3213821aac0d700d201b41b1429b81ae258c0bc89510d1242140349187128505e606b89672aea238a06bc09702f2035a0c3c66106724ffc07f84cc829f042c05340d781ae053ca8d41858d12204206bd449030e06140a7806900d60a6c74083551d82035c90a83c486ab01ac0348ee900d201ac1788ee706b60b9444f429b8d62396a0c3c18506aa51220c2c14f0d6201a4036806b030a396c7754185829e0a6c3588663030a061c1bc429b8d6201b4033806b1cb635d214bc6191c51053ea24814f05360a5c034806700d60e3c0e08d3f1a6e4e5460b438f8536053c14b95bb0cc634fc888931918ba00b4330853d00ce01b40358d75017e12442468c390b0213fa0a7cb1d0536053c1c88429071e53aa0a7c297053634fc0a795da8b03364c1248d6e85370d2c33186b10b010a5e1a586630d62160414b806900d60a6c2df8c1111ad16fe034806d0d12421495c429b80d201ac60888cc852f1ac42df80910cc601a4036806b053654e47758c5b052e17141e384ff0232245c96d895e8b8b198c2df86b1053601a4036806b0b8a252c456896885370d2c2fa829b06751716048806900da01aca9c8c5b104e3f8c87b892b2572253a2dfc6b1030e0d2c331837988721a8a0bcc37902f1162e84a953886f30d2c2c54179812e162c1a28379068a05e2268c06700d63a9a1bcc37902164b042da909511ad0de6033806b109220fc421879f0eae066446d417980d201ac45396191199025e04b817906f2215c2e28885020e16d42df437986f213442e2883a89a30de408585b509a217161a4858b887258521bcc2c90e2643bc3d7810d20250b26034806711f105e6164889912ea24bc34381788593025c034806d212a254416488e30f3e1d643e28363a57224ba164c097059200841a480650eca0bfc52c82091e1a0d8a04bc09706f2162c4378379012e162c4a8892f0b7b042c960458b8b1616f42c287c70eb61e7c2dfcced119916f6036806925721f1c3ad87c30f361f043d792c10d72198c033956b021a)) (q (ReplayFast.packedGroup 6 0xe440da805304824d041ba8397959e2314566437584360dd20dac1b515a10e4610a839115a22c445ab82e71ada2ffa1c8c21506eb17dc5878b24858f2a8c0768b8d00ae086c5c0410181da040402b8b8d058e2bac17e8375148222345b7437591222dfc9cc8052858f22440f6c66503d90406080866503da357c30e82c70bee0dd43218a8686eb4e0488786b506ea378c85791bb06e61a7c9cf86650bfa06921bac5bb0ce6205c3a39157042a014c13e940314710b1e33281ff95a206d40f6d51b10cd04060808ad117f61f6412e93ef036b2c445bd8bfe82030c3456585f72d26190a076c1b506ea07b408080ed0d62241c1c885b303fe2f6446c944104362c341318aca83ff1ac448384170c02082c0ff82c705510e461c88417052a2f5a1c8cbf72be62fba076c6b101da5144ad495f10bbe280c50282e90bd503b6358866309c627ac50089f702020ba450186010722082c0ff8015268e210407683ed13c2261c41780b92a8a48921c8ca012682281c4f0868701d90dd60da8375036a27041c88375168d0e4614a81ec86eb4efc19185ff04b50b1e358890728822f5a0dac6b1036a2dbc4e98907170e224402381b516de274c3588907170e0154a20819315d5096e35886ab22524cac2b041b591221ac45938d051abe0c8c0da424185ca0ba454b41f984b6455c0fc82c706ae0dd4120438f8936557c6a7876e86f3042c40043638c8e192c110897286a7073cacd4351ab5a045a196c4e91c410a6e2fb8f4e8517088460442858c064804303427da402014a12ac6b526da20d406042199f1a0f847c4421782c62cfa0f6c217167607b405389eb05d24e2c46a4217a63605920f6ceb70c0205920bcc1d1014d05965e0816502c62bea0b2cbc1044217bc0b2935b178905965e08ced02022cea0b1c68b2101052e9c08de3068248420a3c483278104767728d5f2702443c35d834127de0bfca8e8017071246f206bc16302c2006c2aa4099813226444fa8a190d0e035a04cc11d14320114a8d8ea3002a025c4e583490132102c4fa8a110d0e11ec60887b30f8a04ec0a3851f029628242798165038a34420b2c04514320474a8d80151d46284460880990d0e102c04b89cb069204ec0a3851f0296282427994728297144428784cb2b85051e0228a19023a268c50880990d0e279c0b285191cae4c3410b411d812e272c04c811d0172059435a86e4824f0bbc9b4937d0ffe095431c411d823a024428f809908164a3c7c981c50296124c0228a1114321a1c6d3411d942a279c4fa8a190d0e202c3d781fd13fd026608e825d013227d450c8687024e46bc4c84127943209747f18a150172286412e80451422279cb548127001605e430981470ff217bc2fc879d142a27743f686191a1905e604b96931395051e30994150dd9049e2bd861f0bd23ce208ec11d0432011450880971396026408e821514320d1c3438619056601dc09380b913ce46e4962412793ea286434389911e9e22347f0936305f604ec86c844a823b025c4e582ef27de112a04cc9a30436136c50c86872a363d3ca3f4045828e01140b8909502ca05e44d181271e9e045c04c811d015602b404d80d9084e00747098de904e609f4704417980ca4254504804513ce05c44c881471432025c4e589f51e9e07b450a8079089605e487787af0616591417d8393295a4fbc81c93571edd07b64fa8171008a279c4c88a1904421bf20b8c045012e272c35d851d03ce05c40f686e51cae268c10bc09713960d2450c86872b5a1a3409d81570eb60cc400a41ed82e201144f381471432025c4e58a0902ca27d40f6821700164f2c81c841d13460e6424b82e504363d949438f80842f079c28e834927a61fd43fc87af0f8a343a0f6ca0913ea01140b280971396079c28e834913ce28641c981ed24da148cac6925e83db0e4c20e90e12b5e56b4ac9879482e305c40818a15012e272c0f3851d008a279c50c89f5073e07b403b966f02764254504964521f255520f6c171008a50a49fc8a1513ce27d41cf8103028e07b472b9285044235720f6c9e71412059421d964482e3286450a80971396079c28e8349008a279c94c819b00ee04ec4fa9095141205941cf92f52aa901160328147012e272c50c817103da268c1428a15042e546c0224285812e272c0b883490d7628f210bc0971396051c0b881ed134628649ba951b061e00543a5819920f658ea0f6c1e70692146c35d88470c3641d40488ed7260e0bac94184211cbd05c628d8147012e272c35d8f4f03da112c1a08e63142a085c684811702e1085e50c81ed0896025c4e583411cc626443439375213627d20f6cf4f26c505c61108c30828f025c4e581ed050a040c0a38f4f01224a620a3c21502e21fa43a78147050a3d3c0b887df21ee279c142810303da025c4e58a190a3a079c2e094530276085a142ca19042a1a1ca3f417182e2285450c821513ce35544fa41ed82e208ba022c045002905c60b890ef14321a1c4054171842a051c14281710cca085404b89cb0682398c0f685a306120bec9f794f1265200848c7812712d907b604b81ed13950a160b88665012e272c30c81eda1ce3d3a0b8c21524ca05c40bcc09713960d1c33286bb0c32468c50487c11cc605944fa84bd2ab905c63e08665042a286404b89cb134605c422583411cc6279c0bc90e703ce) (q (ReplayFast.packedGroup 6 0x3545a080f900d22d1207cca9301aa2d0417285fb0b0619948728b4328b62b841b781f681ab0b7c07c8b450cce03e45a280d50af62d0a07cc227167e16cc2f4824b1526098c570868b0762029c17780f926fa12640e5821505b2211c59843b1882e09f2125d599043607a43ff88590e761d1c93e962504ba1d9457040d58bee035468993dd0212205c3a3824b22ae2b841a189411685089e2bb8227168a199c2f842df8c3e2d0a113d59f0b6611141138263152509f64de80611645089e1138ae0842f029c59c86b103963a3c570821725022a4c97086e516624ad459d41cb8a7e1ac40538a2f137a045c42c81ef039630bcab093b484571aac75d92668427340453f4069830e0b7c15e866d064a084a033c6650b060bfc330806725aa01a2109c66d08f5061e2c1822b05be5afc33282ff042637241a1861904fa115468b8186842708a4109418781720d0c30c866505fe19847c380d3030e03fc83586930ace420c22e42df85be0ec422a80b90c2e160c08488170f5a22e410a85af0726086c5428a828763042440b87470762014c10a954e8763042440b83b126d20f0a1e5c51b02290f0e57c86692d562c021d8c6170b060f0c10a85af07620e4c13e8b850212205c3d685f72606160c33284cf21c612e44448b968787042440b874722ae0c2418786452d56458a1d1c109102e1d1c10a91570cda0c24225864524a20854184864b22ae3f7457c427d8b06114413e422b8456474c029437f8bee086c592863f0c9645021b7c2ff251a53c43e98695068a3c543558c59287d0ce60b094d301ad06b633285ac824b0ce409281ac867318641a3931501ed06b632e856a824b18641a393150cba09ac35a86590cbe0f1c8c4938105fe0c0c9238313269a014c04c9617055a14a45c585371b9901e618a901880cb019403c40e580ca3caa04dc06523d9013603286c08013160c2fe80090242013404d85a90d3e0dbc07293cf12c903962c185fd013616a434f800902420dbc0268a7501ca1a4434085f7268209148898f07279e08b47f380491af604947f583a3106a1092092c43313322edc5bd8af681cb160c2fe809b0b521a7c53a95dc81370e9c0048121075e291433285830bfa026c1e5804d0b4e485c8e6409b801204842fe86650b0617dc1f78685009a0e9c1d78a452aa2049402f8318809b00242fb81210b06199421f93cb0c1a0e9c5228b97009a0fbc0928921048a0c62026c065001204849e5905f074e19942c1860d172e291434f85fd1cf210fc2fb9341079624846e480ff2c260f0c19c804d156a2b6c51291d515a201e4546404d9e9e086c6f240098bfa4d042c1866501ca06b41e585d9009a10fc9e5905f0c1a39e41d387d30012248452296130786388c04d963323a901362fe81ad01ca01341fd85830bb229d42d491cf0d3e43947f8818106de3c1a026c5fd035a40941e58471080e013420141ad8bfa11c42e98583035a0fbc53a8965271e0bc20d6c5fd2069049607d96131d320262072c47109a218742c1827d0bfa0f2c8129035009a100c2498c3a809b17f41fc85a720620134815848b24590136068846d0bfa0f6c2d993e506fe1dfc3c191330f1a1b6c86480e505fe110c77e80711fbe40440268ef281cb17f42c186652aa20394490856700de13c46c784151a6201f41f540e581ca03ec07f96131d363bcc71181ad02660492268c4710c3a174c0008675103a1b2c88b44718b0617f49a083db0b1e40dc2eb8de7079e0f34268903108e240d41f78a7520361f4c212803d1c22368c81544d187e640d223dd4b9012a0bfcaa88e950fa601a219ac5350669049e24c812688b74204110954c88af1b2c6ab444185ca4bf221fc6810d2240ca1f6c1c128910f0633e8dee84f33b44abf8278872305941c8416b82ca05ac1c8c09700c2280a0b5c04707221ac404b83db2042096c21c89c110c227dc50283c10bf210fc1788d770832098c4c38dcb02d619f408b83ed1c7d05ae4c38f311df205ac08b8e3a887f025c2fc82e90877271c800443980c2025a1c8c439012e0f6c1c844399a0a10a6191825a82cb163c0b28097073a17b41ed8d0723a10f16acf85e487234efc19193811abe18142e48560858f2f745888bc528820262080cbc1295629aa04bc09702020e4422a80b9058e18642fb8675102e1d1c1e2864508820c2410a905e878b5aac53794ab17850e461c88100872f02ac05681de87230c3451442df8bee3cfa163cb6f20ee4c420dacb0f1099046616f94ac8203025c0768101023206d458842678fa21ffc2a381c50c720b640f041f985fe3c320dac11d0d6a034a08cc0ed05fa548485f8bc502160262080c0ed171a025c5ff810117f604645ab85ef05d235f4952861f0fd21dc4397874f28d645740d481f8823303b45c6826702032ffc080800b023209740da8e65162106d6080800b17fe046412e95210d1a1d3c30f86190cca0bbc9b482150ffe0b1c05c81b5175d0b1e5389661178906d61a584e1055a4b8c5fa41018c3254844a985fd20be4eec8da8bc5042a426c1778a7127222c4204bc0ed020206d45ab9521012e2f14085896e836b040416381b5048217dc10d8643087e187439e828704ba3c52163c10115460b1c56585f704820e449a0839687232abc22b85bb1592344c1bac6b31d410b1e08080ed0af106d607682c7012a) (ReplayFast.packedGroup 6 0x19b406086a905ae57ea0efcee50d664254b31883703ba077a0f1c51d276106d608086b3212a042440b87ad0f7e06d435583451f0e148c09d81e30d661aa430e8109103a1b2c2fb959883c7078c04b8ab9158655cc9058aaf147a2b2a0f1cab709ed0406359800503c61aa430e8109103a1b2c40b85f7212a040406a81d52af62ae2080c1010d661aac2918069021220543db88170bee425498181d5012e2974a3b8a6c8203042440b909503e220a4344810083e3078c2fb81090d6642547508005102e20743658829097e1a2404b839d0c6e562c06a41ed88a22932051cd391b0e028c4c041e383ba06d684a81b483bb001433681f0830f0784036c11d00d903ae35a938107421aa2049c2ff121d01b69c0803f09d23e8c1a08d5f05820bfca568a590576378c1d08501071617242e98b19059a13945b3405d8782097a01fc429270200fc9df85c91abd00fe1918560800b00fc002805d068e1ad46af818701d500fe002805d007e0b342a89380807f001401f86b500d21bba02ec03f036a07b400240178d5612443544005800a0d2401f86b5221e4e046af80172736079c010811d1dca3c245b980931a4d005e0028349047a005c01480190a824ec200bc23d000a4e0402e81dd1abe078c00b910f007e19b45b490b927a2180c11b84b300da2a7c6a8840921be4ea202ec23d000a357c9c0910f069200fc35a938700ba3c245cd81c1200608dc744917305f208aa11ec109103e1f5c40b87472702148c0028d5f221e0d2401f86b51a4e546c06b823d00ba3c24049c51f069246ec0498905010e4604194423d838a151206bcad30479001600285f7007e4b22002c03f06820954002936d270238bc0e08338800b09541a08005007e38bc693827501ae0584392802d04e602d4356427584aa38bc1a086b51c31095635a803f04aa04640694255868200fc35a8f471e3d00160028d5e80db2a7ca0685b7275100160368005214a4e02002c06d000a515c448866d27023ccc2ab84ec80db001403683470d6a03ae784910f0c5503a6a6c84c481672fe4414406da8ae17dc9c080b301d203ac0369179045e3cec26f8f8e846b0e1c99f40eb8166515c33680eb003e399c44840eb9122515c887800507a619b4059906081d302cc01f80af1bc502ce002945701d200a400c823526c202ca074c0051abe443c41680051dca357ca2b88911a4e08bc70083a515e61282002c66d0d6a03ac13e8255000a1a7c084881d0d9603ac13e8d5f0c3a17dc014801900de01d411a8a4d27f642ca002c6b5007e09f42278dcb04ea4e042fb9457050a01bc052936106e603a48fe8004850b03ac13e866d0d6a09560918d2704aa13ac80a427d81d620dc9b683471dca0e240608029003215049d290a126f5046641b936d27025b041c493c880a7014c5b940eba8ae00fc33686b506b24e046af852304fa04646e582851ace0c8469180ea850b1ad401f9457023209f49c0936d06b20a1208cd381057a3e8408c8b18850b148c3368dcb1f9e03ae27685f720763ae477d961d1fca03ac1548015058612dc8c8427da702443c01f90d484ab4db425080538a6e4e0201fc03f04fa4b0a01fc349050a4e0429d853904fa014c84a866d0d6a00fc5b9815503c6030412a86a905ae180c4988e57046e12cc8248a9f199a291402893a882ab1ad402e403f8d6a00fc771803f00a608bc1a48285270214ec29c866d0d6a030412a86a905ae23b201fc349050a2e2c1a480531a4e00fc28c809301b243a40d081552c2d0a1628c93b084fb36141a090950cda1ad435485f727de0bfc3ee8a59057609bc2d580812525014e35a805304fa1b94a8d83a284fb425433684e911662132029d0950cda17dc0298b7f0c2e045c13e83ab09de0a14a4f8e4b0f22199c67b428584fa1664029866d00d20a1213ec66500a6145c35a86170cda4254b2785af0b0e160c13e86a906da587c6f68f4a84fb4254274424b9c720fa471f42278cd623ca10ed1ad0d55015602a800b0212205cab78be880ab089c02a821505de03e45834055844e092c5f28619177a0b4c1868a6305be08745a6827d174e092c5f285df0c02015424b82e92c06329c1578cc2861b09f45d38bbd04962f94086830d0c0201541cc9144861b089c1258be50c3216c41c9817e85bf2ef4113824b17ca186416f82d38b620e4c16989fc85bf089c1a5821d169a09f45d3824b17ca186433285df0c0219e402a944705d22f6c344960284fb092c5f282270172298c5de827d29561ac4005427d84962f9411380b914c62ef408694ab001609f428b8bdb1ea6098c583427d84962f9411380b914c62ef408686651a124d8c583424b977a27f408582a2844f089c5f28ac5043a2d34a80800b078a089c2f78be4844f2b141258ac5043a2d3417189fd05e209f45f081d12abe1db43b786cb0fae089c02a959d129a22846318493174e07bca04921527e6242c4ad427d93fa105c030805484970dfc00542278bf2419210ec42900162ef410e8be506fe2b1449e81092956205c53187470172014c10a915703f22c1a10ec00b0212205c3f085f704424e745f440f986861f7206ac217168a03e406a8b41043a061c59f421d842e0c345a2421781aa2d0413e95f3042d03e611380f9167e2a4c06a8b4105ca17bc10e89110bfe09f2113c0f9167e2a4ca808b4481f3))))) (q (q (q (ReplayFast.packedGroup 6 0x198c1928c65026e056c8d88cd083ab1764b3e409f8cca198c04f41758cca195433191bb23960bcc0ba80072cf906d6332936f16e608ba0d7c6650336311463081332d1630b20cdc665026e04d4613837d188d056e0ad8c4c832702648c18108832304d46164185a2e6042c28a417f8cc6315c14d8c2682ef196418c416d82da01fa0bac6650cc63bfa0adc13518c90516331967c82232b5c6184107862a311202bc057083a041c0a2811116ea042c84a819317123d4c576411180ae044435b868111210516088832300ae107435b8107028a2cac448819315da1734521851d246e4a0455241459122044402b80f7a12a011a02bc89100ae041c07b8b7517121074ab587b3030903de1b5811080af044444886b100ae139c0ed40579122044435880570dca041c5c78b7501ee098c5218b2b15da04340e782e923e1015e4488111020e015c6828ced0289015e273811111221ac4083805728a2076c2ef8b2b2b962a920a2caa525022bb2092c23509a5041e02b81250bd205140838a8f02b622a2083c125028a044444886b10b66098c56e8107165242543108097145a0e0c5914107824a051408885b304c62b7420e82fd02ea2c849708a2d020e37aa0bac125028a2b7402b812702b7187c596414582220ba42f480572b91049608885b3085103de358820d01ed04762f78f128223051402b811102b62dac0928a47023a2cbc02b866502ee0d2c30c880f10221b2c3eb817f15e210ac2708b9313aa05d20bfc125148e015c08e8b2f101e1b2c3f781770c320d2c332815b16d62e7c0bf8db527a6002c2c1819109c22e4a0c8d3d5089a0e4c2ef8a7482ff0494aba8a4682ef04741ae8aa90436049452380570d1a0bbc83c874f15e209740bb830882b70494523811d165e244c02b815b15e21a343b88743112202e4554835d22fe07140bf8103063905fe1a2851f0342066ca29807702a6236c146825d042a5a34577415b824a291c44880b9035d0496448815b024a2aa430c9439072605fc5bc407b8d661aac772807a824b015c10d812482b7015c10a8125a1362de208ec11d148e2de4086805726c6203c5788199024a2aa49f7825d24f9049608e8a4700ae1a343a7812515e259845bc4125823a0d1c44886b5059a199417f94ad1abe4e041aa87a918b2078a08ec891024a2bc408e8b932a3602e44ea815b03221efc35a86ab0d52148c30e826682b70494578951b02b64e020c8cb8d1b6a557425e8b78824b04745c9834900ae06bc5cf81910cca02e430c8b6b024e0bbc30f82150016049481c86b50b06511c8708566835f4a04554419185fa21546d58f0e823b2e7c08e8af10a3a22441668b7b155105762bd822682b70bfc1a3891324220574297815a82bb05740ab8e9c82bb291c0ae810d16f1057602b868d0e9e0c3c10a8b1882b70d0c19b838917750406ad283e3049502ce08b8f7507363792047c08f212a2f04344803317a202cc55e81011122138c75b86830bbe085c0ad93ed0639056e172868902b504060598abd05ca08bca11808f212a2f04344803317a217e4080851d02ba085c17889111ec219f40eb415d820200cc5e88927027904062fc80b3045e508c047909500662f4408080d50d06045c9f68de50cfa37c2080c5f9157a0b94117942306b2040417889110cfa3d82059c08f212a00cc5e886b10cc6249c07b89ef042e0ba40ae88910bf2064428d92e10c362454059419197821a24b018ba082bb00cc5e8892701ee085c174808f13de42545e0868909c63adcaf985df04c62bfc2e68a5502b714740eb410197821a24b0181d70a362e82047c9ef014e00cc5e8808f042e0ba4080955e811f00cc5e88927277e03dc6af808f0bbe06bc55e41018ed255bc5e740b395fe173452a408f99da22aa034c5ef00d20884aa6895c80d31d2c3a787e50d1a191c1108592806706d408488170e8e023c034803305fe0644002866d0d2a0c94aee408f836a042440b803301f21d1c034c08f105100ce03481b5006622442fb8109102e207c3eb80b3020255bc53d4101800a040416e94ab28960352059c03311220404084881f0fae207436588170bee0772019c1b503da06d40028109102e1d1c426808f006615fa047c68b0c961a1c8b1830a806706d408488170f7e0bfcb629419224e09b401981d5011e07c435586930456056c059408f836a042440b87bf0066075417f912704da5064b62861b0d5e1aa47d08c590d1e1a4c24f858908c6023c5bb80b280670bfc893826f04da506409d96c507b6102c01986af0a46141c27c809680670d0c30d848b03be127c85c808928aa390c0ae87610065077e950815b0d1e129a0eac2ff224e09b4a0c96c5036a042440b83db03be07c435586930456056c0ea80968457186c24f9229217107c617f912704da5064b62861b1f42316424f90b90112118c199869903c74a4c0a441df85fe449c13694192d8a186c08488170fc217dc0da86af0d523e8462c868f0d26127c68c866083bb4f6c053849b0a8506d608488170f5a06d4aba884d0d121924343954729ba281a0dac109102e20a44558379219d040608081b50696078c0ef81dd0d2e19641a5851d1dca1acc91b86a9002e3c7c8f482d5105a51f409741dd836a0404359834b03c6077c28e8ee5246e43b400b81b502020d2c0f190951dca07741cb86b3000a) (ReplayFast.packedGroup 6 0x204014803901ca027a08fc0390cca198c1ed86092d4d0396332822f01ca172401d40e580ae199411786550baa0ff408f863119f1027e3318665028202041178029004216cc01c81450b92182404f83db01ca33720a2d6a70806015a0a0c029004200e42e585d319d618c467e40818052008401c808119ba338c2e4863119c902060148021007205042e496a700ae100c040803a828309ec01485b30072199432a86630baa18241ed814101ca051466d84d70efe1b6c9458253184a142464141458c6200a2072c0012d4233bc66982bf01ca330418a8ccf0366314a0a0c081013e047e1298c7a813f18c41298c82805300842d98039000232dc65885cb0b9203446568cbb07c200a460d8ca5062a32a462582cb03660394419809f195500a60008cb7196200a463883e100ae1a64332869b0cc61a5c03b82b5012a2b5c11b8467020f0ff465940298002199433180811ae614241178cab006a306c13d850a8043000412c803919620fa402b85df0c5a32ec2e98407004200a204fcd35195d0086331866500023034083832509d217dc01093730846027a083c66303b902060288d728073047c04086650cc636ac01c868f0d5500e61f980810bbe199432a866300721754b3e403987e6041c04081210072000433286590d361a3c331869705ae23fc1b98095056a0ab406d8209028e5282083c0810bbe199432a866303a90206040811f07fe041a040c0390002199433186090101047e01c8c7d0002094c659410780720004040ccb70077094c63f4039820e02042ef80390cca19540a0815b0076047c2ec968b0309047e0a28080807702040a0803b0bbe047c202415b8242177c00086650caa1a3c331967d0536533c2ec8485048e0c947718525018105163328144823f047c33185f7013204cc09a815b0cc630b42b284e882b7199432c968b06410506040803b00020fcc12c8cb2810300ec04083f507e633d2040c03b07b600e434c869b0d1e1a5c0a0840502b62d840408c57062a05d20bbd165045d05d600080cf819e32da0adc001196e1994b4580cf849e3272040c001196e033c67181332c521b3c23c8cfb0aa602020a0c03b07b600e400086650d361a3c33183ff26de3a2430185b30282047c192917302b60dcc32c8fd111fd056e66f8c3f02663bd46784141807200ec1ff8c5500020c5464b824f196500ee02b969b00761994240812d953e4332083c0510002199434d8697045e2a7c94f83bb08a6152201cc6650cc600a4664860907fe3312014c00104b23292000c12d000200a4b4d942d020d00a6000812d21761a6434b80290072431a014c029000219941d98106825b0004b4d80010cc604b42758cf4825b000402b866307c613ac66f41078002015c33184eb19ae0f9c67a403b85020f8c1ca403998561172014d69b0003000400c8073005201bc7df9360800300e40008b8b01ba4682000c039028200ec0b480dd0cc645ec19281f323c2332c0838c1f2d3e351c126916d0001041e3318325198a14fc1ed83f707fe0ff42ab9023198209fc65e403b8cc60d9c0ba4039807605040ad81690bbe0f6c16c86590cc6041c192835902ee318463b81a9025a064c4ac823900720c840bf8c30825b318409681e282ef050401d866302b6041c192803302ee00ec332866315ae0c9411086650cc62f9c5e8944103f22c6a0bbc16907b619943318099016e08dc10d8e5d01223082083c6650cc6303c083809918ea08847ee89fa82b71a6434d969f2c7d041e0ad8176814300cc7a7403b822e05042ef83db05b2199433180a10472041c01d93ed0442064a01dc663013208e416c86990cca1a6c3478697185a1454668831506b2064c61382210076522498189ee820f045c34c869b0d1e1a5c0838c2d0a2a04d40c2c315184d041e0998137020e3192050c0a10cc6044601980988143045c331886d014213a46348137187d02860a086990d1e045c050857307ee15bc0f586650cc61a5c0e1919b02ee00b400d929f064a0614168849123c62dcc06c81f5046e3d3c08841858cca1954331901c8143050434c86650caa1a3c33183ff0ada36bc0e180a11cd905fe34c869b1d7a38aa0adcc650d321a6c347869702b604dc0df851501de0d420bbcc650d321a6c347869702b604dc8d885148103198c040417583ce356a0a0c0330cb205d405d80bd22f605041b391eb063504b663086990d3604dc0cd8c31037e04b41a8414182ea05dc8bd869b0d1e0dc433180990cb205041908257035d0506331866526e6026408586990d36195c18a81bf038604b452c95ad0a1a39d408b809f1852050416341778cc6026434c869b0d1e1a5c635813518ae06fc09695ad022e3d3c5b041758cc606d4332817515ae05dc060910f05ed05d63318099036a1a64332869b0d1e1a5c0ba817705ee05fc1b38cc918ea4dcc744818482ff05d40bf81778cc60b3c175832502ed05fe3318099036a1a64332869b0182075c8b48e8922e658fc097817f1e9e06420ebc6990cca1a3c3318c7f18fa59f427483cf1fea533a0bac175036b198c33280ab015202b406e80d903ae0bb40da81df01322b5c63081e3833604dc8d88c3083bf1a643328697046e0edc0ef80b70bee1a6434d868f0d2e31ac09b813516c2233c62b41df8bee31fa0ebc0dd0152198c1928cc903ae07762fb809883af)) (q (ReplayFast.packedGroup 6 0x425429b8334845709fca288085055602ac054828304c64254115428385060a1660b85c30b9200941904283a12a0c0418b941a84ff09fc140c5571c3909fe042939301c509d64c7898b13060ef44c04141822e22046d7898f1316260c9068980810b021434e86a1055a3ef4772814104ea08ee29a94488283021434e86a10a360ab40a0823b015609f684a935714b208aa13ad5c7018109ce2a78e1c84771adcaf9883703b60ecc11d8267abe6015ca2887330483171c60b4141810a1534a24408990ba0ada042c2411f7a1adc04282670c3602249c98ee5028215bc29a80c104e62bcc35442738cfa513412d42679f7a090404284e30d6e099c77282730ade14d413a804b0766554c30c83c72c924cac33e943084eb015c02e90212cc6015c02e82750d5109e633e85cb286109d631585c71ace04fa139c03f1ea9099e271855301b64eac258408589c61adc20c808525c20ecc12f85532891097e27186b7289a015c30293b904bd092e1888f4a811f023c78d89f084833ef470e85370a6a092c1208c1684ab0d0c7a3424b9216030406d911884830b5c7a5405580aa2d2c1b1805521022d2a02acb4f0d0e095459980d504822d2424c82670bbe17a402a858304e5090606a82551666092c5a786870b1642541208417000a28c402b840f0c4217e41cc8a9505e24bac10d8ff7200a16947b44273ab8a0c7a133c24b0d0e567c9be425584ce28c45a7868704a9099e5a780b92a362a545bd8ae284ab0354120c10d0481092e0198b50848f57cc02a424185462d2c8a2936307262b8c84d831d217e085454a864520724b1c1318b50847b425400242358d0e4bba000c001046908e6000950a81270004049407b800201ea115c00104f1082600091a88407000426441ff800215620fcc0010571004e0008012834b00040d241f5800250fa0f9c0011bb507c6000940083db000487641eb800249620ecc00103b107a6000934c83c700042b341df80024ada0eec00109c1075e000908c83ab00048734025800200920e5c0011a2d070e0008838837f000416241b78002367a0dac0011a1106c600093f080bf000402f41af8002339a0cdc0012525064e000937e832300045cb418f800222d20c2c001240d05fe000967282ef000444341758002063a0b5c00124990596000961282b700042534147800256ca0a2c0011229050600082a6827b0004868413380024f9a094c001246104960008386823f000485e411b80021a8a084c0010cc1041e1888e7a81db000417f951b012255d409240e58c961a1c56d8b630ed60c2a069c5170009027e00090e703ce01aa04bc0010d76221a040d40f00ad00ee6f78056800b001401d80811a3a00ec0408005012e252409e4097807602041918005012e0d2435c8391147a33b4585803b01024efc2ef86b9012e317c02b40818102025c02b80611381025e1ed80968103059404080d3013e00ec1ac80ed01ca2b24120838f1339039601d80ed07b600141b580b91dee03945f880a717561e245eb40e5807603b41ed800506d61ac405c84ad1dee139c67483a50bbe317a069c09f0076001456592e10d6203b45d680d317b23e7ca08808e819f0bfc022409f812e020403080970bf2086c1738005140241943ff873b0e8e0a1cb12825d0eca0052040c16b0075011610d82e316c900ee01995ea8073125c02b4005887200cc002816b0089001601d8039000a02045198ae500662d5c0e5810d10822d1a040c03b010200ec04b82e9071e261a040c09709360ba4695403b800a2d4c01c82a914d2173450040398002025c01c82ff00762fd45348c17289218742fc8081019e2b22040c21b050607a201dc0390102027c01d81cf01ca55bc5ff40e58002025c24d82ff000a305ca2485230a8e1f6c3b883610482033ea0c91270292098c2e782b8813f025c3ff849b05d217e431e4081812e00145ab8b53182e126c30e85f901021ffc31d82c904810206002809e8073001408488170072020404fd56f16a900e60848039102d020604b8109103e1f5c40b849b2ade152c0e78a6e807755bc5374039aade2fca014c0010361001601f800500522c4417e902714e222345e24029800200a41a382ff295a4c7435a93811abe47a462c8092805300040ff4021a29e029a00ec48f246900060408029004200e401d809f0d2e000434d8665045e459400e82b1153e3a242d986632d4209641278c95193a321430480cf06fa30cc0998c9718920ff41fb919b191e32446468c9b08da135c0db917c819f0f6c64e85b3019e323cb0286cf0efa135c64885c70c62327a067c6651ebe34d46a88c91192602448e1811b0f0e033c619409f810200043328021005200e43318cb11942321c1288cb70c12027c0838caa819f1b5cb14409f8b66000404f8cad09ae04a43c2409f8002033a040c021007200043328663010208bc101918f04f64a7c01a8051013e32c46438c1b19560944945843507ca32dc6bf8057195a033e1fb8cb2813f0204101929f00a200d4332822f04f6463c01480210072198c12c824f192a30646478c9d251610d43048d7f192218c42e383f719f10206010803b8076094c1278c6e80770004638824d190d00a601080010cca198c301967d019d008600086650cc60084301967d26ae32dc01d80010cca1a6c34b820102ed00860108141023e) (q (ReplayFast.packedGroup 6 0x3c00d8e1d09c600649228031003e00ac116813f265e305a015c01b1c3a138c922801f0062492400780190cfa17ec2e582312861003e0098e1d003a006c271805700ba003c0159244801f121c70e85370a6a030406c80130036155c00e84e300ae006402e9249248a00c4017801f2852011c0cb800f011208b41bb400f803638742718013003a015c02e92452852492400780190cfa17ec70d822f0a4e02ca009c019001e004c9a780ab00d5004e009800f0036138cb3290e11c3a155c023819680d7006c00784e307661adc07b8f1e8027006c70e84e3001e155c00e80190d6e004c05593cd0766038c1788d051e3d004e00d84e3001e419c70e85350a6e030400d8e1d001e138c00c90e1212a14dc0b0827f002601ac9b6842880d753941a64013890e003c00c801b1c3a138c87083b30e8215342ab801d00ae42540c293510b42167487281e3020e01e2007c01b1c3a155c00e84e30032425435b800f0156121c009806b0e82111c04290b30d3e4d44b31805712c201e2042c06b1c3a4254230406b8026003c00d801d09c638742a685570a6a015c84a86b7010a01ac22e40858156015c34f8f471b9601ac08b8057255e007c866805c8027003c055801b003a138c78c8013010a185c12f40858026006c00e84e300ae370c035d0bb00b9004e00d8e1d001e02ac00e84e31e32153400c86b7013e01ac02580130772464ca2686a90c3a0b5c2b0867d0dc1004e00780ab0d6e006c00e84e31e32387429b8019090e491ca2686a904b647a430e867d010a04bc07d8207002501ae00d8e1d0aae1534035801d212a106a007c01b003a138c78c8e1d0a9a155c29a8537212a03040078087011e01ac20d408f810e117c68d88c8801f006c00e84e31e32387429b85350182003c047801b0cfa387429a801d09c6015c00c822f016a49243f590bb08be036413c40b5845e045c7bb85272939023e007801b022e387400e84e300ae006411780890e8204049f685270be60862044c22f022e02249f685270be63e341f28f8280f3045c002868902021e444cd85e72b962162007c61700f2003c00c90950d6e069478f400f803638743a0801d09c642542fd85a50b3202140f5800e80f3185c00d8e1d003a138c02b8e292492017200ed3930037429ca2880791dca305c00e91b1025e0094189801b005e16642e1816b016a0eea00ec0190d060bc4a2480791dca00740ad812d0282146c2a793cd28a2038c047412d82b6305ca288683212a1f3409685c903d504b68538c171d8e04b20adcc17214e5144772801d0a3a050476381e5011f3d2c60b95c10b92023a0a0cc17214e01e400e86830032425435b85731d7e05049fb8f6d016e076c0118f4a82833d2c6d792d903e904b600e8f4a80f3514435b8079025a09049dc412d80f2006434182f1214e007435b95f104960e3203cc0190d060bc4772801d0d6e038403c80572be212ac2518f4b011f4cac12193e880f3429ca288f4b00f20c4414291e8808f42541f6968907a249bc0b0401da8a2006411785a5003a059c070401da8a20064341822f05e2105c02b85a522261adc0ed927b252a4acc9c290951c3a14dc858812f003a42d40db401d9b5e4fda00cc6b70032007402382730251011e60b801d0032011ca2890950d6e04b470e854f011e076c20b86190832166c2d281451b9606fc02b8d4d090a429c341862b015612c4232815b035a0c4c6d78db9252a0ba44be408f9c3a00742a785370a4604b402394510032177c84a80050d6e4dbc54f8e89025e023c30290b90952070c0b0814083870d2c7e1811b24120a64539408f80323a2454f9095011e42d40ec408f803a00640238e1d094a1adcaf885371d1204bc2a7812d212a00146d780a304ea47a413182fb002a0e0c047412d803a156c70e401d825a011c00c945102ce2a7c0e1801d29ed070e35b84dc82cf1adc0ed8417204104b602380e10032014402394510b4a08cc84a81f081c31ccc200805681470d2cb1f4047a726138c0239021106e48bc14b801909c6011c81088370259011e14080190d6e011c28e834b025258fa023c0190d6e011c094854d1c39011e00c909503e2138c02b80a300ba011c07040a3803242540f884e300ae028c02e80e187660144796851b0c364862051c1170032138c02b827b00ba16942cf90e51b6204043c885e7010a36740b3881b25463662042cee50049006684a8085003202b407080d90146146c30d84d90309028e0e184e3010a006406c80e101ba02b4054822b204248bc85d90cd24a60f1c0179429014614746f940a389c6015c84a8161047619f4051423ba12a001404493ed073617b47528d3b04e908ae0e184e300ae021400c80d901c20bb405486b700ba0eccaa990e12c2e0f1c20c8fc1025e003c08087910dc2187c4f9400f80ae19f47bb824d001d070e042801901b2038406e80ad0152029424386b7114644648aa86a10566070caf886a104f9070e0e19021245e099a0e1c05722321adc80a9095000a1a2439990e12cd25a240978d3d1b5e26044c1941113090066042848700321a0c17b4019810a006434e86a10a9a4c54a7b81c3017a33520e1c69d0d424c54243938122f6030200cc23b09c6015c243822b003200ac86681c3076a12c402e41c383860bda115c4870182014c8bd4085810a0aac1158e1d04ff) (ReplayFast.packedGroup 6 0x44020e0c22904924402075c619014a02c4806938105ed01b61a2861900da0e4c29181dd003a02e407594d7025903ae343840f263e4f54053406d81720d1407586b5030e01b4b5f80170d522dcc41681c1207103ae05c8287068a18640ee801d01d60a5c2078619091a120c11b800b2776067c822805720a103ae1a2861903ba02e400e868701d6045430f800b0b064eec53a819f0bbe41fa14bc3450c3207747d08eb084cb055ca0c42378c3e1a1c449826481d702e434380eb001617a4aff81150d6a061c3cc86a881d702e40a886190b0603ac2ef8293236a4e442d440eb8b0602e408381510a460d1434395ff022a1ad46af8237030e03ac3138307060a0b64758880703824bdc14b42b38d0e00720e0c1c127d64ca419d423183c20b3411e83cb00164e04291855102b6046443e801c823308f400d86bb149604b408c838301650786015800b01b2362a0eac23113ad0556840802a8233046461181e081b3036400780a081b3040c0f3929903aa03640aa428789120a1a0eac01b03ce1aec1a4837305e645640ea42b184360392113c22729c10abe81784f31de102ee35894492b823c7c05d8eb0855b0a948184053906e048c0298372854f0f6c24e406387b6018a02bc3df00ad0a961f0805685470f9402b42a187d2015a14dc3e300ad0186030805685330f9c02b42978936015a149c5f900ad0a2e2788520851313c4266428789e2109a142c4f12221001628680048507143c002427f8a22001213ec513000909e6281800484ef14ec002427589fa0012139c5050009055e0ab800484e3132c00242678a320012041c46b010501d62ff8494800f02ec003407380ea01ca035c31100d5097e358838c84ab003c49d424b823229da121c00f1d1d09061c083f0847702b41c440078162001a039c073077d08de19e8f0c8463163c45f422d90521da44708160845704540838a4b11ea5062113c5ed00ad087e81084e701c108661138126842f3c8c33e8f3082631a2473f8217026255aa108c2a915a60bba103d0cf277907fe1d2805683e707a40ff41f184a2377a0f5c11700d227cc4e48c01185e3a2a0e5c61b039500ce01995ce805700cc01541e5806614aa0f1c03304e1016e019805a801700cc00541d980663ab20e1c03323a906fe0199108836f00cc9bc41a5806639d20cfc03313a9066e0198872830b00cc794417180663c1a0b5c033043d059e01983c882c300cc50e415b80664f8a0a8c03312310536019889a829700cc5df414980662c220a2c03317c505060198ae6827b00cc5af412d80662e92095c0331569049e0198ba8822b00cc59b410780662ec2080c03314f103de0198a2481cb00cc56040c980662b5205ac033153902ce0198af6813f00cc546409980662c0a04bc03311c9023e0198a2a810f00cc56340858066299a03dc03314b501760859362803b00cc00e807b16c6021458f873f0066021c03d8b63059a021458f834100ba1ad417f835502950216019808480bb00cc84a807b16c61ad400e809700ba023c58f4097806601ec5b1801d00ba29dc58f408f84aa046478f4087806601a4015407b8066021c17f808f282e04ec00e8a8100f630140e78bd51a061c5c3b788e0811f00cc00e8a8100f630140e7835915b60d4c8f380e480f700cc84a8005010e2fb4261801d1502293c30e8e1d0a46548417f808915b601ec17380c90d3e2e8c015813b067e3a0c12e90988113293c77286b3212a0bfca0b8255029241ac0cd8f1e810f00cc58f8085803a2f548f3884117d901760199095000a1acc00e8a8107062f5200ec033003a2d8c0448b1f05fa3ca49de808505150076019805d180a021c5db8089163e3ca400e408780661ad40448b1f16fe05dc0158adb044a0bba02ec033011e025c5b18b7f00ba4254044808704221b1c0a683d0810f00cc84a809716c60d2404386b3011202a413b80d906e5025e042808e810f00cc04781e7010d023e0198089163e017456d802b044a455c877803301123ca4405405d8066425400286b301122c7c17e8f2912ee017420c802b289a2fb400584c32111021e5b18085810e00140448084810f00ccaba8b1f011e00cc58f8f29212a301405c8bb7102212643eb80870d5e1874093408780664254ab68c04810b00cc04b80b9176e0d2c58f8f29010a3014408849926c620a43e281030ffe007c04388110f3a0d2c09d819f0b8201dc0e292c509e6216a04bc033163e023e9408ada810b00cc84a86b30832001456d82e723ba4d8c41488270d1a040c3b490f70e8645fc04281c502760cac1448196811300ccaba9521000a0d147c3813b104e43dc0428c05010f461c5f64085806638746b58bec80f3185c1d4812a80d74a34820405d81520e5a02cc51f02a6055c72f404785c23932017c39900ad006e28e811503ce055402382ed05d614740f38349027a0a940ce805d25324a0c1508059012e3b2c11b801b02e200ac19485ef1a1600bc58a405da736054421088f70a0a255a023c34903ce1aec1b98047054a0752023c00f012e0d2428e81e70d7607cc11b83b32736067444b928302e236ac3048873025e3a92017c215046e0884015cbe701320a545e8401f8d3a1a4c87f842a803b049c30e8d5327e9006e35d851d0526051200cc13b04ba22b2009c61b0a3604f2007c01b09c6015c00e801300ba)))) (q (q (ReplayFast.packedGroup 6 0x4345835f00a7007c00d849900021a2c029405b80021a2c00d801f0932209c3a8832f00a75754000868b003614fc40887d7101e1b2c0e7835b01da05ca00fc01b00021a2c40887d72152007c00d849900020bf434588270ea2203c365879b217e040c029813b065e1abc30e863906b65752029c68b0506102c9628077261a065a01cc01d007200ac0cd82268073000400d853f033e007401c802f0d160bf485f810301aa203c365879b2baa22ec0e2807b003e014c072834b0c3217040d0842b027601dc1ad8c110c164b12029c68b101643bc8ab827b056100be34588270ea2202c3d7880f0f36024401795d5113a521c26a93d5087a438c9ae81ab018e148c087840b081a14b425c87cb04fa1b6c09d833100fd00e63458115052641fa019d3cb003a0574005401b803a00cc01c80530462006c0a881230231006e118801b01b208f400086b500b60e0c11d814d2899016e032807a80a7000417e80a702221ff40a240398066014c00e80390056047400040398d66000420c8039021a4d8a01cc23d0002007402d800b0b061864345880f27321e6c2d7905f072600e4adb405b847a103c00093d30fde3aaa029c00100660bbc10a80530bbe016c0158619293e06da02dc1630001014e00082ef0d1604f4019801d2102085475586cb020e1a2c015861905d20204aff905f04c500ce00083270066014c02d40678d3e555a029c00100a6078c9b14053847a1acc00e800104c21a2c75593691822589c34681990fde1da43a78ea120fa184c08a8413069e236c8bf8223292d00ce00e800100662dec0644033803a00cc000826101b208f4193915b0e961fbc527861d20fa01e2019c0d9047a0004095837522b6103c3a5874500ca1fbc87b80f70c1e0d2428e81e70c9a13d427d8523027601b200cc34904ce046a000c001003200cc09580530d12192c11e95110022041c3a38a4b0ed2238415e811480a700cc0958053057a04541a280ce80a700cc09581d900a6292c15e8095022a023c83c83530016097408382ff1c3a554462c94e480670af400880330436014c05a82b301ee1a343b882368067014c178806718e651fc0e182f118e6203c365819905fe025483c828d04ba01dc19b803301021a7c0754067812a014c03394b1001617a401980b501ee01f411e8a4f0d121874aff407d8192059c40440338bd201f404786890c9608f418480330201014e16c818702e1006600080b3013e0b9410d8019001617a4029808f8bd2073445440538d12192c11e8309055200ce22b874a803306140aa809f030a1a343a795110c9e0b94407821b03320a343f788110f8a00742c180190862126430782a90c3a07e411e4019830a027c10d82e500320e4c04f821b05ca2a24407868d03ca1104019808f03321dc408185df0282007c146917f0b5201dc0e2869f034100ce172880f0d965a4c31c4019830a0074408880f20f21e74365860b086d000600e8687000202cc00c814100660aa4408880f0f661b2c84082e9089a00ac04085e90c32002c04c93bb11d20522019c687047a103c413880f0f9e1b2c9e9800b0d664204174802b0102186482f8419042a023c84d80988033000404b86b5068e006402982308033007400080b300320aa424c83470d6a052401980990056069479b403382920aa43d8951504cd0066343809901d24bba000c26d000200743438019047a204440787d70d9608ac019810d045a058424c80ed0d5e1874174863884570d0c984825d283204ec0008687047a1a343a788110fae1ecc11590bf04ca4984327900b0c3a446c219842f0d5e3f8407640898c32196c1388d4b25cd0066000801d0d0e022400c840f021a08aa00cc3432832006498442638c3e002a044c001011107e635986a702b6556a00bc0171d61020e14d82ac808737446ea8dd700860dec04141a7834e0bfc1a186b104c6506498486ab0d5207e42c185cf1d1236fa0d3c1a704db0d0c6768011295a09b49c08d5f18b2024a136d3ef04da2e42137c61b01a60eda132c07b01aa15f4053423791960442114d3cb00150436096810d14950776724829b1c71073630f801c82a7405c02b901e80fb01f41788171183a33fa076d56d020103a6047810d013102368f091c8803f147413386890d1a1dc440786cb0d2603a400f80d5014e43fc8ae401f84ce1a2400f882721ee023492f801c81d314741338689104e43dc046801f01d2126405340e9a4ee10bca6b401f8a3a099c344868d0e9e203c365869d0022147c35086930166045408382ef042a03a400f819f0d52187443195ff005617a4075d05f001503a628f8011016607641774091805e535a046c6932ac101e60958b7b016501b6395851d03ce59bc97d895680b3444c03c4011aa3600061a280010eca09747c3815702760074075861d0d5e148c02c40018eca09bc136825d068a3e1c0a982ff2bde54bc036861b0122147c076808d0002004407441af80de415a02cc1cd267604b2008d6bf00da00ac00e8011264a1aba008c177035e400c02c8010835f037450640eb80da00ac5cc801c80db0d1430c80b904ca01b407581af05fe1aac3b286af2bde09740ee800b207242e482f812522164cb20eec61d255200720e0c2af205106be1a281af1c4a4c220d7c229068a099403680eb0382160c17f8f870d5e054c0d78a750b56) (q (ReplayFast.packedGroup 6 0x401c01f91c5059e063c12491df0062004a030c001000a19f47e3405d800e09340008601000a19f402e4035849e00d202ec37d1f1500d60008035000a09641298f8d0cfa3e2a02ac3d9017e092201ac0070002001416c825900aa016c7e48679291e18040bf8205006a428a02dc2012d16454430c859f035a05941a581811241015600280551f92100cb459151022e1864188834b2776463405f814680ab0004002867d0c025a2c7e3400780020a3c0034053807e2d6a01ec267001f0d2c0bb81a10236022c985400780020024291800f000e30f417a91c7014d0026a248000800f00fc724800904b23854003803d0a7e014c6eb805503a217bc4fd4053807e09648398e14807b17bc5ef85e9048e0002004c0090001001e01f8007007a160c17891c503ba48bc53a4007807e00f42c18e4902424d0417891c50c3239e46a5800702de057c14e932922ee382c0c88e2714e6075c044800b0aba0eb46e0403d807e392417886191a5e09446fe4039807e015201ac5a503be423c117401b849a095c7e4400985260a3c7244005800200fc0028cc300b600e409d80091ef200d42ef86010036088425d8fed001e429c1f6848714160ff48fb89fb25be56d413784c0806b40c400482571ef10026000803f0072016c01a95f30bfe0024818801b1d7a3a2413d8e9722e6387c12c8fed053e41cc8988d8c806b000401c805b08e63af474b8a9f1d12085401c813b00e2016c0028e050cbe0bfc522817f002a00d40248e1f0fee363406280e703664d4c03140399de2000401f800500b643948538053007209ec01e805d1e4a033403186d10db601847f6848723ee05b46c640618002016c87285ff29de094c99582011ef10176000803f00b643942ff800f242a41cc7f694ef04a64d247bc405ba05a00ee02684e68037014c002c05b000a0da401d90bb02a6585c411801b0b32059201dc03b1e4a00141b4902d031a01742ab847703820a0a02ec05b09ce40b2002c03b1e4a06ec75e812f01f640b40008303021200ec792805b09ce4b4c2ab855f000a070485d81530b323cb201dc05b026e45ac70f88cf007646c405e94292199016e01f805b1e4a04dc8b58e1f01de45cc8d88f7922f6094c7f6405b800200fc02d81bb025e40b4271921520e63fb402c8001005a017202dc03f00020da481684e3242a41cc9218fed00b601762ff824929dd016e000803f205a138c8398fed04b240c202cd0e50001014e01f93f71b9d01360078000808f35146e2403f807e000201cc00107fa0ffc4c440338002347c8b5867d026a3ad2017c7d504ae07c2015c0510471007e150801e8053015c82a401f85460a94821401b8106006c812401d82ca585a00dc2a1203d006606a817908d1004e1ec80e0802307fc2d280e0801703fc144400185660444ae9814b0222000400580130032029c00d801101722dfc04c80e501aa1a2cace401b8016006400080130c2e13a40508117037e0cb46ec81ef06ca1ad49c0811b037a005c06940198222042c11a801c802704440158295001613a408880a70026028408b81bf00f631046ec94fb2a6207ba009c00100220264345936305de209c0818215044a1d4407980e4801708f434480010a361acc088800b003212942b78535002605dca8d801b1472016416d401b80560a5440580e50e5a0262009c001047a1a24050801b00260794000851b0d6604cc125861703c1006e08b80a10016006411e86890222006c00f807b01aa0274072401f847a1a2417a401b8d66000428d84a50ade148c11e815b036a072c0b58f85013205040e4801b1bad006603081108017002c70e801903ce1acc000817709d6429478c8d771c6605c47f7401989d6028408b8e1d214a391c15282a1054638ec72582411c61002e08880190502002a00cc0010d660a5400c400b8d66000428d84a50ad2148c0e2823d0222028408b8e470016006e29f842d2882507c48187ab0f6a102c23590f70e021c643a78a391aca04e401580d1295e0a9c3d187050db64c843fd817a801707140054019838a12940f3817701aa03948bf87690e8e00640158011044a455c04c40198c2e05d44ad400b847a1a24359800100164d8c04c8029063a0392005c23d0d121acc00080d9014203540bb868d29820392000c01f003600043458019005e002c35a9561113900be096810d05e9007e0888001003e017415882ee803f006c00c800b0d6a0004088805d05de04b411092b50056099c91b40198016007c00d86b500021a2c0a581270932202c877801d005e3aac3f7879b05fa1a2c8ab888d042a021401980190c32116c015401f80024a04043400b80021a2c40587af003e002c09690e3024d002e00e80010d160c9c40590ef003e455c10a812d0072209c1c98079210200ac9e5826b001615d410c401f803e006c02392b50295011e000868b0036202c8779157042a007c24c8039101e1fbc3cd801d006756dc2078393073e4f4c114802a803f000401c868b104e202c3d790ef003e03548ab821500aa07f4871802b072600ca00fc0010d16006c3468771003e011c470807a808f007c00082fd0d16006c3468771104e1d4440590ef101e1e6c02d80532482097403281d3038e42fc8ab8047212247740878105123608540fd82d903861c1c38587090556013439b809b00ee09a420892c480cb) (ReplayFast.packedGroup 6 0x22e02a8021007600cc201804d0116032c07780d1029203b407480a3017a099c1be8e89019d032e02a8215004200ec0198403069601b402680cb025248dc051837d153e04cc06a8087017e48cc06b8e450011035e02a803300f6212c19082fb01b6035c10340db809a053c11f40d78216029a065c04d0696022c036869d04ce02f454f8e89051207ca05ec44327760462010c055006601340368123017a008408b80b3019605dc1a5873101ae04fc8b9837d01ea48dc0f481952d0d035e08b80b300f6002400b80f518ba09d4ad640cb80aa490c08180bd092600cc3f8813f00f6033400484b9021e148c04291c10e9a032c97f80a780ca22ac0a64085809a08fc05380d727125372010c0bd0076048c249804d00da021403d809100fa002432d82d70a46008405980c518ba065c06d84b30182423c04b82770d12471c108402180aa02f404280090a4601ec32d8311024600cc0268c590072505c53a80ff0042014c05a822119024202010c055017a048c019804d1e7a0084a398a26807300e44cd810d1e7903fe02a807d05ae002403d8c59062208045ac82150cb60c540268a750296229400a811d041d02f60a48080810b01540918033009a04fc7908215010a02f401c80190132043446c81a709b502f602a8033027e048c04880bd032e3af409d8321002e099cb1f80a30d3e251205ec04d01b6012425980e50471021632d865f028a009465f4017809a01b400b407b80aa07d403e404580f6029a01cc27b008a00e41718117008230d418e4039808a019410d82910071011605e810913e61a1c07f821b16fa005417f804d277a203c41480450ca21f943b4869f22fe006404293ed00a64eba042d581010903fe4f98687009a03fa084c79105c617a40a0868713e503feace814e81fb045c02080d9002a03f402a884b0066385a07ed2811335007e08b8015095e4fb478989f2800f01540708033003e001a04bc035228d016602a80e10066100a02ac059012e015409c403180620022073c0e71059005e00b8008812f013404b40cf850a065a04cc039019e026452f406980d2284a05dc591247a12d2056c69d0d3e04aa04bc4e7012d02560858aaa80f303fc07e810880ef016ca15406182920182018c031005a0a2413a827908c5015e02b8ffa809f053c027405780ae04d2027c2a920b6029a014c2a502a9004e05680a9015606bc93c4005802601342738004800f00a404a4005800e004c03b804d000a01e4093882301c2172c1be85df009d01de00980070176055c03b80e082af001c009804d000a02ec00e80788177013400984e680530a640144095a0960a6c81f401d9046166400e4077a8520f52027cdbd0175006e2988fba800b001403b801b0d2a1a4c34880070026045ca14809520ba0a6c14c9053208e013c8ef8c1322162914aa892cc817700147c680331f1500fe06c80b71ed5006601f8018811b00fc0464001817600020aac2170001054e01f8e6a82a3087c000414d9b4200020a5c03f03d60002098c03f026200020a4c48700010516109800082835724000413d807e107a09dc3ed000104e612d8000826f00fc9b8413588760002099c03f242904b626e8000825700fc0dc407580ea0002093c1db0001048e01f847d0001046612f8000822b00fc25d4113abe20002088c8830001043e1bb8000821b00fc237410784160002082c879000104060fb800081f70f1c00040f794fe0002079c001007e0952077c03f20e503b601f91f681d700fc37040e9807e4f3a073c03f23890396970800081bb00fc9f040d9807e4fda06ad3f30001034601f917a819f00fc4fc40cda6560002064c03f2185031e01f8e7c818b00fcb0340bf807e38f205ec03f10b102e601f89c8816b00fc51a40b384860002050d1490001027e01f8a36813b00fcb40409ba066000204cc03f137d025e8538000812b00fc6c14091ab820002047d5a90001022e01f952a810f00fca9140859c520002041d4510001020601f927480fb305c000407b89c6000203cc67f000101de33c800080db1ac4000406b807e2b7a032c03f01a9018e01f8b3480c300fc17b405d807e07ba02dc5fb000101562ff8000808300fc17840358c020002019c67d0001006e33d80008027001c0098033006a010400d811706960a7c000803f279e58548e2917b20e658fc1338eb12891006e00d8f4904a23e32020c03f05e200d601a80331f3a004c1289008806700040098035000e001402a8033062a3adc74690071fe604d433d8f1d022e06340c4817d031605a408d92a71b023bb40358fd700823dacb45861922a100ce000803f0026001c002831100b600cc8ef81252aa206c420391710cf6045c0bb82f080670014003801300aa016c18a82cf0812100c2e88165007e001c8b982f701ba00cc12b8e71026a3c0a02dc2cf00b901560098035000e0154167805b00bb490c124405b800e004c01a8055048a016c34f94b520be045c1a58345030636ec05b80151daa3dfc1958f5a80b7004c003803500aa001401f8311059e45dc8fb805b08060f342e881b1022e0594144826726c606740ab801480b7000401f82cf23ee0bc41228eb7009e477c09281132aa206c47448af522e236949274055a012095c7b5968b040245441ee861900b64eec02a84028027000401a8007000a19f42ff805d00c2))) (q (ReplayFast.packedGroup 6 0xc03681130106016cb31800d01de0204004801100523cd2007c0030002020c2e3807c801301b40009663001a0204068804d01de002400181130106016c0058007000a039401b800f03aa16e41d9826700363a24142400d8012000c03680010226020c02d8005009a003400980e503aa12b42dc8ff880270154006800b002a1a2c0268001000601b4089808300b600142ef805d00221bec54f807500ae045478980688023420405a400d800600147a580030106000402d806d022648ea004c0030002020c02d804101b208bc05b80a080030024026800b0002001c001808300da010407780d1029203b401b80ad001e0d2c1338285005a01e4a1a924e801300240058015001a08548ab80090031003600280031e950026004804d01de0014001806d001a053c0858065193239fa006c009009a03bc00380050006385c1278dfe8013001c0008005000636bc75e80371e96002403689350006020c8cd943500490006036807d00020b5478f4001801a004c0018083003a00d4004807d0122013402e800b000e00141eb919b00021a743508daf01fa007c05d80170022034c0a980ab011900060028009001a004c8cd8cbf01ee000c041801d006a002c915804d00da3c7c00080b1098e09fc0a892471559007e01a80d1210600447a5401d80da01f4073939f0006020c005804d00ba001c00285df03da36bc00a90cf00d2007c789821527da51fa00cc00b002a1a2c3a44013800a0c0c0eb8320801b0244002806d0cba0874190814703da000c041804d00da00d42cc8f1f098e0382005c0050006020c17f8101012201f4190865b0326394c0a140078006001c047837d00da044ca149243000a163410481012c2e4a14366800b055605240408009025a0382005c003000e023c020800506fa3d2a003d429009a0014001808300da00740058007019212b41018f4a8017000c041806d00ea48ca002c003010601f42e4806d0045000e02a8033009a000c00684e70026009c00c882f074e028c09f810700f6005c07d809b001602a49ec8004803301540198003001a004c013804d09ce0fe41c98021003250a48ef93f900f64c14020813e804f035400b401980aa00cc0018393001a004c01080b3009a139c1f783f900da01f400480170a46068c068813b027e065cb28831100f6049425c8289077600b48478449019a413c2d98085003236cc01394d7014d009e01f80d91ece20cc7b44021809a017408b802680270154001804d09ce00341c9803300260084077802b00f623c401780530b2e02d2017c05500420524076804d01de01040198003001a139c009806d02ee0d2c13391f52c2e0682015c04d01de01041c9806d23be00f4013c02727da17bc2cb402780fe377412b8dc6804301540198003001a0134273801307f204fc188807b012201f4004812523be0b5c139827504f209dc01080c70182009c02e80e32316012c1dd40278696021a010c055001a000c019813f0012148c03e82d7009a139c03d91df09720c440928091062a0fe4036800501660314043893f01821a7c00c964b23d20eec042804b2ca2071426d93b50d922a2a009c04d105e0ebc009813f020e01ec00480fb0136477c139827500ce0012009c04d00da0104077813700c203ec30c91b5011201ec07580f90d9a23c400980b90c3e04f2006c00d00060144026806d09ce0fe41f7802b0cb60e1401080970c363a24119828901a604a4018402180aa0034001804d09ce0fbc0158027070a008410a839300663544044802f002a455c3a5874d0d961ecc3eb8e55008a019408289de806f0134077814901da065a017c0550006013427383ef00560034010839300660e146a880270112013c10a806d0261009e02a800323be00cc0268071004e01bc05280af024204dc03980c5025e47f4023845880570144036811f00f608cc03b859f074e08340c840218166069a006c00300564acc9c2865f00be03da001c05500660134036803b0042000c020800501660034959911322e600bc34e869f080602fc91980cb00aa08bc30b803300824acc8b9869d0d3e212c06d800900aa00cc959917300820134002884b0e4e444c08882150a46317411c804909b620ac04a80370216037201bc8d500d62dec031402fa70a08bc05e8058801b0154019803b00060104010800c8033013405b809f1b2a2b4a006c403019604fa002c05d022e00e2001c06d000603e43558fa10686506403e801704e6024a001c04d000a00bc10a80030032026414882ef144d000e02a803b004200cc0018a750cba160c08c805880070154017803b000a045c026805d04f60084019806d153e022c0a480ed053a03a4201811b001a044414580370086000a045c055042a045c026805d004200cc79e93ed08fe17bc496402f80aa00ec0028021006650bc017407f809a014c8d980b4806f289c0b193ec805f045c026805d0806032c478802f016a058c513400580aa09ec010804d007600cc036816902ee0d2c201808b019604fc068814900c203b40618159006e01fc07780cf230a068436e86d911e2046c0ce810328521b4c8a6875d0ee6520c04e80f1000a48cc14285b306420bec06b80f51c6e3d6463c8f5681eb39a4a218f4281af11d471b80d703520b0c1ab868b217d035e12b8fb6819f028c13340cb9ace01f2051c0d1002d) (q (ReplayFast.packedGroup 1 0x2c6d7805d01e6037c072909680170004001808300da24d403e85c30049001600180830002016c002822f00823d2a004c00b002a1a2c0268001001e) (ReplayFast.packedGroup 0 0x36804d0006020c003800100b6044c0078009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36762 : (runProg 6 (evenMask 217) (s36762,get4 s36762 0) p36762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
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
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h95 h106 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,Z7716,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4876 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u68 68),(R Z5839 u117 117),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2706,Z7104,Z2706,Z2706⟩⟩,⟨⟨Z269,Z4072,Z269,Z269⟩,⟨Z1082,(R Z5052 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6395,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3119 u123 123),Z7227,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5547 u106 106) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2325,Z6885,Z2325,Z2325⟩,⟨Z3439,Z7404,Z3439,Z3439⟩⟩,⟨⟨Z683,(R Z4740 u76 76),Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5675 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2530,Z6987,Z2530,Z2530⟩,⟨Z3645,Z7541,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R (R Z7750 u28 28) u44 44),(R u65 Z25 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4931,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1908,(R Z6086 u44 44),Z1908,Z1908⟩,⟨(R u56 Z2831 56),(R (R Z7133 u28 28) u44 44),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4204,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R Z5249 u107 107),Z1115,Z1115⟩,⟨Z2058,Z6450,Z2058,Z2058⟩,⟨(R u126 Z3209 126),Z7267,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z494,(R Z4562 u106 106),Z494,Z494⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z5587,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R Z2396 u106 106),Z6903,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3472,Z7442,Z3472,Z3472⟩⟩,⟨⟨Z704,(R Z4778 u76 76),Z704,Z704⟩,⟨Z1734,(R Z5711 u106 106),Z1734,Z1734⟩,⟨Z2598,Z7040,Z2598,Z2598⟩,⟨Z3689,Z7586,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u76 76),(R Z7799 u44 44),(R u1 Z41 1)⟩,⟨(R (R Z943 u3 3) u27 27),Z4994,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1952,(R Z6155 u44 44),Z1952,Z1952⟩,⟨(R u57 Z2939 57),Z7158,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4247,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5275 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z6550 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3321,Z7295,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4614 u107 107),Z609,Z609⟩,⟨(R u126 Z1530 126),(R Z5612 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,Z6927,Z2463,Z2463⟩,⟨Z3533,(R Z7491 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z746 71),(R Z4830 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5762 u106 106),Z1773,Z1773⟩,⟨Z2638,Z7063,Z2638,Z2638⟩,⟨Z3737,Z7613,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R Z4020 u76 76),(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1032,(R Z5023 u107 107),Z1032,Z1032⟩,⟨Z1973,Z6294,Z1973,Z1973⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7195,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4414,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1191 56),(R Z5511 u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2215,(R Z6639 u44 44),Z2215,Z2215⟩,⟨Z3378,Z7326,Z3378,Z3378⟩⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R Z6955 u44 44),Z2495,Z2495⟩,⟨Z3609,(R Z7512 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z794,(R Z4851 u76 76),Z794,Z794⟩,⟨(R u4 Z1825 4),(R Z5797 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 Z2667 56),Z7083,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3776,Z7668,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,Z7725,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4881 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u68 68),(R Z5858 u117 117),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7112,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z289,(R Z4088 u107 107),Z289,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),Z5229,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6410 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7240,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z453,Z4486,Z453,Z453⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5557 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6889,Z2339,Z2339⟩,⟨Z3446,Z7412,Z3446,Z3446⟩⟩,⟨⟨Z689,(R Z4744 u76 76),Z689,Z689⟩,⟨(R u65 Z1698 65),Z5682,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6994 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7550,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨Z897,(R Z4975 u117 117),Z897,Z897⟩,⟨(R Z1922 u117 117),Z6106,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u127 Z2869 127),(R Z7143 u95 95),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4216 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨Z2071,(R Z6498 u95 95),Z2071,Z2071⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z7274 u44 44),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4571 u106 106),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1458,Z5591,Z1458,Z1458⟩,⟨Z2412,Z6909,Z2412,Z2412⟩,⟨Z3503,(R Z7454 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R Z4815 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1744,(R Z5723 u107 107),Z1744,Z1744⟩,⟨Z2607,Z7045,Z2607,Z2607⟩,⟨Z3696,(R Z7590 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3999 u76 76),Z7809,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5002 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨(R u57 Z2943 57),Z7165,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4372,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6562 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z7301,Z3328,Z3328⟩⟩,⟨⟨Z623,Z4624,Z623,Z623⟩,⟨(R u126 Z1542 126),(R Z5618 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6934,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3566,Z7496,Z3566,Z3566⟩⟩,⟨⟨Z770,(R (R Z4834 u76 76) u117 117),Z770,Z770⟩,⟨(R Z1790 u3 3),(R Z5769 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2646,Z7069,Z2646,Z2646⟩,⟨Z3750,Z7625,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5029,Z1046,Z1046⟩,⟨Z1977,(R Z6334 u44 44),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7202,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4430 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5523 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6675 u44 44),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3385,(R Z7334 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z652,(R Z4679 u117 117),Z652,Z652⟩,⟨Z1650,(R Z5659 u117 117),Z1650,Z1650⟩,⟨Z2501,(R Z6961 u28 28),Z2501,Z2501⟩,⟨Z3615,Z7516,Z3615,Z3615⟩⟩,⟨⟨Z804,(R (R (R Z4859 u76 76) u106 106) u107 107),Z804,Z804⟩,⟨(R u4 Z1837 4),(R (R Z5807 u107 107) u117 117),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7089,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3783,(R Z7690 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R (R Z7739 u28 28) u95 95),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4887 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1883,Z5931,Z1883,Z1883⟩,⟨(R Z2741 u54 54),Z7121,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z293,Z4098,Z293,Z293⟩,⟨Z1105,Z5236,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6422,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),Z7245,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z462,Z4506,Z462,Z462⟩,⟨(R u91 Z1369 91),Z5564,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2346 u125 125),Z6893,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3452,Z7418,Z3452,Z3452⟩⟩,⟨⟨Z693,(R Z4749 u76 76),Z693,Z693⟩,⟨(R u65 Z1704 65),(R Z5689 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7009,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3666,Z7566,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R Z7761 u28 28),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z4982 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨(R u56 Z2888 56),(R Z7148 u44 44),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4227,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z6514,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7279 u44 44),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z547,(R Z4584 u106 106),Z547,Z547⟩,⟨(R Z1472 u30 30),(R Z5598 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u127 Z2430 127),Z6915,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3519,(R Z7470 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R Z4819 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨Z2612,Z7051,Z2612,Z2612⟩,⟨Z3712,(R Z7594 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4006 u76 76),Z7818,(R u65 Z71 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z5013 u106 106),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1962,Z6206,Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z7175,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4386 u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6602,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3352,Z7307,Z3352,Z3352⟩⟩,⟨⟨Z629,Z4643,Z629,Z629⟩,⟨Z1556,(R Z5623 u107 107),Z1556,Z1556⟩,⟨Z2484,Z6940,Z2484,Z2484⟩,⟨Z3589,Z7500,Z3589,Z3589⟩⟩,⟨⟨Z777,(R (R Z4840 u76 76) u107 107),Z777,Z777⟩,⟨(R Z1813 u107 107),(R Z5777 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2655,Z7074,Z2655,Z2655⟩,⟨Z3759,(R Z7634 u95 95),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4044 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,Z5034,Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7210,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4438,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5530,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2295,(R Z6690 u44 44),Z2295,Z2295⟩,⟨Z3413,(R Z7357 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z663,Z4703,Z663,Z663⟩,⟨(R Z1655 u95 95),(R Z5665 u106 106),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2505,Z6969,Z2505,Z2505⟩,⟨Z3619,Z7520,Z3619,Z3619⟩⟩,⟨⟨Z808,(R (R Z4863 u76 76) u106 106),Z808,Z808⟩,⟨Z1847,Z5818,Z1847,Z1847⟩,⟨(R u20 Z2681 20),Z7093,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3801,(R Z7695 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R (R Z7744 u28 28) u44 44),(R u65 Z20 65)⟩,⟨(R u26 Z873 26),(R (R Z4899 u76 76) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1897,Z6050,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z7126,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,Z4115,Z297,Z297⟩,⟨Z1109,Z5240,Z1109,Z1109⟩,⟨(R u56 Z2044 56),(R Z6435 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3205 126),(R (R Z7253 u28 28) u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4548,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z5573 u117 117),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R u126 Z2384 126),(R Z6897 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,Z7436,Z3458,Z3458⟩⟩,⟨⟨Z700,(R Z4773 u76 76),Z700,Z700⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨Z2589,Z7020,Z2589,Z2589⟩,⟨Z3674,(R Z7578 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3974 u76 76),(R Z7773 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z4987 u117 117),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),Z6138,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7153,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4235,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5269 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6527,Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7288 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4602 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5608 u106 106) u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u127 Z2441 127),(R Z6922 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3527,(R Z7483 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z733 71),(R Z4824 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1762 u106 106),(R (R Z5754 u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z7056,Z2623,Z2623⟩,⟨Z3719,Z7605,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4012 u76 76) u106 106),Z7834,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z5017 u106 106) u117 117),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1968,Z6247,Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z7189,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4394,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5305,Z1182,Z1182⟩,⟨Z2206,Z6622,Z2206,Z2206⟩,⟨Z3372,Z7321,Z3372,Z3372⟩⟩,⟨⟨Z637,Z4654,Z637,Z637⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨Z2488,Z6946,Z2488,Z2488⟩,⟨Z3595,Z7506,Z3595,Z3595⟩⟩,⟨⟨Z782,(R Z4844 u76 76),Z782,Z782⟩,⟨(R Z1817 u107 107),(R Z5790 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2663 u123 123),(R Z7078 u44 44),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3763,(R Z7639 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z262,Z4066,Z262,Z262⟩,⟨(R Z1075 u117 117),Z5040,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3115,Z7219,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z427 65),Z4451,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5542 u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2319 u46 46),(R Z6698 u44 44),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3425,(R Z7379 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4734 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5670 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6980,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z7526 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4869 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R Z5824 u117 117),Z1855,Z1855⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7100,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3808,Z7707,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,Z7717,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4877 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1867 u68 68),Z5845,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7105,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R Z4082 u106 106),Z270,Z270⟩,⟨Z1088,(R Z5225 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6398,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u123 123),Z7231,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5549 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2332,Z6886,Z2332,Z2332⟩,⟨Z3441,Z7406,Z3441,Z3441⟩⟩,⟨⟨Z684,(R (R Z4741 u76 76) u106 106),Z684,Z684⟩,⟨(R u65 Z1692 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z6988 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7544,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨(R u26 Z881 26),(R Z4933 u117 117),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1919,Z6095,Z1919,Z1919⟩,⟨(R u56 Z2832 56),(R Z7135 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4206,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1116,Z5250,Z1116,Z1116⟩,⟨Z2061,Z6470,Z2061,Z2061⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7268 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z500,(R Z4564 u106 106),Z500,Z500⟩,⟨(R u91 Z1427 91),(R Z5588 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,Z6904,Z2401,Z2401⟩,⟨Z3475,(R Z7446 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z705,(R Z4782 u76 76),Z705,Z705⟩,⟨Z1735,(R (R Z5713 u106 106) u117 117),Z1735,Z1735⟩,⟨Z2599,Z7041,Z2599,Z2599⟩,⟨Z3690,Z7587,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3995 u76 76),Z7801,(R u1 Z42 1)⟩,⟨(R u91 Z954 91),Z4997,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1953,Z6162,Z1953,Z1953⟩,⟨(R u57 Z2940 57),(R Z7159 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z6551 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z615,(R Z4615 u107 107),Z615,Z615⟩,⟨(R u126 Z1535 126),(R (R Z5613 u106 106) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6928 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3534,Z7493,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R Z4831 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R (R Z5764 u106 106) u117 117),Z1779,Z1779⟩,⟨Z2640,(R Z7064 u44 44),Z2640,Z2640⟩,⟨Z3738,(R Z7614 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4022 u76 76),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1038,(R Z5024 u107 107),Z1038,Z1038⟩,⟨Z1974,Z6307,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7197,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u68 68),Z4415,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u20 Z1193 20),(R Z5512 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2285,Z6646,Z2285,Z2285⟩,⟨Z3380,Z7327,Z3380,Z3380⟩⟩,⟨⟨Z649,Z4667,Z649,Z649⟩,⟨Z1643,(R Z5648 u117 117),Z1643,Z1643⟩,⟨Z2497,Z6957,Z2497,Z2497⟩,⟨Z3610,(R Z7513 u95 95),Z3610,Z3610⟩⟩,⟨⟨Z798,(R Z4852 u76 76),Z798,Z798⟩,⟨(R u4 Z1828 4),(R Z5800 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u20 Z2670 20),Z7084,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3778,(R Z7669 u44 44),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7727 u44 44),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4883 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5864 u117 117),Z1871,Z1871⟩,⟨Z2735,Z7113,Z2735,Z2735⟩⟩,⟨⟨Z290,Z4091,Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5231 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z6411 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7241,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u26 Z456 26),Z4490,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5559,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z6890,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,(R Z7413 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z690,(R Z4745 u76 76),Z690,Z690⟩,⟨(R u65 Z1700 65),(R Z5683 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6995 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7557 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7757 u28 28),(R u65 Z30 65)⟩,⟨Z909,Z4977,Z909,Z909⟩,⟨(R Z1923 u117 117),Z6107,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7145,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4220 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R Z5258 u106 106),Z1123,Z1123⟩,⟨Z2074,Z6502,Z2074,Z2074⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z7275,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z4575 u106 106) u117 117),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1461,Z5593,Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z6910,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,Z7461,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4816 u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1750,Z5725,Z1750,Z1750⟩,⟨Z2608,Z7046,Z2608,Z2608⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4000 u76 76),Z7810,(R u65 Z68 65)⟩,⟨(R u20 Z971 20),(R Z5003 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1959,Z6190,Z1959,Z1959⟩,⟨(R u57 Z2944 57),(R Z7168 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4382 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5286,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6566 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,Z7302,Z3335,Z3335⟩⟩,⟨⟨Z625,Z4627,Z625,Z625⟩,⟨(R u126 Z1546 126),(R Z5619 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6936 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3568,(R Z7497 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z771,(R Z4836 u76 76),Z771,Z771⟩,⟨(R Z1791 u3 3),(R (R Z5770 u106 106) u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2649,Z7070,Z2649,Z2649⟩,⟨Z3752,(R Z7627 u44 44),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4035 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z5030,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6342,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z7203,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4431 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z5524,Z1210,Z1210⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6682,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4687,Z653,Z653⟩,⟨Z1651,Z5661,Z1651,Z1651⟩,⟨Z2502,(R Z6962 u95 95),Z2502,Z2502⟩,⟨Z3616,Z7517,Z3616,Z3616⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4860 u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1839 u44 44),(R Z5809 u107 107),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2677 56),Z7090,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3784,(R Z7691 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨Z859,(R (R Z4890 u76 76) u117 117),Z859,Z859⟩,⟨Z1885,Z6030,Z1885,Z1885⟩,⟨(R Z2743 u54 54),Z7122,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z294,Z4103,Z294,Z294⟩,⟨Z1106,(R Z5237 u106 106),Z1106,Z1106⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7249 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4508,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1370 91),Z5566,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2347 u125 125),Z6894,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,(R Z7419 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z4770 u76 76),Z695,Z695⟩,⟨Z1712,Z5691,Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z7016,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3670,Z7567,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R (R Z7763 u28 28) u44 44),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4983,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z6118,Z1931,Z1931⟩,⟨(R u56 Z2897 56),Z7149,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4228,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,Z5262,Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R Z6518 u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7283 u44 44),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4591 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z5599 u107 107),Z1481,Z1481⟩,⟨Z2431,Z6918,Z2431,Z2431⟩,⟨Z3521,Z7472,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z4820 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u106 106),Z5741,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2613,Z7053,Z2613,Z2613⟩,⟨Z3713,(R Z7595 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4007 u76 76),(R Z7823 u44 44),(R Z87 u68 68)⟩,⟨(R u20 (R u4 Z982 4) 20),(R Z5014 u106 106),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u58 58),Z7180,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4387 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5292,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6610,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,Z7309,Z3353,Z3353⟩⟩,⟨⟨Z631,Z4644,Z631,Z631⟩,⟨(R Z1574 u27 27),Z5625,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2485,Z6941,Z2485,Z2485⟩,⟨Z3591,Z7501,Z3591,Z3591⟩⟩,⟨⟨Z778,(R Z4841 u76 76),Z778,Z778⟩,⟨Z1814,(R Z5781 u106 106),Z1814,Z1814⟩,⟨Z2658,Z7075,Z2658,Z2658⟩,⟨Z3760,Z7636,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4054,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),Z5036,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z6359,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7211 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4442,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5536,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,(R Z6691 u44 44),Z2310,Z2310⟩,⟨Z3415,(R Z7360 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),Z4704,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1656 u95 95),(R Z5666 u106 106),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2506,Z6971,Z2506,Z2506⟩,⟨Z3620,Z7521,Z3620,Z3620⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4864 u76 76) u106 106) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1849,(R Z5819 u117 117),Z1849,Z1849⟩,⟨(R u20 Z2682 20),Z7095,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3803,(R Z7700 u95 95),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7746 u28 28),(R u65 Z21 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4924,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1898,Z6058,Z1898,Z1898⟩,⟨(R u126 Z2818 126),(R Z7129 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4116,Z298,Z298⟩,⟨Z1112,Z5241,Z1112,Z1112⟩,⟨(R u56 Z2047 56),Z6438,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3206 126),(R Z7255 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4554 u106 106) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z5575,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R u126 Z2388 126),Z6898,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7437,Z3469,Z3469⟩⟩,⟨⟨Z701,(R (R Z4774 u76 76) u106 106),Z701,Z701⟩,⟨Z1724,(R Z5698 u117 117),Z1724,Z1724⟩,⟨Z2590,Z7026,Z2590,Z2590⟩,⟨Z3675,Z7581,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3975 u76 76),(R (R Z7792 u44 44) u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z918 20),Z4989,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6142,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7154 u44 44),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4238 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5270 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6530,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),(R Z7289 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,(R Z4603 u107 107),Z599,Z599⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5609 u106 106),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u127 Z2443 127),Z6924,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3528,(R Z7484 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),(R Z4826 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1763 u106 106),(R (R Z5755 u106 106) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩,⟨Z3722,Z7607,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R (R Z4014 u76 76) u107 107),(R Z7843 u44 44),(R u20 (R u4 Z155 4) 20)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5019 u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1969,Z6271,Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4403,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1183 20),(R Z5308 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2207,Z6626,Z2207,Z2207⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z641,Z4655,Z641,Z641⟩,⟨Z1614,Z5633,Z1614,Z1614⟩,⟨Z2489,Z6948,Z2489,Z2489⟩,⟨Z3596,Z7507,Z3596,Z3596⟩⟩,⟨⟨Z783,(R (R Z4845 u76 76) u117 117),Z783,Z783⟩,⟨Z1818,(R Z5791 u107 107),Z1818,Z1818⟩,⟨(R Z2664 u123 123),Z7079,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3764,Z7641,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z265,Z4067,Z265,Z265⟩,⟨Z1076,(R Z5043 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6382,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3116,Z7222,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z428 65),(R Z4454 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5543 u106 106),Z1235,Z1235⟩,⟨(R Z2320 u46 46),Z6702,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3427,(R Z7393 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4737 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5672 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6982 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R (R Z7527 u28 28) u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4870 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1856,Z5826,Z1856,Z1856⟩,⟨Z2694,Z7101,Z2694,Z2694⟩,⟨Z3823,(R Z7708 u44 44),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7721,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4878 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1868 u68 68),(R Z5848 u117 117),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7107,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z287,(R Z4083 u106 106),Z287,Z287⟩,⟨(R Z1097 u30 30),(R Z5226 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),Z6402,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3121 u123 123),(R Z7234 u44 44),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4478 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u121 Z1279 121),(R Z5552 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6887,Z2334,Z2334⟩,⟨Z3443,(R Z7407 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z686,(R (R Z4742 u76 76) u107 107),Z686,Z686⟩,⟨(R u65 Z1694 65),(R Z5678 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6990,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7547,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7752 u28 28),(R u65 Z27 65)⟩,⟨(R u26 Z882 26),Z4935,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1920 u117 117),Z6098,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2838,(R Z7138 u95 95),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R Z4214 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5253,Z1118,Z1118⟩,⟨Z2067,(R Z6494 u28 28),Z2067,Z2067⟩,⟨(R u127 Z3245 127),Z7270,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4566 u106 106),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5589 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z6905,Z2402,Z2402⟩,⟨Z3500,(R Z7448 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z4813 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1739,(R Z5715 u106 106),Z1739,Z1739⟩,⟨Z2602,Z7042,Z2602,Z2602⟩,⟨Z3691,(R (R Z7588 u28 28) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3996 u76 76),Z7803,(R u1 Z44 1)⟩,⟨(R u91 Z958 91),(R Z4998 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,Z6174,Z1954,Z1954⟩,⟨(R u57 Z2941 57),Z7161,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4370,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1145 7),(R Z5280 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R (R Z6554 u28 28) u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3325,Z7299,Z3325,Z3325⟩⟩,⟨⟨Z620,(R Z4616 u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),(R Z5615 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6930,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3563,Z7494,Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z4832 u76 76),Z758,Z758⟩,⟨(R Z1787 u3 3),(R Z5766 u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2642,Z7066,Z2642,Z2642⟩,⟨Z3739,Z7616,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,(R Z4024 u76 76),Z194,Z194⟩,⟨Z1041,(R (R Z5025 u107 107) u117 117),Z1041,Z1041⟩,⟨Z1975,(R Z6310 u28 28),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7198 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5513,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6650,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3382,Z7331,Z3382,Z3382⟩⟩,⟨⟨Z650,Z4668,Z650,Z650⟩,⟨Z1644,(R Z5654 u107 107),Z1644,Z1644⟩,⟨Z2498,Z6959,Z2498,Z2498⟩,⟨Z3611,Z7514,Z3611,Z3611⟩⟩,⟨⟨Z799,(R Z4853 u76 76),Z799,Z799⟩,⟨(R u4 Z1831 4),(R Z5802 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 Z2671 56),(R Z7085 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3780,(R Z7683 u44 44),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R Z7728 u44 44),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z4884 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,Z5911,Z1874,Z1874⟩,⟨Z2738,(R Z7114 u44 44),Z2738,Z2738⟩⟩,⟨⟨Z291,Z4094,Z291,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),Z5233,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6414 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7243,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4498 u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5560,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2344 u125 125),(R Z6891 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,Z7415,Z3449,Z3449⟩⟩,⟨⟨Z691,(R Z4746 u76 76),Z691,Z691⟩,⟨(R u65 Z1701 65),Z5685,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),(R Z6996 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z7559,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R (R Z7759 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4979,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R u56 Z2884 56),Z7146,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z5259 u107 107),Z1124,Z1124⟩,⟨(R Z2077 u120 120),Z6506,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),Z7276,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4582 u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1469 u30 30),(R Z5594 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2427 u63 63),Z6911,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3512,Z7466,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4817 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1751,Z5726,Z1751,Z1751⟩,⟨Z2610,Z7048,Z2610,Z2610⟩,⟨Z3708,(R Z7592 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4002 u76 76),(R Z7812 u44 44),(R u65 Z69 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z5008 u117 117),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1960,(R Z6194 u28 28),Z1960,Z1960⟩,⟨(R u57 Z2945 57),(R Z7169 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4383 u106 106),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6578 u95 95),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3337,(R Z7303 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z626,Z4631,Z626,Z626⟩,⟨(R Z1547 u90 90),(R Z5620 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2481,Z6938,Z2481,Z2481⟩,⟨Z3569,Z7498,Z3569,Z3569⟩⟩,⟨⟨Z773,(R Z4838 u76 76),Z773,Z773⟩,⟨Z1794,(R Z5772 u106 106),Z1794,Z1794⟩,⟨Z2651,Z7071,Z2651,Z2651⟩,⟨Z3754,(R Z7628 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,Z5031,Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6343,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z402 1),(R Z4434 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,Z5527,Z1222,Z1222⟩,⟨(R (R Z2293 u76 76) u107 107),Z6683,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3388,Z7348,Z3388,Z3388⟩⟩,⟨⟨Z654,Z4688,Z654,Z654⟩,⟨(R Z1653 u95 95),(R (R Z5663 u106 106) u107 107),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2503,Z6964,Z2503,Z2503⟩,⟨Z3617,(R Z7518 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4861 u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1845,(R (R Z5812 u107 107) u117 117),Z1845,Z1845⟩,⟨(R u56 Z2678 56),(R Z7091 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3787,(R Z7692 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3858,(R Z7742 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨Z864,(R Z4892 u76 76),Z864,Z864⟩,⟨Z1893,Z6031,Z1893,Z1893⟩,⟨(R Z2744 u54 54),Z7123,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z295,(R Z4107 u117 117),Z295,Z295⟩,⟨Z1107,(R Z5238 u107 107),Z1107,Z1107⟩,⟨(R u56 Z2038 56),Z6430,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3203 126),(R Z7250 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4535,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1375 91),(R Z5568 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,Z7421,Z3455,Z3455⟩⟩,⟨⟨Z696,(R Z4771 u76 76),Z696,Z696⟩,⟨Z1713,Z5693,Z1713,Z1713⟩,⟨(R (R Z2585 u54 54) u58 58),Z7017,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3671,(R Z7568 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R (R Z7764 u28 28) u44 44),Z35⟩,⟨(R Z915 u90 90),Z4985,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z6127,Z1937,Z1937⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z7150,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4230,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R Z2081 u120 120),(R Z6519 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7285,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4594 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1490,(R Z5604 u117 117),Z1490,Z1490⟩,⟨(R u127 Z2435 127),Z6919,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3522,(R Z7479 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z4821 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u106 106),Z5745,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2619,Z7054,Z2619,Z2619⟩,⟨Z3715,(R Z7596 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4010 u76 76) u106 106),Z7825,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z983 20),(R Z5015 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1965,(R Z6218 u44 44),Z1965,Z1965⟩,⟨(R u121 Z2951 121),Z7181,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4388 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6611,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,Z7315,Z3355,Z3355⟩⟩,⟨⟨Z632,Z4650,Z632,Z632⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5628 u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2486,(R Z6942 u44 44),Z2486,Z2486⟩,⟨Z3593,(R Z7503 u95 95),Z3593,Z3593⟩⟩,⟨⟨Z779,(R Z4842 u76 76),Z779,Z779⟩,⟨(R Z1815 u107 107),(R (R Z5784 u106 106) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2660 u123 123),Z7076,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3761,Z7637,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4055,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),Z5037,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),(R Z6362 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7213,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4446,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),(R Z5538 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2316 u46 46),(R Z6694 u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3422,(R Z7364 u95 95),Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4715 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1657 u95 95),(R Z5667 u106 106),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,⟨Z3632,(R Z7523 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4866 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1850,Z5821,Z1850,Z1850⟩,⟨(R u56 Z2683 56),Z7096,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3805,Z7705,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7748 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z877 20),(R Z4927 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1899,Z6059,Z1899,Z1899⟩,⟨Z2825,(R Z7130 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4200,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1113,Z5245,Z1113,Z1113⟩,⟨Z2052,Z6442,Z2052,Z2052⟩,⟨(R u126 Z3207 126),Z7265,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4555 u106 106) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5579,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u126 Z2390 126),Z6899,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,Z7439,Z3470,Z3470⟩⟩,⟨⟨Z702,(R Z4776 u76 76),Z702,Z702⟩,⟨Z1726,Z5700,Z1726,Z1726⟩,⟨Z2592,(R Z7032 u44 44),Z2592,Z2592⟩,⟨Z3677,Z7583,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3976 u76 76),Z7797,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z921 20),(R Z4992 u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6151,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7155,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4239 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5271 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z6538 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z7290,Z3317,Z3317⟩⟩,⟨⟨Z602,(R Z4604 u107 107),Z602,Z602⟩,⟨(R Z1498 u125 125),(R Z5610 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2449 u107 107),Z6925,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3530,Z7489,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4828 u76 76) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u106 106),(R (R Z5756 u106 106) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,Z7060,Z2634,Z2634⟩,⟨Z3733,(R Z7608 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R (R Z4016 u76 76) u107 107),(R Z7844 u44 44),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1023,(R Z5021 u107 107),Z1023,Z1023⟩,⟨Z1971,Z6275,Z1971,Z1971⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4407 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1187 20),Z5509,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2210 u44 44),Z6634,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,Z7324,Z3375,Z3375⟩⟩,⟨⟨Z644,(R Z4658 u117 117),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5634 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6951,Z2491,Z2491⟩,⟨Z3606,(R Z7508 u44 44),Z3606,Z3606⟩⟩,⟨⟨Z787,(R Z4847 u76 76),Z787,Z787⟩,⟨Z1819,(R Z5794 u107 107),Z1819,Z1819⟩,⟨(R Z2665 u123 123),Z7080,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3773,(R Z7645 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,⟨Z1077,Z5045,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6386 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,(R Z7223 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z430 65),(R Z4455 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5544 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2322,Z6710,Z2322,Z2322⟩,⟨Z3428,Z7398,Z3428,Z3428⟩⟩,⟨⟨Z679,(R Z4738 u76 76),Z679,Z679⟩,⟨(R u1 Z1669 1),(R Z5673 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2521 57),Z6984,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,(R Z7529 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4871 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1858,Z5830,Z1858,Z1858⟩,⟨Z2695,Z7102,Z2695,Z2695⟩,⟨Z3826,Z7713,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R Z7723 u44 44),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4879 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1869 u68 68),Z5855,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7108 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z288,(R Z4084 u106 106),Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),Z5227,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6406,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7238 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4480 u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u121 Z1280 121),(R Z5554 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6888,Z2336,Z2336⟩,⟨Z3445,Z7409,Z3445,Z3445⟩⟩,⟨⟨Z687,(R Z4743 u76 76),Z687,Z687⟩,⟨(R u65 Z1695 65),Z5680,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6993 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7548 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨(R u26 Z884 26),(R Z4969 u106 106),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1921 u117 117),Z6102,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u127 Z2868 127),(R Z7140 u95 95),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4215 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z5254 u117 117),Z1119,Z1119⟩,⟨Z2069,(R Z6495 u28 28),Z2069,Z2069⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7273,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4568 u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1447,Z5590,Z1447,Z1447⟩,⟨Z2406,Z6906,Z2406,Z2406⟩,⟨Z3501,(R Z7451 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z4814 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R Z5720 u107 107),Z1741,Z1741⟩,⟨Z2605,(R Z7043 u28 28),Z2605,Z2605⟩,⟨Z3692,(R Z7589 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3998 u76 76),(R Z7808 u44 44),(R u65 Z66 65)⟩,⟨(R u91 Z961 91),Z5000,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1955,Z6178,Z1955,Z1955⟩,⟨(R u57 Z2942 57),(R Z7163 u44 44),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z5283 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),(R (R Z6555 u28 28) u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨Z621,Z4623,Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z5617 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6932,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,Z7495,Z3564,Z3564⟩⟩,⟨⟨Z768,(R Z4833 u76 76),Z768,Z768⟩,⟨(R Z1788 u3 3),(R Z5768 u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2645,Z7068,Z2645,Z2645⟩,⟨Z3741,(R Z7623 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5027 u107 107),Z1044,Z1044⟩,⟨Z1976,Z6331,Z1976,Z1976⟩,⟨(R u57 Z3020 57),Z7200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4422,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1197 56),Z5519,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6659 u44 44),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3384,Z7332,Z3384,Z3384⟩⟩,⟨⟨Z651,Z4675,Z651,Z651⟩,⟨Z1649,Z5655,Z1649,Z1649⟩,⟨Z2500,Z6960,Z2500,Z2500⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩,⟨⟨Z800,(R Z4857 u76 76),Z800,Z800⟩,⟨(R u4 Z1834 4),(R Z5805 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 Z2672 56),Z7088,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3782,(R Z7689 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7732,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4885 u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R Z5915 u28 28),Z1879,Z1879⟩,⟨(R Z2740 u54 54),(R Z7118 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z292,Z4095,Z292,Z292⟩,⟨Z1103,Z5235,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6418,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z7244 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4499 u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5562 u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),(R Z6892 u95 95),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z7416,Z3451,Z3451⟩⟩,⟨⟨Z692,(R (R Z4747 u76 76) u117 117),Z692,Z692⟩,⟨(R u65 Z1703 65),Z5688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6999 u28 28),Z2560,Z2560⟩,⟨Z3665,(R Z7562 u44 44),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R Z7760 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4981 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1925,Z6111,Z1925,Z1925⟩,⟨(R u56 Z2885 56),Z7147,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4226,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,Z5260,Z1125,Z1125⟩,⟨Z2078,Z6510,Z2078,Z2078⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z7278,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4583 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1470 u30 30),Z5596,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,Z6912,Z2429,Z2429⟩,⟨Z3515,Z7469,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R Z4818 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z5730,Z1754,Z1754⟩,⟨Z2611,(R Z7049 u44 44),Z2611,Z2611⟩,⟨Z3710,(R (R Z7593 u28 28) u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4004 u76 76),(R Z7813 u44 44),(R u65 Z70 65)⟩,⟨(R u20 (R u4 Z976 4) 20),Z5010,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1961,Z6202,Z1961,Z1961⟩,⟨(R u57 Z2946 57),Z7170,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4384 u106 106),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1161 71),(R Z5288 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6582 u95 95),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3351,Z7305,Z3351,Z3351⟩⟩,⟨⟨Z628,(R Z4635 u117 117),Z628,Z628⟩,⟨Z1555,(R (R Z5621 u107 107) u117 117),Z1555,Z1555⟩,⟨Z2482,Z6939,Z2482,Z2482⟩,⟨Z3570,Z7499,Z3570,Z3570⟩⟩,⟨⟨Z774,(R (R Z4839 u76 76) u106 106),Z774,Z774⟩,⟨Z1797,(R (R Z5775 u106 106) u117 117),Z1797,Z1797⟩,⟨Z2652,(R Z7072 u28 28),Z2652,Z2652⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4043 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5032 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6350,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7207,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4435 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R Z5528 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6686,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3390,(R Z7355 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z657,(R Z4695 u117 117),Z657,Z657⟩,⟨(R Z1654 u95 95),(R Z5664 u106 106),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2504,Z6965,Z2504,Z2504⟩,⟨Z3618,Z7519,Z3618,Z3618⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4862 u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1846,Z5817,Z1846,Z1846⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7092,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3789,(R (R Z7693 u28 28) u44 44),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R Z7743 u28 28),(R u65 Z19 65)⟩,⟨(R u26 Z869 26),(R Z4896 u76 76),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1894,Z6039,Z1894,Z1894⟩,⟨(R u126 Z2815 126),(R Z7124 u44 44),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4114,Z296,Z296⟩,⟨Z1108,Z5239,Z1108,Z1108⟩,⟨(R u56 Z2042 56),(R Z6434 u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3204 126),(R Z7252 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4539 u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1381 91),Z5570,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2382 126),Z6896,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,Z7427,Z3456,Z3456⟩⟩,⟨⟨Z699,(R Z4772 u76 76),Z699,Z699⟩,⟨Z1717,(R Z5694 u117 117),Z1717,Z1717⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7018 u44 44),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3672,Z7576,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3947,(R Z7768 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z916 u84 84) u90 90),Z4986,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6130 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7152,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4234,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R (R Z5268 u106 106) u107 107),Z1129,Z1129⟩,⟨(R Z2082 u120 120),Z6526,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7287 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4595 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5606,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u127 Z2437 127),Z6920,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3524,Z7481,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4822 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z5748 u117 117),Z1761,Z1761⟩,⟨Z2620,Z7055,Z2620,Z2620⟩,⟨Z3716,(R Z7603 u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4011 u76 76) u106 106),(R Z7828 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z5016 u106 106),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1966,Z6226,Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z7183,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4391,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5301,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z6614 u44 44),Z2200,Z2200⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩,⟨⟨Z635,Z4651,Z635,Z635⟩,⟨(R (R Z1579 u27 27) u63 63),Z5630,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2487,Z6944,Z2487,Z2487⟩,⟨Z3594,Z7504,Z3594,Z3594⟩⟩,⟨⟨Z780,(R Z4843 u76 76),Z780,Z780⟩,⟨(R Z1816 u107 107),(R Z5789 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2661 u123 123),Z7077,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3762,Z7638,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,⟨(R Z1074 u117 117),(R Z5038 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R Z6366 u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3114,(R Z7217 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z424 65),Z4450,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5540,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),(R Z6695 u44 44),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3424,Z7378,Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4716 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5668 u106 106) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6978 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7524 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z4868 u76 76) u107 107),Z811,Z811⟩,⟨Z1852,Z5823,Z1852,Z1852⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7097 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3806,Z7706,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R Z7749 u28 28),(R u65 Z23 65)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4930,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1902,(R Z6062 u28 28),Z1902,Z1902⟩,⟨(R u56 Z2826 56),(R Z7132 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z2057,Z6446,Z2057,Z2057⟩,⟨(R u126 Z3208 126),Z7266,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,(R Z4559 u106 106),Z493,Z493⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z5582 u117 117),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R u126 Z2394 126),Z6900,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,(R Z7440 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z703,(R Z4777 u76 76),Z703,Z703⟩,⟨Z1729,(R Z5703 u117 117),Z1729,Z1729⟩,⟨Z2596,Z7039,Z2596,Z2596⟩,⟨Z3679,(R Z7584 u44 44),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u76 76),Z7798,(R u1 Z40 1)⟩,⟨(R u20 Z924 20),(R Z4993 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1951,(R Z6154 u44 44),Z1951,Z1951⟩,⟨(R u57 Z2938 57),Z7156,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4246,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5273 u106 106) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z6542 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3319,Z7293,Z3319,Z3319⟩⟩,⟨⟨Z605,(R (R Z4607 u107 107) u117 117),Z605,Z605⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5611 u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,⟨Z3531,Z7490,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4829 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5759 u106 106) u107 107),Z1765,Z1765⟩,⟨Z2635,Z7061,Z2635,Z2635⟩,⟨Z3735,Z7609,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z4019 u76 76),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1030,(R Z5022 u107 107),Z1030,Z1030⟩,⟨Z1972,(R Z6278 u44 44),Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z7194,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4408 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5510,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2213 u44 44),(R Z6638 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,Z7325,Z3376,Z3376⟩⟩,⟨⟨Z646,(R Z4659 u117 117),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z6952,Z2493,Z2493⟩,⟨Z3608,Z7510,Z3608,Z3608⟩⟩,⟨⟨Z788,(R (R Z4849 u76 76) u106 106),Z788,Z788⟩,⟨(R u4 Z1822 4),(R Z5796 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z7082,Z2666,Z2666⟩,⟨Z3775,(R Z7650 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z268,Z4071,Z268,Z268⟩,⟨Z1079,Z5049,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6394,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3118 u123 123),Z7224,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5545 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2323,Z6884,Z2323,Z2323⟩,⟨Z3430,Z7400,Z3430,Z3430⟩⟩,⟨⟨Z680,(R Z4739 u76 76),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5674 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6985,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3644,(R Z7534 u95 95),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4874 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1861,(R Z5833 u117 117),Z1861,Z1861⟩,⟨Z2700,(R Z7103 u44 44),Z2700,Z2700⟩,⟨Z3827,(R Z7714 u44 44),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36762 ok36762)
