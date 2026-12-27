import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s36566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 999881587628425238) (lf 57349)) (node (lf 1335331) (lf 11543593004) (lf 1335331) (lf 1335331)) (node (lf 119311039013001) (lf 1144040757645852748) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007715) (lf 1130517869235929162) (lf 1007715) (lf 1007715))) (node (node (lf 1138699) (lf 1026922978682372154) (lf 936838889426518052) (lf 1138699)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (node (lf 116562394103954) (lf 1130507969201946632) (lf 116562394103954) (lf 116562394103954)) (node (lf 1126034063100707004) (lf 7305631303900850290696) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5570256915) (lf 954857684640038936) (lf 7969930296323065118788) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 900822185156345914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002650) (lf 134702523662358) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440925) (lf 7453151215494289850380) (lf 3440925) (lf 3440925))) (node (node (lf 837755303000948874) (lf 1144050653250650136) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97926681079912863791333380) (lf 1116998268757950528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 134702523793446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473749) (lf 7969714097152671875092) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 9060565016) (lf 6125057710773940551712) (lf 1597575)) (node (lf 3020202019) (lf 900814488574951468) (lf 3020202019) (lf 3020202019)) (node (lf 113263322349706) (lf 9150621005030519259220) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 5534653800828964536328) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136196747268) (lf 109960491647048) (lf 7453376409769309945894) (lf 81000834017453136196747268)) (node (lf 1433767) (lf 126457259802696) (lf 1433767) (lf 1433767)) (node (lf 121510330671253) (lf 1103469879031496716) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555359906676926) (lf 7305658325498614562824) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5704491029) (lf 17046683672) (lf 8191327260602071187536) (lf 5704491029)) (node (lf 106115691405471) (lf 954865381624414266) (lf 106115691405471) (lf 106115691405471)) (node (lf 139652943691934) (lf 1130512368456482842) (lf 139652943691934) (lf 139652943691934)) (node (lf 3440941) (lf 6051252709085342334988) (lf 3440941) (lf 3440941))) (node (node (lf 103914654638229) (lf 139648446742556) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 954873077937373256) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 1130534359494672422) (lf 7047258185) (lf 7047258185)) (node (lf 3408225) (lf 882806691967041556) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 837764097751072812) (lf 855771897110446112) (lf 2483200005)) (node (lf 95668720124038) (lf 954857684774584364) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436465223) (lf 136347495776342) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 7305577260705321746440) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 136348770959446) (lf 909831590682116158) (lf 1302667)) (node (lf 483379) (lf 14227947604) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151126) (lf 1130512367516958732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 101164197412872) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044749778950) (lf 1117002666804314136) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953575613) (lf 1116994970223198266) (lf 12953575613) (lf 12953575613)) (node (lf 7181492323) (lf 1103490771094913056) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 882806691430170636) (lf 3440961) (lf 3440961))) (node (node (lf 6375612447) (lf 1026906483658948636) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 1117002666804461640) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 111063023444042) (lf 7315742765) (lf 7315742765)) (node (lf 3342701) (lf 8191048005539336503318) (lf 3342701) (lf 3342701)))) (node (node (node (lf 319495) (lf 1138764) (lf 891813892295540772) (lf 319495)) (node (lf 90067113590792198824411146) (lf 9371972904725949218860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1144039658134257764) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 7969669054559328321544) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 1144040757645852683) (lf 972888582535184458) (lf 5436088337)) (node (lf 34638576115755) (lf 136354743648356) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 1130496974890811412) (lf 8120901705) (lf 8120901705)) (node (lf 3227925) (lf 7674755336560062316552) (lf 3227925) (lf 3227925))) (node (node (lf 10330573011789929414664) (lf 125351037157400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624713411) (lf 1144019866924712000) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681093) (lf 1103489671851704356) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490121) (lf 675621314945531924) (lf 3490121) (lf 3490121))) (node (node (lf 14966841503) (lf 9371972895929856196636) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 6040502348) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 138001460822078) (lf 17114718439) (lf 17114718439)) (node (lf 3473785) (lf 855785094336987158) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 85763786211335) (lf 828750302701420570) (lf 286739)) (node (lf 3422904355) (lf 837764094731173932) (lf 3422904355) (lf 3422904355)) (node (lf 972891882211819656) (lf 116554273046612) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811059) (lf 138002266128458) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 102263641948218) (lf 828755801064947750) (lf 614411)) (node (lf 11611185293) (lf 116561118134336) (lf 11611185293) (lf 11611185293)) (node (lf 1531272257522516036) (lf 1130514566271811592) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826975096895) (lf 720650714149552136) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161191059) (lf 1035922479140667416) (lf 972885278631592004) (lf 14161191059)) (node (lf 12953559213) (lf 8412616119798322495546) (lf 12953559213) (lf 12953559213)) (node (lf 14832795804) (lf 1130514567211335702) (lf 14832795804) (lf 14832795804)) (node (lf 3211553) (lf 7231799293808627335180) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 9150620994035402981440) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1103489671985922086) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424599) (lf 828752501322055700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 139647037456408) (lf 738678306798600224) (lf 1335443)) (node (lf 6778363941) (lf 8412616112101741101100) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 125351037190230) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 6124949611188743929864) (lf 1728691) (lf 1728691))) (node (node (lf 774698310208405636) (lf 9060401228) (lf 8781559997477323096102) (lf 774698310208405636)) (node (lf 12819226795) (lf 14227767372) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1130493675819008012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 747672311913824264) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 1144016568389681176) (lf 1071978764487688286) (lf 117108525670533)) (node (lf 140200551866543) (lf 102261695627322) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376071201) (lf 137999044902938) (lf 6376071201) (lf 6376071201)) (node (lf 3424565) (lf 7305631306099873546252) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 7379562406379015110684) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 954873079279550536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 1130512369530224682) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375461) (lf 999900282278887444) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 1026915282369413164) (lf 8191246169420499304480) (lf 11074084997)) (node (lf 1035923583015338118) (lf 94564040491052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 125351439925338) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 666607518621007880) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 126453166162010) (lf 1071961177267748926) (lf 1433735)) (node (lf 102266595197074) (lf 15301640278) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426882133) (lf 1130517865075179532) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 10134634630) (lf 6040420376) (lf 10134634630) (lf 10134634630)) (node (lf 12953575585) (lf 7822320312737077985344) (lf 12953575585) (lf 12953575585)) (node (lf 15504007363) (lf 1130517866417356832) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 999900281742016524) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 8412670146501176623132) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 9150611991234194735176) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 134704671424600) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342703) (lf 7674566193072293806102) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 1138774) (lf 999900283352629284) (lf 1368199)) (node (lf 102816082665643) (lf 1116987273641803820) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 2089211) (lf 5903651732698609958920) (lf 2089211) (lf 2089211))) (node (node (lf 14026940557) (lf 774704900767711256) (lf 114361558171728) (lf 14026940557)) (node (lf 11585104751532957909034) (lf 139653412798566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 103972048106303450790821912) (lf 1103489670777962516) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 8191291192222633558024) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 139646433148952) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 954868681233039424) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 1103492970386636836) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260747) (lf 6272586620770541846548) (lf 3260747) (lf 3260747))) (node (node (lf 2214830105) (lf 1116978477548781596) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745161) (lf 139646433149004) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718383) (lf 1103496271069052996) (lf 17114718383) (lf 17114718383)) (node (lf 3219847) (lf 101165136936982) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 102263909990424) (lf 828753601236353050) (lf 1106053)) (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1144030862041071700) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 138002668781648) (lf 2056437) (lf 2056437))) (node (node (lf 1663115) (lf 1144016569262653498) (lf 891813892429758502) (lf 1663115)) (node (lf 1433647) (lf 12885770304) (lf 1433647) (lf 1433647)) (node (lf 121510599237843) (lf 1130525561388253192) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544902398014) (lf 7674584199774221926408) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 13422362648) (lf 8191291226307494019142) (lf 12013756563)) (node (lf 1564735) (lf 9371846811632964010042) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 1130534358420930582) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 5903651734897633214476) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305586188) (lf 10469605404) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571875973) (lf 954873077803089992) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 1103492970520854566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 7674584206371291693076) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 85771235721244) (lf 8191102054232423186464) (lf 1089541)) (node (lf 125355869642914) (lf 9371846803936382615596) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928551710733) (lf 139646433181782) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 7674476113383164837896) (lf 2007253) (lf 2007253))) (node (node (lf 385041) (lf 116557292945492) (lf 972868785957175334) (lf 385041)) (node (lf 16040583343) (lf 15435874380) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 1130496974353940492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 765686710423339016) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 1026926274868150296) (lf 116558232961156) (lf 116558232961156)) (node (lf 1144019871287689374) (lf 102261695660090) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 193520355442720) (lf 1103473178908606496) (lf 193520355442720) (lf 193520355442720)) (node (lf 3359035) (lf 6125057699778824273932) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939732) (lf 9150449837458353291292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113812943986883) (lf 1026930672914841672) (lf 113812943986883) (lf 113812943986883)) (node (lf 109412288176133265261609034) (lf 1130525563669954602) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506533) (lf 7674737328758622568468) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 999887085186564128) (lf 13221601413)) (node (lf 7046733833) (lf 1144008871808516140) (lf 7046733833) (lf 7046733833)) (node (lf 7449862223) (lf 1117019159478976602) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 6124994647185017716744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 136348770959450) (lf 999906881764573252) (lf 1695919)) (node (lf 20669825044) (lf 17046683734) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882121) (lf 137998105378828) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 8191237149027105013768) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 116554004594712) (lf 48929945346069) (lf 48929945346069)) (node (lf 869299194305118368) (lf 900825485704495168) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 59930430971973) (lf 1103512761327796256) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 8191327223218675843084) (lf 3162439) (lf 3162439))) (node (node (lf 10805829783) (lf 85767947468828) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 9371981927318366765128) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 134706147819630) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 6125057705276382412822) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1677860873) (lf 15436177510) (lf 7969876235535350530084) (lf 1677860873)) (node (lf 837765199679471754) (lf 109963645616186) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027399313) (lf 1130485978969063432) (lf 14027399313) (lf 14027399313)) (node (lf 2056413) (lf 7231817306008113594376) (lf 2056413) (lf 2056413))) (node (node (lf 1319057) (lf 954848888546885656) (lf 130854232637544) (lf 1319057)) (node (lf 105015911276715) (lf 7379562422871689527354) (lf 105015911276715) (lf 105015911276715)) (node (lf 16644776148) (lf 1130517865612050452) (lf 16644776148) (lf 16644776148)) (node (lf 3522841) (lf 999873891047030792) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897410068490) (lf 139646433181720) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1026926274868330560) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130525563267301412) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7674539170375017906196) (lf 3490125) (lf 3490125))) (node (node (lf 106113677910173) (lf 105564659515436) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125765) (lf 136347495645260) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958125) (lf 1130534361507938372) (lf 1958125) (lf 1958125)) (node (lf 3441021) (lf 7674728322658879438870) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 116557292929048) (lf 8191210137324945391642) (lf 1597573)) (node (lf 15235080355) (lf 864785692495446060) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 8486529211176512684116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 954873077803057159) (lf 999900283486847014) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1130484879725854732) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 6272640657369000624136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5704425491) (lf 737304) (lf 999907975907491910) (lf 5704425491)) (node (lf 11732417495893935505438) (lf 102261695545402) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105785658223678075989245982) (lf 1130496975293464602) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 828747003226963980) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 1035937872303718472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 1130525563401519142) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 7305658332095684329492) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630585349) (lf 1035913685531148316) (lf 936849888300892192) (lf 4630585349)) (node (lf 125355869642884) (lf 1035922479140929580) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124497688531386436) (lf 1144039658134208598) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147479) (lf 5682263782215928414216) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 9328869462) (lf 855785095679164458) (lf 1187975)) (node (lf 1417361) (lf 14227783764) (lf 1417361) (lf 1417361)) (node (lf 65427317907527) (lf 1103486371706159116) (lf 65427317907527) (lf 65427317907527)) (node (lf 3383707) (lf 909828288926007304) (lf 3383707) (lf 3383707))) (node (node (lf 47830433718291) (lf 109956263641112) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581121) (lf 1026922976736215098) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 134702523744288) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 828753600296828940) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 8412616103305648078876) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1144024264971305032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176132714901618730) (lf 134703329247300) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359083) (lf 8191327227616722354196) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7231862348606289805445) (lf 13422878792) (lf 8191102056431446442020) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 1116987273641672748) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040730831) (lf 1144050653250650202) (lf 16040730831) (lf 16040730831)) (node (lf 136905708437688) (lf 7231799291609604079624) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214731789) (lf 126452897759334) (lf 999907981276201030) (lf 2214731789)) (node (lf 2031801) (lf 16643981402) (lf 2031801) (lf 2031801)) (node (lf 8120901717) (lf 1130488178797658132) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 7969885227341442498568) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 116555346771992) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 105559156686912) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206628) (lf 1130496975964553252) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3293511) (lf 828744804740546580) (lf 3293511) (lf 3293511))) (node (node (lf 12819095707) (lf 85769021243420) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 116554273030220) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 1130514569895690302) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 828753600967917590) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900799099506311300) (lf 16644137080) (lf 891802893152731172) (lf 900799099506311300)) (node (lf 59926403915789) (lf 12482986042) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 1130494775062216712) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 6051252706886319079432) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 1116978477548142616) (lf 8191246189211708604484) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 864793389076840506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 1130491477466808342) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 6272559594774731063308) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 126450951569432) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042054213) (lf 1144019866924793920) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1103512761596231716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 828750302298767380) (lf 3342673) (lf 3342673))) (node (node (lf 105563922088092) (lf 11543429164) (lf 105563922088092) (lf 105563922088092)) (node (lf 119310502125705) (lf 1117018059967332428) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007735) (lf 1130525565549002822) (lf 1007735) (lf 1007735)) (node (lf 3359103) (lf 7674755344256643710998) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 6051252716781923729434) (lf 155653)) (node (lf 2885984291) (lf 136350985551916) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819716) (lf 136347495776332) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007699) (lf 1130522267282505802) (lf 1007699) (lf 1007699))) (node (node (lf 106507) (lf 1026922978950807610) (lf 8191327236412815376420) (lf 106507)) (node (lf 11611234445) (lf 139650460008506) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 1103489669972656136) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 7674566185375712411656) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 94563771711512) (lf 8191291225207982391364) (lf 10134659219)) (node (lf 12953559227) (lf 7822320309438543102010) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844702937114) (lf 138001058545686) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490077) (lf 7674512144379207122956) (lf 3490077) (lf 3490077))) (node (node (lf 837756402512576650) (lf 94568469331996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 1144019866924826688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 101166210834470) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 8191075026037589147668) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 9329000472) (lf 828752502127362080) (lf 1204363)) (node (lf 368677) (lf 7822320301741961707564) (lf 368677) (lf 368677)) (node (lf 13826089098) (lf 1117009263874359380) (lf 13826089098) (lf 13826089098)) (node (lf 2056371) (lf 5682227753418909384712) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 1026930675263766600) (lf 7674737338654227218470) (lf 95118293049477)) (node (lf 1564847) (lf 13422641224) (lf 1564847) (lf 1564847)) (node (lf 9003002018649834406084) (lf 1130491476795719692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371))) (node (node (lf 5704425477) (lf 102260621656088) (lf 972891875701358672) (lf 5704425477)) (node (lf 140200686117051) (lf 954865382698156090) (lf 140200686117051) (lf 140200686117051)) (node (lf 139652943691934) (lf 1130514567479771162) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457325) (lf 6125039685380314759180) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682645) (lf 837755297698627612) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 954873078205808712) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032777) (lf 138001058709546) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 891813891221798932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 900814492534374444) (lf 7305793446681575456800) (lf 4630683653)) (node (lf 1035923583015338118) (lf 954857685043019820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 139646433312854) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 7674512142180183867400) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 139647037456470) (lf 936853188446388286) (lf 1433739)) (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (node (lf 1777753) (lf 1103492968776024076) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 7453340364479616499720) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 1144024264971190296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691421857) (lf 1144016568390074426) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023779) (lf 1130512368859136032) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 909828289194442764) (lf 3522881) (lf 3522881))) (node (node (lf 2080595991) (lf 1116978477548535836) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1144024264971337800) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693645) (lf 138002266783818) (lf 7315693645) (lf 7315693645)) (node (lf 3211631) (lf 6051252714582900473878) (lf 3211631) (lf 3211631)))) (node (node (node (lf 581639) (lf 14228185172) (lf 909828290805055524) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1035922479409578028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 9372063007504822370404) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 8191029983444245594120) (lf 1007723) (lf 1007723))) (node (node (lf 9731940489) (lf 136348502524010) (lf 111063023288394) (lf 9731940489)) (node (lf 34638576115739) (lf 139653278580836) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973286937) (lf 134702523645972) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 8191264170624869285896) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 126450683002904) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 954868679890862144) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1130511269615927332) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 5903651739295679725588) (lf 3162443) (lf 3162443))) (node (node (lf 8191210140627843104918) (lf 1035913683316555804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333810761) (lf 126450683002956) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 1130534361105285182) (lf 16040911055) (lf 16040911055)) (node (lf 3506553) (lf 936849887629803542) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 85771235328024) (lf 7305631313796454940698) (lf 548883)) (node (lf 6644129827) (lf 8412553061706957799468) (lf 6644129827) (lf 6644129827)) (node (lf 972891882211803272) (lf 1026937269984608340) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 102263910383674) (lf 765703203097755686) (lf 1155211)) (node (lf 12684992653) (lf 12885639232) (lf 12684992653) (lf 12684992653)) (node (lf 1531272257522515988) (lf 1103496267042521096) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 6125057697579801018376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1116987273641295896) (lf 999906876395864132) (lf 10403111059)) (node (lf 12953559197) (lf 8486403096093294919738) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130517865746268182) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7453160222693544607756) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 102265050841116) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1116998268758081600) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 1130511269750145062) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178841) (lf 7010501419716539875348) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 828753601639006240) (lf 1597587)) (node (lf 125905692565667) (lf 8486403088396713525292) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162635) (lf 126450683035734) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224480056518695862450) (lf 7231754255613330292744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907479523466) (lf 9328869452) (lf 8191291208715307974694) (lf 774704907479523466)) (node (lf 16040452267) (lf 704588) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 1103473177566429196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 8781397851398063046664) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 954868679756480536) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200551866527) (lf 1144016568389910586) (lf 140200551866527) (lf 140200551866527)) (node (lf 6376005665) (lf 1130534358689366042) (lf 6376005665) (lf 6376005665)) (node (lf 3473717) (lf 7453205258689818394636) (lf 3473717) (lf 3473717))) (node (node (lf 121506572181645) (lf 7822284264148849655836) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 9150539933640156676168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076801099) (lf 1130514568553513002) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391845) (lf 101165002719252) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 1035922481624170540) (lf 891800694129475616) (lf 13221568645)) (node (lf 2617548809) (lf 1026915279752052780) (lf 2617548809) (lf 2617548809)) (node (lf 7449731147) (lf 1117018059967332442) (lf 7449731147) (lf 7449731147)) (node (lf 66528440295513) (lf 5682272789415183171592) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695879) (lf 7114276871) (lf 891820490707484740) (lf 1695879)) (node (lf 20669939748) (lf 15435874390) (lf 20669939748) (lf 20669939748)) (node (lf 5973401673) (lf 1103503963892465676) (lf 5973401673) (lf 5973401673)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 10604437638) (lf 125351037075480) (lf 10604437638) (lf 10604437638)) (node (lf 12953559225) (lf 900825484362317888) (lf 12953559225) (lf 12953559225)) (node (lf 15504007331) (lf 1103500666699710496) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 101164465848332) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 8486457122796149047324) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 9371972920119112007752) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941733) (lf 138003608961118) (lf 1941733) (lf 1941733)) (node (lf 3482023) (lf 7969714098252183502870) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 1106010) (lf 101166076461092) (lf 1630343)) (node (lf 783720904639398026) (lf 1144008871808679980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 1144050653250650218) (lf 5436448841) (lf 5436448841)) (node (lf 2056379) (lf 6125012661583527231496) (lf 2056379) (lf 2056379))) (node (node (lf 10805715081) (lf 10469212184) (lf 999917876880851032) (lf 10805715081)) (node (lf 11585104751532957909018) (lf 16643981418) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136903762026697) (lf 1130512368053829652) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 936823496263729160) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 125351037190168) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 9150539929242110165056) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 1130514568150859812) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293515) (lf 828747003763834900) (lf 3293515) (lf 3293515))) (node (node (lf 4362346525) (lf 1144000075715657756) (lf 4362346525) (lf 4362346525)) (node (lf 99135754527527676485877828) (lf 125351037190220) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773452495) (lf 1103500669115629636) (lf 140203773452495) (lf 140203773452495)) (node (lf 3375485) (lf 8191210135125922136086) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 109960223064088) (lf 882806692369694746) (lf 1138821)) (node (lf 15235063971) (lf 7379562415175108132908) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 1026937269984641108) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007267) (lf 1130534362313244752) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 900825487650652224) (lf 909828290939273254) (lf 1155085)) (node (lf 3154468903) (lf 136352327729216) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 134699302060040) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 7969732104954111623176) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 622616) (lf 936857581124190278) (lf 14161240211)) (node (lf 35738356244527) (lf 954865381221695546) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087583) (lf 1130491477735243802) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 6051225687487578062860) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397525) (lf 116558702215196) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 109956934762568) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 1130514568285077542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 7969732111551181389844) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 85771235803164) (lf 747685506053357600) (lf 872488965)) (node (lf 1026915284114751620) (lf 954857684640301100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162629) (lf 1035953265466703958) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023543) (lf 8190984947447971807240) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 116557292978260) (lf 8781623047872106397734) (lf 647199)) (node (lf 1433773) (lf 868428) (lf 1433773) (lf 1433773)) (node (lf 52232641470535) (lf 134702523580428) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 855785093397463048) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1035933474257109016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9371810785588751483038) (lf 1116994970223067194) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 193520355377184) (lf 1130494776672829472) (lf 193520355377184) (lf 193520355377184)) (node (lf 3391803) (lf 828752500785184780) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615939724) (lf 9371810766343270563868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007083520195) (lf 1035937872303800392) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609002) (lf 138000118644778) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 891794097059708948) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 12483387450) (lf 828753601907441700) (lf 11074183301)) (node (lf 162734700527624) (lf 1026915279752085548) (lf 162734700527624) (lf 162734700527624)) (node (lf 14027448523) (lf 1144040757645852762) (lf 14027448523) (lf 14027448523)) (node (lf 206716307046488) (lf 6272568599774962565128) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7600842271574581133446) (lf 139647037456474) (lf 107764488405060) (lf 7600842271574581133446)) (node (lf 1573049) (lf 15301640282) (lf 1573049) (lf 1573049)) (node (lf 48934106505241) (lf 1103512759985618956) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 882780300735184904) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 116554273030168) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 1130534359092019232) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211591) (lf 5903633724897170210836) (lf 3211591) (lf 3211591))) (node (node (lf 12819112095) (lf 1144000075715493916) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964745) (lf 1117002666804592712) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 138004682702958) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473779) (lf 7969732112650693017622) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4899151881) (lf 1106026) (lf 8191237164420267802660) (lf 4899151881)) (node (lf 1417261) (lf 12482871354) (lf 1417261) (lf 1417261)) (node (lf 114912791167120) (lf 1130488177992351752) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056381) (lf 7674539163777948139528) (lf 2056381) (lf 2056381))) (node (node (lf 14027071633) (lf 85767678558232) (lf 7453367415764194721854) (lf 14027071633)) (node (lf 105015911276699) (lf 864793388137316410) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354006204616) (lf 1130525562193559572) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162395) (lf 5903624713299868942348) (lf 3162395) (lf 3162395))) (node (node (lf 87421711769747) (lf 1035953265466703896) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734412128323) (lf 1035933474257289280) (lf 46734412128323) (lf 46734412128323)) (node (lf 65428391796839) (lf 134701181108260) (lf 65428391796839) (lf 65428391796839)) (node (lf 3178833) (lf 6051252713483388846100) (lf 3178833) (lf 3178833))) (node (node (lf 106113677893777) (lf 109962706092076) (lf 106113677893777) (lf 106113677893777)) (node (lf 110514274869385) (lf 139646433181772) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958097) (lf 1130514570432561222) (lf 1958097) (lf 1958097)) (node (lf 3473789) (lf 7969876227838769135638) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138823) (lf 9060401176) (lf 7674728324857902694426) (lf 1138823)) (node (lf 12013887651) (lf 8486367059599694495788) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1026937270387376212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 134706147213416) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 954873081494143048) (lf 101166210678822) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 13422477384) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 1130485979237498892) (lf 121510599237829) (lf 121510599237829)) (node (lf 1148555360443678942) (lf 828753600028393480) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1946361877) (lf 15301640216) (lf 8781650087062056714310) (lf 1946361877)) (node (lf 96114251527134608856825886) (lf 1116994970222952506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17047478478) (lf 138001058578458) (lf 17047478478) (lf 17047478478)) (node (lf 3260715) (lf 7305604284502109274124) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230805) (lf 126454307012636) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670170696942895236) (lf 109958276939848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 134701315325990) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 8191102047635353419796) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 85771235967004) (lf 972878685319921696) (lf 1409392645)) (node (lf 6912532515) (lf 94565114150956) (lf 6912532515) (lf 6912532515)) (node (lf 12249124496039062568972) (lf 126450951569494) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800679) (lf 5903624711100845686792) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 125353386082390) (lf 972878685991010346) (lf 1302673)) (node (lf 1581201) (lf 14227816532) (lf 1581201) (lf 1581201)) (node (lf 52232641372183) (lf 1130507969470382092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 936849886690279432) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 954873077803057176) (lf 47830836387863) (lf 47830836387863)) (node (lf 21475369022) (lf 1035930175990972474) (lf 21475369022) (lf 21475369022)) (node (lf 6913040483) (lf 138001058627616) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7305658327697637818380) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 9150485866255372320796) (lf 2214846491) (lf 2214846491)) (node (lf 1035937878814244998) (lf 1026930672914874440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 134703463465030) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 999880488116797460) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 13422362635) (lf 7231889378995314442276) (lf 1105927)) (node (lf 58826892337187) (lf 1144008871808548908) (lf 58826892337187) (lf 58826892337187)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 7305586267904576503816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957261) (lf 126453166194790) (lf 108864000032838) (lf 5435957261)) (node (lf 16644571321) (lf 17046683738) (lf 16644571321) (lf 16644571321)) (node (lf 5973385241) (lf 1130491477332590612) (lf 5973385241) (lf 5973385241)) (node (lf 3326223) (lf 8191246156226359771144) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 1117009263874179096) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570650179) (lf 1026926274868248640) (lf 5570650179) (lf 5570650179)) (node (lf 13134550210374361710628) (lf 134702523777060) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 7674521155976508391444) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 1116978477548650524) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 1035944469373550668) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 1130517868430622782) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408249) (lf 7010510428015306260502) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900799099506311300) (lf 17046757502) (lf 7674755351953225105444) (lf 900799099506311300)) (node (lf 1351139264859291684) (lf 125356808634426) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6107619411) (lf 1130496974085505032) (lf 6107619411) (lf 6107619411)) (node (lf 1941725) (lf 6125039683181291503624) (lf 1941725) (lf 1941725))) (node (node (lf 1812111379) (lf 1144000075715018776) (lf 891820485338775620) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 864793390150582330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1130493676490096662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 828743704692031500) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 1144040757645852696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042086981) (lf 1026926274868363328) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1130534359360454692) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 7305631310497920057364) (lf 3375445) (lf 3375445))) (node (node (lf 864779649745649808) (lf 11543461932) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119311039013061) (lf 1144039658134208588) (lf 119311039013061) (lf 119311039013061)) (node (lf 974947) (lf 138001997692998) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 7969930271034297679894) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 85771235328007) (lf 6125039693076896153626) (lf 548869)) (node (lf 3422855203) (lf 139649520484396) (lf 3422855203) (lf 3422855203)) (node (lf 936859236700815496) (lf 139646433312844) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007667) (lf 1130525565817438282) (lf 1007667) (lf 1007667))) (node (node (lf 221195) (lf 1035930177937129530) (lf 972867686445547556) (lf 221195)) (node (lf 15906218155) (lf 109964048269376) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 1130511267736879112) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975227999) (lf 7969714090555602108424) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10403094675) (lf 94564040146968) (lf 936856481612562500) (lf 10403094675)) (node (lf 12685107373) (lf 900822185827434554) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388194831515674) (lf 1130507970141470742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 666609717644263436) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 97926681115943860034904068) (lf 8486529200181396406336) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 138001058676774) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 720657311219318804) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 136348502523928) (lf 7969732118148251156512) (lf 1335435)) (node (lf 6778363941) (lf 900814489246040108) (lf 6778363941) (lf 6778363941)) (node (lf 13624688778) (lf 1144030862041235540) (lf 13624688778) (lf 13624688778)) (node (lf 1859795) (lf 5903588682303826657288) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 1035937874518523976) (lf 7969885243834116915238) (lf 6346382602072256233604)) (node (lf 1958063) (lf 136352864600136) (lf 1958063) (lf 1958063)) (node (lf 9003002018649834406036) (lf 1103472078054785036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 7674593206973476683784) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 102261695397912) (lf 999913473465630800) (lf 83418980732527781374738436)) (node (lf 140200686117039) (lf 9371900854828492554298) (lf 140200686117039) (lf 140200686117039)) (node (lf 139652943691934) (lf 1130517866014703642) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375413) (lf 6272613637970259607564) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638221) (lf 837755298638151708) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687883331) (lf 8412670170690432434248) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196222757368004680) (lf 1130507971483648042) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490145) (lf 936849887495585812) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 94567328743468) (lf 882793494874718240) (lf 9463472261)) (node (lf 126455045701766) (lf 8412670155297269645356) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449747535) (lf 1144050653250650198) (lf 7449747535) (lf 7449747535)) (node (lf 17114783975) (lf 7969660047360073564168) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695883) (lf 139647305891926) (lf 972881985465417790) (lf 1695883)) (node (lf 12550824099) (lf 139652204838996) (lf 12550824099) (lf 12550824099)) (node (lf 5973401685) (lf 1130514566540247052) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 8191210127429340741640) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 116553870311448) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575609) (lf 9372062984415078187066) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 1103492970118201376) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 936849886958714892) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 1144000075715411996) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 8486529204579442917448) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 134704134553680) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 6125039690877872898070) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 14228217940) (lf 936849888569327652) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 9150620983040286703660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1117019159479009382) (lf 16040845519) (lf 16040845519)) (node (lf 1007707) (lf 675614717875765256) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 136348770959466) (lf 972891881070067792) (lf 10805715085)) (node (lf 34638576050203) (lf 15435907174) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 138001058529300) (lf 8120901657) (lf 8120901657)) (node (lf 3162391) (lf 909801898499457032) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 7114244120) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 954868680159297600) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 1103490771363348516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 6051225691885624573972) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 9150620974244193681436) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 7114244172) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 1103490773510832196) (lf 16040911023) (lf 16040911023)) (node (lf 3539321) (lf 972878684648833046) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548899) (lf 1105944) (lf 7453205266386399789082) (lf 548899)) (node (lf 11208532131) (lf 8486340038001930223660) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 116555346788436) (lf 1663051) (lf 1663051)) (node (lf 13651140118577370775602) (lf 1130525566220091472) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1269899) (lf 1116994971498381370) (lf 855785095410728998) (lf 1269899)) (node (lf 15906218125) (lf 125357211287616) (lf 15906218125) (lf 15906218125)) (node (lf 1531270608053633044) (lf 1130517864806744072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902529118) (lf 828752500516749320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013723795) (lf 12482723864) (lf 8781560015069509140550) (lf 12013723795)) (node (lf 12684992669) (lf 900822187169611834) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 1130525562327777302) (lf 6376087639) (lf 6376087639)) (node (lf 3277089) (lf 7674521151578461880332) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 1144019866924957760) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108012517094375590) (lf 1103490771497566246) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342681) (lf 7231862348601457147924) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 7305658338692754096160) (lf 1597603)) (node (lf 125905692565637) (lf 900814490588217388) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 7114276950) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 7305541231908302716936) (lf 2040053) (lf 2040053))) (node (node (lf 774704907278172292) (lf 126452897726540) (lf 936839988938145830) (lf 774704907278172292)) (node (lf 12819226791) (lf 737356) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 1130494775330652172) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7305676339897124077576) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 105558888153112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299262110) (lf 1026922976333479994) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 5973352481) (lf 1103472079396962336) (lf 5973352481) (lf 5973352481)) (node (lf 3506485) (lf 7674566187574735667212) (lf 3506485) (lf 3506485))) (node (node (lf 6936696433977169445004) (lf 8412580074508629049372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768226848774) (lf 9371900862525073948744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1130517867088445482) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7453367392674450538516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 936836690403262496) (lf 10000375941)) (node (lf 7046750245) (lf 94565114232876) (lf 7046750245) (lf 7046750245)) (node (lf 6375989319) (lf 1144039658134208602) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264484952) (lf 5903633718300100444168) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1433759) (lf 9329000538) (lf 909834889216999492) (lf 1433759)) (node (lf 20669939732) (lf 868438) (lf 20669939732) (lf 20669939732)) (node (lf 8120901719) (lf 1130525561656688652) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 136347495530520) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559201) (lf 900825484630753344) (lf 12953559201) (lf 12953559201)) (node (lf 1035953273856082082) (lf 1130525562998865952) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260741) (lf 891789699013197836) (lf 3260741) (lf 3260741))) (node (node (lf 6375858207) (lf 9150539909450900865052) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 1035937872572366920) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941677) (lf 16443179112) (lf 1941677) (lf 1941677)) (node (lf 3359091) (lf 8191075027137100775446) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 1138778) (lf 7305793448880598712356) (lf 1122313)) (node (lf 837765199746654346) (lf 9372062976718496792620) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12396576851988690042896) (lf 1130480481410842632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25502367852) (lf 828747002958528520) (lf 25502367852) (lf 25502367852))) (node (node (lf 1187977) (lf 864776894657298456) (lf 118759604682840) (lf 1187977)) (node (lf 11585104749883086422042) (lf 17046683754) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136354006204616) (lf 1130514567077117972) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293463) (lf 8191327221019652587528) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 7114276888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 9371900858127027437632) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1130517866685792292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 7305604288900155785236) (lf 3342667) (lf 3342667))) (node (node (lf 4362346521) (lf 9372062967922403770396) (lf 4362346521) (lf 4362346521)) (node (lf 99135754527527676485861384) (lf 126450683035724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452463) (lf 1130525565414785092) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391869) (lf 855766399552307222) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 9060319256) (lf 936849887898239002) (lf 1204357)) (node (lf 11476983971) (lf 864785691555921964) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 116555346821204) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 1130525566756962392) (lf 2007219) (lf 2007219))) (node (node (lf 24740957921293) (lf 1116998270033264704) (lf 936849888703545382) (lf 24740957921293)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 137997836943368) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310388927) (lf 8191093033839028895752) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7748434236364146507923) (lf 14227767320) (lf 8191327255104513048646) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 102260621803578) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523604055) (lf 1130493676758532122) (lf 8523604055) (lf 8523604055)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 10469687324) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276696404162) (lf 109957203198024) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273498697) (lf 1130517866820010022) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 738671709728833556) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 85771235835932) (lf 8781397864592202580000) (lf 1409359877)) (node (lf 125355399856260) (lf 94564040409132) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 125351439925334) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 630578721601978376) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 999890383721447462) (lf 81605370723245044590002182)) (node (lf 1581231) (lf 16643981388) (lf 1581231) (lf 1581231)) (node (lf 52232641470487) (lf 101164466003980) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747780) (lf 1116998268757737496) (lf 116558702747780) (lf 116558702747780)) (node (lf 1144019871287591070) (lf 1144016568389943354) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585318751787155488) (lf 1103475377931894816) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3506491) (lf 8191093036038052151308) (lf 3506491) (lf 3506491))) (node (node (lf 8117414155484147122316) (lf 900805692481929244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 109958277021768) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261412394) (lf 1130534359763107882) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359079) (lf 7674755343157132083220) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 7674593222366639472676) (lf 13221666949)) (node (lf 1400875) (lf 1035922479141044268) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 136347495776346) (lf 14027448519) (lf 14027448519)) (node (lf 136905775325369) (lf 828744803935240200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187857) (lf 139647305891930) (lf 936857586492899398) (lf 1187857)) (node (lf 16644571321) (lf 15435874394) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882073) (lf 1130534357749841932) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 7453376393276635529224) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233367) (lf 1026937269984591896) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 954868679756578880) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1103473179177041956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 6051207677487115059220) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 1026906483659063324) (lf 14966595743) (lf 14966595743)) (node (lf 57729259986953) (lf 1144024264971468872) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 1130511271360757822) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506547) (lf 738672809240461334) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760533807327459983364) (lf 1138794) (lf 882795693897973796) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130491476527284232) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 8191047997842755108872) (lf 2007277) (lf 2007277))) (node (node (lf 1712273) (lf 1026906483658555416) (lf 7674737355146901635140) (lf 1712273)) (node (lf 105015911211163) (lf 7822284280641524072506) (lf 105015911211163) (lf 105015911211163)) (node (lf 16644776136) (lf 1130534358286712852) (lf 16644776136) (lf 16644776136)) (node (lf 3195163) (lf 6051198665889813790732) (lf 3195163) (lf 3195163))) (node (node (lf 102815008792731) (lf 125351439925272) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 105560230510656) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 90168208719908) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 6125039689778361270292) (lf 3211601) (lf 3211601))) (node (node (lf 864779649745649808) (lf 11543347244) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119311039013063) (lf 1035953265466703948) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941713) (lf 1103496271203270726) (lf 1941713) (lf 1941713)) (node (lf 3506557) (lf 8191246163922941165590) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 9060433944) (lf 882790196339834906) (lf 1204359)) (node (lf 15235113123) (lf 864785693569187884) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 9150611997831264501844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 138004682096744) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 109960223178824) (lf 1071957877524906022) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 13422510152) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 1103466580496564236) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555360443678910) (lf 7010510420318724866056) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 46731190542357) (lf 15435874328) (lf 936859780147445834) (lf 46731190542357)) (node (lf 11732696719070832476190) (lf 1144016568389828666) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14966964382) (lf 1130507970409906202) (lf 14966964382) (lf 14966964382)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186381) (lf 10469851164) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 1117002666804346952) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274569) (lf 137999850209318) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 747678908983590932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1116978478823964700) (lf 999900283084193824) (lf 2483134469)) (node (lf 6912598055) (lf 1116987273641558060) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 1117019159478976598) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 6051198663690790535176) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433745) (lf 126452897726550) (lf 891806191687614506) (lf 1433745)) (node (lf 105564794618000) (lf 125358553464916) (lf 105564794618000) (lf 105564794618000)) (node (lf 65427317907479) (lf 1103489670241091596) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211529) (lf 972878683709308936) (lf 3211529) (lf 3211529))) (node (node (lf 10256524826167014998022) (lf 109956934729752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028256) (lf 9150620990736868098106) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1130507970812559392) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 747674510937079820) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 9371846795140289593372) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278150) (lf 1035937872303833160) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 138001998348358) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 828747003898052630) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 622599) (lf 855785095276511268) (lf 73735)) (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 9371981942711529554020) (lf 14966972619) (lf 14966972619)) (node (lf 136905573990584) (lf 7453160220494521352200) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 1071965575314260038) (lf 2214731785)) (node (lf 16644571321) (lf 126459138850916) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 1130493676355878932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 891787499989942280) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 1144030862041055256) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644392003) (lf 105560230428736) (lf 6644392003) (lf 6644392003)) (node (lf 13134568224772871192612) (lf 138001058660388) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408201) (lf 7969669061156398088212) (lf 3408201) (lf 3408201))) (node (node (lf 12819095703) (lf 1144000075715526684) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 116555346772044) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503516619794991923246) (lf 1130522266477199422) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3424633) (lf 7969741119849947774998) (lf 3424633) (lf 3424633)))) (node (node (node (lf 109960827576454) (lf 102263910137914) (lf 8191264186018032074788) (lf 109960827576454)) (node (lf 11068532857727317475340) (lf 126456320278586) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 134702523547656) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 828750301493461000) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 11543085080) (lf 7674755369545411149892) (lf 1812127763)) (node (lf 9224227824150619963546) (lf 9150449853951027707962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 50033349713947) (lf 1130494776001740822) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 7231790286609372577804) (lf 3326235) (lf 3326235))) (node (node (lf 711654513434574986) (lf 136347495776280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412128261) (lf 1035933474257322048) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780423) (lf 1103475378334548006) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 7453205263087864905748) (lf 3391829) (lf 3391829))) (node (node (lf 105563922088080) (lf 125355869110316) (lf 105563922088080) (lf 105563922088080)) (node (lf 114912455598217) (lf 126450951569484) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 1103512763877933126) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 936831192845123606) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155655) (lf 1105931) (lf 6272613645666841002010) (lf 155655)) (node (lf 2886000675) (lf 837764093791649836) (lf 2886000675) (lf 2886000675)) (node (lf 972888033719779464) (lf 1144050653250650188) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 134703731245130) (lf 811091) (lf 811091))) (node (node (lf 352267) (lf 1035930178205564986) (lf 999889284209819684) (lf 352267)) (node (lf 12684992677) (lf 12885524544) (lf 12684992677) (lf 12684992677)) (node (lf 48933972254741) (lf 1130512367248523272) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227967) (lf 8191075019440519381000) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013707411) (lf 1026915279751708696) (lf 8781587035567761784900) (lf 12013707411)) (node (lf 12685107357) (lf 900822186095870010) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 1130512368188047382) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 6124994649384040972300) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 774704903854850076) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 9150611986836148224064) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846534) (lf 1130507971215212582) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359063) (lf 6125057704176870785044) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 8191093047033168429088) (lf 1597579)) (node (lf 827429) (lf 900814489514475564) (lf 827429) (lf 827429)) (node (lf 113263322349706) (lf 9372062998708729348180) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763))) (node (node (lf 702640716170477700) (lf 1117002668079775816) (lf 8191246172719034187814) (lf 702640716170477700)) (node (lf 11745452199) (lf 139651399532616) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 738667312957390860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195139) (lf 8191102041038283653128) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 1116994970222805016) (lf 999917871512141912) (lf 117108525670547)) (node (lf 140200686117023) (lf 102260621885498) (lf 140200686117023) (lf 140200686117023)) (node (lf 6376071249) (lf 1130525562596212762) (lf 6376071249) (lf 6376071249)) (node (lf 3391797) (lf 828750301761896460) (lf 3391797) (lf 3391797))) (node (node (lf 121506840682637) (lf 837755299711893532) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 8486457146985404858440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 1130511270018580522) (lf 61030211084363) (lf 61030211084363)) (node (lf 3514795) (lf 972878684514615316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 94567328858156) (lf 7674737335355692335136) (lf 10000343173)) (node (lf 126455515504774) (lf 954857686116761644) (lf 126455515504774) (lf 126455515504774)) (node (lf 5302214727) (lf 1035953265466703962) (lf 5302214727) (lf 5302214727)) (node (lf 139654621749478) (lf 8191020976244990836744) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1302663) (lf 126452897726554) (lf 104465953521726) (lf 1302663)) (node (lf 12550824083) (lf 737366) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 1103496267310956556) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 855758702970912776) (lf 3195149) (lf 3195149))) (node (node (lf 86871553228934) (lf 5771984920) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389089) (lf 900825483691229248) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 1130514567882424352) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 972878683977744396) (lf 3178821) (lf 3178821))) (node (node (lf 6375596059) (lf 954848888681562140) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1026930673317609544) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 138002669437008) (lf 7315497005) (lf 7315497005)) (node (lf 3309935) (lf 828750302432985110) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 1106006) (lf 972878685588357156) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 9371981911925203976236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 1144040757645885542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007675) (lf 8781325793804024987656) (lf 1007675) (lf 1007675))) (node (node (lf 1187981) (lf 1144050653854679160) (lf 999913478834339920) (lf 1187981)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 1130507970007253012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211543) (lf 7969930263337716285448) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 136347495612440) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 8486457142587358347328) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 1130512369127571492) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244363) (lf 6125012668180596998164) (lf 3244363) (lf 3244363))) (node (node (lf 35736342732825) (lf 9371981903129110954012) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874249) (lf 136347495612492) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718415) (lf 1130512371275055172) (lf 17114718415) (lf 17114718415)) (node (lf 3187075) (lf 999900282413105174) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138712) (lf 7674566195271317061658) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 837764095804915756) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 1117009263874195540) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023669) (lf 134704133898320) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 1144016568994218042) (lf 882806693175001126) (lf 1400971)) (node (lf 8707709974640019669132) (lf 126456722931776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531272257522401300) (lf 1130522262853320712) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 14093884496544902529086) (lf 7305649318299359805448) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161207443) (lf 12885426200) (lf 7969930297422576746566) (lf 14161207443)) (node (lf 864795044787617948) (lf 9150485882748046737466) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6376087631) (lf 137998776467478) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 675616916899020812) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 109961632350236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853765) (lf 9372062987713613070400) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720617126) (lf 1130512369261789222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359067) (lf 7305649324896429572116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 900805696709787676) (lf 7969741125347505913888) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 9150485875051465343020) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 136347495645270) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 7453115184498247565320) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 136348770959436) (lf 8191327237512327004198) (lf 253969)) (node (lf 16040452263) (lf 15301640268) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1103475376589717516) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 8191120055436793167880) (lf 3260675) (lf 3260675))) (node (node (lf 116558702747794) (lf 105559156588568) (lf 116558702747794) (lf 116558702747794)) (node (lf 1144019871287689390) (lf 1035930175722438714) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 193520355442768) (lf 1130493677161185312) (lf 193520355442768) (lf 193520355442768)) (node (lf 3522869) (lf 7969714092754625363980) (lf 3522869) (lf 3522869))) (node (node (lf 8117288054694580748428) (lf 8486367050803601473564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 109957203279944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1130522265135022122) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457381) (lf 7674728321559367811092) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 8191327234213792120864) (lf 11074117765)) (node (lf 7046750217) (lf 1116987273641639980) (lf 7046750217) (lf 7046750217)) (node (lf 7449731143) (lf 126450951569498) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 6051207670890045292552) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695903) (lf 136348502523994) (lf 936856486981271620) (lf 1695903)) (node (lf 169328146415636) (lf 16643981398) (lf 169328146415636) (lf 169328146415636)) (node (lf 5973401625) (lf 134699570495500) (lf 5973401625) (lf 5973401625)) (node (lf 3326221) (lf 7969876220142187741192) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 139646433067032) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526433) (lf 8412616123096857378880) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 137999447556128) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 909804097522712588) (lf 3342661) (lf 3342661))) (node (node (lf 10805829787) (lf 9371900838335818137628) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 9150620998433449492552) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 16845832296) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 720658410730946582) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1677795333) (lf 15436144742) (lf 7674728330355460833316) (lf 1677795333)) (node (lf 837764100167843978) (lf 105565599039546) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448521) (lf 1130484879457419272) (lf 14027448521) (lf 14027448521)) (node (lf 2056429) (lf 7010456377123196321800) (lf 2056429) (lf 2056429))) (node (node (lf 14026940553) (lf 900805692213133336) (lf 122058139566174) (lf 14026940553)) (node (lf 103916399583387) (lf 139654620758136) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564360392) (lf 1103496267847827476) (lf 14564360392) (lf 14564360392)) (node (lf 3326231) (lf 972852293282758664) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897477251082) (lf 136347495645208) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 105559156768832) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1103500666968145956) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457357) (lf 7453178241490100633620) (lf 3457357) (lf 3457357))) (node (node (lf 87045020344130017658339344) (lf 102266124582956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614661) (lf 7114276940) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712428351662) (lf 134703328591940) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3416479) (lf 7453367393773962166294) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 9328754712) (lf 972878684917268506) (lf 1335429)) (node (lf 12013854883) (lf 864785692227010604) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1117009263874228308) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 138003608305758) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 109960491532360) (lf 972878685722574886) (lf 42334217805837)) (node (lf 7449468971) (lf 13422395464) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785989) (lf 1130534357481406472) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310257855) (lf 738665112659066888) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1220629) (lf 704536) (lf 972886378143219782) (lf 1220629)) (node (lf 69823216705583) (lf 1035930175722324026) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 1130494776270176282) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 6272586616372495335436) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682651) (lf 10469720092) (lf 121506840682651) (lf 121506840682651)) (node (lf 954873085387358340) (lf 1026930672914759752) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274597) (lf 1103500667102363686) (lf 7047274597) (lf 7047274597)) (node (lf 3490139) (lf 828753600833699860) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 855785095008075808) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1026915279751970860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 1117018059967332438) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 5534689829625983565832) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 9060434006) (lf 8781650069469870669862) (lf 1187979)) (node (lf 1581229) (lf 17046683724) (lf 1581229) (lf 1581229)) (node (lf 47834326425623) (lf 138001058463756) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1144019866924613656) (lf 1237015) (lf 1237015)) (node (lf 1144019321196232862) (lf 8486529196882861523002) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193519952724000) (lf 1130496975696117792) (lf 193519952724000) (lf 193519952724000)) (node (lf 3244351) (lf 738667311682322444) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615890572) (lf 7822320292945868685340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 927851487757353094) (lf 1117002666804428872) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288167125515646877738) (lf 138001461477438) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342697) (lf 936830093333495828) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 13422362631) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 25841543503907) (lf 94565114265644) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966989007) (lf 139646433312858) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437720) (lf 7010438362724686807048) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1140957193) (lf 1117018061242564708) (lf 972886383511928902) (lf 1140957193)) (node (lf 16644571321) (lf 868442) (lf 16644571321) (lf 16644571321)) (node (lf 5973385289) (lf 1130485979774369812) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 7674737322161552801800) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 1035944469373550616) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 105558888251456) (lf 5033730115) (lf 5033730115)) (node (lf 13134568226422340206660) (lf 1103475378200330276) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260743) (lf 6124994653782087483412) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 1035913683048022044) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 9372062992111659581512) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833839) (lf 1130512370872401982) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 6272640665065582018582) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79174032212100) (lf 16644104312) (lf 8781532974780047196196) (lf 79174032212100)) (node (lf 59926403964941) (lf 12482953274) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 1130493675550572552) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 693629116385280008) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 1035913683047514136) (lf 7969885260326791331908) (lf 1204243)) (node (lf 102816351084699) (lf 864793388808405050) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006204616) (lf 1130488178931875862) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244315) (lf 6124985642184786214924) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 1144039658134208536) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 1116998268757917760) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 137999715991588) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 6272613642368306118676) (lf 3244369) (lf 3244369))) (node (node (lf 88521290514576) (lf 116559775957036) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912455614601) (lf 125351439925324) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973843152) (lf 1130517868967493702) (lf 15973843152) (lf 15973843152)) (node (lf 3539325) (lf 891795196571336726) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 9328869400) (lf 936833391868379162) (lf 1335431)) (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1035944469642133588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 5460866824533992112136) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136398098442) (lf 109960223211592) (lf 7674728331454972461094) (lf 81000834017453136398098442)) (node (lf 1433771) (lf 125357748158536) (lf 1433771) (lf 1433771)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443547838) (lf 7231871349203642138632) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5704458261) (lf 868376) (lf 8191327257303536304202) (lf 5704458261)) (node (lf 106115691405487) (lf 954865381355978810) (lf 106115691405487) (lf 106115691405487)) (node (lf 17047478430) (lf 1130511268944838682) (lf 17047478430) (lf 17047478430)) (node (lf 3326251) (lf 7674539165976971395084) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 136349911810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276696404100) (lf 1144024264971223112) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8121032805) (lf 1103512761730449446) (lf 8121032805) (lf 8121032805)) (node (lf 3375457) (lf 855785094202769428) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 101165808025632) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1144008871808434220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 1144040757645852758) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 828743704423596040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 136348502523990) (lf 891817192172601406) (lf 1695889)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1103490769752735756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 1026930672914726936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 21475368992) (lf 9371981919621785370682) (lf 21475368992) (lf 21475368992)) (node (lf 6778806307) (lf 1103489671583268896) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 855785093665898508) (lf 3408193) (lf 3408193))) (node (node (lf 4228128799) (lf 85767947386908) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 109958277054536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 134703731900490) (lf 7315742797) (lf 7315742797)) (node (lf 3457387) (lf 7010456384819777716246) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 622603) (lf 882806693040783396) (lf 188423)) (node (lf 58827831894059) (lf 9150611975841031946284) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1117018059967381604) (lf 16040714443) (lf 16040714443)) (node (lf 2056315) (lf 7674521149379438624776) (lf 2056315) (lf 2056315))) (node (node (lf 5435957257) (lf 1144040758250029158) (lf 936859785516154954) (lf 5435957257)) (node (lf 1531963) (lf 15301689444) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 1130494775867523092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 8781541966586139164680) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233353) (lf 6040502296) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 1116998268757835840) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422339960868) (lf 1130507971080994852) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457353) (lf 8191029990041315360788) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1117009263874179148) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584176538181550126) (lf 1130525565012131902) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 8191102048734865047574) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576452) (lf 102263910252602) (lf 8191291207615796346916) (lf 109960827576452)) (node (lf 1351139264859242508) (lf 12483117114) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14295916691) (lf 138001058430984) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 7231844327605877866504) (lf 1810621) (lf 1810621))) (node (node (lf 3422773267) (lf 94563100622872) (lf 909834883848290372) (lf 3422773267)) (node (lf 9224218816401005428890) (lf 9371810782835944980538) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844703002698) (lf 1130496975025029142) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391773) (lf 7305577262904345001996) (lf 3391773) (lf 3391773))) (node (node (lf 837756402579759242) (lf 139646433312792) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 97926090784102505085681668) (lf 105560230543424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 1130496976098770982) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7674566191972782178324) (lf 3424597) (lf 3424597))) (node (node (lf 105563922071696) (lf 126455380754476) (lf 105563922071696) (lf 105563922071696)) (node (lf 119310502109321) (lf 1117019159478976588) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 1130534361642156102) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 8191327228716233981974) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p36566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac137826d005203348f452c1839e48da906c1d724194776046866b23b94afe046866b006600d465d8ce723bb04140cc81808ff31fec3fc91dc8dbf1b7c3f486bca57b34642d68d22a2b3456463952bb88b2034a951c44d08924a8a95cc6690cd6077419b52b783b20cda93cc0e324f14ad60829220a40f02ec060920699334ad495b8c99030e327a95bc18d0312336295accdb1a26062c651414580ce07740a2529f85824a7a927d24f0bb7018436b8711016a176c11f52b384c602d49178716a56336ac8ca8da8a55f33fc6708c7b255b053c09e52ab83ba4a9a954c70b0d7f1f5c35f52a780ce052a952cc89232a321a951cd93232a363a950c05f016a494c0a1529f8596472c175529d8ff61cc26fdc5770afe37ea94dc0f303f94a660678336a52f024421152958596476c3275293811602a2948c4af18594a3e0c2816ca51b011c03c528b9b2615fc6f952898fd21b1a943cd171a4615fc8ca8d20a28b183433691450f991ae635c8690a50b013c05252838fd21c5a940c46124c949fe0dd8189016a026c93ec6d10fce1b1293dc051015149e60458045014949de3398671008a011c0da526988a649a293ac44b089e37ca359c75b016a1acc36d52738daa02d2938c0b507521b54937c7d70ea949b603080631b1d49ae1008270a4d3022c211526786b212ec1d752658cd21492931c02904e14836046920ca4c346546fc525f8dd204f2928c0fd24a14976335866903a60cda92dc04700ed496692980b4a4a3494405a52578fae1ba292ac06900ed494e37487d70da9494636b924fa30604f2926c5ad1a11492e04280871a314926027822e8dcb1f9c37246ad80be1ab2923c0b52417482c35d5245855a490e03482408df31f1437c4d639ac631dc1e48d66a4830ce40f7523f8cd619a41a2832ea47b0ce4197523b8116029a91cc1c3027948de0ca922aa46b1fa437a5233841e09c23a8c7e70ea148c637a922f8fd21b4a916c1d30cd619a4151834906651aa607e805f0d5148ae3359229811a05fa904d2090312022c66a522781760af2912c66b0cd2074c1a383328d5b03f405a86a98da61b5435486ad0dea1ba40b6850d027d488e3358669066d48860ec91e8a43f040c0a2521d8fd21b7a90dc66b0cd248661518336847319ac0478238a2f302448bc521389f6484a90bc04500ed48563fe87bb8fde1eea909c4231c154836335920c84730aa413642318462005c11c521187fe456a907c08d241b042c0c1520b8fce1b42904c185030e062467a8cd5240f01340525205889a1124901cdff232a382a900c66b0cd2031c0648336a3ff19ac334832f068a374a8fec66b0cd247ee05d80bd066d47e603482ad23ef083412051f58cde187c3088049009615b28f9d13b0c9947c6035835f077547be00c91ed805a08ba8a8c04b22a11ae63fc86b90fd71fac33651eb81d601da8f4c66b23cf02340c151e588c21492198c4d114a10cbe19880cd065d478e2f0869ca397472c3984219842e086431546578c5a13ac32b51e18f06194435bc6b70fc5477e0f485308b3318dc2cc864ca3bb18d48e651db8fb61c9e3f787268d6b1f7435a874106751a96352877308d9476631f83a3097d473e0f0833301a2148a299c66d0a66473c3f651d7842600ba8eac1ed0679474e29791d18efa473e3f787a0a39b198434851cb8ff61c928bec2cd0e5319b48be8728a39311a42fb47d18fa218323bfc7df0efd471e33486410d3947163168643068a196239ac7970f4e1cd28e1c77b0f1f1fec3c751c181e20af28dfc62d0cad1e1e3fd8786a37b19ac17d82fd058a09aa8ddc7df0e5146e615d82b501a546de014802b0a9946d610e82ab04d546ce1858680a3630a9c13551af8c9a46b629791ab8fba1f7c3d151a98c5e159c33d84a2a34f131c8d2c4770911468e00a802b072d4686108820f231d467e17d918f011e083c154826aa33b11848b5519b86460bea8ccc065232f03b403b51958122116c1b38426a327464c77383cd1db1464e8c48eeb07a23b5a8c8c12b005208d217fc66b060a0bfa8c7c66b05fd463605d80bf0a39462e05f80cf03ed46261f183cb1db9461e03583b680f30194075807880030014001800108820f2c25883a7027e46163ab91838f8a1baa8c0c0c5019600ba2afc55f22ff19b43d6917d8fbe1fc2109c211042618aa8bdc06b08b60eda8bcc45d084d45de320851aa2eb0194079840100f145ce2fb82a522e31194069516f821212028b6c45722d7075428e516981d607440fb516781d645960328076a2c703ac03283ff00f107fe081812c83f307fc05d81f88cbb18b432e51618c5a190432d515f819a07ea8aec6690cd62d0a8adc06501da01ea8accc8909f632428abc1d503ed108604883610841147e22a806b07de0d7c1dc451b8a3e033c28d515583aa148622b8520a2a7019422a83f70771454603280ef07fa01e2210c4530841453e336833b0fda1fbc39f514d861a1a028a5c665082a16fc8a4c4ff228f19b43c791458ff61faa8a1c64f0ab21f6c3d5c7ef0f55450613d913f8cda1c8c3e587f2a27b199420a8504a2771f6489cc7fb0ff144de31c84d50ca144d6089817ca267168c270865288fb11f423f802ea2631944897c5ff0595092610a82a7049144b6332850d08f613fa1f5c4cb08d60faa895c4cd09c22a6a1f5c3a307d5) (ReplayFast.packedGroup 6 0x9cc04c8ccca6a3076c9a78e05232a37e4220844f1c1a17cc70c534f819e03343348447089637e470c934d8b0a17ba951c5ad1c09362e209934b254617540e78d3302a607646c392c102c60bac0dc805d010e0a5405a86d10daa1f9c3eb86bb0eaa362c6c985ad1b42367403a83e70be636529a5c033006a32b48ee8cdea693017401c83e100e9362e20992a30baa033c060805d232a109c6c7835306c212ec1d383c91b154d1e2248451089a48142f78585268b108c6f9533f853a36d2999c5ad0be6354a6b1c0cf018201740368d6b232a109c6b3835306c212ec6b183a6a6630f241d44b298ae2090a2ead20d03b6343499881d91a0a104c67e930d19fe0a540e78cf901ba06e402e8087016a1b643ce87c7019a031c2ea8cfb041a090c2b88b291a2217cc2958d0a96531a2c2ef45d5a41a0944687441382c60bac0e781db03b248340dc80cf019a030402e86690cd6175467c8d051a1a037414c933126662ca405a8c9b0da21b4c36a80330fce1fa43eb86c50d4e1c3c1258cfb04de33fc1038413047e06042b881850bde0264688825d0d162a0a99ac451240917560ec824f1bc24cd406681cf0496093c99b816305d6076c0dc80cf00ba4cfc2ea87c52686073c0ed8d4f2682385a9a1c6690cd62b6c18a8a78a6831bac0dc805d02a614340a05335839e092c1279337266a4cfe6bb933d84de36ca99dc7c50e714ce669b826f1a5d4cde06e8d4ea66b058c17581cf03b606e406780cd00ba17543e286eb0e1a353c920c1b9018201743358153027a07bc07b924099af093c6f04413a41a073c67c80cf018200ac07b8105084e003c66b8d090826063404d4b29a41a076c686933103b2341414c81cf19f203740dc805d019a4ccc05a86d10fce1c1c8ee8cd702b2092c67d8b2925094cce043808319fe4c6c64d53318892113468491951a0d49060c28180965306140e7920d037233ec67c924116511c460dc80bb019a19cc337828f1a5e490415e45d58526081c04386690dae1c4405a823f0ae217542f792051c314b7e334866b25bd4c1607e81c3010e0b940b59305265f495c37b522f801e02d491786a68e3b1e7438e5233811e48ca996c103264d4cae15285eea64b4c94695426f841e09ba994c06702914c9e03381df028d4c961728db4a63307140429318a63f019c081931e8e971f5c3a55323853e35fa990c067263f07440a3531d8e7a1d6a98dc08b0cd60a0c1365319863205ac39d879d0df5476e8ed92c6a4fb49f405a5317841e08ba98ac7e926271b4c05a523185ca02d4918816aa6230a942fb52c181ba035c69992c119594c3e07d80f91a2e483467e530d811e188266eccdd067d32de0c28189250a32da137c66b011e0a0413752f5829e4bd2985c64905b14c2602e80d7013201d4983c6bf0d914c1607e813ca6070b94130530188f6143428052ff80d2457297ec08704c105fe04686730ce219ac15082bd0176039c0bf91e9020a06da97dc08d0ce619c4335801500a6013c0c08183039e06da97cc31506754bde14f82708c4319ac31047338fde1cca385c05d01ba06f40f7813d24ae1c2a97ac15919f147ae032804723d54bce15b822ea5e31de4973c73d0d9d4b76035845506be0eda366c71d0f3a1b3296bcd152593039c14482bca50b022c0738289250933763ee874099b3093c6944621842a0a9c13842eb8ce633740f282eb25ba19c40d8899d1932039c66c891f0c42056463942eb85d62bee334851a85d70bac96e8cdd15f64b9c679814d123d2bee3348aed15ae483457d92c903b6144468652c983ca4b5a57dd20d25922bec67d8223056e2802358c71d001e1e7435852ef9a1a1a2c68852ed85420902974c64f259f19b43ed87ef0fd9482e39587158f961c5266eccdd25d1339605a920b00e9337696e82eb25922bec66e834f19c93376175891f19ba4b2457d814f069e4b3a66eccdd0cd22bb456b85110a36324266ed2dd01d6188643986710c22188448f80770092012c8fa84a915be2b04113811f19b94ba643a92dd10e619cc338866b1a26336c9068cf925d231d4076807725d7005402281b703014ba60a7891ea5bb19a433592dd011a4834082818123d2064c0ed891f25b64ba4976815325d63532976d2e719214bae576851115ad4ba668692e7959a19a4576851715ad4b962868c56a5c74b8c67c815f18e14b8e0ab815518e94b7617592c915f647dc67b891f25ba31cc970c065008e465a96ec1531a360d3c68952db8176031c92d51f780ce040c0a446b78d6e1e0a8aec2a123ed1cc68d5853085d719ac17592db25a234746db873119ce2494169814d069e34f2398c66b1662457408291e903b61cc46ef52db85d619ac334832f25b64b7496fc1d924314b7633586730ce2346c66c83470362269c08d8924a5b74ad496ad23f1a352ca63398671019a02ec0e792d505791cc628b8b2885d7184430f865f0cde0b0417587310ff61c94165821f044e15a456f52d98c6a193a96bc08d0cd6060c0bf86730ce200a400a8105045e4b5614481b68f231fbc3c852d38a6246ac32847dd8fbe1f72968cd1d241a3412967cd03241a346a3bec7ef0ef94b3616082cca59709c46d252c9867219ac9648a7e95f719ac9648afa9673164c59c52c98cd22bb418a8a908d2318f428a8690a58f0b0416552c59bb2112c6f152c3811a)) (q (ReplayFast.packedGroup 6 0x7440ee86a9019a030433581491b42354c6f18e19240a36d4138820f049635ea902c1411a5602140dc805d240a02d436987e90e2e1bd406780bb01820b94103826104e64824909816e8293362c2ea81dd0d5205040a48d991bbe349c97d8db105ca4cc4225844f24c349847025331a5f636c410381411a4e02140dc80cf0182017405a86d30daa1fa43eb87170eaa099c2d68e05232a109c6fc835306c215fc987d3311bd94bee06680c10cd609c4654c20f049635c20a4c4511b1605040dc80cf018201740a482eb1a2e32a49258d19257a02d42d69195084e1b549438d2106a60d843eb8d1f0eaa4cc2654c141082709bc1258d14829317540e880cd018e030433592fb082634dc13880290291104e2288d8b0372017404280b50daa1f5c3aa92fb261e1b443f386c50baa07440ee8141019a03043359341268e4d443458ca909f636ac136931b04e6104c6625351810a0334060866b1b4a09b498d8273082632ea654c5d503a2033c063861f0c2e14a42958ca91b5236bc6d683f5269716241de4ca98282033433986710cd24c6c13781b313ba06241258ca8a68f19cc33886691b0e364c6bf868b09f64c6c0d98cad031227729a0c4511b1606e402e8085016a1b543eb875525f64c3c36b87c50f361b4c3f487650baa077430f86170cbe19a433583a10b224d046c38d930d1613ec1ac841f166a146462985410b4e0b8c25c84b322894d0622881b900ba021405a86d10fce1b1406680c10cd615fc99b826d263609bc139824b082632a299bc6691b4a36ac34584fb18a54c3e06780cd01820174335840d084e00b41a9836104e2369c6bf930f25614bee2288d8b0372017404280b50dae1f1439c86d30fd21d9438b85d503ba033c060842325f54c3e2bf9330a5f7021422881b90cbe19a433592fb1b0e336c6ec84fb0e2316b4598826318ae107420f82e70d0a1c4297dc68b05ca0c722edc66b0bb634f292ec5ad1661362e2ea81d103ba1aa40a080cd0cd6037406b80df1a2634f46a68d531946352498d92691a6e176e6a382e50b5a13ec59845d58baa176a57bc0df0be6342a388c5c706b60d748a246a98baa077c2edccfd049e343a2eac6a90e22362c92e8141049e34a4127824b053206e406780cd00ba19a4335808515ee4cdc99c820705ca2a0c18c87370e721f5c3e2870f0bb608fc2ea8d5295ef092c0ea92590cd22bdc1728d5d069e2a2c2888a949abb368c1378d5c95ef19ac57b8a78a5eb16b46d24239856e08e2965c1d503c234f26c5cd8b24bb1c4435480cd049e378492e8d4e8f9f1fbc3e7860ca583377c92e8d4c9b171c446c58afb24b3093c70b5241840e0b948eec27304c1362e9a1866915ee0c5457fc50d15a12bde334866b1506145c53b47118d52050406780cd018219ac68b8d3324ba07546c38d990e224d0c27d8d93232a109c6c7802d097609c46bf82e514ed1c463548d3303aa366406681411a2e033c060866b0e2235fc138826d005a109c6c984fb056e2a2a388c6a91a6607546cc80cd24ba361c0a08d170cd219ac172871115fe2be428b8af68e231aa4699834f1b091aa638886a9247e361265bc05302551aa60f0923f1b961aa41258d5c8d53050468d808502a603740dc80cf018201741378cb71b461aa414980b50892108c6e14cdf85ca0c6266dc0cd018219ac100820725951c460f2813702822bec0f1470d819e02ec239470b830e06246738cbb009a029a209c033082517562b885ee8827062404c42599b6a09bc6bd41418372033c06680c10cd607640ed81cf082617540a092c11b0e3664699934b1b1635fc961827104e600a40168181084e06146c9808904b24d0c9a0931b0f8a32b4365809884b3054c9a592c103de1c2c386930f0f8a337c36591dd013232b20a0c1cf019e03340608669261a4d4412c9347028109660438083011234dc6588dab24d21b1a0a0d351261a17540e781d90372017412c8da51a6e03740a98711016a1b540a087d70006497a388d30d1a6e0a746da85f30d8f14ac6d641418baa073c9868d3702a603749a881b901760334060805d0cd61b4436a87e70fae1b1438386e9027a490407b83390302061415e814104e6026212cc5d5039e076490681b90182017433586c704b24bd40a98d3d0e22336c14a8033020a02d40c086d1030a1f9c362809904e609d497d8d2e84b31b1c2ea81d90372017412c8003257e04f414a925884b31b1c9a885d503b206e406780cd018e030402e866b04b20604014802b01ee109c09e86eb0f8a1b5c3ab80b5052a0a5c1218dd91bc615c42c292671bad1b1e06b86c684b34d440e781d90372017412c86c7028202d414a82971a7a378c9a9c5f3266714ac6ed41418baa073c0dc805d0cd21b5436b87d70f8a1ba409e814101f21c449a0851512e11c4665191dd19b51b1e0b182eb039e037406f8d49194649a49998d4684b30614986816305d6073c0dc805d0126035c363827304b209d405a86d10fce1c1c38892fb841a4bec11746c781ae4d442ea81d90372033c063805d01324c2436486c707821f5c3f486e90da6050405a84bb052a0a5c6eb8de30b0a0ef29a8d30d0baa073c0ed81d9037202ec06680c100ba19ac6ef8d4d1b6203740a98087052a4d4405a86d10daa1f9c3eb86c50e0e1ba4920813d067203dc00180f9030233cc15e818523ba) (q (ReplayFast.packedGroup 6 0x9040a0930d249606e402e80b50db648fc0ee91ff2546481c69d919502820524986924b0372017405a86d30fd21d9436887e70d760904681815326ca4d746e15365819e031c02e8353000a0edc1e08074a54712f46de520782921c2e9868da28db71b4c3f487650e2e1bd492581b9019e02ec36d816f02da002c38582e51bae378c8ca935d1bb11c2e6d48d371b6214ac2948dad1b5e1c1e1fa84728db706e405d80c1030a1b6c90387070e1634f2383c6690cd60b943838b3516624654904c68b2545481e6a98de324120b9413981710012098236dc6691b4a34dc6d88db50d1607a44b846ad8db602d2120c4bd02820524986924b0372033c06680c70182017435681d303aa4ddc8ee9375269e02d436986d70fd21f1437a87170eca1ce49038241232a48f417293451c0a1a2c18e534585ca082e32f86690cd616b427e935116860994133841b0d0e082a947cd0d09f6342291ece1909f6480a120cdf909f637cc1208426a40f052406680cf097a1ab40ea80c1269a37e427d9344a3bb477414a82971bae4d346f151dda61a36946d4934d2665358e999928e8d5b2bec3564707830a350c0c3818919d63304942920723ba359a356c4bd02820524986924b03720174334866b26ea4d3c9b281e326fa47fc14b80b50da21f9c3838d630d5a343491e8d4c8d5b358c0a4930d097a4dd40a0936503c64df48ff8297269e492c0dc84fb26fe46546a386ad1a114dfe25e814102924c3492581b91a86341c356c1530d59358e0a08149261a492c25e934f037201749ba936503c64df48ff8297016a1b4c3f48717030a059c6b1937f1bf1358e0b3818502820524986924b097a4d3c0dc805d26ea4d940f1937d23fe0a5c05a86d50fae1d5436987e90e2e13ec9c191951a8e34240c3818919da3314942920704e6358a9c1c4fb019e4c3a9bec1490282078c91f84bd019e03349a68dbca6cb052425e934f261a4dd40a0924b037201740ee937705ca0a5405a937d0da61fa437a871726f605ac004826104ce09cc9b28df91c324654951536582820524986924b0372017405a86d70f8a1ce425e80bb019a13ec901868b26ca0c6a9a7c0cf019a4e0499a8df9269e4d029c0d34d0be637e42218df6a6fb06140a4930d097a4dd40ee9377052a0b940a0924b0372017405a86d30dae1fa43e287170e724dec9be8df91c324dfe6a69195030e06247028cf3199a16b4903827304c94df69bb829505ca13ec901868b06364df46a191950bb54df6334866b03ce24a29bdc4bd0292033c066934d0be64de66fc8d430a5637da9bbcdd71bbe465427d8dd8a6eb4ac427d8db0a6e716b46ec528f9b4a0a5c6f1523d82a648f40f74dd5884e4a3c1b08dd4a5df492c334866b26e62cd40b880fd25dd4dce99282e519fe36c434584bb0a3135ee05d80c10155358e0a08149261a492c1308265040635ec6b885ad1ac54dc624f84eea6df127c27b536d829e04fa8eec20323b94dae02e8153027d12f625e814907420334063861f0c2e161c123536980ba02d436a87d70eaa0f241aa83a926cf15c4123536586720af29b1c6690cd62cd459584fb097634229b0c149261a05049afc2eb257a34aa9aec5ad083d4d5e57d8db0a67f19a434584fb13b94cce14a933ea51f1b543eb875506a600b402e83c916520ea225ec0cf018217cc25e8447088245762118e00897b033c33480cd0be617bc2b8814902824c3492581b90182017494784bd1b66384414a83cf016a1b543eb875508460ea41ac8e08897b4a3c0678669019a17bc2b8814102924c34060805d07aa457425e9333075a0ea425d835306b2109c68481d11a8d4cce92581b90eaa1d5c3eb87c50daa1bac05a82951a6e34640e88cff01fa12ec0a144bd80ba033c0dc8149261a050492580cd0cd217bc2b8928f07aa4ccc0ea84bd1b614cce8ae805d019e06e40a4930d0282492c06686690bde15c494783d51a6e12f614a80b50db64c7425e515d80ba033c0dc8149261a050492580cd0cd217bc2b8928f07aa457425e87550fae1b5405a82950a3636c225ec05d0cd20ea41ac851b097945760a485f3018e14ac128915d1ad94b562958d24a51f050494792d51a394a3e0678669019a17cc2f7857103724a3c6f08e1103a607740f083cf1a9e343c9ab8e16a51f033c33480cd0bde15c40a08149261a492c0dc80c100ba0f5499992cb26ba34f40e88d0501fa12ec1d687530fd21bd42118db71bb20d3c27d928f03f14d7691f81d31a754b2e9658ddf03a63532999c6690a364ccc9adcddf247e372a999c3d5019e19a406685f30bde15c40dc933303ba4d6c9abc0fd26ad4d6e0f2814103c648fc68153598d7e1dda9abc05d02a612ec09f91850759082e105820926ab171c8a2534d8cd24d329a8c29505ca002c0068171082e099a120c02d04814d1e25d868b16554c3e94b8df2897b033c060805d1c0a46542138df906a60d8498744b58d1603f427d85ab0b4e05c428c82e3097a12d48a25341a32a381297dc4bb254149d693a8dff088e382a902cddf03be3412354c6d1016917569348dd8829317540e892fb1a661aa46cc920502914bee97d86a924b14cc606f85f31a914bee0a485d503a2093c6a785f30a563842909d1951bad48162f9852b1b2905262ea81dd0292362e6c5829b053a361a6c5cda10532378a0a4cd8b0baa) (ReplayFast.packedGroup 6 0x114c98d8cc8a4f7099444780910cd649ec59492b8a68f00cc04e52b98d16099499a8085038e0c446c5805d016a1b643ce87c726ea35fc948c57f0bbd49ee048866b1b6a2ca61388929805a1092447c4fb111e24a41518dd89253099427d8e0b0d162ca46d582e5111e0a4499a81c7010a017493d80b50cd219ac0388928a4f71a2c17281c70dae1f1439c831c96530a7c4474891816a1b643ce87c70bbd223e594826509f6382c01b86690cd649ec95c92911b5619a433582e50d16224444780f501a54ae613284fb24f636ac59480370cd219ac57b9291866e376257bc4551be6032c172814b15ed4966705861f0c2e19a43359258a4f713ec0a052598b224a2c59f515da2ba38020a0c66b02812ca613289258cde17da132c1490be60a944928e0d006e19a43358265165236c492c81c52521496633489251c0a00dc3359223252137b621f805d06b237b2911c6690bde15c421f80df010a017414a80b50da61b543f487d70dea1c5c3aa9351240237e49a692591b31480602e8ded879e0ea2594c9250cd6023c5944265924a381470682651bbe33e601b922284cb24942318df9079e02fc062843f01be33e4042805d038a32a46d88295016a1b4436987e70fd21dcc38b846d082a10a421682651bda3334139927a995319ac594c6211951249615285f316524a5c49284fb1bb23804916915d8a56351a701d20123712ca667c892509f6118c22f8df31c0614449b149258be605244928295257213ec0e38cf9010a0174334928f1c0203f406f8443016a1b4c36a87e90fae1bd438b87550e1e05ac59485ef0ae24cc46f9934d1b26081c11f4b299c02110c06280cb017e118c6f983cf1652457413052b98be633e44928295029213ec0e3808500ba19a470080df088602d436a87d70eaa4ae42f78571266237cc9a68d93049e3822998c44300ba0f3c28683aca573021427d8e0101be071c02e8443016a1b543eb87550da61fa438b86f500ce00dc06280bf08c637cc1e78b2904c245740b580f7028d2ca602e8201001a081c1d48b291b2545760c28273015619a43358cc5012e144458e4141811e18840a04cf999f24ae4158915d1bbd4ae601b86690cd64574948c3371bbd492601080d299f3052467c84fb006e19a43358dd905620cda8aec66b05ca36c40478621055632a61388ca91b31385694b8dd89c07376415892b899f30b94492c4fb02921b6e3358dab011e18841558140896b116430f86170cd2023c31082ab048316342f741498122117c211414184e2364c107824b1ad500de0a0824101ae037c01b8c9f1a4a49a42f99360806f090406f8149019e033433584b503a6075401b92970db6176c4928cf91bbe381470c82e524b933e633486db0cd633e46eecb350a2a2c9a67cc925019a033c0a4824101be00dc2ed86db252e12d40e981d105ca34146f18dd90b5a33e49488ddc99f312d40e980cf0482037c01b892505ca376c67c8dd6924b033406781490482037c01b85db0db612d40ea81d303a24c3406386691b4a36a467f8db11b6a36b43458c31095e36bc1fa8bc3076e0d7c6d383e11b651b6e12080d701be033c01b9297096a07540e981d102924c3406686690cd64ddc9ba86db05ca176c91e89251c0a1a2c70a8e03095e2caa70ac037019e090406f9297124a380467c8df2924b00dc25a81d5019a033c0a4824101ae037c2ed923d261a4dd40e9937705ca074436d866b09f616b46fc915d1c2a055c492515d8482037c0ea8e0d019e33e605d87068bb74d342f98df6806f12d40ea81d303a2090406f80d702924c34334866b0bb600dc8ae924905ca2cc45938b35254616b43458af719f23432951ce1909763442924cddf1a0a378c6ed8cbb097649a49b98c2ca2bb19a46d28cff1b6236d425d868b186100de2ed84b503aa07440e9824101be035c0a4930d0d621b6c2ea82e519f200dc57b4cf9993633e4681cccd24d2383267cc6690cd64d1a64dccd524d2384a57bce0b1c0a1a2c9b1403782924c3412080d701be12d40ea86b103a6175417281d10db603f42ed80b10282492c066835909f6386466685ad006e35c494281f1259117566ef8ddb197613ec2ea46dba51e326c9348d0a8d6336c46588dad09f649a46d545db896a07540e881d30482037c0a4930d15ee12f42ed85f30cd6376c70682e509762c9a2edc5f3096a090406781d501be030470684fb22b912f62f98dac896b090406e84b5247e34ea25ac24101ba035c65180df1a9249a46a38149261a34dc25a8d530b5a19ac69e84bd05ca2cc42088b18897b090406e80d71946037c6a492691a8e05249868d37096a354c2d680b10282492c69e85db05ca35340ef8cf901fa00dc697820d0512492201bc05d006e080c3588266896b090406e9330848305240a080cf019a12f41208d21232a4d349b04241897a05040a4930d249606e406780cd00ba090436d81d103a607548ee934f016a1b4c36b87e90f8a1bd438b87650f364a8c9a692a3232a197c33484b5240e340c07e817105ca0b9c6ef8dd90b5a4d7420e8c57001a0d6c1ae868526aa098a903cd11240e378a25ac65f0cd236949588cff1b6236d434584b518ad4a8e6838da91bae481e07e82e502e1340e6828d0926a24d7236dcafb02924c3436d937b019a033c25e91dd23fe0a5c91f8da28db74dec0a484bd269e)))) (q (q (ReplayFast.packedGroup 6 0x9cc04e4ca9853202fc0628085085210b46f38cc104ce01446d492410151052e0b2808500ba187c30b8669074211041e7814b0482362c2c88ca91bbe361c67c81c70afe02d462986d50fae1d5428a875a99530e840a582411b160f3c2208165010a058c01b805d038a02d436986d50dae1fa43eb87c50dea1d543cd875b195203c48ff8091084e008401580d3053e051c97751ff8daa1f5c3aa86d30fd21d9430b83a10c3e16442208165010a47fc900931b251615fc20c935d085a32b66bf826719594c6e36a87d70eaa11040b286170742187c2c891ff24024b9e6d085791c3947fe3348359074a3814705868b18a532a61d082410daa1f5c3aa86d30fd21bd436887e70d76071467e9297079e110465492010afe4c6a67ece1919f714ac6a94ca982ca021402e800500160d6403a816d03d2351a3adc3a1074e0eb41a9835924ca4a2c705414b879e11041d08165010a017430f86170cd2052c6ef8d87038e1d6c67c8d8b0b2215fc05a8c530daa1f5c3aa851507591d6e2208165010a017422f8dd906b21d6c6f685791bc11d6e3a987550fd21f5c3b286d5083202d421682930db732ec1338da4829711041d08469010a00dc02e81c50296362c23380b50db61d6c06580c5028e00ac212475b810a071402e80b50dae1f143cd86d30fd21bd406880c502ca058c9778ca904de12ec67d824b19f91b6e36a87d70eaa03141e7844100ba47fa0a5c1c501a2032c0628441010a00dc02e866b0db6052c05a8295053236646bf84bb04e233f4014814682971b6c22f8441006e1b4c36a87e90fae1bd43aa8de32402343c065814a8db7117c0e280d1018a0f3c220808500ba19ac9a280b5052a0a6436d8d7f06b2099c13683a7195a09cc3ad842d25ce4d1a9a2c05d0da61b543f487d70dea1d546f183a6a63736642958d329a1f343c2bc8d99097633f2687ce170976343a6f1c1c502ca0214005835902e20b9436d416582ca19a401b8de30a494ae61a9835924ca3802948c6690cd606ec19b8d3ca4f719a48aa922d1bb5499604884269bc70594232845712492c5e2e98b169b7b16b453f4d9d88ae11846fb4d0380d20a840694ca38cd2326c8aa8d3704ce328a64dccc904ce36b259fcdb504ce3352120c61f0c2e19a4120420b8dea1c5c3b2820a96530abc9a649298c3e185c33482a50bde4a042c646d98db21492447c5f3049e384236cc46108ca37fa105c2e5052a0714042820a84830a94120462188ae119470945d58122117421144b5806e499218ec29d010a071402e80b50daa1f5c3aa80370cd236ac6bf831d23ca36a218ec0370cd215fc6f685211b5909666da808f0c423684125825884cb09946f98da9087e12d46fb42658742111c2208dab096a38020b2c265063a05942ea935b0d631b6404281c50d611b6606b80df1a051ac68ca8e191bf2113c14b805d016a1b543eb87550e1e1ac4034803705424d3c70686d926ce480236cc09116511ac670c82971bf201746cc82070afe08fa2eac31d02ca36c4048829f19510596132831d1c3200dc30f86170cd638140b280d501ba035c06f8d4d199a3834916808b1bbe099c6d885ad05ca22242ea82a101a611546fc85871c2e15d459d45d59c3236642ea85771c2d175630f86170cd6162459d44119b32386430f86170cd637e42c8857f1675099e14f931a82cb0c74702935b04ca0c7470c844b010a01740e2829d016a1b4c3f486f50e2e1d940b2930d268a36c20b2c265063a38642258085038a017414e80b50da61fa438b8d9902ca36c42d682e5040e099a0b2c31d04ca38642258085038a017414e80b5011e1b4c3f486a70da21f9c362831d010a0174335829f263609b41388ccd04e608040199347013210440b2800e863b099401b888f0d620c7436c892901ba035c06f85d5055a36f2494c265266a02140e386b1111e0c7436c8cf9052e017405a86d50fae1d5401b82a1269e2cfc8ca9361012201744944b3f9bb648fc6e34929879e14348ff46d9838e021417282a1232a1b6406b80df19361a2c494861f0c2e19a43358587167d1b6614a933500ba02d436c879d0f8e01a46ce868b26ce177a6cec037269e4cd403491951bfe384c9b3805d016a1b543eb875526610c76447927b06391ce62ba8d9c863b223c01b831d0e72037406b80df0baa36f69a7922d1a911ce61329335010a071c358831d19f20a5c02e80b50daa1f5c3aa888f232a00dc9a787391b7a02140e3829700ba02d49488de29b7b465401b86690cd64ae46eb8333068a36f2948d29126c3375c916852b1a85378e01b86690cd6361c6f18332a5231b643ce87c7052e4a429a7c091269d1ce601b86690cd60cdc6ed431d84ca223c35881c7010a0b9439c831c9657114c94b47398d1619a43358b2a863b0c7406b80df19350c7614a933500ba02d436a86d70fae1f143aa8739232a37fc0489335006e0c7495c8e13269f114c07a9249a492109a95cc05d079e024428b91ff874e2ca61a984248d631ac414f86b11652223a6f1c3451b092ca6048866b165133e68ff8de28d631ac46d28cf9111e49ee048927a8d63223c04886b124f703442114b2b8a1a2caa358c88f04ca1ac493d930d266a02140e3805d266602d436c879d0f8e36d434585df125315c403480911252090a358c091006e19ac06a80d701be1ac4138801f01a6) (ReplayFast.packedGroup 6 0x19ac67e80f101a621fc46a868b264933f6285800d261a0594334866b19fa1a2c59a82e506b923266a7800d054201a40b28037119214ac69e80f101a6022c0488cbb1bb222ae21688aa919300341508d4f0cd217bc2b8930d00d20594042803700ba19ac6f180f101a6024443f88d511920c5c05a4de382ca021402e866b0a5634ec69b80b505ca23246eec87f08451c2e1ac935c8d0b003491f870a885719a43358ddc883b0adc054435d8a5634da1adc5ad268a2cc462b841d06b60d741738685085645126a7cd4f2481374e98693569b5f07140e38dde9a9f003415080690bc6091a69dcd3d052a34da699c34f03f9232636a87d70eaa1b4c3f486f51bda48046f18dd88e2300dc33482a30cd60ccc1a2922d1a750036006831d806e486a0a0c52b1a9d00360b28037001a05046ed80f5063a10f42f992c51192484a18ec00d0282376c01b8669063a14846ef431d801a05046ed80f51b0e0594042803700ba197c334866b038e0c742f98d8b19f202d436987e90e2e1d944648dd700d646546ec88d301a60a7c6d282070e21234e04792f51199232667c8d870c3e185c33583a10afe164446388c9189e2cbc069829f1b4a0acc12e8a54863b00340a08ddb1b0e021402e845308aa11646ec8dd71b1633e41ac857f016a1b543eb875507520f546f04141801a059401b8669028210f4292831c911f10f494b9274863b10f418e93351c32113c22593411b9d0c7621e8241232a17cc70684491c0105060a0800d096a059430f86170cd219ac06280d108ae1184232845d0c4236746ca8e010b2215fc6278b2f18a616b418a831d16fa15ee15b826c828300340b280370cd219ac699888f028236646ca8da10d1603d459a88d311aa034c172932282830714042805d001a34cc4478d8b016a1b5c3e2879b02ca19a4335857b074246546e9814105ca2cc49048b34828346541d0806b006e49ac6d792b1053e0502935ce0d1b6203d43ad4daf80d607144478165006e187c30b86690d1647fc46a926b01a60a7c6d68daf07824d2a6d7c1650c2e19a45e183f51b5e46fc2668c58a4d7058c339867101ea039c0788c9b1a9206cc903c189267d374e0e2808500ba02d436987e90eca1c5c37a81650cd6384c12c920301ea0b941039351083221fc0b78261012e061413980ab19a915ee6c58165006e187c30b86690cd616446e7857b0afe231c5978c5305ca1a2c6688db08af71b4c3f487170dea07140b280850cbe19a43358e1904b20b941038b31166a05c41308b2f0d12040407f85c10af64512447c5f3111e3652699c00d02ca19a43358d331b16374c66084551c1a3654709868b166a0b946d6826f049635b26e9c1650c3e185c33483a10b22374c6cc8da10d161ce46294dd3838a021402e80b50daa1f5c38780d1018a0594334866b1ba615fc5978c5305ca1a2c6d8926b047d374e0e2808500ba02d436987e90dea059401b865f0cd219ac70c8e1304b2114c57b82e516622cd40b885a90b5e1a246b3c10101fe4512699c1c5001a021402e845f08b2118c7008d951bee0d6414c80b50daa1f5c3aa8cd707520f547084cd78af2384257dc7e90ec91d6e047829f01a5052e02e83cf0eb5003657d814b076e0034654ccd71b0d0ede221843f24c10036006814b02ca00dc334866b1952362c6e7806b076e36646d0868b166a2354172852b1afe34cc14f8d5d81e2034a1dbd195010a071402e80b50da61fa43b281650cd219ac6ae83b71ace0b9459a92ef038a02140b286d30fd21bd4172817101ee01ac01b8147240d359e36987e90eca0594042931b04b10ede1e0806b06a60eda6aed1950da61fa43b286f5038a059404286690cd635746b382e5166a05bc0c28dd325df4d7499c4dd3806e33f46f38dd29acf465403586d30fd21d940b28085006e19a412c92ef0d162f0c2938cd1256236bc20c83f10852369a6aec6d30fd21bd436887e70d7607140b28085006e0174002800b00ea05c40b6824b05ca06146ae8d671bcf03c46f34dcf8cd219ac6fc8dff0d162cd446982e51b52334614f935a9953059401b86690cd60904152806b232a4d6c6548cd11b3235fc1728ddc99a307140b28085006e01743358299016a1b4c3f487651aee0f9c7048db3083210b41728cd110fe039c0694d7780ba02d436887e70ee611b4127824b1c12385c6e78d77085a14ac6688d4f069e4b22654c1c5010a01740058ca91b3235fc9a6829501694d6e335808f04da4d5615c80d2a69b059404280370da61fa437a852b02da34cc0c2933d81e207da654c1c5010a017414c80b50da6093c12587e91c1235dc37a871726a24cf2006c14b02ca021402e865f0cd20314068843d1952377c6eb81c7232a118c6ec8d8b19f202d436886d30fce1fa436286f50e2e1d949a28005001600341ad835d02e24d346d282e70b5a315c131841d0d0a4d529a6c66b04ce09b465d8273085a02729a2d35d08323694216826719754ce63458e04a63719a4977868b08d62fca977ce051b621064133842d199932a60a5805d02ca32a4920c469124947fe34585189bcf0d3c0fa4d6783d24ce2660c1650cd219ac6fc8d8f1bfe1a2c59a82e51b5209bc1258d669953071421e80d1018a0214335845f08c637cc6c78299016a1b4436987e70fd21b1437a87170eca32a420c800526a236a4133826d1982)) (q (ReplayFast.packedGroup 6 0x3c405a86d10fce1dcc0a08d931c120f9c6bb41418be6232400682eb082a11b41f381411c2d108e33482a50be6232420b85ef0ae20d6c14a8087001a017422084b50d4a02d435886d50fae1d549988d271c0a023421148c9801a00dc06e80d701be352466492371a49105e00684650d4a118c22f843d019603141ad8295010e17cc01b805d0cd602d436a87d70dd2105c57b88c91a4a12cc90681831a1603dc08284bb26da33c257bc00d006e19ac69088cd830600a497648c9801a00dc02e866b0d62348c702920d0306342407b810509764db4676441786b6021c14a800d08ca1a9421e805d016a1b4c3f486a708c6117c06285f3082e23346ca88c91c01105e043800d05d600dc02e866b1a42363c6f98183040e105c07b8105001e00d467548cd801a1194352845f087a031401b866b0d62348c702879ba41a060c68480f725f50d6e2f982a5001a00dc33986710cd623343cd930d1b5a34641ad808d2456060c0828af71a062cfe07380f1036d2bde0068d19241a33fc335808d006e060c0828ce1029e00d4175805d08be119423187111b62223c491c41711ab0f3c25d8075074e234e3a886ba8d67003401b866b1a3a369404686b28f372334152800d006e1e6c120806b074246549ad92b11b5a35fc6d98089087e0a641f392810d4a35da3cdc8cd054a0034062845f08ca118c3cd888f0e221a9414c88c8919b035c06f8c9a9193022421e800d00ba02d436a87d70eaa1ac469284b319ae48349338d0a911f003401b866b1a421acc6d4479b801a00dc3358d170d6635fa388c00d006e19ac6918dab0d67498c0c146b1801a0bac20a84bc8d4b07240e68d0d241a349a25ec089079e01740b2c0b50d4a1b4206acdab04de35aa038c05d01121acc6f6400d80e2003406e871080e3059400680d50f361ac467c80df006e223c15080d7097a4d3c6ec85ad00e225b2447c6b11951211e6c38cf90c3e185c2c88dd70afe313a358c6b101ab059400680d701be1e6c06e8669167e328c36d80d5261a36c4345807112e1035600680d7195a037406f8ca30f362cfc01b816501aa19a4423888f1b9e01ac935868b11aa034c14f824f1b65223e30f86170cd20e842bf8591118e314c345926a908f059400680d701be1e6c25e861f0c2e19a422a8591198215fc62988470d160f5470b484788de2ef225ec66b1bb6384c64d82e50d0a2cc470685ad1c02117425e479b8be6003406f80d71bb6326c358c2e5001a059433580711245176e9a18a8a8bb30b9453c40ff8d1615fc629400d82ca00dc334800d00d24c3415080ff087a0d6c35885db0f3633e422584bd01ea034c46a85d911991e6e99a8165006e350c940888e8d630d6c21e82a10742111c25e934f0be649d225ed2971c010d6e21e8441088a10fc9018b29261d03fe00682a1006e0d6c07f81c5252248b493d8dae81ff003415080370cd219ac19b80ff06b60034150930d00d2059401b81010bb61e6c6ae84bd0d611e6e6ed8cf901ea4d3c46980d2897b19ac172868510fe12f2358c6691b6a36946d6868b01ea235406941019b3a040412c84b90d621a146a146b19bb611546eb46858cd219ac172868b166912e60808e1308aa37fa12ccdad08aa36a2080c45908c637da07fc00d054200dc334866b066e0d6c00682a1261a0594042803700ba03fc25c8d63016a1b4c3f4876502023774042805d001a4c34150835b01fe12e46b180b500d2059401b86690cd609641728b3510fe1a2c25ec0d301ea384a25cc05d0cd217bc2f984bd0ae2376c95c8e11052a0f5493840ff86b60034986808500ba03fc2598d63016a12e46ed84571bbd12e636987e90eca0d6c259800d261a05940428dd30d62115c22e86210e163802259c46508b2383207fc35b001a0a849868165010a00dc02e86851ac602d436987e90eca03fc080cda51bb633e49a7870b1bb103fe042805d016a1b4c3f487170dea142c1ad800d054201a40b280370cbe19a4335825905ca2cc459a936902e21a2c3448df10012040407f8e130842098457b85c10b5e451212cc6d70f8a1e6c1ad800d05424c340b280370cbe19a433582591b5a1a2c8ff934f166a315c25c84b31b560b8c2d5c5ab0b4e4512342c0850cbe19a4335845f08b238046ed8dad052a0b9405a8b31166a1b4c2d485af0d121fa437a8d6702e10d6e00682a1006e19a46a7835b038a4a4491685251b5d0d6e1ad8d4f0d0a48fc25a8dca8d0b0d6c342800d006e19a4150866b0666353c0b2842b1c060adc466825d108d0d6e6a7800d006e23241ad8cfd1aba377c9408dd691a7234c6ec4d5da61a059401b86690a4a350e3358df91b6238648ca82e524ba381267ecb29096a37e21adc08500ba353c00682a11192477405a86d30fd21d9498681650cbe19a43358d4319fa369467c8dd7232a0d6c6ec4d439a9e0034150930d00d2059401b866b1652375c6d4852b05ca350c43f8d5c9193353c006930d02ca021402e88c91baa358c05a86d30fd21d946ee8da519f21c2c70a4ddd8da61fa43b2800d261a00dc33485250d6305940428e191b621ac43858e049bab0034150930d096a377c0b2866b1b62488c1728ddd1c0923266a7800d05424c340348165010a01744648d63016a1b4c3f4876519fa369467c870b1bb202446ea4cfd9a9e0034150930d00d205940b180370cd2) (q (ReplayFast.packedGroup 6 0x33ea233c46708d212e46ec8e051c160b943459258897312e46ef8e1905ca16b420844b98c2e187c2c884fb020212d442385ad19f112d633582e50d0a4b9c59744b3801a32440338076884f14ac69e442385ca104e27d842a876f003463a80e119190d6e6da861f0c2e36a42c8817f266d01fe025807e863b0c7414a82931b0d0c763688da4862f13ec6e542599bb634f42958dde82971f14371414188ca0902054c4650a56349a006c31d001900de27c9144801b0034175803700ba19ac05481411a3a4b4467c808d03064afc015810519ce053c0a58087052e16b46ec9195084e375c21e845308ba23246ed8ddf079e072c672414b82821acc14f8da4828302a401b825902824c3415083b7252e104a0a0c259001a00dc3358141029602448ca84271a4200ac0c1414b828202a46c58259006e19a40a583b70a4a0a7c335800d05d619a4352831706b64ac4930868b150609741598a0486b719ac04680370306041407b920d001a0bac02e8089089616b46708cff029e04f437587c50dae02d406e80d71a6e48dc6584317801a1a94335808d006e060c08280f7241a01746da8e19096a021c99a86eb0f8a1b5c1ad80b48297003401b8d21082601ac668414184b200dc33485250c2e02a430f83a10b22362c12c800d006e017433486a502821034048842700560d4c1b091e91a3e34ac69392870792113c34583a911c21d543eb86d5016a035c4649269193d050630b80a90c3e0e842c88d8b04b2003417580370cd249d40a58317241a0edc14f8141010e108c2d6928b1c0a342434584bc884719ac0468037030603dc906800d0d4a344495192a106b7037406b835a862f185c30f83a10b22003401b86691a4a34ac68b8d27082603d4345857f011e0a7c46f80d2829702a41d09275001a1a946c5825905d600dc02e866b01be108c046920d03060edc07b8105053e050418b8087016a1b543eb87550dd2052c25a84bb2499108e06f83a124ea00346958d171a4615fc03843b78ce619c433583b6882700349af4259801a0bac01b80d10846104c98684b3097209642d687111be6115470044b381a2032c054930d096619ac0628037030600a4121861f0c2e0e842c344b3801a0bac01b8d251a564d3c95e4413801a108c31086a501a2031405482eb006e19ac6c5841309721ac49068183005203dc082827104b216b42598711a32a4d3c6fb44b38966232422a8df28d63349422a8d208c430344062800d05d600dc33584570c4211746928e01030616b401482711b59104e30b80a90c3e0e842c8842301a2003401b866908264d3c7098d251b2a38342bf920d0d16342c25ec4bb187d104e00686a50152362c06880c505d600dc3358413241a060c01480f7020a09c425980dd01ae05041ad85ad1a8e48dc66241418c2e187c1d085911b6205fc0a04413801a0bac6958d1708264af2259c43d001a0bac02e84b3010e02d436a87d70dd212d42d68d09255a33b225ac05d1a224ab467a44b3887a0344062805d00da1c4404480b524a64aba211c0a924810d6e6a9923719a90c5e00686a50742185c30f8591266601743348e191b6236646868cf3010e15fc103814f249e2ba20bfcdb50afe35fa0a0c6691b6a1a2c57440a9801a00dc33986710cd60a942f988c9015234746ed808d2456060c00e810506b600349688d1d0cd6023401b8183020a339c0a792bf00ba10f422f846508c637646ef8dd706b22352054c5f3054a003401b86730ce219ac0548423015205040068417062e12cc006803700d22ca468191b91a4203c415c817e896702a40a08037048201ac8dc85da862f17cc1d08241096a0c5a20bc08d0116024464f88ab1a450c5e0068069006e340c8dc80f1057205fc69392d51a2502a60a085f31192003401b86690cd6031421e845f08ca1a9420b80a91a4a12cc700920d0306022468580f7097630c459383172541105e00684650d4a118c21e80c50be62324152803700ba19ac4478d21010e0a549068183016a341c07b81050daa33ac3eb814f24bd02a600684650d4a117c21e80c50be6232415280370cd602a43888d231c0a021c14a879a8153105c986800d08ca1a9421e80cb018a17cc46482a5006e017433580a9241a060c01480f7020a090c2b88ded00e21d5c14a87c51b6233fc67086eb09764db2054c417261a003423286a5087a02fc06285f311920a9468c8295097a10a42168d1f193e014405482b71a52094496b4417801a1194352845f087a03142f988c9054a00dc33584171b261c446918e050532021c3cd4417801a1194352843d018a0a9401b866b082e48340c1802904e21ac414a86d1853235fa358c35901120f3c2f988c900ba01c405a86d50fae1d5468783a6882f003423286a5087a17cc4648d17053201c42bc8d28828317cc46482a5001a00dc33986710cd6050468e8ddb011a48ac0c1801d020a0d6c00692d11a3a19ac046803703060414673814f257e0bac02e843d08be11942318dd91bbe248c6eb41418be62324152800d006e19cc338866b082e0504211cd25076f02349158183003a04141adcb3f01a505062f988c9082e003401b86730ce219ac211814116523484046922b0306340c0828b3e828300340a0808d19b2345a0a0c5f31192105c120919500d6108c152835b052a021c006803700ba24a406986a5076e) (ReplayFast.packedGroup 6 0x19c433581b305c60b9420985ad134e109e96d8c98882719ac6a98cd50312262a171c65f0cd219ac6da8cb11a6e06244cb898b133a0b8c4d042418c2e040407f83a1006e0334060861f0cd60904138802d124a104c20bc58922a5104e0068669192e45641adc417192109061ad82e504810d6e2338db483c719ac0f182e506b6350c34289a5084e354a1adc66b09f648f46a68ccd0b5a06244d342418cd629fc53c85ad2479078e6da8cb11a6e481c6d84169801a19cc3388c9722b2324463a868518f6099c0d9920718d9040604280370372033c06686690be617bc2b881011b263824030829902d2342407e80d505ca081c0f1823f1c0a1c4c38781d50f3a1f5c6a386ed0df61cdc09e816b03ce337a06ac24d01a9078e07e829900c219a433582e5040e29e4541823f0a2e188438941699c0207440ef8d470a563812080c037019a030433986710cd60404137826704da0adc2ed816903aa06cc2ed817f02ce16aa0b4c4fb1ae236641268e16820300dc2f9810103aa05a427c80bb018e003490b8c7a82d319cc33881b309f236b469b8cb1085a06244c84101820217cc07f83a1006e078c0b482410bb613e49ba424183e20adc6bd416989f236b465893750971040601b80cd0be602ec06380c10cd607440ef816904de099c138801700ee02140068c7918da32446468c75076e31dc0308299089210b40804169806e077c2f981d1048205a4172820b008a104c0ef80bb096509060ef85f30ce2074433981b302d20b94209866b199a35347068189085a268a105c00d192232342958c7482ff19ac1ad41699b5a34dc2958db081ff021401b81b9019e49b412092751b1603fc6ec8d8719f2375c66d83590afe05a468280fd02fe16b46d286db04de357c01e800f0d4e1fa43698753016a499c06c92ca82ff185c6c380cf048233e46eb857f001a320430f85910ce619c43358847167613ec0b38ddf13c6075496d81b082d3361c067824119f2375c2bf86170c3e16443398671026e07449028d3d09f6211c2d68da50db6099c0c481b313ad03fe30b8037019e090430f8591019a0304334866b01fe382c945857a81ff00dc06782410c2e187c2c886730ce203fc0ea816902fe099c0d9820b0bb21ce46c745d99bf6082e3358a7d15aa059c4cd41698c2e187c2c886730ce219ac6d08dff1c3a15e453e8ad5264a059c13381b3133503fe01b80cf048202ec06680c7018219ac10580ff02d207d4138457b94fa2ba417283151b5615ec547417f8cd605fc1728dbc897b003463d82e509790d6e53f85d914f105a61ad8db0820300f493f4037806e00343448c72806f00dc0068689190100de080866b006e023c14f8271003e19bc0b485f70d4b03d422a80d28d1300dc047866b053e0994138468788f6452a0b4c66b006e023c14f8271003e09bc133826d04e6040404281c502d203b40fa4169a4ea49b40068c8902d2104407f45ab8cd219ac4d0898b062a2632208c0f5063b115c069426581da0c7207fc6170c3e1644006866918f2325c643915901fe3242080c66b006e023c14f8271001a099405f8101063a31ca080c03704ca118c05f866b011e0a7c138800d02020c7464042658cd6023c14f8271003e4d6a080c085020217cc01b808f053e19ac136827304e2099c137825524da090413280bf063a104225cc42d15591046006816919110c7600f81f5802e01da0b4c00d18f2323463b8c6d053200f421680db028349f404e40378c3e185c335803702024d7c0e28daf1bb2361c6d28cf9250216b42c88dd7108e15fc0b48b3a8203050468e81010d4905066d78101a502050201bd24b001a19a401b935f0972104403585ab1902376467c80ed0b5a36dc0fa81010a4a09660068c81074201ac9bb825907ee01ec023804524ee32644ec410188c204020fac0ed069e0c740fa45ab8cd219ac17285ab1c162a0c34591e51c0918863ce86ed028516ae1d082e50cd219ac53c8a7f09f616b436c8e18882312e401b935f0c2e003430f866b0b2216ac6408dd91b0e375c67c806501da15fc2d68411108d16ae30b80370c3e164425c935f0cd60b942d58e0b251629f22d5c4b9006e4d7c27cc2e50cd629e41728620897b00343358dbd192d12e601b935f0cd236946d58db502fe0e848f28466896b011403d44678cd236c49ba84178d162b6a0bfcdb50c3e185c32f86690cd636a42c8817f14fa2b545748ae505c70b8c27e86870b5500de953800d054a17cc23382eb1a3a348c6398d191a4a0194076803708c6034c25c8416806f33dc17585af0b52197c334866b0282348469384bb15a229dc563868905c200da233d2a7096a119c03583a108c64a042f982a5097a03b4069808b09f237649bb8ddb115632ea27cc66b05ca214a233c14109f237646eb8ddf08ce341227cc1410cd60b9427c928f0c4237cc70284bb14ed18863358a7f0bb3105453944f98cd629e225ec00d0cd632048ac85d8896b0a940068c7b1b56019407684b508c6034c43a886d0973105443044b599fe05046d48db108cf12ec27d8ac6884f062466a44119676059c4f1831da4ee01da105c2e50cd219ac10585ad16861a2c208420b8c2e187c2c88dff1c3213ec25a410188ce0e8422a810122ba3812080c43d063a04046ef8d991c3235347068d4300c2038498a820a820313ec08084270d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x19a434e42fb8cd60bea34dc6690d351a7e334869e894b18c425243b980d60ee203ec06500f9029604580a48157022c055414780ce051a2b3c62f0acd15be317856e8ad718bc2b5456d8c5e15b2255c6310955129e31884a6894718c425144a98c6212a203dc06500f5196631686588cb718b432d43018cd60c0217ec66b05f90be633582f88d63023489a417d811a05f20bdc08d02f506060468180877701ac1dd43bd80d60ef2054c40d015102d604780b48d13003495246858c8646fa1b3c36722f5197e024915a8c43012c8b1424980d20922308c00d1921176e0068c8e8bb3003464645ab801a32222c2c00d190d15ee0068c848a2f003463d44fd801a31e227cc00d18ed10ae0068c74884f0034638441d801a31ba1dfc00d19010ede0068c9486bb019c90f435b810a03ec0c3816a862f1cac137c7cb0e4506be0e892a6835b06bc33f81ac84cf121c48a425984b206240c38f0084b33cac0c58f7c814f022c07280a6847f01ac1df423983aa148a103d18b0a45060e3ce873a815300dc96f80370cd219ac1978239015200dc91f820702fd02a60c182eb006e0a8c334866b066e078491f922d0ce619c40d980a9047e109c4ec423f806e19a4335833703c20c5a054c00d22b202a20c1c037247e05fc0c18207808a00dc15186690cd60cdc060832f23fa10720c1c037247e346c3398671006e48b40d98183247e0a8c334866b066e078419783111b460adc10389a504ba261a103c2072582062466642078cd210ac12e8a5b03eb14545244183806e0a8c334866b066e078491f831682031cf43b640a9801a31d417586730ce206cc636818913b101de3f386f2806f02a40348037011a19ac03b81cf119901de054803700ee0034640810100d2465a03bc037015201a4976802923d2058c1758183002e02ec03b418381524c3401b800d191231ec0c185ad192d078e015839c8307003463a81bf01120a849868069011a19a4335835d0be6078c2b885ef0486033c0148182816b19ac97b40a98cd600dc04680a9039e060c00a801d01e2003405a8077190102d6335808d039e060c00a801d01e2058c17580b500ee05fe0068c7e816b03c41a780770bb6003405a8c88815300dc054800d02fe3202054c037015205fe8cc8101808e023433986710cd64baa05ac41502fe2a1a054c16305d6023400686690cd631e46448c7500c20a6404481bf0152325c22585ad18f64b0c1378267053e09c41398c7718da00a406c803d028247a420a81db06b502a60448061001a19ac15285f3191a0edc21f80b50daa1f5c38780a9047e0804103827118f502a6152800d0cd215c42f78463192a15e464340378202348c01b930d26be0d746908359088e0abc68e8d19052a0034639924b0be6349469483cd0152096468940a980c619a40df80e1016a1b543eb8755075215c405485ee820307d401b8101001a09646404467841a0986157924283eb040401b81f504b24c340068669192e119c8aa892483eb040401b800d03ea096464441f5806e040413081f504b301a412c801725d912f60e880d2884700b41ce41f585ca0d742f981f5001a321c211835906ba003464385f3191a32541e6806305ca0a5407882a1261a492c308861f0cd219bc33584bd057a4b241398c770ad2080c98187190fae1d541d485710bde11948ac8597165912f6006834f18fd108e00685f3191a03c43358c6d085a21f458a915903aa119468142618be600dc080930d001a31ec6d68261008e0124022927723ea012c6708d591962369c216818b1b6615544e04261801a4c3463d825981e24952105c0bb017e1492080c6690a3604020fac447087e37da0f1c00d18f60edc6468c87192a0a5421f806306b205a61e69270820300dc986924b00d200346d78101190237646d28d3d1bbe03b422484fb02d233e46b185ad119609646eb870b0eca1fa436980b501b2485c65d41699bbe4d4c69e4101806e01a40068101191209949764101806e04040b480ed05424c3403486730ce2187c30b820b0366078c1d0858703ea090a105c0ed00d2485a080c0370be6082c98685f3020213e41ae84bd08460982080c295020234ea27cc2a1087a111c9c04423a61a13e470684231b5913e698680e11a6e108c6a644bd80c64de21aec4631651098607f85f31b5e4c3492586110c3e19bc33580b50da61fa438b856906ba38346d68d6d09f609821aec61f0c2219bc2b480b50daa1f5c3aa86d30fd21c5c37a930d097a0d74150930d00d236c470b9351048e15c42c28df9079a0ea21aec66b09f60d74130c2e5040609841128b2c897b35c42958d2e89730aac2f7441780ca012403d417f8cd2105c0bf44b589fa4512259c0e503f9119e0068c7b22b21a146484417862a2ada171c6d701690906024916682031b1c6d84037806e34a468b800d18e6093407f8d14806f00dc6f08d87001a32041268d5f01ff01248cc40d5808a466201bc101006e364c07f80d51c1103fe705861f0c2e19a433582e5150629fc2e9858914f900de0808d8b01fe00dc06680c10ce619c430f86170cd609040ea82e304de099c13881b3005a119c20b8085001a31e464b8c7518ee31b4030844b007a062406c899d24fe10544cb446782022492171c0370482075408080ff0176031c25e892507ee12d4171441380c24c12171c4bd0ce6) (ReplayFast.packedGroup 6 0x74c0694db381e236c60ea80d29b5f118c1de4dad853e09aa6d5c29f246536a67a5803b1f551fe63fc87d89b4f14f42ae4da59b0e034c046918e9b4710b42148efc99cb33941d34da1806610b404d4d9d89f610626ccc3e507b63fca6cac0530261364e0e180fd02d5363e9ac846c9b171d9437948cb8086232a6c3c08f0552034a36fc3df090e01d436f8124822304448f34d7f81f2062c0e1816b265e04fa6bdc057005d35de101827525f935c62278575075135b60eb810b028d35ae0ec82f505520cb2146c28d1acf039c9494741a3761d026b1c35103461a02684c3111a11357e29d85589abb11dc262848a8e471c8c3d448018a6205ee3b28800826b04140bd412f826a00540974d598ec61ef26a9c5cb0d010e7e316830d0b9a1a021cac39500320e7a6a7c61f0d0135361b083969a9346fc30c85689a8f1d7c3794d43843e0b2a2dac5c10fd61cdc2da4d3d8dd21d242db4d3b8c4a15a42b3805706c60e5a69bc60b059934be3d0852e9a570e348d44d298a22140a693c7931a4b1dfc2454d238c6a1942690c5470a8a00ba68fc2b326a9347618286809a3717a40694d198992343268bc3110679345633685f90ca1344e967864c9a231cf43ca4d0f85820bb2686d2cf0ca1342e36a8d079a0e1e4a684c1e506a1341e3ee86509a0b11e42824d0385520bd495b4cff8112112c3544cfd811603940694cfb802a08ba67cc35f07e2461a57bc1ef15ee026267bc051247533d6029823499e333d40e18cf099eb33d47df81cb203133d60e481c5039a3f02678c1c7038a3faa3d3d2890ea50c760ea80f30639050e02f84bb0f4e46140a14ced831a0262675c62f0469339e01c83c907523396469807499c3005491d4cdf8aea177204ec0db007e10d404e4cdb80a24a4a66cc40100f9335e2f8868099ab0d24668c0f103f9333607880cd03f9332633e85f6998b141c3404cc186d60da43154cbb810e0a549184cb1869a1a02656c1d103f932a622a83b8994704c428381b2993f0a349494c9b8bce1a6a64cc2a301e20d2415e4c9787f201ea18bc31704f53256333914e992300a40954c8f86961a02646c03307b610d4644c075190f4c1c04d4c85809a4a4a640c43508d931fe00a916498f70a9415e44bd80ce12f263cc0f10692074c0fe4c778bea1a0263ac29724e531ce068847298e3013491d4b4381ce013c5a14c6f85ca07140b54709a46a1c240f74c6d8642034a618c2a303c210425a1c28925252cfe0f089e2965f0d541d34b2d80ae0e5a594c1470056461a57bd2890e1129fe39e843894e7118411f49e3856245c24ecc4610779275e37086c893830d7c4d3c461230d26968a3912c93470b0417449a1886a026a4c3c455230d24a609f9183001d249622a8472924706a434048e181d206ac91d48df86be0e5a46ac02d0731233631686809197121c09248c9a34208ba455c1e10a391fd63fa832c911f0d7c11f486185ce4512423c04f24751fee231835f07711fde02491648feb0ac434d47f386aa0ea23f8c455047d1fbe022923a8fdb1d0c33647e98d32148a3f3d17f0ab91f7e07292928faf1e3c27f47d581d24a4a3e9c66d0e860cf23e8c1a5034e1a023e6c36506c618aa3e5c04722c91f2637987650a5d1f1e08192db028d1f1607984728f8310e43dfc7550de51ee623c837509111ede37187b5a3764b1a38dc3c109e9029e026819f014d0c6638d933b0631050604181408d73198435c47af81b249fa038c44700e11eb604393028e17022438547a78892499a3d2c08326111e7602991908f3719ac8cf46a580d61a923cbc1bd26d51e3604193468f13199c94f400d801a45623c1c053045d1de61f291888ee719ac8cd407580ba01d22dcc6630b7116d633185b48b6f198c2db45b38cc616ca2d8c6630b61140e332850289ff199427f416b810a05aa04ec0830139028604180a084c7021c131416d810a05b20b8c08502e10eae03183aa8753018c1d440998106026220dc08908350e9e03183a6875f018c1d743ad80c60eb20b7c08502dd050e02f8142827f017c09f413d80be04f220cc0890831026e041809a813f020c04f441f8112107a346c6610d190ba633382e88a0b199428245018cca1402176c66705d91a3e330868e8ee3019c92d476f8fbe1f423b6c7df0f111d8e3ef87ac8dd71fbc37546ff8fde1bfa355c7d70d551b863eb86e08d531f9c35446a38fce1a8a3a2c7e70ec51d0e3a287428e5f1d1439747058e8a1c12378c7450de11d963d387a48ec31e9c3cb475f8f4e1e0a3aac7a70ee11d3e3d387608e071e9c38147498f961efa39ec7cb0edd1cee3e5875e8e731f2c3d746af8ff61aba39bc7fb0f711c8e3fd87b48b931cf42e447198e7a1f2238bc73d0f6d1c4e39e878c8e231cf43bc470f8e7a1d3a37dc79d0f8d1a9e3f486a68deb1fa43a4466d8fee19b2379c7f50cd91bae3f6866c8dd31fcc33646e38fe219b2306c7d50c191b6e3e9860c8d5f1f3430645c98f821722007c6af001d1aae355800e8d4f1a9c00746a38d46003a36cc0fd00be48e21adc1bb06b51b5e03492ec8dab199498046918cc21a42369c6430cad1b4633491e28d8f023c8da46b3811e46c2056c08b015915a63178568884b0244212424580d20912121c0690485091e034824684e3023c138426b811e09aa136c08f04d91a8633486a08d3b)) (q (ReplayFast.packedGroup 6 0x31c032834f0a3a3a1a09dc0cb018e019c032851d1cc5016e033806500b63992037c01d002204c4033824f00b63d841a781591f9d016e00e8011026201ac032806f00b63ecc0a78edc80df01a40328f9d029e3aa202dc01d002204c4032801f00b648cc11a926b029e092c7ca405b88820074008813100ca016c433813b0272201c431886f023e08f411d83a51c92037c037922ea4bb1964321911b24ba3e6c437857921dd22b68178f5f10b249a40339241079e01941e68e6507863b4c32a8021002222b4919839b093e49ae724814d069e3a22456d24108d622b41d18866a48301ac034806500e63a8476e824d24823a3a934cf5f00ca196488d925d079e0f3477852638b9e1a02817cf5f08d201ac032902f08122162817d2631ebe40bc03580651dda0f3c88a4ce786aa339a931cf5f08d201ac032840924c5499e7b482caa4bf3f4c7498153204940be88d91be9fbb3f740a9902e9ebf497c88d8f5f237d498e93184cf09c62272931c8130996206a88dc0cb018e446a92fcf5f00d2219c911925f215e093c89352618dea0dfa92fc867099e2032911c06b00ce01947768e6309623b6a88dc6410a4542ae75e81551ca93d7e06580c72446148c7af5055829a39527efcfdf02a605647ac4fdf9ef2053c7e34fcd9cbe05347214fbb803a00440984f5f9ebe031c05c8fbb20aa07f27ddc80d1ebe01947dd922b1dd13eee03480671f9a3eec7ef5051818e02e4800c1fd061607da7e6c15320a13eee03390009ebf203491180cb018e02e4275852321563d7c6998fcc9ebf031c0658523003a0044098806700ca3d7c731814d1c8d3d7e0338fbb02b23d7a800c24f20013f3603380651d0e3eec7e650ab901a13ac06392230196148c7cd806b1ed621bc85585f3223544a675f8fe7029e3ea27ddcf9b029e00740088131049e3eea7cdc06900ce019400e80111d4e3f7c0a781311f3542de88d90b5214e15d485b511ba25244642bb911aa25315e42bf9128a15701ac0349125222215e4855525d80d6436292dc33b10071d0c401525983da215292ac81303da224a7adc15302b23d6a929d1bb0f45415606580b908e6004400f92f320a9492e3408507072d428e035806907aa093c8515223a4463efa828c06900ca40c68188e87049e4142911d24b24460b4a927c06900ca3e147ba824f1c75493608f921f1c264b32925d0552483004400f92f305a5415603480652482492c748d055049e3a42925c06900ca09341288ea4a48301a40328eeb215a092c840523d8b9e15ba91cc06b00d217842c7523784963baa919c06b00d248c62a1858ca457032c05c8472a44717cc90d521f823e357290dd1c70c82485e1a286589c1719e47055213a2ca005c92140058d821d5c1e783a7000a01d2908c30505f548360eb8146a4130d541e283a6a40f141c251471f808a1c7a902c04b2421480e23183b8a403033c05f81fca3ff0d8493251fd8432490a2eec41b0bba1bec3b5417189f605c28fac05507320e7424f84088e3f038c03d471984c61c7c38c85dca3cb1ba43a485b093931d243ca47258e6e1c924aac95511ea047c4e44955823604844aa51e39f1e3e4c2588f54a3bb1f6c3d58556a36b19048df51b18cd60c0c340519f8bc2466e322869aa32f18dc32651918b8e10e23f8c4070fe2102a8c4c04722b545ee30482cea2e314f42ab51638bfa17fc70b515d8c6a1932242c607090a1572642c67d0cf606cc64281b0a2b3150c2b351558b2a14ec2e1855708721d543d84d4d8ad2159c02b8d4ca26b144427f501987120e4401741e3802a078a112c5c5044a09fa803c05101593fce74d908f079242427f8d089212616b484e4feb856e203a7e0c6e310a746ec165480f901e214a445c66311153c362f085f68da319143684e198b7e3862462c53b228922e645c851111893c267e08f0d08523c227e0c42d085e3fc27dfc6410cb13dae321865890db00949214869899e20fe6c585308c1b18343af8488901f20fc434880e905b1054896480f905a0c2c4074869907e199c6fd87eb0f1e21b40b386d510d13bee28e86a0909b3de47b581891df5211642688449efb0b3439787e50ca121362df884c9eef022c009808f004a08d41474f698e721caa432c1170369203e3338dfb101e21946fc4f2b9ee6062477a4ef98e4e4b1a702c08f1c0a3be40c4818b1eed3be6702808b011e3be40c38f248e071c0c185834f19453c7e08f82cd1c263bf278bc41509fd3bf626d8e1d88f2122a432c08b011a045c08f81b50a0e2192381c703105a046c4074703905a214c40782c1059a1cb438181e9031e059c4364e198a7a097420a85b69c2f122c70ac2cd1c271cbc3c24ca38116008c009808d194606b2708c013004a08ba706c0c10046051a705cceb051d382637487390aad3816045808f011a3c5c803818d1ed1380e1478e018026009411a4dff8cce1baa174c66705d137ee2e088749bf30b048be4df78a2214026f9c03300ea4c1c3c64df1831a061c78f4ded8ede1ffa6f1c4d908f2349669286e29a8f351c2444de19f4e405c0c58f469bbf0a846eb42798e4e1bac13c82d085d3170412e87eb253a0ba210dc21b043a18aa6eed12d099a14346edc7911bb31e842984dd7841a090a6eac0f1069e0af26e9c08908921aa26e7c04d1b97039c14192929b7b18ec3474db581e2) (q (ReplayFast.packedGroup 6 0x48e607480aaa45711940f087e8a3e7014c09951e986f6369a8c9c3cf1f613ede7db9192a3bb463c140879a8ef33edc77587791ddd446e5d2812113713ede88d8fb6a0a3044c8f349e380ca038c4f14ffd88021c7a3f7c0e30fdd3fde31587cd1e37152c0174e418c6a47cc346498986ae10a420c48b5866e0cd4181918e8d670854359482d8446089c4c448158b9a0af2403c3d7086a00fc2208355099e48243a986f509b60dfa38dc07d22b602fc00c91868aaf170c2ab44f38c6e14ec8ee864e874b136426688b08277170c8a140c980ce0194064813b0782032c05c83a509e611cc72f44f3819220b21d2c067079e0f5492e8ffc81930e94064814f0e350326064813b0782019491591e8873711e424440c9902a0f0491c880702760e9406580b900ca3fdc38d814f01920e6c27984731d0513ce24d83c11e350e6e0108011073622d4919865509e5032603280c9085522d603480651c8222d42bc922b1d4922d608f88b49c8301949158eea8e3704ec720871b24713fde91c83c109ea0e940a6813b1c83390402d48638d1a44ec328481590c604ec91c88071fee126c1e0881501923c6e8288f1a902b0f3c40a4d8b9b1614da93fc22f0ad92bde0c680d915ed49ee3be8488a4eb1204315523982760f049159238a45f05fc3404807a45e019492e88071d7548be09d83d5079e0f0406580b908e643a2851c1cb097604fa09dc13b00d6428c1e080cb0172436c1f3847321a9428e91790a29f633ec41ed83e12225428e09d90a300d201ac816824f2095428e431925d027601ac8519112a4830c5486548638a56218a7e2c18d01b2026a421c6e10ded163e01d80d9108504ee032806b1d6e019403583c124563b5c920813a874b0f0406580b908e60e942c7806b00ca47a47e28ec8a3d33eec76983c31dd53f1676b83d91db93eee1e68fc49f67142c06580c700ce0194010801d084e49948f484bb001a22da2c7cfb307c20f6c2c783c100d648ac8894fb38b1e0e94035925d1f6343d41f390fa9cd3172c8ac4e438fc2194a720c4bb1035163e1ea83cf07920e941e080cb017211cc88243a58b1e0f0406580b9004200447208397093e39a403283c1004200441cb849f019602e41d28e4285370a6c0a04e4180d6019492e8fbb1f623ecc7205271832a48ea7ddcfbb0b1d49b6183817ca4d71cbc16852698c7219422c7c58f24ba49a491c806b00ca3b5c2938ed8a4d3446c0358fb6a44b0f441ee8ec88193032c064802124ca489401b525d878248aa92cc3cf21c949561f290d4a47301ac032911b232648e41e58eeaa49f493c87b83e921f5493e1ef83e1222d48f61e483d507a6442291cc06b00ca464c777522f818e02e4699511b87a60f541e79122a1971fe496c502f9dba0f147694ff787823fda805c0a90b5538c6770842f1c613eee24f8fba9fef008400883969f6f3edc1f283e7222d3ede88783e922253ece1f38fb29cd30f3c7db458f8782032c05c806510c6163c7348e4388e6390a734c58f10c60f0403580651cd248ac76b4fc5878e3b327afc5430ad139a61e080cb0172163c239886300b601947af8e691dcd3d7e03288630782016c9b78ecd078e3baa3d7c0850f5d33fe67f86ba8b1f163c43183c1019602e40358fc51ebe0fa41f08ff700b601ac9b7922b21e93fde239910e9ebf0f0402d8e691ebd3f161e0805b07920f541e98fc509ea44227e2c3d307aa163c43183c100b6032c05c936f08e6448a2c7c8630782032c05c858f1f6f0f542398fb69f331c9c168458f80d601a47cc824f1f65162e2c786190b153e6e1e990da9e530f248674843831a210a78dc02100223aa41cc4e399c72402c0c58f289c7306340c38f1a90c7218c1f383e51c720f047afc05b00d613d488b4f578c1617fc25f4ea98c5e354a743c6350d19218e02d88631cd3138426588be90c701ac71c806510c63b6271cc05b00ca0f341e783cb0e363bba712c6452471388e1ac84189bb31f6c4ebc7270595229611392c69127224c71d8e1f031238e2449c8931c4a062c7344893831a061c71148638782016c27a48438136275c092481980de3ada403c06b00ca3adc1e68ec0874b01ac0328e49079a390202dc0c700b602e41d281fd205e2064421886302a6053c45284eb1126493c24f880705a21c9c456c73f067d229643183a51086053c0a980c700b602e40fe801d002204c492748a38efa3762431c8431032031c02d80b9074a07f4817806900ce218c7e7824f1f89218e0348067003a004492a815909d604c47b0824f1ead210e40c80c700b602e41d281fd205e032c03288431d0e446c29180651d1201ac74080691cf615e491c801d0022229427588b50262047c927484380b649641d24819818e016c05c83a503fa3d7c40c9259102920b6035806700ca39941e68e5a903301ac03383e7079e3fdc0a9904a902b01ac0328e89079a3a021d2cf5f02760e92403c21f044e088c451923d10850e9681784c31ebe11a40358065102613ac202881b10320dc423b84890ef61e3c40a881d105a208202dc05b101908f62e58566847700e403a83810dea1af209dc46b102901be1e783db2195016e81780cb018e22b4275805b0a3a3e6a02dd02f115a13ac7af925d0caa01bc02d824d003a0044098806b00ca007c09d8e411c7a15e411a923310dd04ee09d814d0196) (ReplayFast.packedGroup 6 0x299e52a9155144d1f0e53387c3172a4f142ca8bec8f87198c99145df8cc6378c980910708f216e45e2837509ae351a287c5cd0b9610941b7929708be465498a83610032114c05f840d27324c043b793bb156d10ee9e185cb0b9a16ec206843b27aa4cc499a443b881a4f0c2dd85cd0b9610ec28793890bbe1f0c9824a61a4861642287d3c71a0e4f3221dc40d14c20b7c571843b0a1e4f2a21dc66314b610ec5f94a6194c24f2a9efc46b22054f766248bef189e45545df53db98c23014633915517a94f6608f848aa5eb151c97a53d78d1a472429753358cc2295c6248c550b8a4cd2897c72f225d4f5651d8c5718c231ac602866508f213649ea53319a0e4cc29eac37b1a8d4f4e5f98bc322aa314a9e4d2430b19299e51a85b914711dbe5188a6722aa28fa2dcc4790cc615042e9863b272a16e43de87fd0ede4f2434751079776441c6234de397d62fd4288863b0b721ff49e747bb8b821bca2dcc54108f2198c3c887bb0f9e34146f185b8a7a318dc68653cf8ba618ec34651078ba60dd42359106a32f11e46a347c38b7a198c8a345dfa79e2962287c4d90b7a11e4331935f256e1b8c3f582970fba1dfc3c79197091613fc68281190a1e144c2ef816b246a1f0a9e6ca37279a29649e393cfa7762fc29e6c4d925614f2e6318a6d2776301a9e4c311057e0be29e0c11f1a6d4e666268bfb08f2452c2868c389bc709549e04a618242198c53085c10dc646ec9cc8ae294c3198c5308a5b0b7a378a9e3c66314be312c2e09322a78b08a49b240a581ca02929e1d381252d4f060b182bf231d4efe0be833505f94ef6137827ea42703b49094e159c2a123a9ddc6630875152e2a586d6a773145434653b7898646d29dacf6905a14ece0f68d8aa763189c3cd53af89de46fa8afc0f122be0af29d5d3ab0de54eb608f88eea7571d7c90f53a98c5a46c29d3c6410d3547962e891e4a74b499c2ae53798c6e4de221dc37b0b7e1bcc37192b70eaa1d8c21d827523d149ae935866ca74729b49ca8a64a743198c51e8c0717fe1704374874927294e7e7af939da5fe162a9cdc663146e19b43978bfb273308a41684a378b7a28da93fc02d003249fa9cbc0d1017e0af29cac5410ba616c25fbc0f5057928ee5fb85c50b8628ea5fbca5d0b8e2fda9c9c22923d128de2e085bf146d4e4604b913f04f949fe1b7836124fd4e3e0f587d2a71b133460653878f621ecc397875f270e0b3a9c5c12109b234da8cbc593232d34de8b18d36a71318d426c86631a192f9e2628be6a70f182c24653858b7e16f45fc51c98ba247229c1c5d326bd4e06229845f0bed4cd631a9334a3030d848c09264a6ff089c6af515588d64552242c48509114df630e8772a6f7114c93253798b26193a9bbc72d0e5e1d7c3368603091913ce2e184f2a60f16fc98348a38a2a228c6ae537588ee34929b9c37b0b86351a9b7c515107d4db6201804b08114a3e947869ea6d7073c0e982fca6d318bc68e5367844e4d9633193638a7a16f49b0d17f0ab14d7e331853d0b7a47929aed2cd14f54d6e048847d094612941b08127005d34763358d1c926324c44d6535989c2139449f5357819e0cd29aac51518514d4e3d091de8e6b0c2446642ed8e6a0bb29a8c639197534be3c88d2ea69f44b461e534d80560064098533b80424cea66eccdd0ca14d2e2668c0aa68f131461b5345a56e318a9a1d2b718954d0616e8d5aa67f182c165533b819649928e5d1cb13454ce63af87b0a5db49941b783610acd341e31a84d91a0e4c123ffd2ed0ffd4cde0eb810b02f94cd626c8d0c9a6f19443ed87270efa34da999c60b0915385e2618e16a5b7198496d533198d631543309322a65f150c98a532583d60642991d14726094c6e921858aa62b190c2c3530fa3760b42986c5110a2a3022984c121023e23ea95ec4db25794c1e2a08d3c9f333e643ed530588f244d27dbc64119351de67db8778a38711e468291c3091123b6090811f11d94c0e02b8234a603459420245358a6a1e3c3cf52fb803208d297bc60f0d01343e68791cb258d1fe63fc86508b7315042e985b8a5eb083c2b652ef845a15b2976c7dd25b14bae8dd82cca5cf1dbc3de52df839e034a96dc6eb0fb64b6296bc5791c8134f63318d3c926307a449852d582424b4624792cb9c260b42962c3f50b154b0e320869ea583135c95fc4d9098a2eda95ec4d7098a24f295cc4cd12a14ade33185bd256d34de69b848aa56f14f469e52b18cc218d468652afa59e194a927c6391a1948f616a8dc89977133468645dd889617720e2c1c5197513ce2c984f29c1719d4705400581be00128aac37722a9050e0e5814299bf113c66f407181be01c28f4c5bd23d1464e234919293c7022c4f152138542484a7ddc3d51f75071e91e924e82e3071c0b849a181b626826dac2a31b6933b601d8cec991b036c64647ad852a1eb2385c4470e151e9601987a4931310fc4c452ad83b605f27e2c03b1f89369e2de8da6993f03a464f478d81ae1e323b9c3030ee54a963358181005648a4067926503b200da7d9c0c700ca01ac2c280cb0cd23ecc2928610a0a3076c828488b8cce222a951c1db0d61238602688e0a54309ac0169264a53f119415580d2a53b118467c52918cce1ba2947c61d05f14a2e1069242a50f186c8df52818542091a92ec029002a08d21d5c3550755)))) (q (q (ReplayFast.packedGroup 6 0x23c17e53d588ca45aa9e9c96f099e30ba9e6c60b27354f2e05b80c103fa328a9e3c307278600bc0bb9398a7870b14163802ea6b70bf417d808f0c3a4d6a9bed37d26854efe1918350a77b19943f5878f0daa14145ab841516e94ece4b28415128d4ec69c186eb0fd61cfc3c7833d03da245c9d1c6d5123112ce0d884b303694e86332866318a94e6e56c8acf156a2bac9c4c50d22954e0e332866315ad34563f28d14a70318142ff8d0ca26b076c89a535b86464d568de82fd05561a729a2c2f90d8e18aa9a1c3230d3d4cee3f5878f2279301620a905894d718bc33582c50a8e18aa3dfc7bf232128fe53585bf0b8228fa535ca6b0b8e3012991c6650fd61e3c8968415156d4c3e26684e1177134be2868d2f22594c1689b8c42a4a3017c928530189c64eca97ad2f50b7e170451e52f594d2171c6014d538a0e0c1c317866b1aa54bae52b85c717dd4a8628a8b6ea4ff0afc16552678b96233292dc16305f5485630d8493237d465e92d868e9a87350c2b5517b8ace4ec42b751558b1a16248a1c463230d44d606681e12379416633187eb0f1e1ba43a485111a5244d40b186070bfa16dc35c825526453ede109822e9f334c3c39048658cc2199462b40938dc61ba48dd826f059e09f404988649efb19948cb4f698dd622b2451c4c511453cd610f8be58a8615aa57fc51523bd299e0f4883e934b0d8421245b98eda1e4a2c8c63515d9157e93f85f90c0a3df21b7d1430fb618244eb436d8bfe499a09dd29708be114c37d813a82933e64329413b884a0d841b78353003200b494b845f08a602fc06891950eb210348839293046e09ac51d813b25ea16e40a4931526024f7433289a517ca30d461d91551769052651d8c5514d2317c6018c6b0cca08a42af85111e6a41fa09dc759084a441c51d802d252e03441b7802b08be033c8ca81490122103497a83030b720db40be91bd0b220c445338c5714ae31245f78c4f0c6a08a429d85930275299e33287eb0f1e44b462189ff0a221ae21b6c425005a441c51d836106da006499d850726b612a4261811715da198493f4a3983d2063a382c5cd1a391c063808705237619b430282cc93cb3da46af476f899a13845da4759a52e1d6433d93808eb305243ac9297017e109400c836d06c2128c275807b005a114c22f90770c6227942e682370b7603441b79195262a090c7db840d14ce12a408b876f27062bfc2889059147228ac1bb93dea0b308a49e28c47a0b2093c74a4aff94aa2ef42d093c48edf14f433193d30ede45ec9cd860b15fe452a533cae314c2299c6238bf50d0e30ca8bdc76f1b7b08a49754a618a224d524f2d1b11a3a4e5a3acc425252e279464d861d233e1d641b6802d029218c4335840d14c2141c18386810b7617342e5939902c6198c37187eb0f1e36f429e8ad90a0a44b43059215149d36f69de8c4a94c3109494b836106de00ac22f8453019e10340be8dbd0b9a0bfc12a82810ada4e145304dbd805a33249cc49e5884a0d8400c802d252e114c05f933b232a05244f285071b7a4d6a530d2b71a7a150462d49e5a52e279415b8305084a00ac06780d10eb210349df825514c24adc9c29343268a2fe49c485112609298694b89e5056e033c212802b01a20c149df85cd06c20dbc5304de3a37645ea4f2c14913ca10941b08507005a4cec00c935b252e114c05f8de2a42b08a490a4de3a32a36f698084f493cb1d64212802b252e033c0be9107270a00b4068836f08be4654048840d25ea0c0c8de85910622378c6de86630dd61ba49d087fd0e924e8c95089ed13ca14449e74dbd98a236f462c4de39896318c52f8de318b54ef68968c3694c30a042b64591a73218742c88a610d660ab417e5399a31e0bec154826a8eb305243ac8425005a0d841b6801908764cec9cc850726b612a42618117056e28dc331927ea73310ec94b82b7084a00b4068826b06c20db401580cf060605f48c782bf08a6117c15b93990cf617da9ccca370cc612a408b917ca7134efc99ac2551a794cc60b1932386220bf2982c60722954bd69cb9296a1eb0f8c1ee83d121e94bae3719215a3761d8c16792150ab94a8633186e9012e08a49de528f80aa0e6293fcd0d0dc617fc9754c018c6a18dc600521586e2045c25451078b9649fa6dec5d3272a48546de50778b9617da0a4c7590876052282dd2f504d5378e2e08de28877172c21282b724fd05263ac814908764a5c212802d00320d8422980bf056e4a4c11b905aa0db088c165505b957a2b145548abb13ee08a4288907f20e63cd621a8f349bc714445334d078d6a193a66fd12d181d2e5623d8c0e94cf4e5490a93ce93ff18dc31c8c3a887710ec0a48759a52e1d649cb47c388ee30ba3acd29708be2cac37dc5cd0bed177e2e593c282930c8c0a486a08b730c0c19186a1251e117c2f492a08a1f45fc8b8443ba786173494b80d1084a00b413580190b9608dc1b0836f06a6117c22980bf0b764654206843b262a143c2dc85df0cc21f0c1bd855f14c645549808a2c8abf08a483b906d20de416c2af83cd052e35c466f86fb0eb11f0e330932317dd177e3309323189116e662b8c61180a4f6c332847906f6100c2618d468a1f4f0c212836f252e117c8ca843b262a1734068802d04d600642e5836108a602fc33e85bb081a143c2ef93010f864eec53385b913fd) (ReplayFast.packedGroup 6 0x18145f7837714ae08a49d251c396fe3c7e3328a911a2f2acc2359301123d1d563328bbe8def140c08c92330cc61bdc3aa8f1f1a2e11ac1bb86e326021d8c6d3822912093c7e33186e30ec62a1c3e0c3771b4e08a450c47558232140c54e86f78cc648cc37b87551a2e11ac1bb84150f81345e33189130dd61cfc27181ed107e24f62858d1725851d5637b866324661fac3c78a97082a44b49af85d1274e142c33193b7107e07b449e46f7950a198c91986f30eaa2a1c2358377082a10e2281c307226a1bdc28191b509d62aea37bc503023246d42618ad72466198c3798aad0ebe1bdc4b593ab18511bde1bd917f091e08a408f89048a0704641838503236a13ac5608aa90cca48cc20a86f6986b11ec9c445038cca48cc8da84c32386140c7be86f306f61d7c4ba921f1869140e91991b52386130c24186410c5a140c0b19345057e130c23c92331e3e3df48a5837b0a1a2582919ca371475470e26184790cca1bcc3af848b023e244a3cfc50d0a61140e20a94090a06470c3b0879f06f648cc3dd8906a46748cc29887bb0a1a292a9a2c66b2732463c0149344a73703fc202535b998208fa9a2c02d0902086a281c78f0e6e140a8bfc66322fe47a2919c1ed151947b64a7837d1285474e08f92d0a34f0abc8fe51918ace015c117513b8cd64d12497c92f1742133c49d47bb8cc61eea347c65122761a3a89ec6391a153da62e8850b274d3cd606882ab1df5354e0f689049a77119428e4d29821e4ca256ac7a10ffa2b5268cc1ed1ed1341690e875299bf1e3c2804b6f83da20fa497c4cb09c6254242fc4ef0cb9046608c892f060e44d442f48c986ea11ac26b91d30735217e6a98cdf10ca23246a983070b7e1fac37586e322721e3c3d0877f10be058c5b78abb082a34a46084b6f82c650242e58ac7098a487c4b88ad58c7a14549eb48c99aa604644978307226a2acc18388c90b9602340b1817715aa45647af8b6f0c86015c1c4923327da00ba56ac865281a2b525b7c5cb0c8639a46828f5e95ab2ab437987610dd61ff468c8ab68fbf1f7c02881b4925f503469d86630b96046456a8d53060e217c0b181751e6a44f40b5851d25860c449d88b6516de4eac497513d8dc61dfc8da8aad2322290c5138a49227a469a8c8c66d0e5e130c55d913d1a8e45ee305906ca27b0dd454e4f35860e198c42f81630fd61cdc37987611e6a140e20a913d0a06181c28585b10ba24e9a79ac6f30ec20c1c42f81630daa2aaa69dd40d1a762b5a77ec311067534ee6a983070cca1b8c379885f0efe1d840b186d512cb30342cc89649a3341642888df7082a4f3c5ed4ad58232354c18385cb15aa190c9198e691ebe015c682838927964fb49e34d0580ae34ec535822e95ab0c1c68288651aa65034379885f0ec2058c56a8adb18231b545f4940918212b5637987610dd61ff468c8ad5158e14549e74d4380ae47b41cb4d19a0b237dc20a8aa89a0b354c66fc30710ca5034379885f0ec2058c66f8c570daa310a66fcac11bee2b5a4ffc029005a1202464d3f30b9645ec2b480571191217e9f985cb280215a415f821f1f81217637587fd0d191e6e191935a8d4719843318c6a8b33047c77e416b8bce11bc2fb411982322b640b58479273505ae6a993a125ea1bcc3b08c2317be105466f411982324bac0b584d915ae198c68683738c722b1a0b5cd531575048e26f93c0823305ac2cc84d908f219941e08307281a1bcc3718f7d0ebe1d848dd87dd06e2122c08b811902460dcc351816327e61e6c15f8d428d47136423c913d0ca244c479a89fe86e70dc426c83070a9e27d4351816327e60dcc89846a390ba217c26c8d0506ae0e043a386a3044244c23cdc3070f35216e31c8d1890af142c34f473d8b963d7a2cccd531466166456084150cca1bde3798761225a2ae22cccd531551144e0f6833e86fb11e420a84d706ea11ac24484390e7a1e020b5c185232205ac56c92f51aa62ad49608f7d06ea2a921b9c21f0ad505ae2cc816b25d613649c18a9d0de60dd43af84890bfa34320b5c599281a11e433284d905be4ff47be86f30cda1f6c1be837506e61d7c3b0872f10b6215c55189f3091644f48a581190a2605ac37b913104421aaa2cccaad281a199426c86eb1efa1f6c54b83710b3239a455851919aa62b0c51993f915522aec8c884e1153150461b8940f8b9615ba8c8c6eb0fb61bcc3aa8ac1153227dc20a846b0b32464455f83711cd15036a0685c70b7e2802a06cab3235b17044fa4bdda35a1942519ca330b8e16fc5234a3397ba1704519479ba7e61e6c9cc856d002e19ec3ef540b88f214023efc1b10fbe06d2a04c4792279501e00b802d072d4ff63be86eb0cca180c33193fd091150162f3851c97a30dd45e854039a1a17f46a35401a7e61e6c2b448658cc621929c0cd150e5e4e0416552eba5d616fc2e08a349bef11e46fb53fb8b364fea9ffc51114314ff65f78375177d4fee2d18ba6a7f319943318c14a7ef18dc55f53f589c22eb29f9c6270a8e4e625a4c4e116914fc623b8d46a7df023400d93dca7db00a42408a6aa7d74f0c17c52c1a58244ac4ad84cf181d4fa68c3858aa7cf18d431b8ae8a26b19041919343238e119428e80c122694f962358d2ea7c7117422f93a6a7c313d425153dfa52606da9eec2fb05fa023c9e14a4f9216133c52753db811a)) (q (ReplayFast.packedGroup 6 0x1ffc74344df82ea0a94069431f863e31b2269c4d30992134c26f892c96b30044010806500d60e742034ad788c21022273c4d92719134e5b184d51255131e26984db098d0cc61988a3089bb13742738950944b2b5c26e84c914492b5e52084d11445291e26c8ba909a23032269cc0f12b6134c5d544c79282131c4b34a3b88124db48b247598baa1d622d8c0bd01760cd222fc53d0b610d6e22f835a946f0c8c2f8869c94071874471c2d30cb1208666f87ea8f7718f4567409fa512027a3b7c307065605d417d4601865217a434e413b88f22e5208cc5070949024e08c809302762b7a1b9c4cd09ca258209dc119146e04ec08c80930cc64d44564413b8232024c09d8a5f0b820c1c1b98c63189630145fc43738232024c09d8a5f0b82198c1838b650232024c09d8c3706e60464049813b14be1704331861d0fd61e3c62588d70daa2b5c0b18b5886e7024c09d811914be312c18386630b821fac3c78ad7148e30da049c093058e0b14314813b06e61eec283860109861294251812911c61dbc27283871042208c9e148e391ca238c4be802f09c60e1c5e9460181260dcc30082bf023228ec68a872f059608a4500460186e604ec534809316c21eec283862927422e1a1b9c6010a0e280c29e85bd0cc6024c15f862906e636f46128a5d899a13944814601940616f404982bf06e618045f08c248c0316f43318600940704ec5018a5d0a0e14f42de866301260afc3148dbc92cb198c99d436d86da1562384c5491e35024e384809312ca29362668acc8e13024c4b284e5099a2e343328a5d0a0e240c2de84c304521b8c8dd876305a2369c08b8708948f496c36a496592ca2e3404981190cca291c5268a3b249d25965c680930b7a30942de8964984b199492789f8982318e43b981631a151fe631a87f88faf1f5c2ac4be1899a13645204b8d81264bac1b9c373171a470c65d8a48971b2df45234b8784521b8c3b191bb05a20b2c08b8609275612a2384c3710955024e09d870902c62e1c183918f04aa199452e850702762d845018307279a024a5c3c13b15b12e0e266913c96fb1334272895e96c317142de8a6894bb2d843dd8119157a2df452e8663149648cc42d4b7d96c204643dd8abd15be170426c8b7984464e025b0c7bb16c12d963cd81631896451c36a8c3696c3046409d8ae096b30c1c9aa4ad7970e17043318311229d291e2e2896584524e02434c5e1233e30c42fb47d78e72390a3ddc11924661eec3eb84d9270208a48e1885b13f11f5e09d8aeb0276198c37187630fae08a450147d782761eec8f48ab48f7704ec56187bb0f8317142de8a468f771eec11489f68f774e043d8c4cd15711c265758a03159e1eec56c46d389d62f0a359d33923d110e668884388d1b1f5c3d44599a5863c7c28e450389de46d21adc091249109f61698fbe8277046436981190d660d6c281851b0c5a166428391b10b7604ec56b8acd0cc21fac3c786eb0ffa0c1c36a912d16f2058c3e082550c12024c500413b8cc218b42cc8507236216ec183853d0e122b1c330862d0b32141c8d885bb0dd209bc39c86eb0ffa1e8431e85150d1a04ec5568231044e369c83e842f085216b4297827d099e24122ccc5991476166433083070dc61dfc56b89650cc21bac3fe886906221fac3c786d516f2058c047829f2379166633083070b7a14f42cc8709980a41643e08aaa8b3319842de86e90e7216645248c0927262f822ccc661155a2aec1bd84c527e10d6e359850302320d6c56d8aed0c5a141c8d885bb26462b421adc8650672061416f92330fd61b8c3c7877f0e121b8c3bf87eb0f1e2b6c5628c1108f216643d8835b22962fa23d8c50d09f629449dd8be88e13315c6218c250daa143490f835b8dc61dfc37587a1098a357441f852f06b606ec07087088e9f1d3c3d8480190024732434c69115991ace08c86b30da748cc2818ad30da62abc1838c0515bd1b4e5fd8c61186a30e2359c1190a061b4c9198865060e21a45ac8c05159a1fac3c786eb0ffa1444183863d0d222de489686d50d1a0c4435987c102c6174429c853b05f62b9430e858896b321943f5878f15da10548968ad090d348cc43488652466346448947c18fd61e3c37587fd0c7a1a4436a87c1096921a6432830716c221a45ac8c0514392d661838c050dd619b43f58b750ffa1cbc3c782290d221b54188816324fe0bea434c51116ba2d5c29e863d08f61ae49de91450f830c440b182bf05f51b4e08c92330a0621943698adb24662e3443446d390ca2e0c5ac8b7f143208a495086eb0dd21ff439c93cf23d22df45b287c10da62d326edc4cf1bb644b2434c91910d22b1a5c6cd1927492de636a93310d212d865b08b79170630d45c653338dc645f43bf9332a763047c93553ab86e21572434c1ed10d1024e114809283eb14440fa53a58a2214544af52a18a224a829a2c5d314354c0629e85b28a1f198c28751c38cca198c52b51358cca198c6244fc181d606da3a0d1d50e820b323ddc6d50ec21eea78fd1c708ca4b0a68bc45d0a392d6e4e485b08a070c1c89a85028c0308a47e045038232180456f86010a0604643318a9f24662d6c557846b260225ac331846b26021bcc3b08415225a25825adc66324662d6c379876116f610548968b708def16546af46018a06046491986f715463c7c8e18d170c02) (q (ReplayFast.packedGroup 6 0x30845ef8c17184610549834a5583a606b251ec24b1d65287e94b8036942b172c50a4a1d862e172c9b44a1587d6151c1ad4a13a78600bc0bb91dc919300bc0bb93dc8f7330143dc87db0ca2194c600863717ae2f449fd44d789ae348c3ed8727258e2be428888c88f7f172c147856d0566151c13845b5a10a3bbc12590b087d70a3c1598270866314543e44317866239a42e58f5f043e0fac0f983710126219489592f5142a1efc18b427b84ba09ea198c09307d616d4198930f142516d604981f30b6a44ac1f54a1b9fbe39f482a8e3e862f29b45a28c6b04460c5c68847258b464aba2dad2f50b6a299235ac25d1a2216ce39285b28b6b1ad43308b8b17122bf45af8b8104ba174c20a85b4942f076c0d643eb87d6024c39d8a3f1436285c5364a1b947e024c39d8b791c824aba50bcb4504461eda509cc07168a088c508c5c70fff199c3db473b8cca199c59a43eb83e6172c1f58e691ebe0dc410f80930cc21cec97a8a150f7f31543df92f5145e29a451e8a11252211ac20a8a7e8e77024c3308d230c6a1f6c393873b258e34343f6c5c70b822c6239dcd230fb61c9c9638a0f140e16fc95843eb812619840f983eb14ca285497a86b58cc21fb43308b4116362ccc111841516790fae1f5809303e6172c69187db0e4e1cec50b86b5161615bc10f92c68e77337c39d93ff14390fae049866103e60dc41f58a65142a4bd433087bf8f7e1fb63f692f88f7f2d0458d8b33082a1efa1f5c37103e6348c3f2874301260fac39d86b525f22c2a35acb170ffe0c5435a47ff9426144458a473b99be28743ff83150d1e144452a43eb9a461f8439d83eb142f4ac42e385c116b90fae66f83ea8f7f2c3c58d846b0b8e1efa50acafd143e2d7c11192c70b8e1ca2509c5c725b50fae50a8a1314360fac50b433383a60ccc0fe5191811a023c8c74b3da32217043f586e30e6e46ec9ca92c7167946465a08ef9862a3be2532ca11143e299453483150c76174c8cb514783c20bea720c5a31461337e66f8e408d6b1ad43294f81816e030c15e45dd86b216b42bf85dc9a1f088c0a44b1d8096456a409c4f700ce0324960881290b3032442c4a5b819a489a485ca5b18f5104e2e392b086b7172c2b441f3986a104c15b862f0b960c2c2838681121607cc0f8835a944b441c932435b8b960ad4916803706b62cac2fb49a1807e2682485c62f06161a0430f91b123d2242c2b644138616172c3178f8108261a0427b865f1639242e18581b3036e451c3c14413856e3d744858f810482065c0d181f1030a0d3c1a488650826289426384d91a1e3452209ccfb1b5613dc20942118c4e08448c84413a5fe051c75e9017212e42ec7d390c51fca053c209437d92fa25bc4ad894106fa2532485c2b71215343e10f8a47146609748a0490ba582242a493c1d923cd242e7c08cfb1b2a3e0467d8f5d043e30d40d6816323ce02ec06781d7082e11cc27b8e451216492451f897f12ba47b44b8490b924e25f4485825d1a1d49262e585f70ba24e944314cfb805233ea409ce451025490602b8566a3d33ecc0d981b7011a451c08292b500aa00dc1b0802e9f033e040f985cb056e3d7c8f48c05098e289452385c125b6488626c93faa3d30d3c03e84f721da3f2e83382511d79345626c8d149f0330d47ae8fcb0b963d7c2b4856f0a8a468c15a83971f0217ba7e5cc351eba172c2b4856f0bee15148d180f508e60e5c7c0c0cf00aa2bca7aec2b7012539167e58f811c8a054c7ae51cb81f204fa7e5d1c31cc205647e551c3829a053c74251bd872e15142b44a0d855209c23ffca0d141214443ff42638b5a098a58ed2c10bb51ee6393877d258e2c9459a8b110f722c728a3c02d0052479c91080cf227b499401b51318a0e4f8283ec47d27c1390e2888515185d315652c8b3315e2315252bc4e11c85295652b85d314a93c6e1568242986b41f461a85cb1e36013c11785470acd0ac615885ee82e705cc0d881d1022931ae6358a6ca1970c5419e4ef99df20cea83ecc350b960a242b75059878e3b6278dcc35281d1f0e09d87c3182d3be677c873e9c874afc54c4e418b3628aa578c25d15e12bd657a8a929b7b0c545384b0b8b46166c5854d678b5a177268ac4e11605344611192c6821f043c3154333817a02ec1994c6b98d609745a24c3580a230d46b34cdf8b46337a685c3cd07ce3ada683c3151a0d337e2ce8a64943b28744314cbba7ce3432636c0510fa9287650e9241141b28342e98a0e86630cc45364a1da68a287252dc0bd017e17ba512ca25098d294652d850d14a131a622b8472986b0a2461a468f8c6a1a3a431c63510c514de2358536986b014461a4c63a12e419c1258ebc962f4b6472087e30eca14bc330863521960c546898b1708d616fc5864b17962e2c621bec5bf06f930d618685cb0c5e15a430f85452495309e169865c984b44542bc90ae981b141c23e802f024e12925ebcc0d17ae16746344c0da7f630341cd859b18a530363c2875f0e5e1f8c8984c05980a13649fa4b4989b229d226bcb4916a6135c5b54b4989b22d22602cbd709ae309a497d2bd125d2f864b88b958a1a25a25c6c2c90f992e1e02a813095eb0c545404109820e042431547bb8c6a1eea451c11f11452bce8f381ac95e34b1c18a91ca91932bc457c8af311922bd25b2c3a321b124b631c8be88fff) (ReplayFast.packedGroup 6 0x22de855815f02a63f9205cc8b702be02e245bce9302aa393a459c0fd027d22c607e816c91530c2c0d9489f837a054c0f7489d82a63d82444c3ef25b922161ac844707512206019807490f7343431c8a9a90e70054439487783be4a9a11bc057005e0e2c11b487380560e62437c02d00562e32387c70f0d9d21ae0778cd890cf173c2b3486391ee07b44d7485781d632b2153c215054e490a42ac247019a4a9a259c4b303a206c2098c0470261214600a807a9083306426c8c5a8bf717ec49b81e9136517ee0f681eb11f50dbe1b0917886db0dbc2fd836c86df0dbc327482b824234da414c5e10b0d209621f846c846f015c11b43199bda4732170c47d09450826170820906324bf240ed1b509861bac41f873f1279206e2e691b0901b13ec80848038afe15dc86d47cf98be170c601422b806a03ec0c380dd02da08ac03a4791839612bc8e546df889a4822297c44109624822279c44706b20e9a1d2c3ef138104e607d81bb02d9032e1ef842f1911032601a86de818f3c3c710824f1e0d007600e88668173054c7e9406ba59a019e7098d5c80b70c4442b401d874a346c406806b003a031c05c8067099e016c29792231ffe054c82781fd068e1a7a02dc05b09e221dc31884cf1f6649a43ed87e30eca477c415850701960c2c06486808197016c06380b905ae21540fe84f280d704e43c8886700d64c2c3c8406b8986032c063852310f601ac034851510c6436484c85d11a0e162c437479190ee30d402d4139803a04e4461879110521f3c8df88e68f9f230c06580c70a46019c93487e30eca30d49118fff02a614c23c8c4cf105104e64338c350196031c29181390196031c291922300b602e4033852f104a133c7ff81531a66413a297c06b00ce3f9c87584b121b104e62668069215e019c7ff92230272054c06e81bd103a133431e87f9053214ba09cc4cd0c7a4b4a00eccdf003a358c00e8139117d1cce40190ca8273133c412401d803a04e402d88768273007409c8c6b117d04e609c801d0a1a233a2d7d0ed21ae15e484b41398a2a190443d401d803a215409c85af103a143440d45af8c6619443f285138e86144a297c6510fc61d943ec87870fb61e4423d8b83225a14bc2608085087e4942279c1ed2079101e18382fa8273007405c80c703fa1924065851d05ae019c0328fe71d7e40f40a9880c803b007443d84071a9a339443383390c6620343fc8863053a21ac89b87e30eca477c3ec87870fb61c9c23d8b830a62130409c814d259a4c62203cd6319c9007600e83a5818e032c28e40c98b761bac3318872803b3394064801d0c6619443ed83a5062221ac33287910e6618cc433885108f644b416089a30f9e16bc43943a5856e1a8431986450c32004400f822f0be215a41d28667246634321d2c88511122104440859b2789032632284cd019222f200ec6451a9a3394319860f0c3a031c00e937d02c605f420384f30a0e0e944598c11116113ce3828092880f01ac03284d90ca21f6c3ec87e30efa1e443c38765281614bc45b88c708d211dc8d291d906e2101444f40c981922274035806509860e944548407019222741b8838d09e622ea6b1c4cd09ca206a6a6c8671a3714344354d1588ee12fa683c57f25ad07be06e81ef255201d2676c3c92209339643b8cdf80b631ae3208c3498c7141c8d94c55871a08f261ac8670a2a21ea610d09109764262602c14f029a3a22357c66705821aba600c4bb00052f5e3be91a497a3172c5c4c38d22b1001622080049637053458d445f8b7a117a5aec5bd26012d163348ea8968316f48b849e383c2278a59ec0d919d9066e2e7819a8e77198439d4b358616358a58dc1bd23951e5e1ed803900e9000e0a98005079e460c3cb800b0006339258cc04923ad22b613c88ac82f714bc0bd91cc962f01548d1812c8a9315248c34b0b808e01ea2f6c6450bda1a7257ec5cb15f321a43684af38bce346a53fc2a51b6529a6193832501a5299618193be94af07ac2984a1da65617da50acfa71d7a053c7f24a1380a201540d64859838e3b3c82c8eee9027449c88a83d51dd91efe9728c4289ef31dc3bc44df860e0304061833527dd038e071929289af15141c58566862f46f42b7425fa45a00da115d2350d7907ce18a890c80e311fc8f3402190b20c5c61a830d00e2097c3df822b03e600849e5822d0a0e41f21bec425006d097e0f9802105aa2c740bf85070c5e172c8a683168337151c115856880e300842838a1c80430c5c2e5819b1ebe08b42a18e6903e630d46a6915b05ba13dc8d18b87072e0d7c01080270ae2135c6d5837d25820ae468f8473217643847a390e521ae3af40dc8779085a01c45cd825f1601135e0108027061a0ae497f858d0b1618742f184df23b9066e0f982dd062e0c3461a85cb0c5e066c26b8a15045a456c91747b9839e479a26bc19b1439131e0db81b3020a36520cdc1f305ba0c5c61a84f70336204c10f822d22b6377c52b84c70f7218d426b92211a0e3452409c30d14290df6067920115e5066e18b8a65045a456c115837d061a07cc9e585cb0ace189c2a291dd1426066c0cb881294cb503c1bec31709ee07cc16e8c350b960df4116915b1bbe4b0452bd0971d7a093c876437da3462e1c27b82dd061a0a3c12a82b900fa295c263837d14ca047c7d34a57849213dc52b8c6294cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc13b843110221724367878d22ca38ea408c013004a153c2a982351ee516a608d85a90035202e00d84e50a33207c40b841510450966048808b011a0964413900d031a3c7226ac7b50036022c046883109aa06b428c8ca3022e0c1c445880b10220b04040917c9017006c272883089ab202c26a8832906b022c0468507115120c63da801b0116023441b8845035a20d441d88310cca16fc9c093d1043e1cf441c48458f6a006c0118013022e04ac28c8844906f1ed4045808d106e06b428c811700362116040855e906f006c2cf88368b53209c70285a90abd209e048808b011a09647b747b78236157a3dac0c1016e07f40fb8f5d0f6a030405b81fd056e02023dac0c1016e07f415b8025002608bc3da888b0036209c111859f0f6e220a413c88b0e7a006c2cd82230f6e221a3dac01b0b3e166c424873d10951d06117873c810337ec422401b8102234404088b90036223441e8665104e022c04682c111ae06b46518519022e0c2c427889503da1d0445687b491af030405b81fd056e020445c80c1016e07f4407801b907a006c0138013011a0c1c9ee93cb0692328a45cc081104e07a406080b7030a07dc45c8185104e008c009808d0256046c7b148b9904e07a406080b7030a07dc45c80c50046004c27d812b023614747c148b9830a0244045802300260234806812b04b121d620a85bf16b613fa3b5ce690b960e942fb408181020314013823f0036009c009808d10e23dac3b58703068a4f72438c64311c521b618191908f6b022c047808d1e220b9479247998c3a189c2c347178e2e1b0a3b5c3090606203a061c3d51f61020604080c310f114967958f6482873c84801818b1ee5030e061876b05a5030e00d80c1018a02dc061886d0122008c0468fbf1ed6051c29285ef049e42647ec90932022424484e857502851dae7f580c10186023c0469055064622d430e92168e4333d40d6427b8b8209ec3da87208ed310b40b245238af23b7a28cc30d194505be0c58f22810302040b780c50186030400d80b710da48c4321887882df02040b780c3016e004c0478025011a0af42e590591fd60d048c7822f0c4e15a20b7c519011e02340b78feb207a0c8c17f83450a46187432c88dc82df020428c80c5018621e4471864102de17bc2918eac8e3b38e446b470b818a030428e4523818603142f7802504863f7c2bc85228df3030c060880f065902060408519816e004c8b2408181023ecc28c86f90a47030c06285ef0186009412180911d46023c2918eab0aea236a28cc6f9004603040618025048614640a38e508a33030c01282430d06031406085190a3a3a9a28cc08d1cd6070c0488ea306b2111c0138013097613ec28c879924de0e9c1e083c707323a7a0b7c0c3004a090c060802302de190446e8147118215e42ba8e511d5612ec3498ea682df21d406180250486031404785ef02de148c37cc57910e1148e74c85ad1d5505be06180250486024449e88708103030c060808f011a3f94040816f0c3a22d20b7c0811fca030c060808f011a05bc31388b482e31054457416f818600949e440958cae0e72040cfe50ae23ecc0318091011602040138013011e023443c8e0d1cae148c67888b91c9638847298e631cba13ec14a844d06b205a472f80950e161064733842f1daa39641fd8398812b0a5427d82e50ed61da4080871d0df21ab40b8816f012a00243d6416980c6036c0b448b99c1a395c2b8808b0046023c04688b91c6639d475782e5052a39bc3a99283246a35dc6c98e95030a062c65b8e469cdf02447718359088e009c00983a907820f1c1cc8ed0917312ec45c4e578ae202440468ec31cde148c72b81431d89148e06280c10a45050e07e8142a0b33fac82ac08f011a402281ec08f011a0c1417e500986060bf27f2c5e10186009498d4fb3818600949218ea100263eca7efcedf0aee3a827d9c24d046a3a3a76ac0c5018646d434285ee9d5b023c75680911daa3b7c2d688e5265e236a7bdc02d00560b227bac5cd11993db6283830b16893d9e33185bf0dd5337e2cf8cde9ec3173c1c992ee9e4f0a3c78cc0e724753c5e14192789e2b245409088ea9e1f0c8c7f549d793ae18242ad4eff8b860db2720c60905951e2e3a8878a91a7234c2794e13a59e4de24e3c11b138d38269448fc49bdb1d443a34db38392472a6a0c53b1c111e5e06f87969a6318b43188bab024226ea287c5bd0a1d17766a08d511a6a34c42ee8d449b5713944ab4d63823e27326a6ca7f0bed2f869d28be09a6f30d483b4d33839e4cf268dc1d5039e4df217bc2f7254644ea683c631061a331246ac01711a9339615691fc99bf089c1b64cd98b9e15a2656c0eb03ed29fe2328a7e9913076c8a34c6b8c5e1f442e78cda98b700b4012801f002e0c1c9f54c35a74e30c48e34c118a223a1a5c6c6390a1a46ba170c50705c1038e02280e29417089c505468d88f214f41bd8557082a1a32463c47b1e2d230e5c688c3118d300e28384a8971b06344634b83831a061c78a49b3a17e15e484642ab855609c24d7c4550779268e534869e927b24f48508575215124f62bc85772219235e46b8efe919f233c77b4937930e239e00c807a91af3dec0c48f6c919f3d9c0c48f74918f3c9c0c38f189187062c80448bf844e088c4fe48bd80923eda45dc8d70452213a436c86d01a5) (ReplayFast.packedGroup 6 0x25961fa836691ff4bfc77a48d9a426236477b410f828e043408748f780ca03b406948e9810e0a5493947e988b21fa246dc7cd1af501e600a80788e330a5c38c48d99e0a093407f8ef4897b198c25e48c38a5a149c81348a9920e220e2e3894a909b170c47f484b91862132424ca8d062a29ea422ca8f062a29f20f9c1f3124120e681d8e7d02ae3f1a414caf515dd1e96269831516911e360ab815d02be3d4a367c305105119e6984895c8cef19dc08d811f130919de480812111d112f633286671661108e6d18fae80b301647da842f1e05016621a84291e01007e06d842d087e20ec04c4011856e004444180590c5a0adc16a8d392426090400f884b049a360202cc011108a18c415b888302620adc00888830c5a0b540f286770cf209cc6718423036e32cc59e86c924de12f42f991511072212c6e88db900b20fdc6dd85dd86aa35c225ec2b70c5a0b546718273084632cc00888831b8a2cf4367871101b218b416a86310a5a23dc27683f907fe0f046dd8db908823202211c011056e03544414141802e48ea034cdc90c5a18c42784011939620e403482b70f4a17740348141050221243178e010022211415c82b3056e09cc21184bd086a18b45ac44bd81be18b43188df30f1a1b3c16e8d9511b61c440a7846d1a0210f425e45dd80d2050414088490c5e18c414d85dc8c1f035c6f945dd907201a40a08281109200442ee8cc70c1e4dec661460f8be6334c1408613199e32bc3178e010c1e0acc2d689650d4a32fc2c385751bbe2364454846f16152596669860f039e074c0ea8c9d0d3a32e4665868b09f6315a2eec2b7108a00440a0896504e6035c2ee8df292cb18b431882dd1b2a236c6e2814f12ca34022eec069056e17743d2c62d05ba32ca2eec06902820a04424862d056e17743d2842f16b30b746dc47a58c5a0b746df45dd8c5a4dec16e8dc48267013409940598c5e18c4698859f2235004615982b70022037406b8d2d25923282008c8390022211431882b704e601a400f85dd1a7e32f402c87a5030a06348f98ce88bbb0a0442484238c5e18c414dc0570739050615b801e80230044034c2b70512007e316934080230adc008801f007221140348cc7194a0f6c1408059109201d436187110a56332c0a08465042a49946614215885220920a0ccd3088a45e42368429198501a642282b704e620e43169341007218c402c80750f4a1af40c2818d251247cc04e8cee80b318c40ac8d9511b5007e31682dd1a71004602e86130c1e0acc15b85f31072108c0088d2d1a7e35449648281007232844248d35052e007c6a5805907ea4dec2c38d451bbe10bc2ee401f8be6354414b8ca11a7e20e4261801f00b34dec6a2842f0b5a2e6a00fc5f31aa218bc318827308de4dec5ac8b0b1a8a06e4225842f0281004621188390be62114309860f05660adc2e68273002216242c3806908aa2c2c00f83b307ea01646b08deb25920834675815f197a014c3d2818d19d101660dc805d0072016414182891aae35e46b78297232a057c6b48cff00e901663168059041a33ac029937b05ba236c6e48dbf1966056401c818d01950166060806900da19e431882731ade0a3c652815f042a1e940178185025e016200fc455230e00b436b4011907217cc02e862f0c5a0acc00880691bbe090c1248d731af200b41008d57003e32a46b285751879007e2f98d79052e021c139846f26f62c2c6b481b90b5a112c9594011907217cc15982b716b64b24140884918fa0a6c00f801119d531f6654884b115318bc31688a9187b2f3c2cf8bc4853717cc41c842316b60a0415b82b32592212402e827308de499458581b9187a37bc70d8ccf1c0e366c01c842f08960a6a61ecc3d049e367a61ecc3d049e36246558d7d1b220a5c1ab842f1acd30f602e88a90aee0fd46cb8cab1afa36440af8881052e33fa211c5f30c5e184c307863105660e541f785870846090c9818b5b9ae6093c6aa44238c5e18c400b8422961718bc33c82b90b9a347c3ad808b1c05272e15b862d05ba09446e6496583a24a6a49ec4630bed23de316923c91b718b416e8ce2908b2114317925d0c5a0adc16e8dcd04a2356a422c01505720adc42248d788c608fa45cc59f187922a645485770af237f2454cd9f0aea3632422d165110520ee978846c90730ae41e0883b108a22a441c8e0f1bd237d41ea807f191520e642288a9107237bc6f283d107aa37ac4358c8290730f0441c48a99152211441d83c10c5e18c41ca8de891530f0415c8924908b18b415b82dd108a0f846e64845856e2114441c62d05ba31f2425c62d05aa3732424c02d0032382a422c3c10a3120ee1e0883b07b20f6c28c8c9290770f043178631072a0f046f783e70a32320a41cc62f0c620e5241bc00b074d20ce418906b2136092c76048319062093c1268e8c9063414c1288e9a90530bfc0ec82f8904f23dc08f89ca83e707cc4874823842208c240fc0e918d1205e4058811a042093c73c480b84a2093473d47b588f2349c27f476b83aa07f23a0c0ef161517262e18a208b530f3c1e18ed28abf0f64887451981da01f226ac013004a1d0213bc5bf12c909662a185e1233e19143b585868047189430d882880371ed4011801309aa061409582590a32135408d801b0026008c0c2812b0f6a09644058e05016e022c2d481e90abe)) (q (ReplayFast.packedGroup 6 0x12663188109093222426cfc547041a15a246cd0ef21b6113446c4d599682356422f48d9a1b640fc8748fe911b23b02292c1e123360cba0a1c1430a4906266cf818b03123dfa6cfc719030e3cb26cec08d25bd050e0a1818d030e3c4a6cdcf4b031a40fa6cbc1ad0126479a6c8c3f323e10cde34d83368abf0f1c2af4d8da212445c1e19122889f10d401f83c306aa1fcc6f68380875b113c1d64d89860a0be2698c6391a61303e23e84a8916f303c45b4383890e010c1c14d3f8c4a34fa3a7cf090e9e3c2c21a8ff8813f027c3ba4d7d893245ba6bdc12124d532ce65983009af326143d3809c97b7023c94f437997322f6c1bc8bf48ab714ec113855a977314442868bb89aef476c3264d73864635be18182f89ad3417c126908e9acf43c4401909a9acb1a7453f869e9ac72c640d64d61924e06b26afd12b099e25026add20b04a5273e2e789cf033640626abd12b12ce138c5db4d558c3a189c2c44b6196c2297c2e08c5e93cb165c4f24d518a16452a2adc5970ab52296336872f114914c60ed922880b71e8439f81ed23aa016c2984d4582aa38da4e7cd450acd19e698486790236273a6a5c5c3129d3516690822d0add262e4c5812114e923e647c811b1ac523e64ad812111f134fe08a87089a733e146028fce9a6b2d9c2e98b68935323bc0f689a890932124571460fa23e44847a88eed085a183a698c63515a11eee3dd8aee9a5f10546974c599c8631620c7c507031d08ae0dd822a8fd307843f44d2d8c7a4ee22d4c3cd0b5121a643486d09a0303346804cef888e388a309c3f519dd155e3098556930b11044c2488181ae22023c8c1510f211b7e25686de8273061c09c44df804e137a3a0c4010e812c660eb920e81d303a467b406580ca2c62464c3071191349e2e683ea9a2f170c8bf48699c4a21a2680c3251e6933fe5be93d299eb05448e144df8026137a3cdc3030f3533c61af8369095133be22a87c497872ebc28a8bc299d70c0c9ee4ce981ca33da671c3ef124922ce07292709123014c8eb468b838622ca340c3410d0117761e385dc839b0734345889099a7172c2f183b5273d206640c90d48aaf1864313861f0aad333e09481270e11332e1568246998f164c5e6417b8a2a05ea662c5cd1a0d330e1218ddf0a8e15a262bc5f725fe2fce444858a8e631cc493444678c864cbc91884671ebd2fa6205888f0811081e0ea820693c307b426d8530938b18bc93142499e36092417c448f8242123a26ec097227e09fa268c4d109b926ae67d91f293033dec660497fa76a357a4b8c32f2189255e8158fd902a63a6a3cfc79f0d3d253e113892c92871104236470f807e0dfc387809a925b1ba433687390e5e39042ac4827899a49a23fac4c518790c5618a86908d331a6423282b080071104001422b82b208aa3eec11b023e26aa3d1c5930c6e4a523cfc35114fe1a723b6cecd085a3b2a3a7cf091fdd1c9666091868da7209c090811b12ad1a1e3fa869e819303ec06445b98892367229ac0b7018207ea25cc4b905620be225fc5c30b7e318221cc10502f9063e0c78439188a2bb421c8be90b7e12fc43284c309d625a42dc8bb888732adc576818f097e10e429a84150da61a1c4c046d389d6250c343c50d03d2376a29ac6d318b110e657685bf097e219426184390a6a16e60f4846b1b15155e66083ba8a6b130c4b88be112f611ec46385b923b110e657684bf093619ec29a846b22b225c45f0897706ee10e229ac4c322b211ac0f48535189a14f41bb80730b420fb43a785568a6b105428685352259063e25f818f18ae25fc0f486870f461f74982468789861e7c621418f897e1a1c392892d09861944392894f03d22fcc26187db0fc61bfc3b291df09f6046c0c74725882a1db44b84687897e27143928be112e21a1c4b449c58e4a1db62df84c30f6d1c965f98be9129e07a46ee44bf90ca27ac25f89e10a7a27144ee84150cf6130c4e9847b0a1a34bc8e48874897f1db44f689c513ba105433d8725137a2e244e989e708f614342a084bf10e91c963b689ed138a16fc26187248edb27144ee8415098613ac4de93e513a517ee2fd81f9207512fe266863908f644b428687930fba1db43268575097d32fe26c8d12990b17346424cbd85ea41425f7c51b03c21b42408c5c30b7a2fba405ccbd10162044623852b1d21202e4058251049a3a9c2958ea4997b32f481490870a56420265eccbd197e092c819852b216932fe744852b1de132f691b90ac99730c8c78f4cb786f6155a659d26d05f132be01580190255303e2728c0e995b13646d54cab812211746d84c0f899e136c6074ca59fc63e940a78eba994714546154ca1839e32b245bc8b712b613144b34c9d83b6345a50aca15193a3d640ae8e54993b055c0a88e3e916f136495c44398b7e105421c88c6907322dc41c4c978b8e4e42649c38d094e189411e4c8b8c32186c6954c838dc20492640c4c9187931f694981ac987b11dc1bd848898030c1c335863119892d6e0978a1a96b3011c64b4a5583b2295246cc0dd18011c6646c8f048b5b16b438c48ff854e4bfc14748d991b2387c127825111fe3bda5a4c04b22c91fce22083c30fe52c2e1fd847295eb0f546b84a8d8382374a152c0f5054929f622e916a9397111414e9272854b0a9495d415f81ba057c03a4263852e098a4c2c3c3165d) (q (ReplayFast.packedGroup 6 0xb5c27f82a90c820ba69a186b703b60adc3cd42a985521a1c53889f3131e2a7454d8a9715460b0412e82e88d0f0adc27f42a9855219a4662809305522a7c3348cc513e629c454e8a9b152e2a8c61a8e191392231a282c87317b513fe13e82d685db147434342d7954a0b5c176864b06461b4427f82a905da19a43a4864b0a0913fe3aa8e1315410bb617684ff19be0bb23dbc63118c50bb658482ed05ad14164dc893f17921eda176c2b714520b045e38b9704ba36c418886d1178a4c1c20a8bba85d3105423d816705da141216bc2d705d225023a4ccc50125192e27f8749172d0ba616b893f19be170c49c42d785d206140fc864b16a6079c16b464b85d221ec0f484e50c9521ee43d82e88c972d2c3258b4c90f7079c0c281f905af355c16b42e985d223bc0fc89a905af0b5c27a903a85d319a41548cc510f60ba46408a2890f7355c43d4c818b8e2e5a43dc75510f62a92477c9bb09ca23ba5e4d359179130d654d850d153930c60d78fe8981f436c7a590ef21d23fa46bc90d2981b06dc028828c976302e45a8902502ae3f0a5a8c0b91cf1249e8288926969f0d245da4a6594ca2d3c21684291e812d3e86684351e851db63b68e31085210d47174a659e8a437c21790ce924f249c34f46f98df229a23d6c7ad0369225e34f93d50d3920be43783988f0335b425942e79ef61c92154c2a905ce0c8c82a8781258632e415b879b03b61ea2413c12127591e0617382a90f02346c16c8a648f030b9c1548f5d0646415416c8a6523161ea235bc3230f024d0a346d21f0d6e209a2b9c69d0c3a35ca22fd2a302fa0b1c89d42a995320aa42b98b4f168e2d3422f8b508ae70aa49db87550d1a225c41782e90dc619b43b1877f0e862ec42b98efd0da120be44b87550b9a13fc37186eb0ec61dfc3d08bb10ae6467c434850b14ae20ba5d8c59726fd225e3aa8bb1172e446c23b87491a491a361548c0d05ce024c3aa85cd09fe1a3423b93730dc6225c3bf8869129e165c2b94c0d97622e5c23b8bc727122eea24cc5bf082a150499a401d803a12625edc01d181d2f3e00e8bda979b00746ce479f803a1e7a5dbc01d1a7d224600e8890976b00746b249cf803a273a5d9c01d19d52ebe00e8cce975700746a64ba9803a32aa384c01d0e11236e00e88da854b00741524ba5803a34824d1c01d13452bf600e8afc9747007461a4ba1803a34da11bc01d046d0b8600e82e0972700749f54a69803a29a2579c01d15e529fe00e8a7e91930074464431f803a0c7a5c8c01d18192d0600e93c2967f00749ee4b0d803a3fda582c01d20311d6e00e875a960700746c34af9803a3692523c01d1b69288e00e8d1e914b007467e431d803a0c7244dc01d167d218600e8c308823007420847a9803a46e223ec01d22e5034e00e80d2805f007401742ab803a11f2154d2c105561ea45c985c306f60aa23d4c75508ee1ea45ce84ff26a11ea6960875526e51e562e688688f03501434e47498b7e2f1a2e4c5c50b911cde965921e8db7079c19f468d97262ed422f8bae8c97143439845c9845235ea2dbc0e701550aa63aa86e31a8e1dfc2fe8d0d055115ce5cc87f5176513fe2e185bd17350aae3aa8bc9172e2f1c2df935117610aa65ce87f5176d09c613882ab05521a72174c5c50b910b9e1738b01172e2e6c2de875511490b9e17382e917462e945d484ff1aa2105436d93a685d30074173857306f616dc32588a1177e1a345de868515f21b4426185cd0622289c39b84890c160ba239bc7810e724e4a346c64b177e0dec2cb850e8c970dec2e18de48b6f2c1c22f8b0c8ae72eec23c8573233e142c8a58bc68ae72eec23c8bc5178e15042b98d51274d15ce20a85bf0eaa4792173c2e717222e5c5ce8b9b0b7a37742cf8d1289ff11ec5d042e78eaa0b9c5dd8ba31782170c371877f19022eba173cb0310c2170c1738ba911362eac20a853d1a7a09745118b050b9a21a45d342e785ce467c285847906f6170c3aa8573082a192c27f88a70f2a21a43a485cd1c3228ba2b9cbd3148e3df2173c4790eaa16dc3468bd3179e14f420a85c31a7a4d7c13b82e70ae6451236dc5d126bd1a362e187550c96331a2dbc47906f6170c3aa8bcd082a14f43468b411ab2142c3d487390ba21a6c3c787370c6650242db82e70db52f363aa8d411799356620a8d58960b1d54709486196061d545d28bc908f22f1c2df841504ee452c285919f178a18dc2a08861260d2c0e5848b0f160e2c0c1bd85c3160a3df222fc41506f611e48da84c307361e043bd87490f1e117c7b484fe9bbb18e45c9464b8a7a105423c837b1a8e143c13b92b70c962182689c7551bba344a6f2d3b71ef937762648b929abf442c87f84fb203932de65b93391879355e6af8d568eab198c3aa4b05960a132458147ad8f7206da366c665229100f601e82750406026436687ac9af312ec6bc476d8eda38aa6edc4b11d01374e8418eed049642ba6e8d02320d214ac8324dcd9cfa3afc2958eba800b460c0024dc99fb6054c74e4817902e40a4744824b206537162e78d069b7f198c8a74dbb8b7e4ba2057c0af00e933b624f8b868f3f29a43cf45a98b523bac67691129b73189c30e86230c5216348d387989b632f1c1748a288b53464c2d48edc90ef21dc95592c29b5746fc6d1c6190ad512ae28384aa9a57186430d84eb1a55) (ReplayFast.packedGroup 6 0x6c3f189cf056e005416d9165025e0cf40bc83112556192427888b70bf628545f087f8867b09dc3f182b708a20cf23f1c7e30c920b6c5a684f10b3e21124b9ca2305021b3a422c12f12aa3e9a3f1c2b704ed05e6182802b002a2e4c59f826902f2034a19ecc111a6219443f287430b36279c3f181eb09a60cf23f1d38b16d9166e69885a304ee19443ec91390c920b54197801b139e00ac11f819b048a134c8e689b30f49134e2cd884488a31cf410f8e6906e2134c2288d871589134e3f184d309b23be468f47e39a62348c69087e30eca295a4b8cb531d0d23be2848b448ceb166c33a4845908a2ba230ac6151b711e663cc858b054e1b3a33ac59f11dd164e42489708a4b285c28e432d8b26258213bc9eb065a168c13b809314522ce463342778b460cb433a89eb0c6219a4324852504ee172c62a838d192e05ac31386190a8e503c26182db03f24d6c60d8c81273612742008cfb2652286c6a08ccf19b914962d1832d0cea27ac53489730a4922e645c8c1894d318c4334801b0b9631541c682bb02d6189c30c940f14d21a749ad85f32735298e3328663226a164c62749eb865a27ac6088c810126166c59d4a25858e0cac0bc830093d7328c1968a2501ce27aa512cca3065a02ac4f5cc11065a320432887db0b4619d44f585cb02d6192451282d50b36298c6868c1f0cc6370465a842f17f9233e38e857902df233c5c1816f2009328e65d8093194532ee4f585cb0c5e328c28491b099470cb4608859b19022cee59d8a631a192ce6333866316722cea2fecd0d0bfa18dc9fb89ab26e62b72640c6371af52d2e2cd8ae89453172c00d850718aa0e3451486251a7a2e923d2c511194519d63d285a30cea325c2618b4a8ceb19d41968c348ceb1e9419685a30cea130c6408c9798aa0e3464985470f06503a640c66118cf48cc6194c1b945208ba3d2c7a516970cb433a8a3f1976166c6334675865a4f9c958859b0ce9298e5318ab08f4b0cb4608467594c634fc5fe432d8b460cb45e88bc90b460cb45e88525a4663792264c5cb0c5e46ca196c6750992024c3d285e10da21494151832c8f4b19d426480930e76306c68d84d30f4a453a33ac5a30cea27ac73485cb07221cf42648093045e367c5f985d10e7632042288d1b0fd644e426c8b4a9903168c33a8c1b93d61cf426480931cd234c410f83710e76344c69b4675803619a432288690da20c9c33a87a9076a277c0118ce496a714545a94a05817602fc3d449eba4662d346f247a58f4a114626c8ac4839b11440e648498b3e21224d5c59f155d216e1da851c89bb198426e47c18f8229142e08c1a89bb198c4f544c98b46006c13b8bd115fa39a439e8371200e087c4d584dd140a27dc4fc84c91a25137626e8993133a265433185c110b513766408a3315822aa433184dc9903048438c82d1012e4ddc4ccc5c1156509de91982770b3e27f213bc64904ee0b542d18de509863204118859f117e2abc4cc80971e6509de56f86630dc646ec2cf88bf155e266464b82cb258e095430582bf14f60c0c569918f02c609da6f2c8bf2701320691c8c809bbb167c5714dd98b3e24fa56fc59f15bd2cee3338663167535ee31c8aca94c7171c2df8a62983f1df43758d7b0cc6307a69fc6511a7e1f6a6e1c1211c2936f65a280208b47168c3aa8aa3152e2a6c2df9350945b36f451085bf145936f62e085c7173536d63aa8aa313e6263c54b85c109b9117e0ed845e9b630c145c982b3066936965308e868187030c7dd8ec907b23b5a685cd0b1d760f5486a4d9da1ae0f5475e4d7b9af6500a52bca891326295c55c4d7b8c061222689cd7b0c16344a6c3cd310ca21f6c3be91a515a135ee6ec8d2297e72fcc2fb4d7980361e526b2c8d714e61a6a6acc0e718e1354610f93809a9b33ec8f7822f0902084a6a3c54324620d7c8aa4d418b3624ca667c59b19d5319e330866318cd21ee2b5856f0c4a21ea4f3c59b13cd28a600a8393199e135c317801b0ace189430f8619145134fe33186eb1ece46b269ec127180534de51f8d0c960b33f451d406580ca2c142024d218ca21f6c393933f1a412c963338b249a4b02a46e14d21a3c2122268fc4cd163d346e26c8a329a27348c95887db24f628ca67ec8d70bed33ae0f58862999f006c2b78569198f0e4c5d242118c4e084265cc65f163a15ba655c12f1f4e166c3694211842215a252bc51514ad32568db81089903401c071840a98c7115c2fb47318a2a1cc2630c38717212e162dd8ad4966f167c2cd8b85192a2cda4b9c59f09ca25ca5eecbdd0a2a30625eec515117121062cf864917ba166c4204233805a00641194c5d8cc230ca61ac59f186930ce2cf9351183125ce2cd89728d1b167c2cd868c9833166c619468d986625cc3468c18986b166c62e4bf58b362fd245cc6490b2622e2608c59b19592f6e25283fb09512f5e759825120b92f2627284cd0b3e25825a9cc1116a52f1e00d8a22978b0e3c2058047094d2eee237847101a52e5e5eb87fc96a7167c6144b4d89b2167c9a54b4ba61a3a1a584c8610bed16267f181531d7515262c5858908c2152254ec6350a222f72514c8910951277e2f189c9876a162a4dcc1e101a526a62e384dc9283049c5ed493f8cc2198c63048ef98324e2c4ef487b8cf6128a343c6d70b6913fe16c90ec85af2a146de8aa68553)))) (q (q (ReplayFast.packedGroup 6 0x4ca450d46fb8252049c5d246f9861a141c6de828b139e0e340cd822d12811b3e33192ae8d1f0f24760468d85522eb233ac5c10b7e27d2328d2a71ada47dc05d81d118f918e62e086ea8bfb19a46624173a6524a9c08681728b5b0e8c85e45a38fda283a19bc3371319032e06b80ca8b3f0c8c37c459b899a2e32001c0dd00050d8e1b18d7c81e703cc3b5459385522f2a269c4d324ed13660d1849d025d134e00a92a50ce619c43358045008e1eb217bc2f505ed05a604181688633198418c40cb807e032a14ac2a1198503260ae80c881cb03946354209852a082225fd3db17251146548891f159a2bb40f6873087670ecc0f58930876726b40f688f4866f07b44754293a21644641e48ef084ef0cac1948af8842f4abc974863909ca245a0bcd2a7255607441a8416589b21ec204fc45708b20cda030cfe102ae3aca008c01104ee173404f80610cd2341a030c0610b46004404f8a2902c9027e030801104ee17342d1809f02f205ac10b84d7071a0a2c11f939a842f01841d9417980c209dc04f82b7002217342d1801b042e273c26b838d051607e407f840b02f2130c19784bf169505e614080150ede033c6d8409f84ee0adc2d180610022006c1498179013e315430c85f30d3a218434d409f813e2ce4619417984ee168c238846f05262f1c030801b02f2273c1d9c8b9013e298c9a842938c920b542d1846f00c200443188277052611441438b2b1a4a31dc1d980ff0b4600441c682770b9a135c03087f10986166c0c743b3813e0eca228c2930b4611bc030827700361dbc4e781648767212459b42938b46004410b828b871a503a10bc86500c2027c6194165813e317461a406184ee0adc00885cd0b462e246bc86310c920b54030830d0a0e11442698849065e36dc66b41418cd61d22030c277042e0adc32482d5002217342d18b891af20f0400d84d310920cbc861814102ca178c2f292c905024bfc5118f3f217242340dc92970106036c0308293218210fc3b44165a1860adc1e0801b273a432415982b925920a0497f83b5088a034c79f90b9211a06e404180db052e018412781651d6610d421683f3232a43ca0a0c277056e35e4269832f002217342d18b891092192416a905d076609dc10b82b71af2134c19780110b9a168c5c488490c920b542c9828b1e7e430c0a085e50bc6490c0169265218210b44d5459384ee0adc6bc84d3065e00442e685a31712212432482d520ba0ae42c9923b11fe0eca2c9c0170dae349c06a8832828309dc15b8d7909a60cbc00885cd0b462e24424864905aa417413b8217056e35e4269832f0c920b5400885cd0b462e2442482b9028217f41d944d3842e004413b85cd0b462e2400d859325fe277c4b98629058a355411a84d31789164e2d1827708a200442e685d1056e2e246bc84d30c920b542cf8bc90cea419a269c2771af2168c1828d310cd600443188cd70b9a17445c484c3031e19443ec913912e1114613b85cd042e17da21ec6290c3a47f46aa421784ee0adc10b85a3002209dc2e68b891af215c4139864905aa212419782b30be6432421e908d0b160fdc1278eb2887b0a9c92190b9005a08049bd90c1089616b21d9c24d2119085e13b82b704ee168c237864900360b5415985f314461e6410b83f71aaa25cc419433d9682322204fc59f0ff1004619e818504ee173413985a30782192400d8593056e0b5400883b3139e066c00a802b048a109422880d1019e10f40b5833511921a3496484d32186430479f842d01b6027c236468d81a2033c19a940f1822134c862908d20ba0ffc51e44518b4609dc00d83b3139e00ac00885930b9a19245e380bb09e22c121d9c68d0023192413b82b705aa168c00d8011139e066c00a82b90dae459445b87e280232d3413b86fb0ba235e415b801110921a3c6ee40118df6178c00d82771446179415b833d061a05d400892c9050246849b58720803f014c0d6401184ee164c15b8d790c920cf400885a30df6178c00d8a231a62146c94b81750ba2376416a801f0622291c34784511ba1007e186818504e60f04324801b080e0bf46dc828307662d0401884f121c2439400f8f46842f0a9c92182170d9d1bee2c986fb04ed17f600d827714460acc6bc8571056e09cc1539243042e00b410086cf24ca212419790c32182432485c84450b59164e13b82b704ee164c0cd85a30036273c32482d50bfa091400a8471182245943f1c4f11d7a093c84b476f858e25ca2fece690e7a17cc2e68c568b2709dc15b85a308de11a413b833d0036164c6088a230fc61dbc59c859f0bfa1fe65fa85bf15bd1dbe3b7832b0c3a320434f850b10811f8e9f38c3517ba21022c9c64905aa168c2378277003635e451185f3169a1f8c97f92c51aaa25cc2c947e384ee35e432482d50b461f8c424832f0b2610045eb47e38f320fd41fb8fca8ceb219469886510fb244e46d284508bf718dc56e455383e64312228c4511a190cf613b833d017602fc5e3433d867a09dc2d181411822192413b85a3067a0adc16a81410ce912fe32482d509a61fe481b852b2185050623780d10b9a178c4ef8cc92486050447f4451897e154c5fd433d84ee0cf422885fb0fc505e619581788fc709dc00d85cd10d2192460882d50ceb13c465545fb861223ba228c33d04ee173400d88690ce90cf613b85a30c92) (ReplayFast.packedGroup 6 0x2de667d8ba484bf172c317825f1961155e2ab91f10acd2d4e66386fa95d317145744b4d84524ec25a5cd5d23a2297235cc5150c7a19849b78d090d712cee1ae8d62967332bc6784b378a761f9a592c66116490cc6330833094232e5c696460d88ee18fc30643798a9e0de41bd8a109187230c83f4ae98cc208a45744b178eca297257fc0cd019e17ba57ccc6105c12bb60bb918e95d31b8c6f1936095cf48641a84adf88c2118c3504ad795662242566c61725ed2ace01692fa954708c42d14a918a2a27421b6c011152229ec10f836d0b7a2aca548c01114f6087c77f448d86f61232543c2a9173d089604b822494f7168c0914a69812e10547a74a1186ee2e9a4fec229012e3cda39bc11f0e6d1a362a7868c915319a43db42f79a56195a177c2ef05ed073614e81cc82d311040b4417b8c7a05ea2fdc0d525c206b22d1c011056e168c24488a88b4712242d185fb09122abc4fe88bf142229ea2fdc3230da248cc2fd913525d1266e6d684be933311ec43a45a3856e168a464c469153922a69198cde8b47004424485a315c648cc96d468d86f60ddc34645a38b46337a441c0190fe12136454888310991f3e330866318851bee31286fb180510ee1c9802e84bf10ec12f45378c5e353c2b444898c9212243e78123061614da367c61b0d9d1f3e09182b727061cf4008940d0f9d19361c88389119117fe680826c8a6f141c1458dbc891314dc008873d09124fdc5548ac10cc636ea247ca970b7e2a8a244c4890a6e0592244c123056e1cf4008941109121f6c32685ff0c6e370c4cd44898e4e1df4247848922f6260a29bc28b0a6e193e15b81228a6f14dc008873d09c228b43274537933227cc4c189f50a6e07a447e499996f2171c4cc4a638936323a327ca690c9e18dc531464f8c9e1f6c393906d0c0a4ba2534c4e113e5298e2708aa08fdb076c06945a38b8617144fa41e78b461fb40f34a5d899e2bfa52bd1991065293e6238251049a3a9a51ec0c3080a0aa2514cc371896317c4638bf8942f47ac2044a0f94ba293a503c5e110b5272622c84570d4117ae2f589c892572d7c5c584151701216e322919b0d3a161c0f0885a8f9f24ac9574271a70a1f3a10dc669043609c22f6c3250bd924ae49592e894032f9c5ef49f18c4e2eda4f7d347183927ae567863f15cd279e62084c51845277e8148fd502a63a5a4d8c4c515851f7e07a84728f5b143436647238f5a1c8c3ef49ad9aba30ba4d5cad717d126362ae8da70a7631924b8cf5b1f9918e61218f1b0c71250638e83d5112524d691481d91267076c34f49318f9a49d2495c63719591c8e02887228edb07b43b6421d91fe0874493d39904d610e247fd18f11fe10e23b6c93503d226c2135c0cd04d623fa3a7c2f911fe0cd202cc0590eda053c3a748ff85f207648c747e382a63fb23ecc7d90fc6392247acdaf135e17da391c7ad252602ec8f3458181a24d5a2acc53b0b021c8c2ac485d8cc221722afc55f21ea23d488283cb21f5157e6c6855f22020f3487b48f587ae0f14889488d909e0974446406180c24312441c5c5110523be675893291db19943338b3291bf143462648b98a36227487547a58f4a314c2868c3e913b390c62c850d18891fee3fd877890b3127c58b42a1854247f20b7c16f1125212692f824b1fb9211627d8ee48fb334e40ac889c88471de446f83e587ca1f641f483dd07c63b320e3c859038e48943d8405980b2108c7d643e58fb20f941ef83d71dd50f9676983e5220921067fd8d991cc11f663ec884107b20f6c77748419dce0f8489148198a0e0e523f1cc051cc915b62e585470ad905be0a1824b02dd1e663cc90ec8ed31da43f147e18fc23a6a3b5cd5722561daa3fcd09702ae3f6213acfd11fae09d478347e58fca15dc2bc90dc8fcb42442ba909c8a47148c75085751d551f8e86b92591d791f8684883cf21291f768a18bf28fb3442488083e71d9d148e2bb85228faf09d471445a997722f0a061c0c30b511ec60e3902e8f333e6c760476f8bb215ec1e185848db71b6c3b783e707b23ad23b7cec107b6434a3a1cd0b0e8501be40c806f1e523aea3b5c4e30996259a3b4c7691d760f2c75b476987a649523a1cec121d20f3c86d406f80de0f0c75a471581a24a6237cd0dd213a15e487846dba1d23aec1f090ce8d9f11fc493453789c214dc8d591328c730abc34e4607a58e29e2228c60709190cfe047808b051d0cde38f8e9a85b717347bb41e78b7e281a0a4c6630c71048e0a48123099a245a0a4c4e5024700440f38a91123e048c0a48a00824700440f3891f1522194c3f2874302461b6c4ce412383ce247c16d812315810b6e0f385fd08a1094e2e092ae83cf079c3318011255e16fc48941e780220b6c0f382530ca61f943a181490db6260a16dc25303ce00444c689f10236343a129c1e70cea0b6a0a4c6530fca1d0c3f08715067e088c129815902910b6e0088093066e194c3f287430fc21c54367814905b60cfa367c6530fb6088c6ff89ee866f27c400886530fb61c9c688809314dd0b6e0ac825283cf1be436780110c920b6c0fc903f03ce0cda37cc0110cc64abc2df8a868d9f1da4186864927961be436785bf02462aa2367c0110d9d1da600886530fb6198c3b486eb0b7e2aba3b4c53d0b7a089c3eb474980fa1c7c8c48fc08e6323b43ee892a8e43)) (q (ReplayFast.packedGroup 6 0x7dc8ab81b903a6074484c908d1fb202641e083f507f64244446908f09760d541d3926f24e60a740cbc5f3213903ce4449090806700cc04cc9572056027484a80990c26427484d801b038a3ce40a88e9b01ae0174041809d212a255c81587e518f242340e6909901e60ad418e4099813a42544ab902b08b21f12019c09d212a0fd41fd85f3013a42548479091213606140e28f3902a23a6c01980d7213a17743a992890136026421782731062424c5e3823326f5054604e909510d6255c815815123d63e5a0a8d097013a42548a8908f12ae40ac08b8151090e3f640e8916910ae12ac0da8197202209b4849809108a61ea2136d097038a3ce42178bd909ca13ec500909922ee196a0dac11712ae40ac84b81511fb245a407a81d1200207146b681b4838b09b40e24285968620ca136c957205609b40ca819f1f2e06940d3809d212a1c7c0718401212e05447ec82b7096509b64ab902b01ea07dc06a8e9b12ae40ac0e88fd9029e09b204ec09d01aa02740e2c95720560714136c0a71f2d07164ab902b1d36053c07ec1af1fb1027604e908f09b203f4067826d1d361fe467c8f3912ae40ac07e81d5213209b426c8fd9013a423c74d87f9029e3e5c24f81d3211a017c06d80831b02361484d81c5025e06840d18cd684db027484780f5169103f626c8fd9013a423c79c8957205603f484b87f902a23a6c7cb928d21360f041f9826d19aa4232136d0910962006c02f80db01060724293909914fe42743f289cb24de0eb20e2d09d0fca073207ec957205633444ab902b09b23f646c080f5013a423c9028e9b029e3e5c63c908d0392017c79c80db1b0a07dc0c28193166a404407e883b2132110c0e29089053e0a14136483b81b6020c07a929d212211040e29089053e2f3c5d4909d21260a7493e8da08d5b4b0c27844d992ae06bc815446d885a0d32227ce0115ad11161f3909a870b040c676415da12e1fe40ae931f1f2d0d3606d883b0135027607a809d07820f6c03e8e9a813b3ce421a895720560e1404e80c118f2113c668409d92ae40ac222843501b60d34139883b01390d364ab902b088a10d406d834d030a20ec4d0434d92ae40ac222843501b611b43ba8711251226844ab902b22be0d346c08c79211a3a6c02e80831b0a4cf469981b903a2404435687f903160a747cb909d09b2335a227d08d011a023c82a901121120b9443e43859e72297c00980150092011c8298f972136155450f8435007e113c4c290910e960fe41c28487212d26164ab902b0d9226840c2818b19424042227c435007e255c81583a106aa113c1c087e50e8e29fc3a89099130a12ec509d3211fb111162228443213a29fc84c495781ea255c74d8a131fb205343e58f9694bf03d48b2470f886a1c3a509c9571d3603d45098f9702b6297c84b4b3d81ea297e63f93272132287c20089b89457035479c4a1f81ea01f2509c9571d3603d43b8495780da07940ac8f9723ee255a4dcc52b212926de2959098927708ac80848ef9f7e13c243ac52d212903d68c680f5212a426429580f12055218e74d909110830f5484d482787c2426a3fdc1c1037e42643f4908c84c3367c13045a38b464b1a3b7cf951c92092c7ce46cb90c623ba344cc510cca2ffc63285bf082a1fac3c7934e88a3141c37d8dbc859f0b3c9c3872d0aba1d7c228461f8b8e1b8a28bc827136e046c49d44fd8ff60f92218c72f0e4e2e1433642e38a76165c65b42578d9610c4224808901b22cf4171822104ae45021dfc45713710456312862702290ef61e083bd23e20eec4d7802b26522102175c47b10e90b5e00b8c90810f021c63a425d942631f2054c227015102d627a8c5509e102a61118a5e80f7006403d80a920160064015802d232a4604595876e8153006403d817f0cd629c400c807b005a287c36b84fd0c3e185c334866b247e02d480580a9077e145c8ca868905ae0b942c68579056e0bac12e8a2a943f00641db807b8cd219ac03d80bf23f6287a508c66d225e4ba2451c1ed11450abe2a1864322aa4a2c06882af230e4cba02dc11f09b6016c399c7270efa284218ac73306291ad62e086b48b47087c2d14a11859a182c9ec45b38b8209742d992cc84f7088c13d48fb8ed6315445b48f191e623ec50888f0978f465411e854526f610125e2c0630112111c9394bc3836e06cc082813090c707a44314a4584462912391c05700a20faa23fc507023212ac23f872284db024c1364bb7975e300a5d6ceb914c33afc27d8e6c91bf237c5308c38974f33f42024b8da40632a42fb494387ca32a40e34837971a0f1c1f08e8085cf0b9c8c3410f83be043a179c3c3128504461798110889b1b943a884bb089a20dc85149ff93fe084a46fca6111bd2e8e99492a7002a02ec8b24b9f9d1e12c47274b9783a60754961478d9c8a1e345cb8cf502b639325cbc78d1a8a38ea5c9ccc11ac92e3682183d51cfd2e2e2f98ba2949f4634634468d949e421c778824b2169164e15485930d1a2e7a5c1c1b7170606d2473d287094d2376135817d273102f605e8c7291833dfc741814f1f910ef61de83bb017e239a453c9d91b5e1a6a446d091089a42622d6c0c5004e08fc00d808f11ba230445385ad111a239237dc38d0df6159a0c4c189201e06246f88f709523144454842ab8c4a3d841554b83839e334243ac50d10e9) (q (ReplayFast.packedGroup 6 0x2c01988810d761d442f9909d0842424c026909107de0d7c22a93e90a3d01361ac8af48017425406d80031f2e00ec019804d212e0d3484783d7090e268438786c90016320a1a6c04d212e42540018f9700760d4c849842d087e0d341f1909a86a746540269097212a000c7cb803b21220f2c220834d085a424c1b09179212a015484b409b88820dba026c04d212a036c0018f9700760d4c84883f906ce424c216809b0d8a1d141cb8621253a26dc815439787f20d9c84990950066423c4c48397213214344a3439793b211845f7851c86a742540018f97007611041a9908f06df10d41e1834c86a7013407a83ff00fd013684a80031f2e00ec0198e9b191a423c1a98881009a1aec2169093072e42441b780330a56113407e902a872f0fc41b34353a12a111474d40c980063e5c808818b1d36035c019908f191a032484a909712ca42447f983551102426c35d875115ea065a12bc0f5124a31a4610400f837a000c7cb80f900be063401d8089006603d46c18b1b0dce460c944921d1f8a04942178483211e012c1fe839718d20d4c84c8257001d0e1622980f5074e0e1474d43a7a1220e9c35d8751076a423c84d85dd032d0ed622980f516150e9e06e80031f2e00d48488033108201d21c2c40108e50c4e8ca9090850b1b7c68288ca83ff197c1ad419f87f201f20ccc3f916510576008895a82670f7484d40398072057a096d1511d35040e01986e50db1029e35f8099a692426a026c88101ae321a001d09b000602640268f390332423c05383c1006646548488355050a425c3a08e9b11021aec3a88d71032d01361da804d0005032e5b9859716e1026604c80f502ba040c3b880cb025a014c41940cb8332423c07a815d0ee23a6c01c9093014e0f04019818501963ce444080d7085e321a065c15d0196425c8498003014e0fd48488447213603d43b88e9b0332423c019819f205603741c28ce68197032c79c809902ba04cc00180cb1e7201360268c9f11c236046c289228267040c09940cba13603d404c815d0ee206640538e9b211e424c1ab83c10066032c06b842f030a08ec2aa905300a607fa0aecfd921260574142909682bb000c05383c100661d041fa8e9b21220c4c04e84f31e721d5c419918302ba4a12189c003014e0fd484884470e823a6c84d80890332423c1e080990976426422b83a7030a01dc81588ef047101de22b80392122006c02f803301ea03740de889f2692339c35d87e500ee1aa43f48291211a034c18981db1b2640421d3c003014e0fd4848874121360f041ae86bb0ea222141c2c5f30fc90a16261809905090d7674d8033110220cc9428f388333000c053809907f60d720aec19902b90d7684b82858cba22da001c003212e0a1405390950a5a285c815432d88ca034a142d0950006425c296902b050a426404c84610472458445b413f8ea21b941d3800b027d0a160018233a12e06a6293909480ab149c84c40059d3600cc35f80548007425407a8005065a0ed40198003211e026407a8d85030a323479c81a9033206ac11984f0800740ac00183851fb1000e05383f121220ffc74d8099000612ec27890991f7e146a02ac881050a3ce2002d095014e0f0404c803301ea0d74847805507fe0fc474d909107e6455c09681ff213203dc7ec84bb000a428a1f9d0951d36037c8488033030a067c79c88810d761af49448da121260e147ec844d06df0dbc84c435d86ba47ac74d435d813204bc0198185033e0d721dac099025d0d766468f388467321446641c5924a3fca053c0a7013224bc84b40a789de02660e29095014e425c04c829f212102660539097038a42541e5809909662a6a04cd09b0036029c84b81c5212a03d4219838d096e0fcc1198099076a14b4293902b213207540fe9001047219143cf4099a136425c0198be913560264067909906ba12bc7ec4233a2c208ca25bd09b014e425c0199091096619740088966896712b42589099265a3f62219d097212a100c14fc52d0a4e40ac8ce9098814f029c14f432d8f963a6a053c0a7093e423c26181c5212a00cc07a84eb128e259c21a84331e72013463892930bfa4ac44b440a7893e423c0e29095090600cc14f83c1096642441aa80a7096e3a6c01c832d0f2d12de07a87ca814f127c84784b3212203d421a842908663ce4053804d18e240ac0c28199202212dc8b28e9a896f06ec01987970d7601dc2959099265a3f6425b86cd116112ce275849f211e426c2598429232a424a259c0330022253214fc49f211e071484a8483006603d414f909116b20d9c74d909307b600e41d6c79708520d5c196429f893e423c24e81c5212a0f0c14f432da4c21af214fc03301ea361449c84f5086a3ce40268c71073e4a4a0e2c0f5038a423c14f892508e631a422c9099065a1d047f985a9274e13d2196d0992122425c1e284ad15350a7e0e28b2b21260a7c84b908f006608cc8b0831d065a3ce421784cd12990cb611980f5009a31c42fe87d4863b4ecc4af429f965613ac84d909300660044136c94d12fa10544b742338066146c5f09098838b03d4671849f038907de3c584e8838b17cc84d865d0b161f940dac0110d110576345901082a30f4c258809d91a6220204cc963065a259a019c9572056054474d815d038a3ce40a88e9b01ae0174041809d212a255c81580f50066) (ReplayFast.packedGroup 6 0x261c0158146809b000c7cb9097090e015484980331fb203e438f80e31e7100e684b83c1138204cc8474007800e427400290970a5a17cc84a400987a2426a003c005213203d400383c101660322003c04d211a0a740df8005212e0154849808900063e5c0038e9b00ba00d406e924702bd001e003908f000a425c84c80f50a5a425422b83fd08e5001e026908d053a06fc002909700aa424c04480031f2e00cc1b8848700723a6c004805f000e018c7ec909101c63ce404380fd08521fbc84a84ab07ee226207ec05521260d5c0018f97008600cc1bf874d029604940c28187266e4042071c42f0b1d002602a90930112001484b804d211a06fc14e80391d36000c7cb8009010e3ce406c842f01c33824989408787821c7a004c055212602240029097009a42340df829d00723a6c84c800901c2036484a8f392136021c3a387510bba42441fb881e810f0154849835700063e5c1c185551686414a004c055212602240df829d00723a6c1ab80031f2e121c021803324e64c4c370874b25060dfc2178f39008a1fbc071818504e6232c0048dcb04c6422201cc05d07be03749238038809b001484b909900aa424c0018f9701ea078407e845716064224026908f0086121c1ab813d1d3601741ef80dd00721af435f86f506fe10bc79c808b1136427404381bb037a40440ae8fd8827b000c7cb8005212e0134847848721320154849803301ea04f484e89e311363ce4046842f0b1e069607d9010827b000c7cb804d211e010c84c81e101ea03f422b8b032112079402a9093052e2184046808b202206b44258f39100a10bc3d7404d81fa04b407e8005212e01341e980f2809b000c7cb909901fa04f479c818d009a426a09ec08b10c103f60028875212d02ce84b83c107ae0f2c84789c12121001684c80b3000a03f409e81a502161f8209ed099000a03d463440fda132001407a8c690066000c7cb9099034e3a6c01a80dd00ea1aec37280fd1fb203e40de813c81fb426407e81a51e72014405990910066000c7cb81a71d3600d406e80750d761afc0ef81a9037635b480841a981160154849844700c6022407a86a90522034c232909d010e372c84441a781fa001407a807e834b000c7cb818d0015062e06c80dd066e3ce207ec0f501fa115c002847281fb015484980b321220d64002908f01fa1dd484a80e10429042e38f8f3881fb000c7cb804300aa424c07a8077019331a484a40778dea10a41c0854f0552146a002c0770782015484980b321220d64223806300063e5c01980f507f60ffc84a8e9b2136038401a80750036001435d87510dca0ea43f2889b211a06fc4749089179e076c0ef90111fb203ec09e40778782015484980b32122111c031808900063e5c01980f5211e032422b84011d36426c06e8ce72692006c3f286bb0ff61aa414880d303b6077c8088fd9030e01da064c0b3211e01548499095085203841e090912136032480881db05e61ddc93787f31a761f92064c0552126425407080031f2e360c0648187037603ec214804306b2018c04487770eea49bc3a586ab246a13cc3f98381058614fc0b6847b0c7e15448a240c980aa424c21482f28167079402a9093006603d494e908f0166425407080c907820fe474d879701b71b0c3888214819327647b58461230e0da400c80f5000602cc94e84ed1806147491d81db1e72212c00540b388c21c1a041c03310110156041902b00aa425494b845d136d021659e8fd880ab020c815805512ca0e12041c05501063ce404284530f8a100484d8b431061021684a831301fa11040648033134a423c0598e9b0f2e1aec37286bf01be017407a90a3213232745d49011052202140e192728193000c7cb80f701f2284a059ca2b0107000c02a89a51f2e020c808818b001621ac0644083934a423c0018f97006602cc7ec80f914fa426404180db2122223485184bb0dde4c7459783c72135036e4b28054810701540598fd914fa42640e580031f2e03e402f8083134a423c01980f5212a002c06d81850216110c848845b06ce2f341e083f90522491c1ae410b8786110406bd0a309761bbc98e8b2e8167042c9904055a32a015479c80b3008a03d491d85d52132425c84880031f2e035c80880fb00660614142908f084206a2059c5d52132015479c9097081a36046c28e9b069a02cc06e9095205646545a1909107a607dc0d381a518ed07de25680031f2e00cc0748a7b211e121c0fb86de81af015479c80f501ae4264119818519c24ab2119cb2b212a425c06b909908ba47fc84780031f2e00cc1198fd901f2232c36e87510a5e0c4a119c0d721320576085932681af2cac11940b39d36037c1a6405580063e5c02a902b031a2cac0054055881a015406b8a7d213101568ca8a1f212e000c7cb8033078201542348421211e426c24380b31fb245a432e84ab02b902ce848835500063e5c243806303ca00ec041803301ea360c07c84b106de42640ea839724120eac05987e5239624a45e786e70dde0b0c84486f50e26080c1c187a309d10e5e243803b0ea61bd41bf84370a650dbe3c891850dbd015684b909514fa01521b0c529212d035e74d80d7069b425c849834d03510d4e0018f9703a2075c49d902a869b000c7cb8e9b006a00cc07a845308e60f0403a86bb0ea2108484b908f0dbe0c4a026c00b025a))))) (q (q (q (ReplayFast.packedGroup 6 0x424c1ac84471fb2000402683af00721b9c91a85710012001481580f503aa01045e7908900be020c34c908d008a40440be8531002a00ac18184be808b001481580031f2e00cc1728d7f1e72011415b80a480bf001481581d501ea2f3c84480031f2e03e40c2805f202231bc915908c80bf0014815808d14fd0106848805521260d642238fd9000201341d780390dce2bec20d854119de1bb40c184f3078200240018f9701f2018c04480f51b0642747f885d70afa169c2e9841720a60104353820500be12d48084083800a40ac0ea80f503f5017e0318055212602240018f9701f20d6402086a70402001481581d5078203d402f908d0392020c0fd80031f2e01049448005205606140ca8f3904420282041c33906360b7c42887b880bf0bd4506403980aa424c8488fd90002013427983c106b2111c00480031f2e03e403180052056022401980f521461a2c6d990992022423420b9053008200e420d87670d56080c84483491ad500e607a808d113601546c08038809b000c7cb80f900aa424c1ac8447006603d46c087530eae2bec8c1841b21461a2c6d9909920224234046889b00733fc465e8d0305ea1a5c10d40099fb2424402a909300063e5c0198e9b006a0024431803909e5002674d80011fb2424425d90991082000c7cb803500aa424c84884470066002484a80df1b1e01d2007c79701be036a004c00522da40aa000c0031f2e3f6407c8055212642442238005205600cc00090950012423c2178f39001e3fcc06b916d213100e63ab931d23061b0c05791ca801f000c7cb80f900aa424c2238005205600cc02287ef116645d40c29011212e070c1e284b1119604fc36e40099fb2000484a909101ea003c79c80391d360ff463490990396001481580391d36188484b84b100063e5c02a90930066472c377931d001213ca01cc055212600cc01c8151212d00e602a909300660fec12b88410139003e7ec8001212a00148158d811b0a03a40288007993e1f42000c0031f2e03e402a909321220d6403180052056022401980f5085a10a479c908f00a233a466d88b3030a40440e1800701be3a6c31082830512425c8449053096200041018928800f070c0018f9701f24244002902b00aa424c00386e724ae48d45e2816d052213ec84c81d5114a119484e829705064222003c1c308d2000c7cb9091000a40ac01991cb0962425c3108e9b0fc200d403a81030d75001600289b9000a070402a909300063e5c0198007211e010c007805f00720f0420083f51d36424406e80750d7e2f1201cc05f001e001c847800500aa424c0018f97009a00e40428f3901b210bc7e286c90d8a4a242869257151a020c58d805d21223f6474d845503ae0662042c05f000e021c84880851ffa3fca042c00f00063e5c003908f008600140e08055212600cc0c58bc524de1afc04240398072003c02a9093000e423c1ab80031f2e010c0028449038200cc043909103162f14041926f0d7e2bec20c8375010b01d427980851d35021e07a89248107003c02a9093000a11240e0808900c6062c989404d807201548498007211e0d5c00280031f2e404427d81390dfa04042dc842f06ea3ce411583368073000c7cb8007211e010c0028055212600cc026901101f6061c27d803902490136386800f000e423c02a9093000a11240e08089006601340418f39010e026474d805d014e49ca04cc0830215021e06e83368107003c003908f00aa424c0028449038202240018f9701b20634217808301c101360468007000601340438c03028201c2026c00701ea3a6c0e2804c810f001c8478055212600cc38f8f39085e251202fd0970a52001201cc8430271003e00280f5001e00e474d805f010a24dc8484085800a12b425d8085212d017e1fb8401212212b484b403981620a44003908f00aa424c0028449006600e404c805f010e424202fc3c100063e5c07a83f508aa425c84d879100363f6402f80d28133001c847800501ea02644929090813300cc0588055212611241d0808799ce17cc3f2909a80bf015484981d7101a0d4a007c0b1000e423c0078e9b00be209c54d405f80063e5c003908f008601548498005089200cc1e080750d761d44597909107ea0d82007c00f1fb2000c7cb805f01ee03ec906901080bf017c8448297032d017e0078fd90522001c847800500aa424c0018f970066023c2f9909d053a42340ee86a52122017c14290971ffa3ce4217909b1f8a1e9c2ee405f80063e5c0c2818d1e2e3ce2007c0552126001c84780031f2e001458d80391d36003c79c871f00063e5c07c80552126112401983c107ee035c8484039a3061b040588007211e00cc04c4007800e454474d909b07aa03ca003c0072022023401c81d7025a013602a9093000a11240018f97006603d402e803501ba01d435d87510e8a2a3414880d308b2115484e909106b213cc442850d0bae107a01cc00500063e5c0198fd922a23a6c01a80dd00ea1aec22680f2800f001402a909300063e5c27d822b0259001602a90932132001c223843f2122425400283a5211d001684c800500aa424c0038447212210fc84a844b213a00e484b80031f2e013474d803502be1af437a848706ae0dfc217840f1e7208ac045901103b60a92026d099000a01548498007088e424421f909507ee2704847804d03be) (ReplayFast.packedGroup 6 0x2c6b68407037902e64b0800f109a165c496400b81720494113800a837b47dc6b141bba37e45dc2b892810c8218641188cfb23de36542b393291b2e2c143c6851f15fe2f8485b409b821646fc30b857106162b341cf8093013606a42fa8a3a835319748df8617073e0c2c566809b035200641d891650bea2fa20d4c30b047e033c1a78c8523ce005408293de821706ec0d481bb0032456c2b8802d004e2a6c8f889af05c2042a0d4c01922b606a454d830b0c5a13dc00c915b0a0e071c1ca8365056e47bc1ad41bb8a3215c454d81a9077606ec283867b037a35245968942837b15c454d81a9077606ec40c81c683770c2c2648749073e071c1ca928f01ad06a6185865d0ce201ec07e81a9084a1d2402683470b564b8c18e4125824a22fc5a841a98ce21d242ed41a795d227ca0d2c3091ee9067e090811f11e5066659c9186832f291c5da419580f644f20c5c22314950596526866306da059400883730912087c508912b071a130c24486490b7617045c48a0f18aa08b42a280450fe211c48b241738022062c8ae81730fb5062e432801114a2094c3df41838a1a27720b9c5150a2207d40a48c2c82e305c4126824b1d6105c684582511d3105b61268579049e3a3a0b3c27502a63a643eb8e8a82bf19b43f3872f1c8105761bb87e682a3132c198414b8a9e089c118907881e7150c079413f8f56089c4eb413d8c8619542ab874281bb20dc06e4035806a159a09cd253258d0176436805c813f033c04f410d821a4ca2099cc8113d504460ec8110825b117c298412580da212208ac6270439042e1e08422813f034404f410389861ec204dc0b7140900fe01f809a82030cbc07ec07b06f903de5538a9f01fa244407b898f0b96040408f8a99180229c454d92c7099e1c9c56a41018eaa0b44397848f0cd903de08d82d10e5a1d9407b40fd8b9632e410f82230e7a27cc940883301f70adc16940f9a4ba05f207bca5d153503d6734873d08ce0d7c15740f38c86351c2b540e38b961bec01040e18446356c83640df8d0a172c734846707e20d7c1578f5e81bb412c82283c91d11036e27580db01be03cc0a088ed03da1fac3c780e101ba13ac286912d1256037423d84eb028223b431880e31eda1a2431f8a29118a0b0454040f381be0374275814111da130c41f850d01c1037e2758ad909d6036c06f80f3056e1db206fc4eb01b6037c3b680f513b629645c0811b0e024c949d088ac81eb13ac06d80df0eda03ce2618665107e03962868ace81bf13ac06f879b2742058c3f5878f15b21b5407040df89d623b43f5878f01bd038e334919f0c8a17b45038bef0a3a18948fe85ea81bf13ac56c80df01c313ac56740df8daa267c0b38a8081bb13ac56c40db89d6036c06e896712de09b423d87ac81bb036c275897d0b7e253206dc011122e0db448d828b17a20e3402284690b36246206bc30b012611fa064c0a11a9902ce18f81228163262c16840af987630ac20a8be2814f3a040a68e5a814b27a44ed8415138502869208568813b06044254099849a38a2048cf371e7a092c71a40898b7e1ffa043d10722f102165878bd3145e020e2a086b480f31ffc44340778036213c41e88e5115e29a44684075861e3aa2003c2d5000d018e3f28d6680bf083c6d6400f844e003a02ec31f1add0156054906a800f00040038688809b47dc6948172808b03fc2e5823d27360dac5d34043a72e296c3ad40418c4a158c254403989ce279a01ac61911c500ce76387e3208100be96c87db0e4e168a007c223120d002e60584db12c1002600d809105aa048c87188d102e22392002c68910520012003c8030df100164d990c6800703040ed8115005d0006002902b001e001c847800100720fbc84a8055212610b479c8ce91b0a0d7c028803300163a6c1e080031f2e00d406f80750d7a48740c288b3202203ec09284830011003e019800b1d3600e41e080031f2e00d40008007211e0fbc84a80df00ea1b0c3888055104a424a003c00f212e00e41e080031f2e002c74d8035000a40ac02a9093006636046c28487075a425484d825120a6010435e888106ba3ce402780068083000c7cb800f212e121c019800b1d3601548498357007200d41e0909b04a2414c002902b01ea1bd490e837f085e3ce44238185032a0694465400f80720f040058e9b00020154849803307ea0fc484a800f211d00e601c9095010e000201cc055212600e4847835700063e5c0058e9b006a00cc06f83db0f2e10a411d86bb0d7a153c3a28077055226245dc9098807300041af9187228647c40008889212a427400084612132002c74d80df0ae20174002902b00aa424c0448039039a423201cc349233e1602005c039212e002c84a829f000100e600080f5033d002e435915100020fdc22a80052056002c7ec81d11651002e0018f97212e423c243805521260d5c021800107ee03d484d83dd0e3e3ce4217837f0e8e1b943c88c6921310006002902b035e0002004c0e5073900068488005205603d47ec8009000212ec2589099212e455c0c280d51e7221ac0054001801200040018f971fb203e402a909321220d642238063000a40ac044804d09e600e43738afb251233bc20d8041213213ec8088045030a065479c803b01421a9c139820104b636b48444045800a40ac0e783c100f205f2020d09100aa)) (q (ReplayFast.packedGroup 6 0x165c369834f036d0266035867d0cf616ec009805d236a0aec00580570076133c06a82b70f9606f45a48955127e06dc04981e50352100c2348d8a80d7004c02e8051236a0aec8b28017048a0064005803b099e2c141fb806b0b2e146c46f8c2480d71974009800b0076133c5d187cb236a146c3d2834f041d017600985cb1a920aec3fb40518382002c01d84cf056e22fc842403b8026015c15d87cb16921fdc01d82b7001e246c48e8597210a41d41338f9480772d2410a4027a22e42941278ed88027015c00985cb237e352430c80a1047a009ca0392f2804f004c8df8619047a0dc42e580a11a92087c30e91b500ae002c32e838905762c14237802700760adc98b805d121a4b1c39687270ebe469456a895c8077004c2e58d49237e00c410182b70215009e0188649099e009a018d329056e33ea013c46f047a147c15d85cb01424a042a7834f06960d145a182b7017200ec98b805d121a11bc1e083390be61ea40dc8031004e01ac04c88810e2e0142035d04b09623f3a028c24f0b4a40b42ba90348077031c2588f4d1e76093c71640278076009a018c03104f601ac480403180d62562013c2c1031a2bdc0f7827b01c2148c4bc401380ae002c32e833902320e540f19329170e026c009802d004e0d7c122840904060d3c15a82b7001e205c636814323c6024401d812a8027197402b8119072a002c04d81e3170e4ca419c839d002e004c0188051048a0adc0488203069e0ad40078817028604ac4448a73044104ae1e0840923c62eec0c681b903de2e7a08cc1c10cba0464095816f135e062402b892f056e0d3c15d88bf1286072c48841898cba015c9a681c7039a24420b7c65d023204ac02b91bf0c3a1fc4016934d04060d2c1a282b71b5a213400782f903ed050e3438e93049e415a095d329254e00ac3f8870c8233015c20581191ada47dc99481af039e0adc1f28015005602b428b83bb028504662058057125e0f9415b8a9f0462089c08c90710b2e0de208cc92f12222a7c1138fd320e23a4c2c9814f034d015e02b81d700ae485408c92e100ae46fc32186170a0e0c2c316816f025631dc092416f82de015c283830b237e185c3168c7682df015c28391bf0c8610240a081a88257197402b812b237e18641ad830b0a0e01344888a9f069e089c5d8412b80ae141c185812b250e128c2b28acd237d04ae02b8231237e185c6624057825603fc095816f00ae086c8df91b50c2e190c6ef81c9040a49741188ab307324ca413983c104062f84475822b1112465444780bf019e462c67b817d20620624296860e845746fc3218ddf24ba4ca410191b517c2015c5598399081217cc85b891c840b05bc90a812b237e185c0e484a50cf6190c8da821b00160bdc2ab82b719f64ca41018be11222132c4094203839a19720e4c2d70f3a12843c185650e6905be09591bf11ce186c30c91a90f3904ae10d800b236a04ac0b78be111ce32bc970820310f6089c5f081c908f625aa101d08320e63a541ef89110d0a1fc20e4c1c9044e25ac8a5897482df04ac47392e1025621ec0b791f71762077615b88be82df0d3c32e412ba36a197410d800b0c5a08ac1a5834f068a08b40ee82f7071e3c64102820302de045c250812b191e041c08285bb05f61cec1198bb1044e1ca49ae42338e7637e4486416f84561974116834f03ba0e3c78c800b043646d434282f7040a0734475816f02c60dc411987932746002a119c7631236156c48e42059ada47dc0b78183040a23aa0c1c515030508162678dd283bb1a14116822b236a086c0ee865d068a03f43168caf09424a3c647856106b5077600581dd040908b6342928084570aec5a442218a52230a10ec00f03d220b20e5c1cb1fa5086e8bb91be8133376c726409181220264713824f1e6102661288098842b1fdc6d5420f9f723ffc0a6904e840b002c32e834f1ba62f843d285a90f1a0e8c0398137077a3b62101c6110bb612bc21342018c5a19a43208b9283ef1ffc48641dd8996133c48841d7a50e481a0e7d329056e005432841cb826e22fc92f90250f9605340de41c395e6471a0dec231117e3e4a005c685037a002c0e0c2b70461002e565800b022e06f45558ac90b86089c2cb897e801719741a7800b039606f40eb81cf0382070c1138ac883af23cc4b1894712c2165c15b89fd1205073e6b691f7265206bc5d18029048a05bc4ca41bda37e18641ad865d039e33ec994821f037a002c17b812f236a03fc1a7878d11e6251c48187cf1351073e0de91bf0c2e002c17b83090a1227120e6c34f0f19072e00581cb00a23c620e5c0d5037a002c3f880191e310726113894a82871c6411888bf1f263e440a18f8d1f1e201c47541c59e2a046c08f899283873dcc7c981551ea906f60de89168383046c4ca41bd953601cc005865d0a32265427181e9069e3a120ddc5650461002e342800b1595062e11385c306f60b3a0a5c227031504963bc91f107c9042e1188cfb1916365205cd3db0e05026e559829b0fe1002e15b8571021646fc32082bb013645dc33d92810c32002c5d185710fee2d248b287cb06b600645829153017217cc85b40b991be165c113814b210a3e547ea836f20e9002e08585710576002c66d88832525002e2b8810b013619ec28382bb0cba0d141a791bf0c821f3c94086190c3a06ec1ad88170172) (q (ReplayFast.packedGroup 6 0x87c04c84051b69039e04980ab14aa0bb2055c69f112e149203ac5cb0ade38442b38cfb174a013c31786250c32017402f82111ae62d3c03a8d97035a358449940758156172c2b78e110ace18645a7807723de359467d862f0c4a01740568099003a14243ef8b4506820d2c34f932700e902ae2e5856f0ace186405691ef013201dc5d384710b3e17cc34e40998b9602ac2b38619013102ae0259198813719a467d8064813319a4317856f0ace189445e408b8b96367c03b8244810f0074278407789aa2bf202bc12300f1007604c85cb09ae02b400e8b89071a0a2c6b2939b007717cc34e88ab0d35007600e808b0b96026405687df0bee17842e880ab007613d48c484fc80772a6c3aa8a2d26a2021c344401d8b96026405687df0bee178426b80ab0cd2300402b8129024e13d48ad8125145a00ec5d2835b003a159a02bc0570b96020403b81ac81032d0c0738cdb0add01de04c80ab0b9602b426b92650fbe015c0c08077011611446009187033a2c643678081039e2c74898408b8b96026405687df0bee178405584d724ca461c02b81810b6e020434480770ba2021c2e584d7013202b493287df0b6e02042fb931101361d0c49a865f03fe23dc2b785470d8e289421d40818912004432f874321b643a47d58f4b1b52438c2208d9b08d901de045808100ee12240b28d5080af172c04c80ad0fbe17dc2f080ab00ae065c0408535180200ee01d85ac8303015c05582dc815b179c6318c9a80ef02340d680768157015c13e409f87aa0f1c76840998c8a015c091861918aa172c26b8569171a018a043ca9b17a6150408540638c8a190434482d51bbe018c000869300b303940b8405780b20e34043861903fe172c04386190ad2191445480590c3a017c6b9821f071a19043198393015a08bc67d809f013217dc2e88057016a049204cc8a903021c340a382d70131027e0088204813322a427a82d90ed628546f088ea810f021c19185cb03ee079404383270576034c579809f0bed021e02c838d03ee2bf48f885cb0156021c1c583930cd218bc34e869f0bce293c28e81df163a080c1ad85470006128424f8c8f013107de046879b1fd502ae5a780b7018a167c44b4087871a189490a849706c6124c5a281ff010e0d0c44b40879a521dac16c90ed0022073a02ec053040501660fb85e70b96079482d820f1fd6016419387a880b307dc2f98e6900b20114145405983ca39a402e85cb1152085434f918d015607dc2f3851d03be021c44b905b041e3fac49a86690c5e36bc10d940f19f647bc2b380c30c4a224448880590fb226d44678b988437172c20b856e842b172c30c8566841f35cc30e82e883ef172c0f2905b03ee0c8c2b9420582ca07ba101c6691f6d07de11e86190d361a74193880f03ca172c8c683bf08f907be25e81eb9aee079c95741e5819a034419285e91df5078e1188a7a83af28442fc86052529073e50d812a839b434c34790da83170dec11385c303161824305855d267212320e5c46504710726181882305f1071e2cb85588383171449641b19aa628620d4c27d03621a0c02883c10c82153c1188227035216840e080c10176033c4d189d907822e2c83c90810a320f3c74b41c38b3e41640e141a98d0606a436841c18d0606a42cc41bd83b2076c96141b78c82467c2f0854883630adc13e41af878213bc0e341a995b60c8c0288227035e471440886f703520ddc5f641af8f661cbc30341a99b4e1bdc627413f80e616841f6813f0eb903265f7919e81071acc3fa405195b606a402882a915b2190432b808305d22b1c55d80c91231020e3208657035e020c2de8b7b12d6016c60940838c82195c0d78663237e130c545881d0dc607b43bf895f12d6252461e895280a3014404141af96fe305402d896c810709f456c405181060adc0288f6d025a0484486891f04f62412090c12101922924593827b185904865218c1504f62c82064d24d14f1014615d85cb02d6167c05581af112e014417b8a5913b62fc497a812b19fe025c06d81e91e5d01460d7812d0b96014431786690a12032429c8121191e3efa090c68913b630bc5998c170f8618fc09086af0ef626b2064c5cb0c5e19a4064835a835f190456c412d8b9618bc8d880930a120ba430c8c54810718bc4508bc115fa19045d08bbd0ba20adc5df8a2701062c1c191830301261e6c096934280cb120431789ff00c906a609181a90b960adc53d805f043e00440b288231ae6194c3ed87270c0d06a61b6801114f6087c5f58c49226a16fc50841a7823e1cca0c4c5a126cd05d638d807d01d603bc874871f1e96436c8c48b1d1f56434c6cd803e81cb039456c406780ce0b420b8d0ef0af243620b7c4570fd9050e185832102ea06c40d98dcf201104ae4a6896f12fa19942df84150de61d8489689668233227485b868882172e745e082eb17a503862e5821f06b6151c2b78d49048a36b40b883ff1971031e2628ad481734b34486409990720262052c9c303d62d7a04dc84b014a26ec4e1846b21bd02663b48910810b25c4460407985aa299455a407580de286c488406b8cd2142403a405d8486375c2b64057810a1a22028c543140d00ee445801b0912087c974863700f1004e0ea832c80171a14009851900ba014432e801301aa0adc00580570076133c15d87cb037a01ac33d867d0132) (ReplayFast.packedGroup 6 0x648f784d7062d009e0138619056e238a013c5cf0ad20a1c01980270a12173c15b802700b2001c5a281011199016647180af159900ce2e782b700662b34471403390ce126c15b8c26804f001c2e785690142219c0cd82b701fe4f2c01384d705ee01d45c88dc50a0e4dc428d8611083a1e042128be1084e00dc0a683330855009e2e78569056e219c07f819b05a63efc7b5865d10be146c12283fb07e2000483b828915fe334459d88d9049e3732002c8d707ea41da001c007056e01ac15b800705aa048c001819b0e7a336434482450c32151400080051aca0162002c0010d120cbc4148005218e235c2bb90c88007146c12c80330b9e000c0438cd9067e18640568a228007001c2e78033168a009c15b80c1019e0784976812300060a2403186190ac602642f9827d00f1018e0cd8669056e18bc433888f00c6236c3158109055602ac284400383be02ec0cd85cf19b215bc1f585450e4633dc0d580028067173c1438cd90c32146c01985f30172030404c40338b9e0a1c66c873d0ade146c2a28a73061a33242e882b916920adc0918cd90a7200cc13e828b05aa2b3c3a1810a810f001c15b827d00d7048c044402780d6173c0cd8627000e15a415b862f010e03fc313812305a60b24013812b020e02d450a406b8c4e219c00382b70c5e473c105806b1692021c16986270c3a196400382b7016a23ec41c8552810f189c30e8623021d01ae0ea81cb0a4241da003c0070012146a003c009060a0adc2e780070ad2219c03580870122351c30e80b306be461c06882810e9d02ce18291910b16178c4b94091800e01ac04385cf0ad20c1415b85570246024405984d701a60a0450182f881b3429c1278eda81a70b5427692c10b5e1a22059c3050b9e02842b48281097d024615b806b0012160415885b10b0211cc83b4087833609142e780a110ce0c140cd9245054e0be425f835f0c2901ae2e780070142219c2b48305071201ac8fc82a7097d01ae035800718aa021a035c00710ce01ac0488cd30c861a1467c858c8123173c18288670712028415b800909be2d044e78177231e09a40cd864d19a6024405d80b305aa23ec05a88b881230adc19a406b800e219c1c485cf014215a40048305056e01ac26f89cf168205dc140918e80d7001c433838918aa173c0508009060a066c15b80d30b0208fc159833501822d04035809081a7219c1c48c550b9e0284182866b0c5e4f6c59f89cf168201ac08986470c55001e31380071b120a0400380d30c4e03643279211060a46444e7810500120adc145806b113a0b5447c8fa881b300242a182b70c32151432788e3056e1a241dd889d05aa2b3c5b28aa481a7189c0039211060a464430c800902ee273c5a993af0041001e00482b70b02001a057c2f70a11001e31385430c3219ac317935b000d024625c9191017602cc1248118800f150c00483050c4e12e48c88619056e173c15c82950166238c0034009860a173c00486270c32464405680910d3e0cac5114091860a0242004c2b70246173c057832b00121a5c05cc0ad0a3900268cf88670b9e0adc0918569015e02e4056832b144609f400440b980c61a5428f85f6815f219c2e7856905660adc36880af0d421a7c2f3888f00c502be18293db0b9e15a48c6809b05020bf204dc16f03b611f204cc69d16121a6a019c2b704fa048c0198aeb156a2b0c47c86630b7e4cca044c21f15022ad40448aea8123322428e408b899605ea043c62f0a121c1203bc011042d01d62fe801c80d70c1433585091ee9013e11481c0807b00f413e804e807b2db403a806b16ce2da45b68d350c7600f442e40758a2a2d8a035c871009f048c5b5403d8b7e2d52013cfbf01f6004e0098123003a00cc03580270622004c0278371003a01d43be91a5151227dc01e8ac080eb009c188801302461cfc13e833b152501ae009812304fa2b3a01ec5c11b7d00ce26191b501a5009e009802706b6186434e869f0bd2463415e40278026048c02785cb042201dc00e86690c5e33ec8f785631262018c56f823e8027013c1b880990b9608440458077003a19a4341862f067201ac01386411f7e46fc1008503015a1f3426183fb05760e442cf88770d5a4c442fb92930386416428581db0026323c2e881b9025a17fc028809b0a1206140d6811706b614e4019803d163e2c8c1758b12807b27dc2d98ac08067024440b80d906b614e425e847907361ed43bd87850f1e1cbc28080b9010e01d401989df007a0382043c0af15622664572407580ea27e40b6816680eb0e6c3bd878708f2183431f8f57098215e40a981671b92082474c4027810e01d42e5816b009e01dc4478099011600745f480e700221a2445b80270aea15e42f990b281cf22dc27f40d393622b3a03ac01d00d64b04276807500222a9203ac04f0132022c00e807480d701dc00e83c10a064b0427682d900d643b203acd430b6901ae008859d0d11017605680d315e60a8c34e404f80ee172c2b791ef0ace18646b28099003a06bc2e5856f1c22159c67d8ba5009e18bc312861900ba02b402f8211003a01d4073806b024e1a7c65981db0601049e2e585670c32007403a80ad0c5e15bc312805d1c2233ec5d2804f01ce01ac300832b024e2eec3ef41278b9615bc70880750ace1864056862f0c4a017467d8ba5009e039c03b91ef1aca)))) (q (q (ReplayFast.packedGroup 6 0x2c56d8051010211ac045831109de018c07e87b70b76054205cc0b9005d02ce5568051010211ac48c802f0016130c1bb813e80df01bc0404051816600bc06f800b09d62b4c1e080510cc2246455d8087056e27ea06fca8b01a7037c069802e81bf246407380df0b8a198468c40e7958e00bc07880630a0e24640f680e7061a037c18a8a790cd63dd2078c0df12322aec4518ac681cf02cc06f868312320ce40318a530362146c52481f51146133c18a8a4314120c1c07382270462420a073c0630a0e294c01784eb044e08c43a4808100e63a5206fc0df005d02ce002802f805e048c56c402f95b20db456c802715b600440178ad9004e2b6c00880b3056e18d43308063012621fc5988a0901c6170465f8b2081672b64551827301ce2b640138adb01663122073cad9004e2b6c56c801118924b643ed8beb0b7e37fa048c0690e09018e0318005012206a45694091932e2b6c48c8ac70236133c048406395b2018c09140e1834e1e82031c0e100c62b62070c02715b60adc4fd8aad16fa104a031cac700c6037e56d80d98352034e0028ad280c71984031808101a6036408d800513aa26fc2d08d4a81b3018c040800512d606244b640d39232002c26189970123145431e866103d2297440087a106221bfc3938a3903220b34966816304f20afc53c921113f5018e00583c109d6014409781c50d06146c55d8063158e002c26186610a2a4dd467985bb0a121cd2031c00b09d60f0402884c300c602440e28abb00ce088c4fd409193a230244af81a726a5018e3418661261a018c5f080911492172405cc005185102d600c91988167004496d85bf146a2c540038bea813f09941224069813e01a2057c579036901a6034862d0c6222da04fc62d05b1027607881fa812304745a54089962e1cb2043c5c516990206040809d010e022407a8a9e8113020404f82271222002c0448087153613bc05780b30f6e02442d4851b0cbe1842059c089154e263c538813914b902be040809f0016130c0448087180216a43aa898f152e170c533409f810221c404ecaa10102001454f85970eaa192c4a7409186161edc283874909f1022604080050551021e33e867b0cde020404380890a9e0aa4048822714622a1c5ea827b1622244404989bd044a046c7cc4091812202745a3809d011228841148b9b0b761d545788b01012626d4935811b1221027604482270a9e08c404885bb0eaa1ba4371826f23760b2c30487e70bea4e5c04e827f086a10bc94b907a813b02244f940918cf619bc0408091000a069454f82270eaa0b0442989f30c3e2a5a048c0810cf619bc00281a5055229c40498aa70b762a6c04089110016130c3aa898f0a2a299a044c67d010219bc33d8f74810f499c54f4081810e2a9409183390101021e1b68aa4810303dc0138a8480f3146474b4039807201ae013812280ab14ec2a08c5e807300e432080648073190401c8c1d0c822fe43208c3708ee312c2868c4b2296317a01cc6410c8a1a2429d803915862b3c2cb8cb7156900e60b286410072190402a80658006004a02ac6630c82191434489ef044e165c9b14045808a19045cb86b6808b3fac3208b4e806b08c402a4027856e004c01340338d3e119434e403182ea1d0a013c2b71545001601380130a3600d4002803100c9001601a85cb0066009c04082f7000a4ea412f806b025e019407f8cfb008a01e404e88ea80f3172c3178c8f0bbe402a022c0050089019601980350016172c2b783fb00c901ae18584c70a6d011601a85cb275200cc17b800b0986009c009804500d62b5439381a714ea34444fb406b950649345624045806a172c9d4803305ee009c53b8aab13f2199c11185c7008900160198005015d01163ff926b121a047c58f4005808a00d401380330016037c00980791c221ea48f7800505ee33ec6ca85cb2502020415a809303e206b42f78a1d02c611a443284c300d604840438a33158a4c343e44087823e38743bd878f0daa37dc568406b923e24345f0827b216e2422022c03308de0114032c0270b9600d4019835b0c32196415a8dd5001615bc1ff80df2502202a022c03308de41dc2e8803501be0bdc00584c3004e004c10f80ff19f601146ca837100ca32641a287151436024c47892d512290196019846f006a037c022837105ee009c67d8d950b96031402f91ef01fe087c83b84630ce2084400580131ade019432a84c300d644a48e9808680d7247c486827b11f900ce2a78027002603dc03580350b9632e400582bb056a009c01986591ed6217c0bf82471066186409e87b7010233ec2b384730e1a2164475817d2316212a019c5cb004e00cc04480df1719022601a862f0b9632e403580b5191e009c005801308ce4a04277849b17c20244149406b806a01ac1a2808880d7172c01a80b31972002c05a87b701be23d415d80270cb21d0c30c847306b6159c8c58cfb00d5022605980350016009c2e58cb9016a1edc04080df11ea084415a80130c5e3754647849d093615bc82d80c3006235bc38687d924522504031809f011102d60bf923f01f902ce01a80ab89de002a048c09f01b100d62e580350122009c9cb82d30cba0fec3ef409190e2009c83b80131215022676d8ff502a64122043d30d158901e62e5856f07f62872035cced0e41018e0c18a9113a501660058c268067) (q (ReplayFast.packedGroup 6 0xc8c4e487a880ef09f40328bbb0102007c0d5806b002600442ca80a926c90196032806980120c1416d4065811e023409c8bf6808b0b242a6805e8047008c320865905a6008c320801f0016011432b808101fa196202ec231102e1dbc10e8e3d049e3e1a022c0230156008c022800b0cd23efc02e80bb037a0adc19391c70be217cc06c85090bf6008c320801f0cd2019412e8405022e2e9a032c641000a007c334806919da4d345d3405d80463efc09e8feb0f51014e23e82bb04f9012633480c30c71008e0ba80650022089c00885c3003e06ac4f292c701a5007e32285e1003e486c471401f8da20c4400f818300d6198c2df8f0f229e05ea00fc01f0da217843ca80230576167c42d854b0bd5008e368919f10d20a8c8c68814803f007c57e80810da20c44064802f0cca01242dd85cd00461ea407a806b0152004429e815d0145008e8cf86450bc219a423085490046041a024c6d1233e007c4308f0c803f178405b80c508e617dc00d80c5016e1b442e685cb0b3e09f40358011032e4d92003c1b706220adc2e683050106007c0358663000e00442de8003065617f40528049051e3c9c3f78d59002a0b540a281b0809319ac2fe80110b7a087c02486290c3a0b1c0dc837106ee020406d8109094d012618280e2803f007c0358007002214f415b830501060acc188874f057e04ec08a401f860a173400f82b9067e017200fc083036e0c4415b821f003e0cac01c806b000e01d43318077060a19ac15b816b028e044c11a82d500a601240d8401f803e04440b140a3a29e05ca00fc2b70622087c0358007032201d403b8083036e0bfc0b380a3003d05ae1638aec80ef00440528d1700ed059e00382c5046904ee01781a5027606bc18c4163805e001c03a819101060c148c78163034a04ec41040f985aa06c2071c0f9231d020e0db828305ea038c00383050366141c15b831100d6004403a8663229e020a02ec32b00720172071c00700ea0ae4035866305e20c1418882b70b9a02940e080810386038c0b5827681c70adc33180a500221bac8a785970ffa059c0d5869101c5070e003801100d6198c4a741c180d6001c00883770a1e16840084077807a4e3c03b41b98a7a16f433187e6814b02943e98172810700f40b980cb044e020a0dbc1d3056e3342001c06b000600442de81a502ee00bc0dac06b0cc61bcc3b088c702e900460088ae080ab004402a4035802200d20d8c011039d04ae008812a81cb004407241af80221eea052c0110149036e00880da8357004434440a9802202a20d4c0110f85069e008898c834b004444e419d80222d820cdc0111051065e00888ba8277004409d419180221a8a0c4c01125e9060e00888ae8303004443c417b802222520bbc011159d05d60088ab482e700445af416d802229b20b3c011171d05960088c0682470044622411580222bba069c011150102c600889ec80ef00444e64075802209c2035c01115d5010615382451996316a010d2c70161004609182b702ce004424486490042384403a402182ce0044010848900ee01ac1c6812301a63fac017823d0576151408a85cb00821fdc6498165174e23240c74115871a08f40298b7881a7048c181816700220084244838d0b9608f4108811502d901de0b3801117a20082008c123056e059c03b806b0b2212240b2821f002235dc0eb80d303cd01de331801100ee19d496d407780d628fc03b40d38126048c0b385cb0a12034a0b6ccfb0a8e010433f88dc82cf193c0f14153976e017a0a8c081240617cc2af41498716172c3ee413fa2864e9c46f40fd878209f407e8345258503f613e8641114e1c2c5c580050cd20d2c90d851901fa126c51e413d868a3c7a07ac6410cd206dc368919f0bc20ab407a810300461184080413986464022096c0290a09049e86890cd09f6404a090c463021504760028230823739c427d8eca81972dd408d8b7116ae198c07180cb1a95038e29e86630b86038c321811d044e1f9a08ec37b06ee00f432b808082370014071c12316ed01d603a80e280d301a464a411980d220ba08bc0691301044e03489fe821f01a45c9410b80d20b9a084c069089d041e03482a0820701a421e410180d21c9207ec06919ad03ee034886e81ef01a417740f580d23392078c0691035039e0348d1c81bf01a458640d980d2323a069c0692361030e0348218817301a48fe40b380d231da050c0690f99018e034821280bf01a43154051917e49aa018c2271489009e04086db039a11540cc4021804e1924040803100d60084001801109a2194c028801100d61374957899d0b82260a028c82b0fb62b040a489f68063009c324864f003a00842e5821100a2150c39e8e690142048c008821f1c2233ec11b9317041a07fc69881651a8e2fcc2c185e50bc600c405d817d116a07240f7403180d20edc04084730062298c3bc4051804e172c26b864f003a0204244812300222e3415d8051082e158c061810318d205cc1494051804e172c327801d0912048c02f84d7171a004410f93e70102159c0ff83b700a2072439d84e103d5014603483450d02014424d90ec80a3009c04084c300c60142045c86d101d009e091808109c2009c1b68ae306da2abc2358a9d005d018e32f848880a31e646ce83d107d23ada017c0d31516014406c802e80a302cc05c8aad005e) (ReplayFast.packedGroup 6 0x2667748025220502060408d5f00ca026205bc34f010502c600180050119026e032806921f5020e00185070152196430d84a902520c2c566808303e20d440ec828d0365020e001830b1f7e020c7ae8ae68107000c04d85070152196430d84a91f7e002c275928d010502b68819125004a3ba2041c02f0a36020a04dc507061602b40594083800613ac03783670326020c04d40af815e3b4477480751db502be057806500d243e2057d10300d64442056c0030a0e0c2c00584eb0e9205fa054c0030a0e0c2c05488a9119a4ea400584eb0e920edc008801b06ce33e438a80368153000c054800b093e141c185834f1819028e07d804480a7014c0518eb68153000c00584eb1ed647c4283830b0cde1d2405480b30147014c05190da81533b0475b801100a5029e7b58002814b14445ca40a380ae4352050d07900d641d203bc0050007000c017818902ee001c03b81b4813b146c8734003800e000a019c51d0066146a04dc193008600ba041c12700ca2eb2029c08300a601cc75d408381063b0204ac0951f41026680f912509f6447204bcee109f63ba2021c04321bd01fe03f8faa812b38fc0358fa280ff02547d091f11f46014c0398e3f1f4a03bc03f4095807200d47d289af1f45024603c908100d241e2040cef1108a39da030c061208e41340298e8280c3018403480731d11018674080572095017e02b8073014d01267f1814d2071010e87384fb2029006e2c280730bb1004e3219231265e150c30a82610cde485402f4011802200144448013009201842838043003602043848baf17b604b2040c0110086190c2f9858680c3485400840138022010c321865700260166003851a802722248a88013005e0164210800c80b3004402480430c860e6430a80a08027004402480430c86006c95280130016124c30a887301bd004e01780130e1a21cc0be40138e1a00440218643000e146c8a88421001a012408c80110086190c003851b237e4544210800d111207e424f84c3242a03a4024846900364a9c4f8805f058e004a024c043071e222405e801724860122009c17d00b2004c4ca40599126014c38e4013932234bc4ce401186e20164048838f00224544003806101d20204009819d0462057c3308ca702ca02c404b816c80270adc0094081844e0042009c2d5002608d436b883280270b540fc801280c3010c02c809107f60e3c1f7847108de4544003801b15f200a430a808105aa04ac9948a15107207f46668bcd0342074c17d819b00c102061fd9151056e08c4054842101ae47dc09582d91762418c040802e8123016401d801080b3010c5e880bd0e7a4a2c0a480498be6162a021c0590356010c02c81ab071a0122047c59715910166002808d07f60162046c04300762b72041c06921d102060c9931f22da0204530815721d613ec80b40819f7a13ec7f340778a221434091407587860202039c3cd010101ae1e4808080d30f3c040406587b6020202bc3e70101014e1ea8080809701cc04040438b3a020201dc5a1010100e61ec8080806b0f1c040402587c20202011c00500ed007e0f88142803b188c081401380520b5c99481b0800f001c011400981ba0202003c013000e17342fb800901220adc00f801d006a009413e849b00ea28f406d88f4804b001c00980690b9a17dc2f38a2306560ae42e8931100120c1415b801f004900760098069000e17342fb85e714460cac15c85d12622002418282b7003e0074012c0390106014c16982bf0136196417e806b04aa00ea00ec013000e1734182801f00d217dc2f38a2325020ae415b814104fa06ac03582d50eb21fbc000805701ca012c6c8807f070e0cf40b84013802600e4320801d033a009406d84f4804b001c00f80250086049404040438026186c01c8007004a00d42fb867b094a19040498cc900d6198c00e819d003e06ac30e840917d22b7c1888323005e23fc24c80a4806b007c2f38042804b004c3208181004a004c01c861b0cf64b842524025800e4c442fb85e711ee00941818a5a804b004c34a85d1004a001c01c801d0c820674008806b0c3a007c13582f9005a09545ae87bd0ec600d41b880a9034d00d62018150804b004c01c861d0c36001c049801f1b220194253867b0cfe249c2fb802d11ad004e00f8013004a28dc1698659006a06ac024c5970021009630080ad011e3e0452d88f7003e00943148049011e004c13e808c811f1804191879b26860aec82a809a811b08c416a8832804b007c334810f004a36b46b980130462007c31c827d01520b54830906b015e0002041c05319122bca03bc02d002e025446a40538d361a7c1958af2804b0094300801f048e004c029934319361a7c19588f705a60156118883280a7004c3008025000e024c029832b064602749cb88f7005a00a400b801f0cd2043c0a38a3d23ea23541ce865701f1014e049869d00aa19f40294055805a005c17c80f7167d014e00380130c020c0c15e8a5b01da00945d5802d0052007c334810f028e28f48fa805301f1010e5f484fd010100ee01786650356004402a813303524b9c5ae400780860c14003832b019e17cc01d86a10c3a3222021c007065617cc35085f50182026430e80bb019a05bc18087730085019630d84a30071001e00380d10bd20ca477d400780ca020c03b84110be62e2c00386a08107))) (q (ReplayFast.packedGroup 6 0x14003801d0016130c015872b0e5a1c9c39c875f001e1734017839b06f625dc0638960801f000c00584c3001e213448d818b06f61212015c003000a0adc00792c70126243200ec913056e000c0028007003a2ada013c0110061007e00186050c06385c0054019803e00440e280350006007c008812f00723e8c00580a7006e00640158007026e12ec7d4820b040e3de45ad83ff0fee0adc013821d1f1100d6001800b003e004409780370076000401a802b08ee130c24587850de23d640b081792652092c1848cfb1f1100ee05392808073000c00580a7003e0044097803700320fe471f8fab049e4a040004037800600ac01a8477014e001c00584c309161dec89c8787250200048b1891d124234b428a857f1a2900d601a8011122900d6015801f002204bc00380351f52145456240358022007c0978007040e3de40f4803480570adc001802b002200dc00f812f1482088c08e8f88806f00ac00f8011138e2542015c01f033e000c00f8011025e001415b823102963e2200cc02b163a21ac03e915b1f423e9405f801900ea0ee47d14035803e00444c94033920e292c9268a0a8057012c71f4029877201ba013c0031b461962011c0110155007e0018f6b000a001c185800b0986196415b8633003e008c4268027005600cc01486b912f500ce00180110016130c35c895c8057000c00280070016130c35c89768053000c00584c305c5009e008890312a225a456589610cc208a41bd8b368047000c15b8f6b000a08c40118acb0296023c835402380063dac9408001056e00141188011117e41ac39b87c1157e2af42bc8577038d007e0038ab71226000c002801d8cc2004455789f5010e2aa200dd2650085004e33e867f01b200360088669005e146c006812f0026184420e85110cf1004e00186170cb248fc01b80b50849003633886730022003406a84d322ce2f0a006c0030ce219cc30b8659009a00bc334851b0022184421380a5069e10ac0a6841d269a109401b92b50019004615b8003001613ac00980bd0006009c00584eb003e006c00988890c2a022c58e8011076e195424980b90b1600d415240138006006c00580270caa007c27580131ada4ca495392ab005200540158cfb019a033c0ca9243176603cc08c4013804e0d3c00180070036007c00580270caa007400184eb163a127c249801319f20d7c94e802f018a034401180a50fb200ec002813e8047184401980b90d19004e0018b1d00260184118821d0046246c01d90791d2e01a4840402380961f64042805f1c79006e15b8003001613ac00f91f1004e2c7432a8493003a008c0608035003600cc1a78061000a00e201ac003001613ac38640238006007c005849b00464ea42fa8003001613ac00f802709364ea40dd830323e22c7432a8493003a379c1a28061006a00e610e808d012100d61c5839314d6266a019ccfb00c608da011c00300460014001801f001613ac0138b1d23e2195400d80fb092621cc46a80448047000c00f800b09d6009c58e86550926004403b83b7004621cc0514027856e029c001801f004e454400880050006002c2758231003e127c00e807f1d8241ac007821d029e30c481f40278006007c00584eb163a3dac8f88052803f000c00584eb0a32000c00584eb003a007c30c86430caa0adc012867b0ace4a0402a40258162009a00fc0030cb20d2c0018659069e000c005803309d6009400f84550fbd007e001800b006613ac248801d003e041c01280090fbe000c00584eb00ee007422c858b056e0474058821d014201e2012c003001613ac0128059000600e400584eb003a007c080810d021612740179343006a063c28880991de2019488540398006002c33d84eb127a009201ac085014a02b2019c003003a002c2758071006a00941b3819908c200bc0678033010210e42544035806a015c001800b09d6007400f80d12316115422c800900d6162c03b80f1016208c410e80a11d2d00d6001800b09d6007400f88cd0bea000c005801d006a033c03884eb006612a409a802506ce1184040802e8067000c005801d2316033c32c84eb005e12543588039068a00ca01cc00301020d9c9f18039015e021405240358006002c2758057006901c68fb8d29095101ae00182470172189498a40578006002c27587de803f19a401792a500f602cc28d937b00190076001800b09d60c2c28380a9010619543a4801d019e007c38680358166042c012c039004a01ac88240258186009401a8ed6807301c402b803900e63b22038c09b1da601d476e401d8006002c27585070616020c3a48655015202dc41a809700e2032400e806b00ea019476e406ba22601ac775401d8006002c27580a901061954283830b0e9202dc41a809700390326769910500d2007487d40718006025c05b8835001613ac283830b01061d2432a80a900e2030c02b8073003a3b22061cecd049e094484f92ff20dd01c6001800b09d602a4283830b01061d2404b80b7106a1954012803500723b5c00ec14106ce02cc09081170216269c1dd80d1005e020400e807102a502ce1db857b0072176204bc003001613ac283830b0e9202a404b807b076e15ec4c380350b09025e283830b0165006e00d83b68103020404c80c30192009404b8e72819343f427d901a8187015c01c811a8133026402b80391da1) (q (ReplayFast.packedGroup 5 0x4e00f8025003e19840088477098601dc48d93731225002e0058013000f001c00c40138006004c012c0071241004e00880270042007c0094021800e2b1200fd21f0a261e12009cad11572245c015805a8017144401740038012002c03b817f002608c466280028027002c03b8833048e091406880bd005a2354014400ba5c2002407f8007002221ac00980d5240a061404f851901da00041fc800b0bee00d4139851b181e35a41269061007e3cca005c67b0cfa00da004c0110016009c28c800900ee00cc15c82308013029c008800b004e002424f849d0049002603b8007014e002c0088027003e286c4758033043e2acc11883bb0b9a0084073802f0936211c052851b012a00240c68f488043243401880210f123e7c0c39036806700ec419400b80ee029c00f812f038a3de400580330b2e3eaa005c00b0d9500de0058b82806b002c63d403380160eca001c85f000500c600581f280571904001402789d6000a011c00b00790086005832e803f002c0fc401d80162a3a00dc00b121d00660058a94801b002c5374005800600140068abc802f002c065401380063efc0178013014a0272009c01700263aea00bc01720720064872815502b63f8c3e38fa48033000c00c801709d63efc00e80491f4a011c098934d22ca041405f820b003600ba00ec0030016006427580d5002e40e43e38d6d1f4a06b40f687308033005c8c4915b00fa3e9400a80bb028e012200bc00b01d609048b29065002e33348749243049a0002009c00b1b8e01b4009903903f233340058003238233441cf81d103463292009c06d02b216248fb8fa480231974001400f80160b4a006c5c31551002e0058003000a0772005c003001e00440e2800d0016130c96882d1004224544c9808915710036001800f0022001415b800d004e004c0e282d08027000c009800d0042198400584c30861004e00680111571003600182b7000a0064006921301fe0d141a7801f00160fe443580d50022003c09780230026052c38c8f8b1f223e1c7c7801d1ee606fc14c857906aa05a2011c011001e071400182b7000a22fc0334021800e0044562400d86e200340114013801e067a006c00300320a9c009800b001a19541a292ff020e4a0423a862917ca0be401580030022003c00584c3056e00c4010872d0ebe07142454031844e088c019402b8022003c00382b7164a009c3e087290041008e0018019069e0044007812f000a0adc0e2805c803f008c001401d84620044007812f1aea3e544aa804f0ced003e0018005001e0adc00e811f003e48cc028401d8006004415b80050f82009c04987ff14e9003e00889150006) (ReplayFast.packedGroup 2 0x3c03b80012652497400a80a710aa295a000c0a70012004400180270016001400b80230022130c00e801b0c7e493490f800d0ef6010489c8787000234542bf8d2d000d0016001800b0026004401384c300422454330800516dd004e00580110986004c48b80e113c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36566 : (runProg 6 (evenMask 217) (s36566,get4 s36566 0) p36566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h46 h48 h64 h76 h84 h88 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R Z7290 u116 116),(R u1 Z3 1)⟩,⟨Z811,(R (R (R Z5218 u27 27) u91 91) u117 117),Z811,Z811⟩,⟨Z1862,(R Z5746 u102 102),Z1862,Z1862⟩,⟨(R u57 Z2942 57),Z6656,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z194,Z4398,(R Z7559 u116 116),Z194⟩,⟨(R u88 Z1103 88),(R (R Z5429 u27 27) u91 91),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5996,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6786,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4774 u76 76),Z7808,(R u1 Z405 1)⟩,⟨Z1499,(R Z5521 u102 102),Z1499,Z1499⟩,⟨(R Z2318 u46 46),(R Z6194 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3454,Z6895,Z3454,Z3454⟩⟩,⟨⟨(R Z650 u109 109),(R Z4903 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1735,(R Z5630 u109 109),Z1735,Z1735⟩,⟨Z2634,(R Z6410 u28 28),Z2634,Z2634⟩,⟨Z3712,Z7078,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4034 u76 76) u117 117),Z7398,(R u65 Z27 65)⟩,⟨(R u26 Z869 26),(R Z5247 u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5781,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2959 121),Z6714,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z272,(R Z4484 u109 109),Z7612,Z272⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5449 u27 27) u91 91),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2180,Z6042,Z2180,Z2180⟩,⟨(R Z3261 u128 128),Z6811,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4812 u27 27) u76 76) u91 91),Z7843,(R u26 Z459 26)⟩,⟨Z1582,(R Z5543 u109 109),Z1582,Z1582⟩,⟨(R (R Z2451 u109 109) u112 112),Z6268,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3530,Z6932,Z3530,Z3530⟩⟩,⟨⟨Z690,(R (R Z4965 u27 27) u91 91),Z690,Z690⟩,⟨Z1765,(R Z5663 u107 107),Z1765,Z1765⟩,⟨(R u20 Z2682 20),Z6448,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3759,(R Z7129 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4198,(R Z7459 u116 116),(R u1 Z43 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5268 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z6741,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4616 u107 107),(R Z7735 u28 28),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2212,Z6076,Z2212,Z2212⟩,⟨Z3355,(R (R Z6846 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z518 u27 27),(R Z4847 u76 76),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u88 Z1634 88),(R Z5582 u117 117),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u57 Z2518 57),Z6322,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z6993 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z714 7),(R Z5006 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R Z5685 u109 109),Z1818,Z1818⟩,⟨(R u62 Z2781 62),(R Z6547 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3817,Z7185,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4328 u27 27) u91 91) u102 102),(R Z7524 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5302,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z5859 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6760,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4707,(R Z7755 u28 28),(R u7 Z343 7)⟩,⟨Z1458,(R (R Z5497 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u48 Z2259 48),Z6124,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3415,Z6869,Z3415,Z3415⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4870 u76 76) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5607 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2592,Z6370,Z2592,Z2592⟩,⟨Z3658,(R Z7051 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z751 71),Z5046,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,(R (R (R Z5717 u102 102) u107 107) u109 109),Z1834,Z1834⟩,⟨(R u120 Z2856 120),(R Z6596 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3862,(R Z7248 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3973 u76 76),(R Z7297 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z828 1),(R Z5227 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1869 u116 116),(R (R Z5753 u107 107) u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2946 57),(R Z6668 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4406 u117 117),(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1114 88),(R (R Z5433 u27 27) u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6008,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3230,(R Z6791 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z422 65),(R Z4779 u76 76),(R Z7813 u116 116),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5526,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),Z6212,(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3470,Z6909,Z3470,Z3470⟩⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨Z1741,Z5645,Z1741,Z1741⟩,⟨(R Z2661 u116 116),Z6418,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3719,(R Z7085 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u76 76),(R Z7409 u116 116),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),Z5252,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1925,(R (R Z5790 u107 107) u109 109),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z6718,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4518 u102 102) u107 107),Z7622,(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R (R (R Z5454 u27 27) u91 91) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨Z3320,(R Z6816 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z484,(R Z4825 u76 76),(R Z7852 u116 116),Z484⟩,⟨Z1594,(R (R Z5555 u107 107) u117 117),Z1594,Z1594⟩,⟨(R u48 Z2461 48),(R Z6288 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3566,Z6939,Z3566,Z3566⟩⟩,⟨⟨Z695,Z4979,Z695,Z695⟩,⟨Z1788,(R Z5668 u117 117),Z1788,Z1788⟩,⟨Z2729,Z6468,Z2729,Z2729⟩,⟨Z3775,(R Z7134 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4232,Z7471,(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R (R Z5277 u107 107) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1992 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z6746 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4632 u109 109),(R Z7740 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5475 u27 27) u91 91) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4851 u76 76) u102 102) u109 109),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u88 Z1640 88),Z5588,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2547 121),Z6332,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z6998 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),Z5015,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨(R Z2795 u56 56),(R Z6554 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3825,Z7197,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7528 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5308 u117 117),Z1051,Z1051⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6764,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4734 u76 76),(R (R Z7761 u28 28) u116 116),(R u71 Z364 71)⟩,⟨(R Z1469 u30 30),(R (R Z5502 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2266,Z6138,Z2266,Z2266⟩,⟨Z3425,Z6875,Z3425,Z3425⟩⟩,⟨⟨Z615,(R (R Z4875 u76 76) u107 107),Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z5613 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6378,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3666,Z7056,Z3666,Z3666⟩⟩,⟨⟨(R u48 Z771 48),(R Z5052 u117 117),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1838,(R (R Z5724 u102 102) u107 107),Z1838,Z1838⟩,⟨(R u120 Z2860 120),Z6610,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3868,(R (R Z7255 u28 28) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3996 u76 76),(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5760 u107 107),Z1876,Z1876⟩,⟨(R u121 Z2950 121),(R Z6684 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4420,(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1129,Z1129⟩,⟨Z2163,Z6020,Z2163,Z2163⟩,⟨(R Z3234 u64 64),Z6801,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4801 u27 27) u76 76) u91 91),Z7824,(R u65 Z430 65)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u48 Z2404 48),Z6232,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z6917,Z3503,Z3503⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4955 u27 27) u91 91) u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1754,(R Z5653 u102 102),Z1754,Z1754⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,⟨Z3735,Z7090,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4080 u102 102),Z7420,Z35⟩,⟨(R (R Z912 u84 84) u90 90),Z5257,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1934,(R (R Z5795 u107 107) u109 109),Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6726,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4554 u107 107),(R Z7628 u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5459 u27 27) u91 91) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z6056,Z2198,Z2198⟩,⟨Z3325,(R Z6827 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4832 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1602 u91 91),(R (R Z5562 u109 109) u117 117),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6298,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3589,Z6946,Z3589,Z3589⟩⟩,⟨⟨Z701,Z4989,Z701,Z701⟩,⟨Z1792,(R Z5674 u107 107),Z1792,Z1792⟩,⟨Z2740,Z6484,Z2740,Z2740⟩,⟨Z3782,Z7153,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4314 u27 27) u91 91),(R Z7486 u116 116),(R u65 Z68 65)⟩,⟨(R u20 Z986 20),(R Z5284 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1997 7),(R Z5830 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6751,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4644 u109 109),(R Z7745 u28 28),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5480 u27 27) u91 91) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z6096 u116 116),Z2250,Z2250⟩,⟨Z3382,Z6860,Z3382,Z3382⟩⟩,⟨⟨Z550,(R (R Z4859 u76 76) u107 107),Z550,Z550⟩,⟨(R Z1655 u128 128),(R Z5594 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2572,Z6346,Z2572,Z2572⟩,⟨Z3642,Z7031,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5021 u107 107) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨Z2825,(R Z6566 u28 28),Z2825,Z2825⟩,⟨Z3837,Z7202,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4352 u27 27) u91 91),Z7542,(R u20 Z158 20)⟩,⟨(R Z1075 u117 117),(R (R Z5419 u27 27) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 Z2075 120),Z5964,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3198 126),Z6771,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4741 u76 76),(R (R Z7768 u28 28) u116 116),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1484,Z5509,Z1484,Z1484⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6152,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3439,(R Z6881 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z625,(R (R Z4882 u76 76) u109 109),Z625,Z625⟩,⟨Z1712,(R Z5619 u107 107),Z1712,Z1712⟩,⟨Z2613,Z6392,Z2613,Z2613⟩,⟨Z3677,Z7063,Z3677,Z3677⟩⟩,⟨⟨Z787,(R (R Z5209 u27 27) u91 91),Z787,Z787⟩,⟨Z1846,(R (R Z5730 u102 102) u109 109),Z1846,Z1846⟩,⟨(R u120 (R u88 Z2908 88) 120),Z6628,(R u120 (R u88 Z2908 88) 120),(R u120 (R u88 Z2908 88) 120)⟩,⟨Z3876,Z7267,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4010 u76 76),Z7367,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z5239 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,Z4473,(R Z7594 u28 28),Z268⟩,⟨(R u7 Z1146 7),(R (R Z5444 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6032,Z2171,Z2171⟩,⟨Z3257,Z6806,Z3257,Z3257⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R (R Z4805 u27 27) u76 76) u91 91) u109 109),(R Z7830 u116 116),(R u26 Z450 26)⟩,⟨(R Z1574 u27 27),(R (R Z5538 u102 102) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2427,Z6248,Z2427,Z2427⟩,⟨Z3521,(R Z6922 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R Z4960 u27 27) u91 91),Z683,Z683⟩,⟨(R Z1761 u102 102),(R Z5658 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,⟨Z3753,Z7100,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R Z7448 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5263 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1945 u46 46),(R Z5806 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3021 57),Z6732,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4592 u107 107) u109 109),(R Z7643 u28 28),(R u71 Z319 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R (R Z5464 u27 27) u91 91) u107 107),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2206,Z6066,Z2206,Z2206⟩,⟨Z3341,(R Z6842 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z497,(R (R Z4838 u76 76) u102 102),Z497,Z497⟩,⟨Z1606,(R Z5573 u117 117),Z1606,Z1606⟩,⟨Z2507,(R Z6310 u28 28),Z2507,Z2507⟩,⟨Z3610,(R Z6961 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z705,Z4996,Z705,Z705⟩,⟨Z1814,(R Z5679 u107 107),Z1814,Z1814⟩,⟨Z2745,(R Z6538 u28 28),Z2745,Z2745⟩,⟨Z3801,Z7167,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4322 u27 27) u91 91),Z7498,Z87⟩,⟨Z1027,(R Z5290 u109 109),Z1027,Z1027⟩,⟨(R u71 Z2013 71),(R Z5837 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6756,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4694 u117 117),(R Z7751 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2254 48),Z6108,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3388,Z6865,Z3388,Z3388⟩⟩,⟨⟨Z557,(R (R Z4864 u76 76) u117 117),Z557,Z557⟩,⟨(R u1 Z1672 1),(R (R Z5600 u102 102) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u58 58),Z6356,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3649,(R Z7043 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5032 u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,(R (R Z5709 u102 102) u109 109),Z1830,Z1830⟩,⟨Z2839,Z6580,Z2839,Z2839⟩,⟨Z3858,(R Z7217 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4364 u27 27) u91 91),(R Z7550 u116 116),(R Z189 u76 76)⟩,⟨Z1095,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z5980,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),Z6779,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4749 u76 76),Z7800,(R u1 Z389 1)⟩,⟨Z1495,(R Z5513 u109 109),Z1495,Z1495⟩,⟨Z2306,Z6176,Z2306,Z2306⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩,⟨⟨Z637,(R (R Z4894 u76 76) u117 117),Z637,Z637⟩,⟨Z1726,(R Z5624 u107 107),Z1726,Z1726⟩,⟨Z2623,Z6398,Z2623,Z2623⟩,⟨Z3696,(R Z7072 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R (R Z5213 u27 27) u91 91) u107 107),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1853,(R Z5741 u102 102),Z1853,Z1853⟩,⟨(R u57 Z2938 57),Z6644,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3880,Z7278,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7293,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5220 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1865 u116 116),(R (R Z5748 u102 102) u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2943 57),Z6660,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4400,Z7561,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1105 88),(R (R Z5430 u27 27) u91 91),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨Z3211,Z6788,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4775 u76 76) u107 107),Z7809,(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),Z5522,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2319 u46 46),(R Z6196 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4922 u27 27) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1736,(R Z5631 u109 109),Z1736,Z1736⟩,⟨Z2656,(R Z6411 u28 28),Z2656,Z2656⟩,⟨Z3713,Z7079,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4036 u76 76) u117 117),(R Z7401 u28 28),(R u65 Z28 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z5248,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5784 u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2960 121),Z6715,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,Z4490,Z7613,Z290⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R (R Z5450 u27 27) u91 91) u117 117),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2183,Z6044,Z2183,Z2183⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4818 u76 76) u109 109),(R Z7844 u116 116),(R u26 Z460 26)⟩,⟨Z1583,(R Z5547 u117 117),Z1583,Z1583⟩,⟨(R (R Z2452 u107 107) u112 112),Z6272,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3531,Z6933,Z3531,Z3531⟩⟩,⟨⟨Z691,(R Z4968 u102 102),Z691,Z691⟩,⟨Z1773,(R Z5664 u109 109),Z1773,Z1773⟩,⟨(R u20 Z2686 20),(R Z6456 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3760,(R Z7130 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4206,Z7461,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z5269 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5813 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4618 u107 107),(R Z7736 u28 28),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5471 u27 27) u91 91),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R Z519 u27 27),(R Z4848 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1635,(R Z5583 u117 117),Z1635,Z1635⟩,⟨(R u121 Z2535 121),Z6324,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z6995 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z716 7),(R Z5010 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z5686 u109 109),Z1819,Z1819⟩,⟨(R u62 Z2789 62),(R Z6548 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3820,Z7188,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4330 u27 27) u91 91),(R Z7525 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5303 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5862,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6761,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4714 u117 117),(R (R Z7757 u28 28) u116 116),(R u71 Z361 71)⟩,⟨Z1459,(R (R Z5498 u27 27) u91 91),Z1459,Z1459⟩,⟨(R u48 Z2260 48),(R Z6130 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3417,Z6871,Z3417,Z3417⟩⟩,⟨⟨Z599,(R (R Z4871 u76 76) u107 107),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5608 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6372,Z2596,Z2596⟩,⟨Z3661,Z7053,Z3661,Z3661⟩⟩,⟨⟨Z754,(R Z5047 u117 117),Z754,Z754⟩,⟨Z1835,(R (R Z5720 u102 102) u107 107),Z1835,Z1835⟩,⟨(R u120 Z2857 120),Z6600,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3863,(R Z7252 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3976 u76 76),Z7300,(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z5229,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1870 u116 116),(R Z5755 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4408 u117 117),(R Z7576 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1116 88),(R (R (R Z5435 u27 27) u91 91) u109 109),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6010,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,Z6793,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u76 76),(R Z7815 u116 116),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),Z5527,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6216,Z2401,Z2401⟩,⟨Z3471,Z6911,Z3471,Z3471⟩⟩,⟨⟨Z657,(R (R Z4952 u27 27) u91 91),Z657,Z657⟩,⟨Z1746,(R Z5648 u117 117),Z1746,Z1746⟩,⟨(R Z2662 u116 116),Z6420,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3725,Z7086,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4062 u27 27) u91 91),(R Z7413 u28 28),(R u65 Z32 65)⟩,⟨Z897,Z5253,Z897,Z897⟩,⟨Z1927,(R (R Z5791 u107 107) u109 109),Z1927,Z1927⟩,⟨(R u121 Z2964 121),Z6723,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4524 u102 102) u109 109),Z7624,(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5455 u27 27) u91 91) u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6050,Z2188,Z2188⟩,⟨Z3321,Z6817,Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4828 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1595,(R Z5558 u107 107),Z1595,Z1595⟩,⟨(R u48 Z2463 48),Z6292,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3568,Z6940,Z3568,Z3568⟩⟩,⟨⟨Z696,Z4981,Z696,Z696⟩,⟨Z1789,Z5670,Z1789,Z1789⟩,⟨Z2731,Z6472,Z2731,Z2731⟩,⟨Z3776,(R (R Z7135 u28 28) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R Z7472 u116 116),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),(R Z5279 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1993 7),(R Z5826 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3079,Z6748,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4633 u109 109) u117 117),(R Z7741 u28 28),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5476 u27 27) u91 91) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2247 48),Z6090,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4853 u76 76) u102 102),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u88 Z1643 88),(R Z5589 u107 107),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2548 121),Z6334,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R (R Z6999 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),Z5016,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5697,Z1823,Z1823⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6560 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3830,Z7198,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4338 u27 27) u91 91) u109 109),(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5309 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2041 48),(R Z5871 u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6766,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4736 u27 27) u76 76) u91 91),(R Z7763 u28 28),(R u71 Z365 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2282,Z6144,Z2282,Z2282⟩,⟨Z3427,(R Z6876 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4877 u76 76) u109 109),Z620,Z620⟩,⟨(R u65 Z1701 65),Z5615,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),Z6380,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3668,(R Z7058 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u48 Z774 48),(R Z5053 u117 117),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1839,(R (R Z5726 u102 102) u109 109),Z1839,Z1839⟩,⟨Z2868,Z6614,Z2868,Z2868⟩,⟨Z3873,Z7262,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u76 76),(R Z7354 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5235,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R Z5762 u109 109),Z1877,Z1877⟩,⟨(R u121 Z2951 121),Z6688,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z4422,(R Z7591 u28 28),Z247⟩,⟨(R u7 Z1141 7),(R (R Z5441 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z6022 u116 116),Z2164,Z2164⟩,⟨Z3254,Z6802,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4802 u27 27) u76 76) u91 91) u102 102),(R Z7825 u116 116),(R u65 Z431 65)⟩,⟨Z1555,(R Z5532 u102 102),Z1555,Z1555⟩,⟨(R u48 Z2405 48),Z6236,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,Z6918,Z3505,Z3505⟩⟩,⟨⟨Z679,(R (R Z4956 u27 27) u91 91),Z679,Z679⟩,⟨Z1758,(R (R Z5654 u102 102) u107 107),Z1758,Z1758⟩,⟨Z2668,Z6428,Z2668,Z2668⟩,⟨Z3737,Z7091,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4088 u107 107),(R Z7421 u116 116),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z5258 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1936,(R Z5802 u107 107),Z1936,Z1936⟩,⟨Z3018,Z6728,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R Z4558 u109 109),Z7629,(R u7 Z315 7)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R (R (R (R Z5460 u27 27) u91 91) u102 102) u117 117),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2200,(R Z6062 u28 28),Z2200,Z2200⟩,⟨Z3328,(R Z6839 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z491 u90 90),(R Z4833 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1603,(R Z5564 u109 109),Z1603,Z1603⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6300,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3591,(R Z6949 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z702,Z4990,Z702,Z702⟩,⟨Z1794,(R Z5675 u107 107),Z1794,Z1794⟩,⟨Z2741,(R Z6488 u116 116),Z2741,Z2741⟩,⟨Z3783,(R Z7156 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4316 u27 27) u91 91),(R Z7491 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5286 u109 109),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u71 Z2007 71),(R Z5831 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6752,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4646 u109 109),(R (R Z7746 u28 28) u116 116),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5482 u27 27) u91 91) u109 109),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2251,Z6098,Z2251,Z2251⟩,⟨Z3384,(R Z6861 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z551,(R (R Z4860 u76 76) u109 109),Z551,Z551⟩,⟨Z1659,Z5596,Z1659,Z1659⟩,⟨Z2573,Z6348,Z2573,Z2573⟩,⟨Z3644,Z7038,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z739 71),(R Z5028 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1827,(R Z5703 u117 117),Z1827,Z1827⟩,⟨Z2836,(R Z6568 u28 28),Z2836,Z2836⟩,⟨Z3839,Z7211,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4354 u27 27) u91 91) u117 117),Z7543,(R u20 Z161 20)⟩,⟨Z1076,(R (R (R Z5420 u27 27) u91 91) u102 102),Z1076,Z1076⟩,⟨(R (R Z2078 u102 102) u112 112),Z5968,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 Z3199 126),Z6774,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4742 u76 76) u107 107),Z7770,(R u71 Z369 71)⟩,⟨Z1485,(R Z5510 u102 102),Z1485,Z1485⟩,⟨(R (R Z2292 u76 76) u107 107),Z6160,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3441,Z6886,Z3441,Z3441⟩⟩,⟨⟨Z626,(R Z4889 u76 76),Z626,Z626⟩,⟨Z1717,(R Z5620 u107 107),Z1717,Z1717⟩,⟨Z2618,(R Z6394 u116 116),Z2618,Z2618⟩,⟨Z3689,Z7068,Z3689,Z3689⟩⟩,⟨⟨Z798,(R (R Z5210 u27 27) u91 91),Z798,Z798⟩,⟨Z1848,(R (R Z5731 u102 102) u109 109),Z1848,Z1848⟩,⟨(R u120 (R u88 Z2914 88) 120),Z6632,(R u120 (R u88 Z2914 88) 120),(R u120 (R u88 Z2914 88) 120)⟩,⟨Z3877,Z7268,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4014 u76 76) u107 107),Z7372,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z5242,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z5775 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2956 121),(R Z6710 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,Z4476,(R (R Z7595 u28 28) u116 116),Z269⟩,⟨(R u7 Z1148 7),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z6036,Z2173,Z2173⟩,⟨(R Z3258 u128 128),(R Z6808 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4807 u27 27) u76 76) u91 91),Z7831,(R u26 Z452 26)⟩,⟨Z1577,(R Z5540 u102 102),Z1577,Z1577⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z6256 u28 28),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3522,Z6925,Z3522,Z3522⟩⟩,⟨⟨Z685,(R (R Z4961 u27 27) u91 91),Z685,Z685⟩,⟨Z1762,(R (R Z5659 u102 102) u117 117),Z1762,Z1762⟩,⟨(R u20 Z2675 20),(R Z6442 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3754,Z7104,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u117 117),(R Z7449 u28 28),(R u1 Z40 1)⟩,⟨(R u20 Z921 20),(R (R Z5264 u102 102) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1949 u46 46),(R (R Z5807 u107 107) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3029 57),Z6733,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4598 u107 107),(R Z7648 u28 28),(R u71 Z320 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2207,Z6068,Z2207,Z2207⟩,⟨Z3351,(R Z6843 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z500,(R Z4839 u76 76),Z500,Z500⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5577 u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6312 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z6964,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),Z5000,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u107 107),(R Z5681 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,(R Z6542 u28 28),Z2772,Z2772⟩,⟨Z3803,(R Z7170 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4323 u27 27) u91 91),Z7504,Z88⟩,⟨Z1030,(R Z5291 u109 109),Z1030,Z1030⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z6757,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4696 u117 117),(R (R Z7752 u28 28) u116 116),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5487 u27 27) u91 91) u109 109),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u48 Z2255 48),Z6112,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3390,Z6866,Z3390,Z3390⟩⟩,⟨⟨Z559,(R Z4866 u76 76),Z559,Z559⟩,⟨(R u1 Z1677 1),(R Z5602 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2584 u58 58),(R Z6362 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,Z7048,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z5034 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z5712 u102 102),Z1831,Z1831⟩,⟨Z2842,Z6584,Z2842,Z2842⟩,⟨Z3859,Z7218,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4366 u27 27) u91 91),Z7552,(R Z190 u84 84)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5425 u27 27) u91 91),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u57 Z2095 57),Z5984,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3207 126),Z6780,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4750 u76 76),(R Z7801 u116 116),(R u1 Z392 1)⟩,⟨Z1496,(R Z5517 u117 117),Z1496,Z1496⟩,⟨Z2310,Z6180,Z2310,Z2310⟩,⟨Z3447,(R Z6891 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z646,(R Z4897 u76 76),Z646,Z646⟩,⟨Z1729,(R Z5626 u109 109),Z1729,Z1729⟩,⟨Z2629,Z6400,Z2629,Z2629⟩,⟨Z3707,Z7075,Z3707,Z3707⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R Z5214 u27 27) u91 91) u109 109),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1855,(R Z5742 u102 102),Z1855,Z1855⟩,⟨(R u57 Z2939 57),(R Z6648 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,Z7283,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3898,Z7294,(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R (R Z5221 u27 27) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1867 u116 116),(R (R Z5749 u102 102) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2944 57),Z6664,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4402,(R Z7562 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1106 88),(R (R Z5431 u27 27) u91 91),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2145,Z6000,Z2145,Z2145⟩,⟨Z3228,Z6789,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4776 u76 76) u109 109),(R Z7810 u116 116),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z5523 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2320 u46 46),Z6200,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,(R Z6899 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨Z1738,Z5638,Z1738,Z1738⟩,⟨Z2658,(R Z6412 u28 28),Z2658,Z2658⟩,⟨Z3715,(R Z7080 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),Z7407,(R u65 Z29 65)⟩,⟨(R u20 Z877 20),(R Z5249 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5785 u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6716,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,Z4494,Z7614,Z294⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5452 u27 27) u91 91),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2185,Z6046,Z2185,Z2185⟩,⟨Z3318,Z6813,Z3318,Z3318⟩⟩,⟨⟨Z462,(R (R Z4822 u76 76) u117 117),(R Z7846 u116 116),Z462⟩,⟨Z1588,Z5550,Z1588,Z1588⟩,⟨(R (R Z2453 u107 107) u109 109),Z6276,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3563,Z6934,Z3563,Z3563⟩⟩,⟨⟨Z692,(R Z4971 u109 109),Z692,Z692⟩,⟨Z1779,Z5666,Z1779,Z1779⟩,⟨(R Z2687 u56 56),Z6460,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3762,(R Z7132 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4212 u102 102),(R Z7466 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5271,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1987 7),(R Z5816 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3055 121),Z6744,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4620 u107 107),(R Z7737 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R Z5472 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2243 48),Z6080,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3372,Z6853,Z3372,Z3372⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4849 u76 76) u102 102),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u88 Z1637 88),Z5586,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2541 121),Z6326,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z6996 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z719 7),(R Z5011 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,Z5693,Z1820,Z1820⟩,⟨(R u62 Z2790 62),(R Z6550 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3823,Z7189,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4332 u27 27) u91 91),(R Z7526 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5305,Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5864 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6762 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4716 u117 117),(R Z7759 u28 28),(R u71 Z362 71)⟩,⟨Z1461,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1461,Z1461⟩,⟨(R u48 Z2261 48),(R Z6132 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3422,(R Z6872 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z606,(R (R (R Z4872 u76 76) u107 107) u117 117),Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z5609 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,Z6374,Z2605,Z2605⟩,⟨Z3663,Z7054,Z3663,Z3663⟩⟩,⟨⟨Z758,Z5049,Z758,Z758⟩,⟨Z1836,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1836,Z1836⟩,⟨(R u120 Z2858 120),Z6602,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3864,(R Z7253 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3990 u27 27) u76 76) u91 91),Z7301,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z5230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5757 u107 107) u117 117),Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u58 58),Z6680,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4416,(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1118 88),(R (R Z5437 u27 27) u91 91),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6012,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),(R Z6796 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4799 u27 27) u76 76) u91 91),Z7822,(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R Z5528 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2402 48),Z6224,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3472,Z6912,Z3472,Z3472⟩⟩,⟨⟨Z663,(R (R Z4953 u27 27) u91 91),Z663,Z663⟩,⟨Z1752,(R Z5649 u117 117),Z1752,Z1752⟩,⟨(R Z2663 u116 116),Z6422,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3732,Z7087,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4064 u27 27) u91 91),Z7416,(R u65 Z33 65)⟩,⟨Z909,(R Z5254 u117 117),Z909,Z909⟩,⟨Z1928,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6724,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4534 u102 102),(R Z7625 u116 116),(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5456 u27 27) u91 91) u102 102) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z6052,Z2194,Z2194⟩,⟨Z3322,Z6822,Z3322,Z3322⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4829 u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1600 u91 91),(R Z5560 u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 Z2472 48),Z6294,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3569,Z6941,Z3569,Z3569⟩⟩,⟨⟨Z699,Z4985,Z699,Z699⟩,⟨Z1790,Z5671,Z1790,Z1790⟩,⟨Z2735,Z6476,Z2735,Z2735⟩,⟨Z3778,Z7146,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),(R Z7481 u116 116),(R u65 Z66 65)⟩,⟨(R u20 Z974 20),(R (R Z5281 u107 107) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1995 7),(R Z5827 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6749,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4636 u109 109) u117 117),(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R Z5477 u27 27) u91 91) u107 107) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2248 48),Z6092,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R Z4857 u76 76) u102 102),Z547,Z547⟩,⟨(R u88 Z1646 88),(R Z5590 u109 109),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2556 u117 117),Z6340,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3637,(R Z7020 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z725 7),Z5019,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R Z5698 u117 117),Z1824,Z1824⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6562 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3833,Z7199,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4340 u27 27) u91 91) u109 109),Z7539,Z141⟩,⟨(R Z1073 u117 117),Z5312,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2053 u56 56),Z5956,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6769 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4738 u76 76),(R (R Z7764 u28 28) u116 116),(R u88 (R u71 Z366 71) 88)⟩,⟨(R Z1472 u30 30),(R (R (R Z5505 u27 27) u91 91) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6148,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3428,Z6878,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R (R Z4879 u76 76) u109 109) u117 117),Z621,Z621⟩,⟨(R u65 Z1703 65),Z5616,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6384,Z2611,Z2611⟩,⟨Z3670,Z7061,Z3670,Z3670⟩⟩,⟨⟨(R u48 Z777 48),Z5056,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1844,(R (R Z5727 u102 102) u109 109),Z1844,Z1844⟩,⟨Z2869,Z6620,Z2869,Z2869⟩,⟨Z3874,(R Z7263 u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u76 76) u102 102),(R Z7357 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5236 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R Z5764 u109 109) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6692,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z261,Z4464,(R Z7592 u28 28),Z261⟩,⟨(R u7 Z1143 7),(R (R Z5442 u27 27) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R Z6024 u116 116),Z2166,Z2166⟩,⟨Z3255,Z6803,Z3255,Z3255⟩⟩,⟨⟨Z436,(R (R (R Z4803 u27 27) u76 76) u91 91),Z7827,Z436⟩,⟨Z1557,(R (R Z5534 u102 102) u109 109),Z1557,Z1557⟩,⟨(R u48 Z2407 48),Z6240,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩,⟨⟨Z680,(R (R (R Z4957 u27 27) u91 91) u107 107),Z680,Z680⟩,⟨(R Z1759 u102 102),(R (R Z5655 u102 102) u109 109),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2669,Z6432,Z2669,Z2669⟩,⟨Z3738,(R Z7093 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4092 u109 109),Z7422,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5260 u102 102) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5803 u107 107) u117 117),Z1937,Z1937⟩,⟨(R u57 Z3019 57),(R Z6729 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R Z7630 u116 116),(R u7 Z317 7)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R (R Z5462 u27 27) u91 91) u102 102),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2202,(R Z6063 u28 28),Z2202,Z2202⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4836 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1604 u91 91),(R Z5565 u109 109),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6302,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3595,Z6956,Z3595,Z3595⟩⟩,⟨⟨Z703,(R Z4991 u102 102),Z703,Z703⟩,⟨Z1797,(R (R Z5676 u107 107) u117 117),Z1797,Z1797⟩,⟨Z2743,Z6492,Z2743,Z2743⟩,⟨Z3784,Z7158,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4318 u27 27) u91 91),Z7496,(R u65 Z70 65)⟩,⟨Z1023,(R Z5287 u109 109),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3107,(R Z6754 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z334,(R Z4648 u109 109),(R Z7749 u28 28),Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5483 u27 27) u91 91) u109 109),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2252,Z6100,Z2252,Z2252⟩,⟨Z3385,Z6863,Z3385,Z3385⟩⟩,⟨⟨Z553,(R Z4862 u76 76),Z553,Z553⟩,⟨(R u1 Z1663 1),(R Z5598 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3645,Z7039,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R Z5030 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1828,(R Z5704 u117 117),Z1828,Z1828⟩,⟨Z2837,Z6572,Z2837,Z2837⟩,⟨Z3840,(R Z7213 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4356 u27 27) u91 91) u117 117),(R Z7544 u116 116),Z163⟩,⟨Z1082,(R (R Z5421 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6776,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4745 u76 76),Z7798,(R u88 (R u71 Z370 71) 88)⟩,⟨Z1487,Z5511,Z1487,Z1487⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6168,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3443,Z6887,Z3443,Z3443⟩⟩,⟨⟨Z628,(R (R Z4890 u76 76) u117 117),Z628,Z628⟩,⟨Z1723,(R (R Z5621 u107 107) u117 117),Z1723,Z1723⟩,⟨Z2619,(R Z6395 u116 116),Z2619,Z2619⟩,⟨Z3690,Z7069,Z3690,Z3690⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5211 u27 27) u91 91) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1849,(R Z5738 u102 102),Z1849,Z1849⟩,⟨(R u120 (R u88 Z2920 88) 120),Z6634,(R u120 (R u88 Z2920 88) 120),(R u120 (R u88 Z2920 88) 120)⟩,⟨Z3878,Z7275,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4018 u76 76) u109 109),(R Z7375 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5243 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z5777,Z1895,Z1895⟩,⟨(R u121 Z2957 121),(R Z6712 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4478 u107 107),(R Z7596 u28 28),Z270⟩,⟨(R u7 Z1149 7),(R (R (R Z5446 u27 27) u91 91) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z6038,Z2175,Z2175⟩,⟨(R Z3259 u128 128),Z6809,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4808 u27 27) u76 76) u91 91),(R Z7835 u116 116),Z453⟩,⟨(R Z1579 u27 27),(R Z5541 u102 102),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6260,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩,⟨⟨Z686,(R (R (R Z4962 u27 27) u91 91) u117 117),Z686,Z686⟩,⟨(R Z1763 u102 102),(R Z5661 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u20 Z2676 20),(R Z6444 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3756,(R Z7105 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R Z7450 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z924 20),(R Z5266 u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1977,(R Z5809 u107 107),Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6734,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4602 u107 107),(R Z7671 u116 116),(R u71 Z321 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5467 u27 27) u91 91),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2208,Z6070,Z2208,Z2208⟩,⟨Z3352,(R Z6844 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4840 u76 76) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5579,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6316,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z6969 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),Z5001,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u107 107),(R Z5682 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),(R Z6544 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,(R Z7178 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4325 u27 27) u91 91) u102 102),(R Z7522 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5856,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6758,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4704,(R Z7753 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5494 u27 27) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2256,Z6116,Z2256,Z2256⟩,⟨Z3412,(R Z6867 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z561,(R Z4867 u76 76),Z561,Z561⟩,⟨(R u1 Z1678 1),(R (R Z5604 u102 102) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2585 u58 58),(R Z6364 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3653,Z7049,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z748 71),(R Z5035 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1832,(R (R Z5713 u102 102) u117 117),Z1832,Z1832⟩,⟨(R Z2848 u56 56),Z6588,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3860,Z7223,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4380 u102 102),Z7554,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1101 u30 30),(R (R Z5426 u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5990 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),(R Z6783 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4769 u27 27) u76 76) u91 91),Z7803,(R u1 Z398 1)⟩,⟨Z1497,Z5519,Z1497,Z1497⟩,⟨Z2313,Z6184,Z2313,Z2313⟩,⟨Z3449,Z6893,Z3449,Z3449⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4899 u76 76) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1730,(R Z5627 u109 109),Z1730,Z1730⟩,⟨Z2630,Z6402,Z2630,Z2630⟩,⟨Z3708,Z7076,Z3708,Z3708⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5216 u27 27) u91 91),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1857,(R (R Z5743 u102 102) u117 117),Z1857,Z1857⟩,⟨(R u57 Z2940 57),Z6650,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3882,(R Z7285 u116 116),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3915 u27 27) u91 91),Z7295,(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5224 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1868 u116 116),(R Z5752 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2945 57),(R Z6666 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4404,(R Z7564 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1113 88),(R (R (R Z5432 u27 27) u91 91) u102 102),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2151,Z6004,Z2151,Z2151⟩,⟨Z3229,Z6790,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z421 65),(R Z4778 u76 76),Z7811,(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R Z5524 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6208,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z6904,Z3469,Z3469⟩⟩,⟨⟨Z653,(R Z4929 u109 109),Z653,Z653⟩,⟨Z1740,Z5641,Z1740,Z1740⟩,⟨(R Z2660 u116 116),Z6416,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3716,Z7082,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),Z7408,(R u65 Z30 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5250 u109 109),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5788,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4508,Z7615,(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5453 u27 27) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6047,Z2186,Z2186⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩,⟨⟨Z473,(R Z4824 u76 76),(R Z7849 u116 116),Z473⟩,⟨Z1589,(R (R Z5551 u107 107) u109 109),Z1589,Z1589⟩,⟨(R u48 Z2459 48),Z6284,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3564,(R Z6936 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z693,(R Z4975 u117 117),Z693,Z693⟩,⟨Z1787,Z5667,Z1787,Z1787⟩,⟨Z2722,Z6464,Z2722,Z2722⟩,⟨Z3763,(R Z7133 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4224 u109 109),Z7469,(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5273 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),(R Z5823 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6745,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4630 u109 109),(R (R Z7739 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5473 u27 27) u91 91) u107 107) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z6082,Z2244,Z2244⟩,⟨Z3373,(R Z6854 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1638,(R Z5587 u102 102),Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z6328,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z6997 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z720 7),(R Z5012 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R Z5694 u117 117),Z1821,Z1821⟩,⟨(R u62 Z2792 62),(R Z6552 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3824,(R Z7192 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4334 u27 27) u91 91) u107 107),(R Z7527 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5306,Z1049,Z1049⟩,⟨Z2024,(R Z5865 u117 117),Z2024,Z2024⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6763,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4730,(R Z7760 u28 28),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1464,(R (R Z5501 u27 27) u91 91),Z1464,Z1464⟩,⟨Z2262,Z6136,Z2262,Z2262⟩,⟨Z3424,Z6874,Z3424,Z3424⟩⟩,⟨⟨Z609,(R (R Z4874 u76 76) u107 107),Z609,Z609⟩,⟨(R u65 Z1698 65),Z5612,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z6376,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3665,Z7055,Z3665,Z3665⟩⟩,⟨⟨Z770,Z5050,Z770,Z770⟩,⟨Z1837,(R (R Z5723 u102 102) u107 107),Z1837,Z1837⟩,⟨(R u120 Z2859 120),Z6604,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3866,(R Z7254 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3992 u27 27) u76 76) u91 91),Z7302,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5231 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z5759 u107 107),Z1873,Z1873⟩,⟨(R u121 Z2949 121),(R Z6682 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4418,(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5438 u27 27) u91 91),Z1127,Z1127⟩,⟨(R (R Z2162 u46 46) u58 58),Z6016,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),Z6799,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4800 u27 27) u76 76) u91 91),Z7823,(R u65 Z428 65)⟩,⟨(R Z1547 u90 90),Z5530,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u48 Z2403 48),(R Z6228 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z6915 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4954 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1753,Z5652,Z1753,Z1753⟩,⟨(R Z2664 u116 116),Z6424,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3733,Z7088,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,Z7419,(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5256,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5794 u107 107) u109 109),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6725,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4548 u102 102),Z7627,(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5458 u27 27) u91 91) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z6054,Z2196,Z2196⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4830 u76 76) u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1601 u91 91),(R Z5561 u109 109),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6296,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3570,Z6942,Z3570,Z3570⟩⟩,⟨⟨Z700,Z4986,Z700,Z700⟩,⟨Z1791,(R (R Z5672 u107 107) u109 109),Z1791,Z1791⟩,⟨Z2738,Z6480,Z2738,Z2738⟩,⟨Z3780,Z7147,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,Z7483,(R u65 Z67 65)⟩,⟨(R u20 Z980 20),(R Z5283 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1996 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6750,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4642 u109 109),(R Z7743 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5479 u27 27) u91 91) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u48 Z2249 48),(R Z6094 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3380,Z6859,Z3380,Z3380⟩⟩,⟨⟨Z548,(R (R Z4858 u76 76) u102 102),Z548,Z548⟩,⟨(R u88 Z1649 88),Z5592,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2560,(R Z6344 u116 116),Z2560,Z2560⟩,⟨Z3641,(R Z7025 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z733 71),Z5020,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7200 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4350 u27 27) u91 91),Z7541,(R u20 Z155 20)⟩,⟨(R Z1074 u117 117),(R (R Z5418 u27 27) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u120 Z2062 120),Z5960,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3197 126),Z6770,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4739 u76 76),(R (R Z7766 u28 28) u116 116),(R u71 Z367 71)⟩,⟨Z1481,(R (R Z5508 u27 27) u91 91),Z1481,Z1481⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6150,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3430,(R Z6879 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z623,(R (R Z4881 u76 76) u109 109),Z623,Z623⟩,⟨(R u65 Z1704 65),(R (R Z5617 u107 107) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6386,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3675,Z7062,Z3675,Z3675⟩⟩,⟨⟨Z779,(R (R Z5208 u27 27) u91 91),Z779,Z779⟩,⟨Z1845,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1845,Z1845⟩,⟨(R Z2877 u117 117),(R Z6622 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3875,Z7266,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4008 u76 76) u102 102),(R Z7358 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z5238 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,(R Z5766 u109 109),Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R Z6704 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R Z4472 u102 102),(R Z7593 u28 28),Z267⟩,⟨(R u7 Z1145 7),(R (R (R Z5443 u27 27) u91 91) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2167,Z6028,Z2167,Z2167⟩,⟨Z3256,(R Z6804 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z440,(R (R (R (R Z4804 u27 27) u76 76) u91 91) u107 107),(R Z7828 u116 116),Z440⟩,⟨Z1568,(R Z5537 u102 102),Z1568,Z1568⟩,⟨Z2413,Z6244,Z2413,Z2413⟩,⟨Z3519,Z6920,Z3519,Z3519⟩⟩,⟨⟨Z682,(R (R (R Z4958 u27 27) u91 91) u109 109),Z682,Z682⟩,⟨(R Z1760 u102 102),(R Z5657 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u20 Z2670 20),Z6434,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3739,(R Z7097 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R Z7444 u28 28),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R Z5262 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1943,(R Z5805 u107 107),Z1943,Z1943⟩,⟨(R u57 Z3020 57),Z6731,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4590 u107 107) u109 109),Z7631,(R u71 Z318 71)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R (R Z5463 u27 27) u91 91) u102 102),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2204,(R Z6064 u28 28),Z2204,Z2204⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4837 u76 76),Z493,Z493⟩,⟨(R Z1605 u91 91),Z5572,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6304,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3609,(R Z6957 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z704,Z4992,Z704,Z704⟩,⟨(R Z1813 u107 107),(R Z5678 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2744,(R Z6536 u28 28),Z2744,Z2744⟩,⟨Z3800,(R Z7165 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4321 u27 27) u91 91),Z7497,(R u65 Z71 65)⟩,⟨Z1024,(R (R Z5288 u109 109) u117 117),Z1024,Z1024⟩,⟨(R u71 Z2012 71),(R (R Z5834 u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6755,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4688,(R Z7750 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u48 Z2253 48),Z6104,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3386,Z6864,Z3386,Z3386⟩⟩,⟨⟨Z555,(R Z4863 u76 76),Z555,Z555⟩,⟨(R u1 Z1666 1),(R (R Z5599 u102 102) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u58 58),Z6354,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3647,Z7040,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R Z5031 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,Z5707,Z1829,Z1829⟩,⟨Z2838,Z6576,Z2838,Z2838⟩,⟨Z3854,Z7215,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4362 u27 27) u91 91),Z7545,(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1086,Z1086⟩,⟨(R u57 Z2086 57),Z5976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),(R Z6777 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4746 u76 76),Z7799,Z387⟩,⟨Z1490,(R Z5512 u107 107),Z1490,Z1490⟩,⟨(R (R Z2294 u76 76) u112 112),Z6172,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3445,Z6888,Z3445,Z3445⟩⟩,⟨⟨Z631,(R Z4893 u76 76),Z631,Z631⟩,⟨Z1724,(R Z5623 u107 107),Z1724,Z1724⟩,⟨Z2620,(R Z6396 u116 116),Z2620,Z2620⟩,⟨Z3691,Z7070,Z3691,Z3691⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5212 u27 27) u91 91),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1851,(R (R Z5739 u102 102) u117 117),Z1851,Z1851⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6636,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3879,(R Z7276 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u76 76) u109 109),(R Z7390 u116 116),(R u65 Z26 65)⟩,⟨Z864,Z5245,Z864,Z864⟩,⟨Z1897,(R Z5779 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z6713,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z271,(R Z4482 u109 109),Z7607,Z271⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5448 u27 27) u91 91),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨(R Z3260 u128 128),Z6810,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R (R Z4809 u27 27) u76 76) u91 91) u117 117),Z7837,(R u26 Z456 26)⟩,⟨Z1581,(R Z5542 u107 107),Z1581,Z1581⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6264,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3525,Z6927,Z3525,Z3525⟩⟩,⟨⟨Z689,(R (R Z4964 u27 27) u91 91),Z689,Z689⟩,⟨(R Z1764 u102 102),(R Z5662 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u20 Z2681 20),Z6446,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3758,(R Z7128 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4196 u27 27) u91 91),(R (R Z7451 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),(R Z5267 u102 102),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1981 7),(R Z5810 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4614 u107 107),(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨Z1235,(R (R Z5468 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2210,Z6074,Z2210,Z2210⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4843 u76 76),Z515,Z515⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5580,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),Z6318,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,(R Z6992 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5004 u102 102) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),(R (R Z5683 u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2780 62),(R Z6546 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3806,Z7179,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4327 u27 27) u91 91) u102 102),(R Z7523 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5301,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5858 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3124,Z6759,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z341 7),Z4706,(R Z7754 u28 28),(R u7 Z341 7)⟩,⟨Z1447,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1447,Z1447⟩,⟨Z2258,Z6120,Z2258,Z2258⟩,⟨Z3413,Z6868,Z3413,Z3413⟩⟩,⟨⟨Z564,(R (R (R Z4868 u76 76) u107 107) u109 109),Z564,Z564⟩,⟨(R u65 Z1689 65),(R Z5606 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u58 58),Z6368,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3656,Z7050,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),Z5042,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,(R Z5715 u102 102),Z1833,Z1833⟩,⟨(R Z2850 u56 56),Z6592,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,Z7224,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4392 u109 109),Z7558,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u121 Z2119 121),(R Z5992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),Z6785,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4773 u76 76) u102 102),(R Z7806 u116 116),(R u1 Z404 1)⟩,⟨Z1498,Z5520,Z1498,Z1498⟩,⟨(R Z2316 u46 46),Z6188,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3452,Z6894,Z3452,Z3452⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4900 u76 76) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1734,(R (R Z5628 u109 109) u117 117),Z1734,Z1734⟩,⟨Z2632,Z6404,Z2632,Z2632⟩,⟨Z3710,Z7077,Z3710,Z3710⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5217 u27 27) u91 91),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1859,(R Z5745 u102 102),Z1859,Z1859⟩,⟨(R u57 Z2941 57),Z6652,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3883,Z7287,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36566 ok36566)
