import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s21138 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7969660049559096819724) (lf 155653) (lf 155653)) (lf 3154468903) (lf 52232909905947) (lf 116560715481146)) (node (lf 3288604689) (lf 105015911276715) (lf 135805726941351) (lf 126456320278586)) (node (lf 50029725442067) (lf 125907571875973) (lf 2039929) (lf 1130493676355878932)) (node (lf 12013838499) (lf 16040714439) (lf 3178801) (lf 1130534359494672422))) (node (node (node (lf 2483101701) (lf 7010483405318030360596) (lf 2483101701) (lf 2483101701)) (lf 105564995944592) (lf 1008927827197329564) (lf 136354072559706)) (node (lf 14161191059) (lf 34638576148527) (lf 7449698347) (lf 123159530176596)) (node (lf 990879889489035404) (lf 5973286983) (lf 3162371) (lf 1130507970141470742)) (node (lf 125355869642884) (lf 14698569923) (lf 3342697) (lf 138001461477438))) (node (node (node (lf 145136608681988) (lf 891813892429758502) (lf 145136608681988) (lf 145136608681988)) (lf 1499191) (lf 15101321433) (lf 116559775957036)) (node (lf 10671546515) (lf 4362584096) (lf 974899) (lf 1130485978969063432)) (node (lf 12819112095) (lf 14564270217) (lf 3244301) (lf 138003205521434)) (node (lf 10994520702001000833058) (lf 9003002018649834291348) (lf 8412490002516081475612) (lf 1130534361642156102))) (node (node (node (lf 253969) (lf 8781623061066245931070) (lf 253969) (lf 253969)) (lf 135802505322647) (lf 125909316706469) (lf 116560447045686)) (node (lf 12416458901) (lf 14161584323) (lf 1728691) (lf 1130485979237498892)) (node (lf 12953329823) (lf 4966613004) (lf 3162395) (lf 138001058660388)) (node (lf 95119232770189) (lf 8120901705) (lf 123155772080156) (lf 8781505937789120135176)))) (node (node (node (node (lf 548899) (lf 891789696731136012) (lf 548899) (lf 548899)) (lf 7449468967) (lf 122610379350227) (lf 123158187999296)) (node (lf 1187981) (lf 1126003273486450858) (lf 1108016365720846502) (lf 123158187999296)) (node (lf 10404369013426501156891) (lf 5302198343) (lf 1121531563521802424) (lf 1130507970007253012)) (node (lf 15235080355) (lf 1843407) (lf 3309873) (lf 1130511270018580522))) (node (node (node (lf 4630683653) (lf 828753600967917590) (lf 4630683653) (lf 4630683653)) (lf 3959873587) (lf 12913153249393756454942) (lf 1835104)) (node (lf 1220629) (lf 11732412989545260630046) (lf 1941733) (lf 125358956118106)) (node (lf 8117414157133615890572) (lf 48933166948361) (lf 3227907) (lf 1130525562327777302)) (node (lf 1324114369164197927) (lf 48384216547396) (lf 3309935) (lf 138003608961118))) (node (node (node (lf 145140366835721) (lf 1071957877524906022) (lf 145140366835721) (lf 145140366835721)) (lf 65425170161703) (lf 1013431976714764448) (lf 123156845821996)) (node (lf 100066162565266) (lf 106115557171377) (lf 2007267) (lf 1130494775062216712)) (node (lf 14966841503) (lf 6107521091) (lf 3211535) (lf 1130494776672829472)) (node (lf 12483657899) (lf 6376022087) (lf 8486322014807327686684) (lf 1130525566756962392))) (node (node (lf 647215) (lf 9076653868811560468630) (lf 9003074083391570215076) (lf 125356540198966)) (node (lf 14564139157) (lf 15235342531) (lf 2007253) (lf 1130494775330652172)) (node (lf 15100813469) (lf 7449731147) (lf 3178785) (lf 1130525563267301412)) (node (lf 103915460010125) (lf 136904298930389) (lf 136349911810076) (lf 5534689831825006821388)))) (node (node (node (node (lf 1597573) (lf 7969714092754625363980) (lf 1597573) (lf 1597573)) (lf 11215908654132681342992) (lf 1126020867820241098) (lf 125357748158536)) (node (lf 1450129) (lf 12685107357) (lf 9076870067985174806694) (lf 8412670170690432434248)) (node (lf 18143888236557) (lf 113263121064130) (lf 2056379) (lf 1130534358286712852)) (node (lf 1351717) (lf 1843345) (lf 3178821) (lf 1130525563669954602))) (node (node (node (lf 13221568645) (lf 101166210138138) (lf 13221568645) (lf 13221568645)) (lf 12282388627) (lf 123160269275294) (lf 2031736)) (node (lf 14295408787) (lf 105565935583414) (lf 1648378493358686254) (lf 9150612004428334268512)) (node (lf 4228128799) (lf 119310502125765) (lf 3178761) (lf 137999849668634)) (node (lf 15436406946) (lf 117112149942421) (lf 94568469331996) (lf 1130514569895690302))) (node (node (node (lf 3020136461) (lf 7969849220534656024624) (lf 3020136461) (lf 3020136461)) (lf 105015777091751) (lf 843875) (lf 8486340043499488362550)) (node (lf 14563860629) (lf 869299194305052832) (lf 2023651) (lf 1130507969201946632)) (node (lf 53330676293661) (lf 119860593516738) (lf 3178773) (lf 1130507970812559392)) (node (lf 26941055131685) (lf 7986733079) (lf 8043645193033766928412) (lf 5903588682303826657288))) (node (node (lf 1695903) (lf 16711688377) (lf 7449927719) (lf 8043645209526441345082)) (node (lf 14564139145) (lf 1613893) (lf 8121147447) (lf 1130507969470382092)) (node (lf 12953329809) (lf 1695947) (lf 3162407) (lf 134702523793446)) (node (lf 8707655931444491223180) (lf 16711885013) (lf 119858310889516) (lf 6124985642184786214924)))) (node (node (node (node (lf 106663500726404) (lf 972878683977744396) (lf 106663500726404) (lf 106663500726404)) (lf 106114751766673) (lf 14832853149) (lf 125358553464916)) (node (lf 1812127763) (lf 864795044787617948) (lf 8121000009) (lf 123158724870216)) (node (lf 121506840682637) (lf 126457663250626) (lf 1941725) (lf 1130494776001740822)) (node (lf 94569074278532) (lf 745555) (lf 3293511) (lf 1130512369932877872))) (node (node (node (lf 11074183301) (lf 828755801064947750) (lf 11074183301) (lf 11074183301)) (lf 409636) (lf 6510329944) (lf 7084387488397454164012)) (node (lf 14295408773) (lf 1581121) (lf 1941681) (lf 126459138850916)) (node (lf 6375596059) (lf 119310502125705) (lf 3293449) (lf 138001460477978)) (node (lf 1400875) (lf 9003002018649834406084) (lf 136349911810076) (lf 1130514570298343492))) (node (node (node (lf 85771571798148) (lf 1071965575314260038) (lf 85771571798148) (lf 85771571798148)) (lf 135802102669463) (lf 15504007363) (lf 105565330604086)) (node (lf 12416376969) (lf 5033730115) (lf 2056403) (lf 1130525561388253192)) (node (lf 10625756967207516225552) (lf 119860593516738) (lf 3211543) (lf 1130534359092019232)) (node (lf 24741830492172) (lf 5973385289) (lf 8265123215508996046876) (lf 828753600028393480))) (node (node (lf 2214731789) (lf 34638576050203) (lf 61029808136231) (lf 9150566947541339553850)) (node (lf 972878684649324680) (lf 97926681115941660810297348) (lf 16712130791) (lf 1130534357749841932)) (node (lf 2885984291) (lf 13893198023) (lf 3326247) (lf 1130512369261789222)) (node (lf 3288719403) (lf 16711885001) (lf 105565330604086) (lf 7010429357724455305228))))) (node (node (node (node (node (lf 286725) (lf 8191020978444014092300) (lf 286725) (lf 286725)) (lf 4228243499) (lf 52232909840411) (lf 1523770)) (node (lf 9731940489) (lf 9224227824150620029098) (lf 131407143297191) (lf 136351925076026)) (node (lf 50031738724379) (lf 125908377182341) (lf 8121139288) (lf 1130494775867523092)) (node (lf 15235063971) (lf 16040845519) (lf 3211569) (lf 1130500274902138922))) (node (node (node (lf 4630585349) (lf 7305631310497920057364) (lf 4630585349) (lf 4630585349)) (lf 1466419) (lf 1826911) (lf 1785946)) (node (lf 12013723795) (lf 96111964126363120197550110) (lf 6644391979) (lf 125358553464916)) (node (lf 990895282853224596) (lf 48933166964745) (lf 3187075) (lf 1130511268676403222)) (node (lf 1324087980348203042) (lf 14698569875) (lf 3162479) (lf 138001998348358))) (node (node (node (lf 1188989885118226436) (lf 909828290939273254) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 34638307680295) (lf 15101321377) (lf 8265123224305089069100)) (node (lf 12282159251) (lf 106115691389105) (lf 811091) (lf 137997836304392)) (node (lf 14966595743) (lf 972888033719779464) (lf 3260685) (lf 138003608223770)) (node (lf 102815948431523) (lf 6376071239) (lf 6863008536317934354460) (lf 1130522267282505802))) (node (node (node (lf 385041) (lf 7969885260326791331908) (lf 385041) (lf 385041)) (lf 9076653869361651925158) (lf 1099008066820260036) (lf 8486484158687564480566)) (node (lf 14563942549) (lf 15235326147) (lf 9224480056518695862450) (lf 137998104739852)) (node (lf 15100813471) (lf 1695823) (lf 3195163) (lf 1130507971080994852)) (node (lf 103915728511141) (lf 53332287332425) (lf 9150611967044938924060) (lf 7305793433487435923464)))) (node (node (node (node (lf 1161964990027153412) (lf 972854491231764492) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 7449600047) (lf 122610245066955) (lf 136352327729216)) (node (lf 11879456905) (lf 1126004372998078634) (lf 1071983720075411622) (lf 126456722931776)) (node (lf 10404369013426501148690) (lf 6912811079) (lf 1121531563521802424) (lf 1130512368053829652)) (node (lf 12013887651) (lf 1843401) (lf 3244351) (lf 1130512369530224682))) (node (node (node (lf 9463472261) (lf 855771894291628058) (lf 9463472261) (lf 9463472261)) (lf 3959840787) (lf 123160269373646) (lf 1867876)) (node (lf 5704491029) (lf 106115691405495) (lf 1941677) (lf 126458467762266)) (node (lf 1302559) (lf 4899512329) (lf 3252619) (lf 1130534358420930582)) (node (lf 10847144912193109418018) (lf 48384216547348) (lf 3252619) (lf 138004682702958))) (node (node (node (lf 109960827576452) (lf 7305766428382346068006) (lf 109960827576452) (lf 109960827576452)) (lf 65425170161687) (lf 1859683) (lf 136350985551916)) (node (lf 10805764245) (lf 106115288670369) (lf 2007251) (lf 1130496974085505032)) (node (lf 999903581619609750) (lf 745547) (lf 3244303) (lf 1130496975696117792)) (node (lf 102266125508770) (lf 6376022039) (lf 100066027552796) (lf 1130534363252768862))) (node (node (lf 1216014783430770704) (lf 12953526455) (lf 1099008066820014244) (lf 126456051843126)) (node (lf 12416458889) (lf 14161633475) (lf 2023543) (lf 1130496974353940492)) (node (lf 106113677893777) (lf 6375989319) (lf 3211553) (lf 1130534359360454692)) (node (lf 130303739076749) (lf 15101272277) (lf 100067101294636) (lf 666609712409772044)))) (node (node (node (node (lf 1335443) (lf 828752500785184780) (lf 1335443) (lf 1335443)) (lf 1369121227842879504) (lf 1126021967331868874) (lf 136352864600136)) (node (lf 1204243) (lf 12953559213) (lf 8121016421) (lf 9150539933640156676168)) (node (lf 15944730714125) (lf 1035941177416278210) (lf 2056429) (lf 137998775828502)) (node (lf 6778363941) (lf 123159128375440) (lf 3195205) (lf 1130534359763107882))) (node (node (node (lf 10000375941) (lf 828753601639006240) (lf 10000375941) (lf 10000375941)) (lf 12550824099) (lf 122610177917086) (lf 8264961094718503436332)) (node (lf 117108525670547) (lf 105565935583390) (lf 16040911055) (lf 125359358771296)) (node (lf 6375612447) (lf 110514274869385) (lf 3211529) (lf 138000118136858)) (node (lf 126456052375714) (lf 121510599237829) (lf 100066027552796) (lf 1130522266477199422))) (node (node (node (lf 9887652997286160605188) (lf 891817192172601406) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 105015777091735) (lf 15504023779) (lf 9150422830154240180278)) (node (lf 10805764233) (lf 869298094524989600) (lf 2023635) (lf 1130512367248523272)) (node (lf 10625612834976808796176) (lf 13826089154) (lf 3195157) (lf 1130512368859136032)) (node (lf 26941055131661) (lf 531476438982475846) (lf 105563585773596) (lf 666607513386516488))) (node (node (lf 13825720464) (lf 136352328261814) (lf 6912794663) (lf 105565599039546)) (node (lf 828750302433935496) (lf 5704851525) (lf 974951) (lf 1130512367516958732)) (node (lf 8265006124671624773776) (lf 1695943) (lf 3227943) (lf 138001058676774)) (node (lf 8707709976289488486540) (lf 136904298930377) (lf 125355869110316) (lf 6272559594774731063308)))) (node (node (node (node (lf 1089541) (lf 855765297221812244) (lf 1089541) (lf 1089541)) (lf 12953460909) (lf 15101305045) (lf 126458065109076)) (node (lf 5570256915) (lf 1564735) (lf 197918938923080) (lf 136352864600136)) (node (lf 103914386137229) (lf 1646665) (lf 1941693) (lf 1130496975025029142)) (node (lf 125355869642914) (lf 14698586323) (lf 3342663) (lf 1130514568956166192))) (node (node (node (lf 13221666949) (lf 828759099599880230) (lf 13221666949) (lf 13221666949)) (lf 409620) (lf 6510329888) (lf 8043618180232095678508)) (node (lf 954848892909928580) (lf 35738356162593) (lf 15973843120) (lf 136354743648356)) (node (lf 6375596055) (lf 14564270277) (lf 3326217) (lf 138001863180314)) (node (lf 32438747504683) (lf 9003002018649834406036) (lf 1277980) (lf 1130525565414785092))) (node (node (node (lf 94567664820356) (lf 7969885257028256448574) (lf 94567664820356) (lf 94567664820356)) (lf 105015642841239) (lf 15504007331) (lf 8265042165009354391606)) (node (lf 14563860617) (lf 5033746499) (lf 2056371) (lf 1130534357481406472)) (node (lf 10805829789) (lf 5033730061) (lf 3227927) (lf 1130494776941264932)) (node (lf 97318390292645) (lf 8120901717) (lf 8486484144393913319452) (lf 972878683709308936))) (node (node (lf 3288473613) (lf 34088820293674) (lf 131407143526599) (lf 119859250413626)) (node (lf 972878685320429704) (lf 125907571876035) (lf 16712130743) (lf 1130485979774369812)) (node (lf 2886000675) (lf 14966972619) (lf 3195179) (lf 1130514568285077542)) (node (lf 3288719399) (lf 1117015867454554312) (lf 116560447045686) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 548869) (lf 8781316788803793485836) (lf 548869) (lf 548869)) (lf 7449468971) (lf 50033349713947) (lf 109964048269376)) (node (lf 10805715085) (lf 1126004373065261234) (lf 135805189808295) (lf 109964048269376)) (node (lf 10404224882845128286226) (lf 954873085387358340) (lf 136905708437720) (lf 1130496974890811412)) (node (lf 11476983971) (lf 15101190345) (lf 3244337) (lf 138001058709546))) (node (node (node (lf 1409392645) (lf 7969714097152671875092) (lf 1409392645) (lf 1409392645)) (lf 450611) (lf 6510338139) (lf 125359358771296)) (node (lf 14161207443) (lf 11732417495893935505438) (lf 7382777930) (lf 136353669906516)) (node (lf 990895282853224588) (lf 4899528713) (lf 3195139) (lf 1130512368188047382)) (node (lf 1324114368627269666) (lf 981901281160872082) (lf 3244399) (lf 138002266783818))) (node (node (node (lf 1188989885118226436) (lf 972878685722574886) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 34638307680279) (lf 15101305049) (lf 9150566939844758159404)) (node (lf 12282224791) (lf 106115691389089) (lf 64877763379250) (lf 1130491476527284232)) (node (lf 12819095703) (lf 1663051) (lf 3293453) (lf 138004682096666)) (node (lf 102266125508770) (lf 6376071191) (lf 8043600157037493141532) (lf 1130525565817438282))) (node (node (lf 647185) (lf 9076653869361651925142) (lf 1099008066820260004) (lf 119858981978166)) (node (lf 12416360585) (lf 13624729795) (lf 2040053) (lf 1130491476795719692)) (node (lf 10805813393) (lf 5302214727) (lf 3244315) (lf 1130512369127571492)) (node (lf 97318390243469) (lf 66526963769429) (lf 125354795368476) (lf 7969876220142187741192)))) (node (node (node (node (lf 1204357) (lf 7010483400919983849484) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 1126021967399051474) (lf 1572928)) (node (lf 1187977) (lf 12953559227) (lf 1108012517094375590) (lf 136352327729216)) (node (lf 1286173) (lf 12027736546106405347394) (lf 136905573990584) (lf 1130514567077117972)) (node (lf 15235113123) (lf 15101141137) (lf 3277119) (lf 1130514568553513002))) (node (node (node (lf 10000343173) (lf 891800691847462938) (lf 10000343173) (lf 10000343173)) (lf 12550856883) (lf 123160269373598) (lf 136354877866086)) (node (lf 10182981046450943836164) (lf 106115691405471) (lf 15906676909) (lf 136354072559706)) (node (lf 2214846491) (lf 5973286921) (lf 3285391) (lf 137999446966298)) (node (lf 127005875298467) (lf 48384216432660) (lf 3187075) (lf 1130511271360757822))) (node (node (node (lf 1155085) (lf 7969849215037097885734) (lf 1155085) (lf 1155085)) (lf 101717107957927) (lf 6913040483) (lf 7084387493895012302902)) (node (lf 10134659209) (lf 869299194305118384) (lf 2007219) (lf 1130500272620437512)) (node (lf 1318945) (lf 6107553867) (lf 3260687) (lf 1130500274231050272)) (node (lf 12483649698) (lf 7986733127) (lf 8043618171436002656284) (lf 5460866824533992112136))) (node (node (lf 1302673) (lf 136902151184567) (lf 1892455) (lf 136351656640566)) (node (lf 14563942537) (lf 15235375299) (lf 8121147495) (lf 1130500272888872972)) (node (lf 123705863938193) (lf 7449731143) (lf 3244321) (lf 1130496976098770982)) (node (lf 6936768500368374268044) (lf 136903762026697) (lf 105564659515436) (lf 5903624713299868942348)))) (node (node (node (node (lf 1597587) (lf 7969732107153134878732) (lf 1597587) (lf 1597587)) (lf 11215908654132681342992) (lf 15101305051) (lf 1638472)) (node (lf 1543675923) (lf 12953559197) (lf 6913040457) (lf 119860189937736)) (node (lf 18143888187405) (lf 126457260597442) (lf 2056413) (lf 1130491477466808342)) (node (lf 125905692565667) (lf 696403) (lf 3162439) (lf 138001058758704))) (node (node (node (lf 11074117765) (lf 828753601907441700) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 1843297) (lf 9150404810258172526636)) (node (lf 10537312389) (lf 105565935550622) (lf 16040902862) (lf 126458870415456)) (node (lf 2080595991) (lf 14564270279) (lf 3227913) (lf 138000520839194)) (node (lf 15436529831) (lf 119311307415701) (lf 102265050841116) (lf 1130525565012131902))) (node (node (node (lf 95118293082253) (lf 999903583229689918) (lf 95118293082253) (lf 95118293082253)) (lf 101717107859607) (lf 15369789635) (lf 102266795671606)) (node (lf 12416458903) (lf 1597507) (lf 2023603) (lf 1130514566271811592)) (node (lf 10625756950164884652048) (lf 14631420107) (lf 3227925) (lf 1130514567882424352)) (node (lf 24741897609229) (lf 1777753) (lf 109961632350236) (lf 5903624711100845686792))) (node (node (lf 1187857) (lf 1531963) (lf 61029808365607) (lf 109963645616186)) (node (lf 972865490509791368) (lf 6778593349) (lf 7986798647) (lf 1130514566540247052)) (node (lf 1335331) (lf 1827023) (lf 3260711) (lf 1130507971215212582)) (node (lf 8707709974640019669132) (lf 15101272265) (lf 1409068) (lf 6493920523659648335884)))) (node (node (node (node (lf 872488965) (lf 891794094777647124) (lf 872488965) (lf 872488965)) (lf 11879686289) (lf 15101304989) (lf 136353669906516)) (node (lf 10134659219) (lf 35738356244535) (lf 7449894987) (lf 119860995244116)) (node (lf 121506572181645) (lf 4899528773) (lf 1810621) (lf 1130500273559961622)) (node (lf 1026915284114751620) (lf 14295916739) (lf 3277151) (lf 1130525564072607792))) (node (node (node (lf 13221798021) (lf 855785095410728998) (lf 13221798021) (lf 13221798021)) (lf 3355738132) (lf 6510280736) (lf 102266124582956)) (node (lf 1237015) (lf 35738289045536) (lf 974947) (lf 136354877866086)) (node (lf 6375858207) (lf 13490495625) (lf 3178765) (lf 138001997414426)) (node (lf 3959791659) (lf 9002984002601856041108) (lf 7822194192156302082076) (lf 1130514570432561222))) (node (node (node (lf 94568470151309) (lf 8781541996272953114686) (lf 94568470151309) (lf 94568470151309)) (lf 100617327796375) (lf 6778560549) (lf 109963377180726)) (node (lf 14564139159) (lf 13356277955) (lf 1859795) (lf 1103463281961631756)) (node (lf 106113677910173) (lf 606276) (lf 3277079) (lf 1130496975964553252)) (node (lf 97318390292621) (lf 6510288969) (lf 119857237147676) (lf 7305766411889671651336))) (node (node (lf 2214731785) (lf 32438948806682) (lf 131407143526567) (lf 123157785346106)) (node (lf 972878685320413320) (lf 125908377182403) (lf 16577781943) (lf 137998641610772)) (node (lf 11208532131) (lf 16040714443) (lf 3244331) (lf 1130522264866586662)) (node (lf 4228259887) (lf 1794139) (lf 125356540198966) (lf 7305577262904345001996))))) (node (node (node (node (node (lf 286739) (lf 855760899175301132) (lf 286739) (lf 286739)) (lf 4228243495) (lf 51683154083914) (lf 119859653066816)) (node (lf 11879456909) (lf 1126004373065261226) (lf 1108016365720846534) (lf 119859653066816)) (node (lf 10404368998033204142098) (lf 1630279) (lf 136905708437688) (lf 138001058529300)) (node (lf 12013854883) (lf 1695945) (lf 3260721) (lf 1130507971483648042))) (node (node (node (lf 2483134469) (lf 828753600833699860) (lf 2483134469) (lf 2483134469)) (lf 483379) (lf 53332690034767) (lf 136354475212896)) (node (lf 945853788350218387) (lf 11732417495893667069982) (lf 6577274922) (lf 123159932829786)) (node (lf 990895282651824268) (lf 5973286981) (lf 3219847) (lf 1130514567211335702)) (node (lf 1324114369164140578) (lf 48933972254741) (lf 3285391) (lf 138003206307928))) (node (node (node (lf 145140366778372) (lf 999900283486847014) (lf 145140366778372) (lf 145140366778372)) (lf 34638307581975) (lf 15101272225) (lf 119858310889516)) (node (lf 100615985488019) (lf 106115691323553) (lf 2056437) (lf 1130493675550572552)) (node (lf 14966579351) (lf 6107553867) (lf 3162383) (lf 1130493677161185312)) (node (lf 11544125602) (lf 5973270551) (lf 8412535038512355262492) (lf 1130534361910591562))) (node (node (lf 385055) (lf 9076626847213796245654) (lf 1099004218327990436) (lf 123157516910646)) (node (lf 14563844233) (lf 14161600707) (lf 2007269) (lf 1130493675819008012)) (node (lf 12953329821) (lf 6375989323) (lf 3277083) (lf 1130514568150859812)) (node (lf 130304007577741) (lf 66526963769417) (lf 126454307012636) (lf 7969885227341442498568)))) (node (node (node (node (lf 1335429) (lf 7305631306099873546252) (lf 1335429) (lf 1335429)) (lf 35737416622125) (lf 1126021967399051466) (lf 116561655005256)) (node (lf 1319057) (lf 12685107373) (lf 1108016365720617126) (lf 8265096218100487585864)) (node (lf 18143888236565) (lf 127007486189767) (lf 2056411) (lf 1130525562193559572)) (node (lf 8338730055520019054755) (lf 1646737) (lf 3350935) (lf 1130522265135022122))) (node (node (node (lf 11074084997) (lf 972865486348091418) (lf 11074084997) (lf 11074084997)) (lf 12282388643) (lf 1008928926708908190) (lf 1884262)) (node (lf 10537312403) (lf 105015911309471) (lf 7449927759) (lf 8486529217773582450784)) (node (lf 2214846487) (lf 13490512069) (lf 3318163) (lf 137999715434522)) (node (lf 12215181474) (lf 119311307530437) (lf 3219847) (lf 1130512370872401982))) (node (node (node (lf 1946296333) (lf 7969849217236121141290) (lf 1946296333) (lf 1946296333)) (lf 101717107957911) (lf 827491) (lf 8043618185729653817398)) (node (lf 12416376981) (lf 869299194305118368) (lf 2056439) (lf 138001058430984)) (node (lf 53328528793629) (lf 120410416439491) (lf 3293455) (lf 138001058627616)) (node (lf 1417261) (lf 6375923735) (lf 102265050841116) (lf 630578716367486984))) (node (node (lf 1695889) (lf 16711622839) (lf 7449927751) (lf 7379562422871689527354)) (node (lf 14564139169) (lf 8338874188302428700867) (lf 991351) (lf 138001058463756)) (node (lf 123708011454621) (lf 7449862223) (lf 3277089) (lf 1130500274633703462)) (node (lf 8707709976289488486564) (lf 14564368585) (lf 116559775957036) (lf 6051198665889813790732)))) (node (node (node (node (lf 1597603) (lf 828753600296828940) (lf 1597603) (lf 1597603)) (lf 1369129474381430800) (lf 14832853205) (lf 119860995244116)) (node (lf 1812111379) (lf 12684992669) (lf 8121016393) (lf 9150593976835685220424)) (node (lf 17594132365324) (lf 126457663258823) (lf 2056381) (lf 1130493676490096662)) (node (lf 125905692565637) (lf 6107603027) (lf 3227975) (lf 1130507971886301232))) (node (node (node (lf 13221601413) (lf 855785095276511268) (lf 13221601413) (lf 13221601413)) (lf 837769598262853778) (lf 53332690018337) (lf 100067101294636)) (node (lf 14295474325) (lf 105015844192414) (lf 1958065) (lf 136354475212896)) (node (lf 4228112411) (lf 13490512009) (lf 3260681) (lf 16845832218)) (node (lf 126456052375714) (lf 121510330671253) (lf 125354795368476) (lf 1130534361105285182))) (node (node (node (lf 774704907479523460) (lf 1071961177267748926) (lf 774704907479523460) (lf 774704907479523460)) (lf 135802102669479) (lf 15369789603) (lf 7379562420672666271798)) (node (lf 14563942551) (lf 4765294659) (lf 2056419) (lf 1130522262853320712)) (node (lf 87046201075363972919820304) (lf 14631395522) (lf 3162391) (lf 1130525562998865952)) (node (lf 26941055082509) (lf 6510288981) (lf 116558702215196) (lf 720650709317664776))) (node (node (lf 1140957193) (lf 34638576115739) (lf 65428391780391) (lf 116560715481146)) (node (lf 972878685320429716) (lf 6778691653) (lf 974903) (lf 1130525561656688652)) (node (lf 2617548835) (lf 1958095) (lf 3309863) (lf 1130511269750145062)) (node (lf 8707709976289488437388) (lf 16711950553) (lf 102266795671606) (lf 828743704692031500)))) (node (node (node (node (lf 1409359877) (lf 972858889278275604) (lf 1409359877) (lf 1409359877)) (lf 12953460881) (lf 14832803997) (lf 1736788)) (node (lf 12013707411) (lf 35738356244527) (lf 7449894955) (lf 9150593983432754987092)) (node (lf 846764701413179532) (lf 40136939708425) (lf 1126034063100707004) (lf 138001058545686)) (node (lf 125355399856260) (lf 14295916691) (lf 3318163) (lf 1130534360165761072))) (node (node (node (lf 1122313) (lf 882806693175001126) (lf 1122313) (lf 1122313)) (lf 294932) (lf 15101321437) (lf 8265096202707324796972)) (node (lf 1252030385236402194) (lf 4362584112) (lf 974931) (lf 1130480481410842632)) (node (lf 10805829783) (lf 119310502109321) (lf 3195149) (lf 138002265882650)) (node (lf 3959808043) (lf 9003002017000365523092) (lf 8043555121041219354652) (lf 1130525565549002822))) (node (node (node (lf 94568470126724) (lf 7969903271426765963326) (lf 94568470126724) (lf 94568470126724)) (lf 105015642742935) (lf 55531914428452) (lf 8265096208204882935862)) (node (lf 10805747849) (lf 13624713411) (lf 1859763) (lf 1130484879725854732)) (node (lf 123705863954589) (lf 606220) (lf 3293463) (lf 1130500274499485732)) (node (lf 103915460059301) (lf 8120967257) (lf 8412724189696705167388) (lf 7969849198544423469064))) (node (node (lf 3288473609) (lf 105016045559979) (lf 135805726941383) (lf 8486529196882861523002)) (node (lf 32437539397651) (lf 125908377215173) (lf 136356019617974) (lf 1130491477332590612)) (node (lf 11476967587) (lf 14966972615) (lf 3260715) (lf 1130525563401519142)) (node (lf 7449485359) (lf 52232909905995) (lf 1490998) (lf 7453151215494289850380))))))
set_option maxRecDepth 524288 in
private def p21138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1532453c8a70e0205f403981b1120b135c2678373090d23ee2978588800b001418648db83fe22ea380c5590a4e145c289851103de1c0415982b70572094412f88a700e6236c3c2871f0f2a1cdc102813506c622ec03f89050d9d236e3ca876103a21e1245fc5ad0aad1c0645f85170a2615640f7852700da04ac0a481450282236c10288fb0ebe1c5c39787470ed202041b788e1021a043c02b80330e0123ee2938559117e236c1028141029204ac03685170a2607bc47d874d0f3a0dbc48186cd120b00ac02d4903804201f4480c041116f01ac45b853091f7149c2ac88bf11b605040a4812b00e2074447b88fb0a1e020425088ff86aa1d5247dc20511f61604291854711fb1ea41b7806a91f7081410948f784a206ba46dc1af04a21e122b3c5a70acd233e00b850f00e205141ac88cd89421c9a45fc5170a2615640f788be914f145c288806d010a229a45fc00f115b022402d45598a2222fa293c5170a2614444568527031e15640f788bf830a07322acc18f0f560bbe28882c304330944158418f8a4e1dac3c08177115a073c288818f00c2019c09588bf0eb20b1c3cf82b7056606fe12082b90ab1063e293876b0f0205dc0df8219115a1444467879f03ba1e4c100818f05de0adc12081a30ae616ac2a5807306c601aa177c8ad037e07743c982010a2205243e588b100d6152c2958573117a0904466418f8f0222b40df88cf0f3e07743c982010a4e135c26d818f058e1d643b581770432144403e86db00560bbc0a2872b0e8a026446d88cd919a0ac246dc24111b514b6296855d017d0bbe28884db09b2135c26782b7056601cc161837106e621ac13382ef01860062467c5270ed61e040bb88ad039e233c44e80810eb223743d548cf84320d8c458807302921f2a44ec1fb0a2201ac45d854b057214ac15885730482068a293c1bf115a073c28881e103ca1e4c3cf81f90a4e04ac0a481410f961d64458808100d6152c2958573113a1e0445d88bd11930ae412082b08343143c45d88b1034122760be889d035d149e0df87450a4e090445681e50f3e07843c981f9119e148c2ab8571117a1e0412f872b119223b609a80be919f06fc45681e50f3e23b436d807f03c21e4c0fc81cf0a22160410882b90565149e29387590a22233c15848ed8a4e1d6407587aa8ab3084443e81a28a4f05340df88ad03ca145c28882b7056609ac16941bf8df222b447a82c70eb201e447b879311da23ec0a481450f961cac3a28111013222c445f88df00d608043c081af048202fc2ac85270ac606fc08248fb915a23d428888fa91db22b447a851111da23ee46682b291db1be445688f5058e1d643a2811111ee1e4c28b851303ea05f43c08201002e01e445f850f00e205240a283590f961cac3e388b10132100c47648f98b5e158a47bc6f9115a23d4163875900f222fc0e785110a1e076c0e6876b002e009c3a2811100a614f4291856111ee0acc0388149028a0d643e5872b0f8e0264201810691ef22b446688f58a2e144c28888f4843322b428b85130a2201b41598219011223d60f988f383ee23c60bf81cc91df0dec21945958b5a1652476c10700d6158c2d78548858f050428882c7056522b645687aa91d715a40aa48df8132237a474c15300d622dc2b448ad8a222374456879f05860acc473c06d0441239629188e38a62010246ec51102820b1415948ad91961e4c2fa81d10ed6074c37c803503f21d6445f88dd021a015c456824104a609443a2872b0f0202640bd88da91bb020445f81f911ba05240a287cb0e561d1445888e1813201ac46fc5470a92148c29385690ac60554212810691bb07e428882b30572020445f81530ade14b42c3821691b702fc46cc1a30aba169c2ba48d7817e010446ac5570b5a14c2469c5af0aa523463e3887f079e1f02467c2c50f55233616187aa919714440e448c981321d12463c52f0aed231620183550f8d230e2bb806b0a5e153a0d0c42f0f95066e0cd800f034123062888253058a0ac245fc12d0e8922f60bd81a29177084445cc06b0b0222de2d68546916b0494091803300b51c46086810f02221c4437c88b38066015a458c50f06d60d9c457c7c110fe1f1a456c51100da0ada455c17d035d22a60be81b0914f0b4c15948a585ba0c52451c01703312286018886a913f0dfc219489d84a21eaa44dc511096a01c41594899830e0624271489787e213941388508912b13941f68504912713ec272826f0a0d0f4e279830b07a5224627d84e504de14220c1c1830031223e1fc888a911b02dc091488b89ca1412444c511050a0a1c11981c6843f087c039488789ce118c28c83b8910b003400a8304910706040bf887a910321ec0efc17f038d07160bf81df038921fe1bc82e506b121f62b885ad0b010a26288828f051121ee288828890f3169c2ae41838302060c271487786f20c4243ac38300e5142e27c850a90e7005405d450d89ca1432438c08b009521be21f851e90db1b5420186d886a30b7c1a8442d86e60cbc16e8312885710b4038842a90d7023419e804a885f050c2218375085d21a61b9833706250d461b8835090cf0dcc19b8310880f0d2c203438d8906219a1c2c385071a01ca1cfc4dd09a606bc246439d89e2140a13dc39d073e0062114c229053a09ea433c185036d21962128399080d196e1ef83e10cb5) (ReplayFast.packedGroup 6 0x2f409589c5034e1cc44b885570aba16b42d385310a9a06ac03580570eb62426010804080af01f4036804100360074374896b00ae1dbc0f0894091e3007447841ab80e2143c26d84d7099e24ec45987810efe12d40a4826913320d343bd887f0919069e03e812b0afe06ac39a81a70e5e25dc399820111ad069e03e812b00e205dc46b89090412167c3a28577034d06ae095857f139201f44b885570b5a14c40d586ed139f0074020457f80fa07ec46b41ab825625c42ae85a70aea155c2d6853100fa01c40d588d70082082400180210afe069e0d3846d096923c608880528aff1e4c4bb876a835704ac4b8855d0b4e15fc2ba854d00fa01c4036817b040201ac0d5846d044212d40e781c111e212bc13c81490f6d273609580710ebe05ec100806b0356236c23689cb896a1e7a4e2c9c50a2e14540a68125139304ac4e489710aae16b4298855d0b4e15d403e812b00e2235c02081fb0402082400180210ebe069c4bf846d096a1e4a4e4c07d0256235c0fd82010e6a25fc39949c780e2243a4e2c10d00fa04ac038850f0e6202644b8855d0ab6169c2d5854d0aca041408389c506aa1dea4e2c12b08061dfc0a48775053e0d3403549c392361e324e0c20303f21e5a4dfc4b70f6d26f6038836506d21efc3e589bb890612d24dcc4b70edd22ce28788b2936f0d9c1b7836b116212d424189b586aa1ef24d9c20b0f2526c625b8758935f156428984bb09061e2c3cc87530f5e080c03f89ad8576085a4d5c50f0ece21fc1e787649353143c3d889a790fe0f3c3d749a592061d720dbc0710a1e21fc1ac8725002e0b5416f81b70e4611b44d1c31f0619268623681b0800b01c425a848308da1c9419280049227144445e81a312261c6a4cfc511117a068c4cec9130e95235e484859f0aee068c003800311ad242629c855f1211266e1b788b0920f241c0d449998a1e19924cbc3550f8926563aa887f0ea5264e03582a70a9a169c2c649918e9625dc3a3498f80d6151c2d68581042d263625b872a931725fc37049898a1e0d9c1b5872710fe1c924c3c797048e1c72478c20102f615342ba806b035611b425784b511621f2a3afc5110ebe23c43c1498584a625824c1c9830e8925de0bf8976930709e43c9498186b21e6a2cdc58f0b3525fe28881dd039125f601a81e102fe06624bdc54900d50866288821892f30434088896b0ddd25de28881db039523de0be88f692eb09e4082497380ee014c02188dd0a8125c604c80be92c7258c035490589662412485c07d025e054c05f890b0ad925be1b9896d85ba0c424b5c08703ca24924b4c2c70e69259e21a842a92cb079402d49638b4e1532067c517019e032c16749618a220b0c158495f8a9e01aa4aec3750865256e113823a92b30d643d84957839a1e1a4aac511117a068c489873292a70b0c39b4951844e08e24a7c7b106d21eda4a6c32b004601124a5c0950e25154e2a985af0a65252639984a10e7d21b643686c2928f0ddc25a49458a1e10ba4a1c37700e525060fc81fb0ed924e6365878b064a0122459c36b06ce24e237fc06d11651bf637f86fd0dbe043c37146fd822a044437e46ff8dfe1cb408986e4927f0204372493d8a220adc13582b2926324c4389812d0e29025605f8099012a1bf2295c50f0f1a21fc3c5452383fe01ac2a5852b0ae6151c29185811279227628881c9039a073c0ba889c927b144449f88bc926f16ac2b948e98ada23762d585349183149c0ff85bf0a2224ec49b88dd04a6230439882b10e920ae409680cf0e06043c4744937810224dc3a448dd8b7e1c6449a8527127607fc28888dd0e920204097806b0a8e148c2c0893d127f090415882b9042d24f6097852d1277143c1b4836d12731dec43f8778926f01fc07586c8926b02643984933810201fc3624931825e04d4396492f8a2612ea496c51109b6133c0a088dd04ce0ada495c77b08f21ef229fc5af0a7d22e645c82129253090445e49278a1e1cc439f847910fe1cf2492c03500ad241e483857292470dfc47a49218a2e1454069891f819a048a48ec5170a2a00ac016812692370dc4487459986d20db43de452f8ae215dc291852f0a62166400249198a9601aa48bc06b0a8e152c291852b0a62165c002c005008924562d58596922705d40e6491182f60692487c50f06a923f628b851109b6133c13382d3056123d6287843291b7143c1b4836d0f3621fc3cc479583a601ec46d470190fe1efa2dfc70111ea232c29385bf0f2a1e12467c50f06de10bc3c847958a4e1c042df85170a221e5446782d305620acc120825f0256052447e490d8e7a21fc39f48cf8f2a149c38085bf0a22050415982b704be233c37749098082000405f48cf8e3e1cdc09a807b03a60ae4102808f00e60d8c45d47958a4e1c042df8794914f0dc403945bf91ea232c28b85150a22143c12888dd056e06bc038812b0292005c0be812506b2229c467874d0e6a1bb43af87830f3a1e6c088840303aa16fa467c8cf094207fc3aa86f50e7e1f14040811106de2382467c5170a2a049428786eb0eba1ccc3a5878d0f22075c08884030b7d229e0a288cb119e1c6a380c70102fa23dc29385170a22229c0958149028a050416982b104822422296c52d00d5242e2d5855a92131e5447ec1ff0e3e1d3c39b8099010202fc47e855b120f16ac2a5452d8a5a)) (q (ReplayFast.packedGroup 6 0x15d42ae87ca8aeb091c2ba877c8abb081c288855d0a461e422aec12b00e2143c28881cd0392005c0e7835911760da43e241a1840e091c03f87a70efa04ac2ae870303420dbc4c941a18a2206844c181cf03911e9e03884b508da1ecc0d4477d840e04ac4aa82a78ae616ac2c582a68a4709e432a42cb8a461ce402b8751034e02f447e877d057a1e9c3d082cb11be1edc03884b50a1e135c267892d0919237e39c8957017a04ac104836f0f2a261c49a81a50aee167c2a7806b11be01dc3d886f112fe12843c349358a1e11e43d7892d90fe1ec4492c4030c0d1e56104807f131d0b2e4ab812b00da14440ae82cb130e01fc0fd887d0f6e0dbc45d81cf03921e1c3ca81d10de224943b1487d83f601c425a846d034a1ece43e82168a4702f402b88fd0efa0af40d3892d0e5a1ecc29181fb04021d343a5890b8436232a291c12b00e214443a782c30e9a01fc2918759096a11b410b85850b5615cc0d2891113391dde0e6874a8a471d341b7889d0a461d2a15ec057017a1ddc47e82bd0e7224b439648fd828605243a842bd817a015c3bb877d0572069c3d987a7057a07ec10489bf130d2306189831b00890af64ab88c1034a15dc2cf88df0f620d9c15e48df8a1e269a460c07108da12d423887b6857b04ac2a7806b00fe0af23d3c957025623043d381a2918307ec10489bf0f2d1ece0d38057017a144449682b1048215740fd820913621d322aec12b0ab91e9e2bb859f0abe25c23bec7b5125a1d5a3bbc1a7017a136c267829b048e09a42ff4575848e081c09581430abb25c42ae85a70aea267a3b0c1cf03811c3e3a181430e591c0e2888654834f015c05e850f09b6133c3988749125a050c13487750efe069c2ab84030ef621fc1e787788aaf143c2888999053a19ea0d3c0570e92050c3bf88b3017a24b43ba8731025601c42878511034e1db40e681c9002e073c1ac877b08060a8410d876f00fe07f445d42a18a1e1a1a0d3c0570e9202f449687750e62144413c8673017a015c3a4892d0eea080c0a1877f116605740d3876f05961dca0d3c12b00da01fc45d81cf03a6074437489250eb5015e02b82a1034e155c381824112c21dca381c55700ae0a840d381490efe22cc49a873100fa04ac4b8890b0aba04442d386e90a9a25fc035876d040a12dc3c045578542052402b81a70efe01f40a680bd025601c426b84cf0ede23f446084b5091a14840248041129a0c6c196801b003e1ddc3be87030a870b741da83048a4314d42d5856d0a4205620d3c149034e150c2ab856d0ade16ac2d385350ae6161c03e807100920c6c387875f0f3a080448883cf08da0c5c3cc470f80fa07ec10b4557825601f40a9810d02b2150c0a4806d0aae044429086f70ed21bbe01a80588aaf14843a145438a22069c03e812b121214d42d5856d0b0a05640a985430e6a07ec10881cf03a207243994543821a052408781110a421e7437b870f03f608440e786fe8a43143c2128622834f069c120814900fa01c44b087370f5202642a18761004205dc48485310b5a148400582d5079e0f143d187a7066a0c422a1c73700fa04ac038897712f21e1446f820100d60d9c48787a4834f04ac2bf85430e6a1cdc16181a68a8704ac2bf807d013225c448585570aba043408885ad0b4e069c298854d0aea24244e682c30dde25ac3b042a180ae01f409582a10a8615fc4e987390f2e02644b8890b0aae043408885ad0f661bc4298804312d600843b149d382560a842a1807d11af081c46b49c984360b422a1c2a1029a02f40a5805700fa04ac3988775013225c42a1890b0ab61ba4086810f0b561c0c2c586ff13921db4101830984f20a8a150c14d017a052c02b807d02560c2439887750ee6150c37482a1021a043c38186ff039e27243b6820304f2274c4b5875b01d200840bc877d038215f42bd85ab0b5e14d42b5804307ba05624e9c7310eea1db413c851705a2274628886729393073c4bf81e10ede1d6c0fe8021042201044e2c8dd0b090a862a186e90e62015c03e812b0a22054c33b856f054209e42d3876d0b0e07244bf81cf04221dba2a1c73100ae01f409585110222054c33b856f04f2169c3b685430392073c4b6c01d00a519de04c894102090c260a6807d025601c428b8515048e1ce44ab80990cee04340918125138a054c01982d10ada15bc4bf85ab0b4e1e1c29485350a9a0804035896d0086002c18d830905aa0c443d7496d80da00844b287628cef091c4b640578a220ae402b8241056219dc12389c512db1ecc0a680bd0296143c4e4842b086a25b24e4c06d0036007402c86f092db1ce403e812b008614d42d5856d139205524abc51102ea05ec4ab47b3829a02f40a5850f063625b43d683290f661104215496d829a02f44b6814a939301b4384c10f02221c240d586f092db01c4287842b08821ecc1e3896d0f5d271628882410562091c0a680bd029601f409580710a1e04344e481550ada16ac29a89c5063610ac22087b3078e0ca43d7896d0f5927260a6851104820ac405e814b0a1e259a4e2c07d0091250628785630b5e15ac49dc96702a919de15c851100ae0904158807d029a04ac28b85150e621dd404c829d0ee624ec0868123020a02dc07485630cee1df42d7856b07ae055249dc73100da14442e7810f02221c0c37481ab8066016202bc2b900fa) (q (ReplayFast.packedGroup 6 0x15c28b891b00e212d4241814d0256143c28882d10a420aec13c88bb042a19c42c28583069a16ac2d787bd0a6a15ec19281c100060112290c05700e212d424187af064a084c2c480490b3e14e215ec2bb04f218e2002c05700e2143c4db85130976108c0a680570ab204ac002814b043201ac0d085470b5a16044d687a104aa22aa10cc9c103fa1e1a0d0c06b1172151c2d68581135a1e1c0e88762800b015c03884b5090604ac0028219057206840fc898e8343015c10c82b90ab204ac01f85211271001602b8145029a156428b851105a60ac4120800503f21e12002c057025601ac2a3854b0b5a16ac29885970ab600144b8873680af04ac0d08057028a04fc2c587010e921dd43bf88b300fa01ac2a385ad0b020af44d6876e857b12dc15e4701857a015c09f81a10a221c043ae875700fa12dc3ce82bb10fa05d40bd81cd0f21230639987bb82f615d23bbc50f06ce0dac486475d8b1601c415e84b508da015c09f812b0a1e1d743bb87950aea0d9c1b589948f2b01fc25b874c8eef14440ba817b0eed1d76380858b00e20af425a846d0256143c26b84cf0a2201f4246830710fe1d740ba800302f60734295836712011d7e47285468ebb15d40d283670ae216b425b8581135a1e6a380c58b00e20af425a846d00ae04fc0a281a102561d444ab87b500fa15d4287836706d61ec443f87ae8b170af402b81450b16081c0fd84b70f2d162e15e8057028a1dd40fe89b8857b015c0a282bd07930f24104820b0ee90f263c082070f6d0af615e8057027e05140d0812b0a220f243c087590f6e1f2c458806b0a8e16b4298858b0f2607340bf89090ed5162e3a2812b116201ac2a485af0af6158c038806d0a1e09e40bd81c1039e1c44462810887930af40d0850f07921dfc2c5836906da1b9e38087c48b17162c3c8812b00e2143c035854b0b56165c25087c510fe0d643df82d505be11e44d187ba8b1704ac038850f0a22073400b817502fe0d643b487c500420da42ba806b08da11e42a387bf0b5a1b9a1e4c2bd00ae04fc0a2812b0a2e143c1b783c905a2162c460806b0a9616ac2cb875d0ebe1d243ba877b11be1dba3afc7950a2e051409f82d10a1e14440ba817712ae07343af874b0f1a237e15d89248f2b0dbc095806b0a9616ac2b98517028a04fc1688575034611e412088f111be1e543aa84030aad23c623680710a221ebc3c381cd002e0c6246fc7950576230c2ab479586de143c34387951187100c3cd48c180ae051409f836f025623022c5c057028a04fc1e4836f0256162c460c7310e721cb439a82bb0f290f261b782bd025601c428783c90e622304399894900d6128443f83590a96249c39e82d505be16ac39d85971345230609580710a2207344bf801702ea1b8c00e806b0aea151c23684790b5a1cf4373c53111810f261b782bd00ae04fc095806b0a8e16b4298858b079224244c843c986de0af4095806b0a9616ac2cb858b0eba15342d3859d0a8e16b4298853d0a220f2437384030f1a07244bf81cf11e21bd2373c2bd00ae04fc095807109ae133c21484370dce1e2c3c7833509120c5a373c5170a2a143c4bf8977024a177408889090dcd0f261b782bd025601ac2a585ab0b2e162c3ae8057028a143c26b84cf0a220c1c24888c30eea1dec201867b0d56114413b83cd07921312461c36f025601ac2a585ab0ae6144423c877d039a05d40d2477d8a1e1e3420186aa8ebb01c42878511068a0d6400b82d505be07343c4876d0eba14aa2c5c36f057a04ac035854d0b4e163402b814500e2143c1aa858a8ebb11e44d1458b8256162c381c4a10f61162e287851104f219ec15484030802127c3bd824984920b2e12184c4857b015c09f807d00fe01dc3ac874d0dca25fc48d874b034f12843aa40578342015c09585110e321ca415e8989034e1c6c0e6801705961cac104858b0aea01fc03b898b0e39162e038846d08f20c6439242cb80ae068439480710e32262415e812b096a11b42a2857503f60b2a2bac8c30349069e02b81a10e52262438c82bd025601c410081a70e5612d423681a50aee167c2a7806b0a8b01fc165c4b70e39069e02b89c71199068602b81470e32052439081430e2a136c26782690342155c15e820700fa04ac03881a70aee167c2a7806b069a243c39341a7840e14440d1829d0c05068602b81470e320af40a48721040e050c38a807d025601c428781a1034a11b416584b50e3a1cac23c872510fe1c9c1b4806b0a8e16b429e81a7095f128438d42cb857a1c5403e812b10fa1cac2578794857b14440ba817b039a1c6a0d0c057028e052439087130e32050c38a807d0342081c2b885ad0b020af410b8986857b051c02b87130e3205243908207025615dc2cf85730b56162c2a281a70e3609e415241a7828e1c4c0a1871500fa14440e4897f039e23c437041a1840e04ac038850f0a22244c2bb85710ae6167c2d685ab0a9e16042c5806b054609e438d81cd0392005c0e7835904221c9c38e83691319015e26d84cf017a015c0d382bd05960a6c12382690efa068446f80770aea0a6c05e814b048e081c288870304f20a9c0d1817502ee07343af875d0dd625ac0ae8658854f04ac15348df8256235e12388d68abb143c1b4836d1329068602b81a7057a0b2c12380bd09b6133c14d82690efa081c03f87a70342) (ReplayFast.packedGroup 6 0x26c31c812b01fe0a940a5863d0a4e081403585490b5e15ec28784030b3221fc3aa8727021e044438686f512d61bfc0e787608b33100c03885988c7b001402b814b05de026c03889bb0f450a9602b8005013618e42ac80ff025605141e88279040601ac31e85490b5e158c2bd8105000e07040e7812b00d615342d3858d000a01b446f82a48c73143c25b899b0f7e26f431c463d80ae156404d80ff028a0f44101812b0a1e01ac2a685a70b1a16fc31e87bf0f961c1e43f84a10f8918f61e8820304f2143c2018583054a18f43a9887f034d18f628a8511021e054433e844901ba034438345838a1e22ba1e8c50f0f5e1ed443f84030f6103fe29584030f21026e02b8559025616fc31e809b0e8a1ccc38b820500d5026e28783d101fe144433d83d101fe1e7c04d812b0b061c740a488fd0cee1c8238ec3d10f3e18f42df812b0e3a2324035471d8b060f4438e458387a204042c143d18f3e026c0a6876a81ff03fc3cf809b0c7a16fc02b855902561d3c1e8806b11e21da21e8c79f0136001402b812b0a9216bc2b1810701320f44390474f81fe1e7c04d863d0b7e015c2ac812b0e9e01ac46488f1829223963c382050f6d232602b85590ed3052c3b485268e9f026c095850f0a8e16b42b4871d127623f238ec54b0b56156c2a385ad0ad21e7c0028057025614440a582ef0e9e1c74391c153119225c238ec79f0c7a015c038850f0e52100c39383590e3a0b7c391479f813616fc02b8559028a1e1c3db870300ae156431e812b013616fc3db8787040a01ac038850f06b21c7416f87ac81ff026c07f8583029a04fc3b5c1410aba1c7e1e787208b07160c0a4871e8ed308143ae471f8b060514002805705de1c7c1e787a88b07043404d863d0b7e001402b855902561e1c3db8751040a044403586f10a9225ac2d787630a4a160a3b0c1c102f21dac3b484a113551c5e31e85bf00ae01c428788d106b21c7416f873a8e0b1d2c0878704893b127c12243cd8e361b8438b86ff054705e43b0409b80ae156431e812b0b7e1d1c035854b0b56156c2a485af0ac6151c2d685690a1e14444e388d105461e4c3c6879f0e96231447288b30f22100c33d8107093a09dc04d83cd0989239602b855900da043408781ab0e090a8e2df89c711a2015c2ac863d02561d1c03585490b5e15ec13c88e50382073c15148e58b7e015c183817509ae133c24381b0854716fc4e388d104f2015c2ac863d02561d1c035854d0b4e1634183800500da135c2678487036a088412082b90545237e15c822091b7143c288867b08060f3c39348d180ae1564467c9490e8922ce02b85590e6604ac45948c580ae15643a587330256145c28a86eb024a044445887911167051c38d89710cee0a740a948b18a1e100c2ee479f827e050c3aec71b079e1e423a3c20313651c762a585ab0b2e0b5400b831f13420c32387c241035d18f62df8307123614822dfc4b70009157647e87b502821d5a1e8c2ef0e3d001602b8071000a0f443cb8145029216fc38e879d13760f3c3cc43d180ae0014038850f07a2236c3cf89bb0f320d941aa879a87a3015c2ac80050f0601c428783d10f3221fc3cd89bb09421e7a1e8c0570ab200143c18203025601ac2a585ab0b2e01c4287832507a20c3416a82db13010f46038846d08de272a0dbc017035d001602b812b00e206dc25a846d09060f440fe8005027e050c2ae863d0dcf0c9448b463d80ae15640fe812b00d615242d7856300e21cf43df878b0e4a09e404c810b0806166648787bc8abb01c4287855d0f7e0d9c4da455d80e2143c1b58365132d00161e881fd00e206dc02b84b5090611b4002812b0a1e1d4c192891706ca23fa1e8c1b700ae01c425a8483000a23f41e887510ea61d5c0a283cf0e290f4600288fd036e015c03884b5090604fc0a087210f5e0f3c3da424b86d2092a0dbc0570ab216fc10c80050256143c2cc81b70e8a1d644c1813f02861cac3e58099116201ac2a485af0ac6042c20188d0836f015c00285bf0ab208642cc850f07a2128424f824b036e1cb4387873f027e21fc38983cf0e79092e287855d06de1b9a0dbc2790a22143c33d800500ae04ac035854b0a9a16ac2d385970b1a0aa4120824b027e06dc1cc82448497156428b85130a2222ac3a381ef03a218f20dbc057036e1c9a122c24b048a13121e8c12b0e961ccc467813f028601ac38d87910a9216bc2b183cb079e14aa1e5c09908061274085827707a20f2c26246e786da050c373463990fe1f122ccc55911fa1d443db87870f6a04fc39084a11351160e02b85590f0e01c4287802102f2002c16a84a112b100162898005097514862cc87c106ca1f1a10ac7b5028e1c82002c00500ae04ac03884b5090608540e7852103f2074c31c81490b06246c29887c50b5a26f4380c54700d518e610a852103a6073c02b8071096a120c2c1852103f2015c03884b5029a04ac29885350b5a16ac2a3858500d626bc4d683650b17246c3d8458380da012402083250036016c379452180ae01c425a8483000a156401f8791029208643c389ad138a24e210ac05700e212d424180050ab204ac48d82150f221e2c3c6814906ca086445c421580ae246c03884b50906001409581f90b060524290821505761cf439f83651175160e02b8071096a120c09587bf0f8a0d9445c421583f2)))) (q (q (ReplayFast.packedGroup 6 0x133c288849e842f100c10b807f00ee1e6c4bf86f4893f124449586808493081400285110ef609243d882a992520ada124c77b040a04e413c82a9093e092210bc00708061f1c4cd81390a2215640e6877b02fe08243b3806b00421d7a003c50f000e085a294c37d121d085e1bb82170f8a001425b879d02f21e44294812d0eae023c039452983f201fc25a846d093a1efc4dd877f02f60d342ba449d80fe0d9437342ef8f6622f212fc25f12e20b5210bc4030272001428882ef06ee12d425b846d02f2243c3d8878d0f360acc03f81f90572085c2c285890b56167c2b9854f122201ac3bd836b13761ef21e5c2c70f350bbe2018377121e00141bb84b702f201cc15ec79b0f1a0a6c28b85130a22023c044875505a21bd40f981a783a60af20bcc5170a2614440e481cd00e605fc04481f6813714440e680170a1e0df41ac406986ee135c267855900af123425a400786fa0d52002c00500fe001c39a891b096e2342003c0690a1e144433d81a700e2015c002807f013605e44878007028209e4122c7030f6d069e0388057013601a40038143027e1564287878b0e361e441e2878f066a1a5418882dd06561e220bcc9bb096e1e62034c071121e001c0a1813f034e01a43e28179078a1f0a0bcc09b000e01c4487806902f21ef2034c09b000e050c02b800500fe01a41528559094203fa0bcc06d066a111c1c9409b800e050c0a0813f00ae1564287851101361d740bc824485471f2c1e7872a848b1c7c3da409b800e050c09f814100ae1564067824504f2246c04d88db0f89026e02b8559000e050c067809b0806092e25087ca848b1ed4201858a834f246c16a40cf8f22100c4e1409b800e050c09f800500fe151425b83cf0f3901a625b879d1236230a003c00500fa246c3aa80570ab21d2c00384a10eb1001e002807d0f29001602b80710a1e026c002873d10fe26ec46840058136001402b8559025601c40348007027e05040a185290c7201ac2a485af0ac6069c4dd850f034e21fc122849d0e56033c3db42458f0e14ac38d879107961e4a0d3c7250f161ebc067c09904f2042a003c0690136015c09580710a1e14440678149028e14a42df8007034e21fc122824b0ac616bc2a4853500d5092e0838109013209e4390424580e2015c04d81490a5215640958245049601aa003c5bf019e052403480710a1e144408682ef000e0a8c43f853582f2253a151c90f0a41001e08682ef0b7e01c402b809b019e0524294814700d20014095806d0a1e01ac2a485af0ac615ec00382a310fe12764668099021609e438142a38f5e09e415142ef8b7e01c402b809b019e05242948559048a18f2067c0570ab2033c2df8071013614a42938205000a0bbc3c240cf8b7e015c002809b0c7201a42ac812b00d6033c17785270a6a1274287887f0b0712843d2453581361e8a24ec0570ab21e12067c54d0b4e16742a485af0ac604ac038806d0a1e052c0678109085209e43d787b710fe1c0a214c54d0b4e16743c5874b0f2210a421a84370f1e0f4619a8392819f04ac036810d019e06dc3848750836f143c288817984f219ea003c7590f6e1c4413c81cf0216001c0e040cf8a1e1d2c382879108520544067868680d3026c00280570ab204ac038850f00d204fc0a0814307a214a407f863900d615342d3858d02f206dc43f82a505aa09e425087c50802127415442d58e52100c39342a58f96100c2c141b78ab203fc13c850f0f7e100c3de82a906b209040db417980ae01c404d80690286143c4dd87bf080626d2034c09b00ae04ac038850f054a05240a380690a520b5429a81a710fe26ec4a782790b3219dc0bc45998e560da439341a7828e052404d80570ab204ac3a98941034d14d62ac878b13760912294c529040608143d789bb0f6d14a62ac87870f1626ec3a342d580d20a940a381490136015c2ac812b00e2143c03585490b5e158c0d3887f1376092c16a81050132233439542d5854a01a412585470b5a15a40a4812b0a1e09e449d87508497152c2d5855b0a8e16b42b4814900ae15643c388b30e95069e392878b0f5e02644ba4069834e16fc034817984961d62034c0570ab2026c12280690202040c086800500e2043c088859906d2243c38686f50f7a25ac37f8767039e00840bc81c10afa16ac29485350016010c16a831b062116661a38582879b16ac29442458a560da43c941a7854a052402b85590b32069c3a388e4834f0a940a485990206043404d80050256143c03585490a9616bc2d5857b0ab618f4151887f048a069c3ac4245820604340a381490136001402b85590256043c08883cd12e20e64379849f094209143d846f38f6e160c2518244879b1bec370896b07990a8e0868753021e044438586f312d61bfc15187648c7b015c2ac812b00d6152c2d5855b0a8e16b42b4809b000a1e1c295874b118a25ac4d24599821a026c00280570ab204ac03889bb0ea61e2c3d7811104061bcc4b589030ec90a9604d800500ae1564095851101fe18e4152814b0c7a149c102806b0a8e152c2d685ab0ad2156c2cc87070e521c8c3ab47078b32015c2ac809b01fe0a940a5863d0a4e081400286390256143c201870710fe1d5447087268e0f026c095875311c21c922ccc0570ab2026c07f82a5029618f4293850f0b321c1c3df45998206043402b8559000a) (q (ReplayFast.packedGroup 6 0x233c09b82a98f6210043c3409b85521ce404d871c85531bc404dc9230551019e03384b7119e14a404d824509b6133c134851104f211d43bd8727048e195223ac30709b6133c13484750946128412387808deb06dc33dc40305aa091c3bf447584f2143c288864f0806128423a87ca813714a425b8245099e12dc26b84910a52233c26d806704d2144413c809b0ef61c9c3e3892b048e194204dc529096e233c04d858b86ea23d22b1c2470945151600282008a5312dc46784db099e019c134850f0f0e1db438d824705720c1c44f80fe8a4f00ac02540ff8a1e03fc33242b989ae133c3c584910e8e19aa125c4db099e09a4002850f0a221b2436086d110da1c22033c067096e233c12582b908ef022c039409b8942026c3e5442981b21e92125c4b700ce0dd41b9824b0f6209e424f424b8496100c0db84018942097a15cc0050daa080625086da837f03643d4409b84f2100c3794067800a1b2c069878d096e1e4c1b480050d96022c39980670a2e14543a5809b037e01ac03c86eb0056247c02c41bf8a1e10cc3c98369000a1b2c045876d0f22100c2c584288137135c26786f506ea0dcc3a3879109221df2033c067040608043ba40678e461e1a00dc7a5000f100c3d4400580361514200809b00c2019c00d8007000a144439887350572232c0e681cf05660adc0ba81be8573001c04d806100ce006c002851105721cca154c38300ad026e002801b08ee14a415484010a1e21fc00d80070e621cf439a81fb0136149c1b68479113a2302154c01b0552151600285298a220adc12880070e6d0aa6154847780fe01f400d800712d21cb2154c2a90a22006c00282b3000e1cc40fd89530e690aa6200801b000e1cd439f873105520d9c23b87428553001c00d80050a2201ac44e854b0e6616ac2b982a88803006c00380050a22254c159401b800e006c39c4243848601aa1ffc36306ca26ec3d742438a9616ac2ad870f017d04062b187b48037040400380050a1e006c1218559043214a41ff850f10fe001c39e80070e6a1d1403f836d00d6151c2d6853106e2151416f873b00460c7c02142438a1e006c003800504860ffe477871c8487143c00d887f000e1cf4080801b042e026c1a280070e8a1cd4398892706da01fc1b8854505be1cec18f86388137143c43f800706fa026c2a282df0e761cd439e87310e66008c18f807f008a14c42d685710e15006e121867b07fe090c08083c9000e00143a284010e6a1cfc39e83690036248c38e401b80fe01ac2a385ad0a62160403f85110036004c0e581cf0425006e003890900821cbc00d802302fe006416e873a87ff090c1ff867b8ab21002257c2bb02a5128e257872a87ff090c18384cf09ae124400387450e6211e43174243800e0ddc37f824313761cf2121c10106ee085c00380050a1e1cfc3988433000e00140bc873302f6128c39a807f0a1e144438e87430eee15d4035854b0b5615cc45c88bd037a13d4121867b07fe131237fc3770202001c28787350e7e07f425a846d093a04c438e842f0e5908664e082190f050406003873902021bfa200c007119d040608084b70ab2001c002874508022522080c00706ea04043a9c3730e7904060028401000e1c7425b83c906c6001c28887450e6225244bf81cd0dc605d403b81008e9f1ca439347478f2611e43b64729848e19aa391c2070ed91c7e2ca85308e3b04f43a1471781aa09a2388c2bb0ce10a862ab82a08e1b0aec15046078576181a177c36302f10ae615b824105660ae4177470b88e624422c5c50f09ae133c183858a8e1309e4123864e8e0f07243c34703821a016237fc00507951bee1e586f5036e0dcc3d746f586e61e2a379c50f0a2219ea378c13702721ed2340c90700d519de1b180728c7b0444458463980d6151c2d68531008a000c2ba45bf843a01ca003c0070b3b143c31145998eda25fc374458b8922162623c86aa8af71bc44bf878688ef001428882b30a1e145c217893d05a5001e003850f000a11dc21945638a1e10bc3a845458a1e0d6223bc375000d015e26b84cf00ad11d6219837f07061f021a4c37b06a901a61a480690f150d26183836500d21e3210bc1fd040e1dba0d1c3830865001e48d8006820311e42ba4007800e085c3e587c5020201fc03b879d0dee25fc1654101800e085c3e587c506d204043da82cb000a14442ac88cb0efe073415b82b3039e08240ba82410572068c2bb85710b3e16b42a7858100d60844096879d058e1d5a080c007042e1f2c08085590595040600382170f960404165c4a10f21040610b877f000e1f2c1b48137041601ac20281010f3a082c035854b0b5615cc28888b9039e072c0ba8575034611dc23a82ca820315242d785250a8e16b429e82170a2225fc0e481cd0dee073c0ba801d00a60d24080800a8a570dc41aa42179236085a200c37107970244039425f8a4e1eda124c06b0a9e167c2d484b0842f001c20187c70802266c09c80050a22085c3c682050a560af43d882b704820f2c035854b0a9a16ac2d3855b0ae6163412f8248879701f403f83cb0ea90af60398091057914ae00384030f8e085c3c68205133604e4295806b00fa01fc3aa879b058e1ec413c853586e61ef4288890508de1a02295c0070806085c3c6854f0b3e16a43e3820513360dcc3de87c708de12c224fc7c709ae) (ReplayFast.packedGroup 6 0x1b403884b502c2136400286c90d8a24cc15d887c82c3005c00284d7099e1b34076c8670919033e28985170a2207240e6817f03ee073c1778217026e03b406780050d8a24cc15d88ba81db001436680cf8106250a02bc00b09b6133c13b80cf0ef61e34076813f04d2015c39340ed8f1a05ec3cd87550576020443e40cf84ee01c425a800b09b6135c2678511019e04fc0a18269034e09e4125848d01da0cdc445816102c60a84201867b0f92196c32941a7828604fc23682170eda1e4438d8403048e155c15381a8819f09dc03884b500da002c28b84db09ae133c16880cf028e09a40d381c104f20ae401584d9891a0f2619b804a8573001428886c90d9a1b1436082bb048e19320e0c1470791069e28b800b05a2136c267827700e212d4067814704d20a842368217026e1454289851103e604941e48279057207043a481a70dd10706488817b0aee15cc2cf85ab0a9e15f40e0834d03a624fc03542b989b6133c13485110ede1d344c382b90dd90f2610b87830eda1d2c38d82bb0102091c3d342778016001413b86d50792127e07587a487931e3413c879b0a2e0b443aa82bb13a109de00583c9093e136413b850f085e100c291c0eb0f51148628b80eb05991366287842f00160014125886d01aa091224fc50f085e1e442018245000a03ac365447584f20aec1a5867087930ddc2878433019d0c260f7805a854704dc28787830dd61d2c088807b0576055c2e8856f069a258a0dfc54d00d5033e28b800b05a2085c09b82a3019e10a41e484030eae0aec040834d00d615342d3858d061206fc33d43c98a2e0b4426d84cf079110a626d84cf0f3a0f3620183c9848a0f2415040cf8a2e0b443c1874b019e1c321e4c0d904d10a9628b85150a2614440f98125054a09e41e483cd08061d5c0d386f6879b143c28886710c760aec0e986e48793143c288874d0dda1e7408884030b990a9628787830dd61d2c3c881110576100c2e842a3800a143c28886cb0d9a1b1443682790e2109de07582458a2e136c2678263059a0a82005c51100161cfc25b88cf12fe0734371800f00cf0014361835b10d61cea005c00509ae133c288800b00ce1b4425b82450f0e073400b82a4848b019c25b824481ff001436880eb0f41019e26d84cf00ce1dec07f82690e4e091c2ff40ff80ce001421486d480cf12dc00580670a2e145426d84d7099e144413b826901fe050c151897f039a049400b82a5000a143c36486c10d8a1afc123811106961712151c06701fe050c13b84b7001601b404d83370a4e136c26782690a2e145409282a304f2128428887810eb21be43958247057304442e142a38eda1bac38d874b048e04442e540ff89b6133c13b8269096e002c18384d70a2203fc0e6801705460a9624488688547001428786c90d8221b4123866481ff03fc13c86f5054503fe3b6871b048e03fa13bc4b700160c1c0338511027e051c10a8337124209dc007802b039a097a13bc06d0095097e12f8277036d0a8e28785110c9e09de25082a484bf1bac3a5863d0f21085600285170a2a21b436c86c5036e1b2c4bf8125020318f435f4057848e1444291400b80ce04ac03880570a420f2408087b10eea097c3d7895705b60854390809909421e1c2bd89770ec6009c00585250b5e152403583cf00f2157210ac77500e2015c12f87af08f2133c26b84910a2e145428780bd027e08543a8840309421e1c2bd897f022204942ed4101899e019c038805709ae124426d81010ef61f1c495827700e2015c3e3892b099e135c24885170a2a143c09f849f0d5609e4081878d0bce25fc092410180ce01c402b83c9099e135c24885210256145c28a84db0a220ae413482a3028611d408081b912ee25fc0e481cd024a073c0ba84d90a8a1de438c87490b321d6c16d80990222009c03c800b079a014a2a2c2470e4a1c54370847900f215d226cc4d90a8a11bc3bc454588e2136628785110ca2198c08185c8820304042b184a10ed911d626784d70922145c28a850f0a221e0439587c1048e11cc32886631306040c4bf81250b910a8e26d84cf057209a4033807100ae052c151867b02c20a8215cc4cf00ce01c402b851709b604fc0a3847501b2098c1678007054109de134874e8203128415c409b800a15143654067800a019c361808b00e6026c18387528137019c25b87450e621cfc39c84db09ae133c248873d08f2026c1348713048e136204dc067000a1b0c06c873680cf1bfc03381b904ee15ec4bb8763004e12dc4a787b1079214440e681750f5e0b6c04d8721013204d400585250b5e152403583cf00f2040204dc00501361b4213bc2770dff0244294c37300e5026e03385110136073213bc6f104ed14161cc840689b3143c1a5866284ef136c267852904d212dc26b849104ee1dec39387c712561ca213bc51100ce073425b86ff0116133c26b849109b214a426d8269001e1454263850f054619ec025886b06820ee4379850504ee1aac356869d09da1144335c39509890a8e26784d70922143c15187810ef21dfc201846f0cc50a8e287866b0cc611c415187c08cd7100c3e584710cd51bfe37884748a5314a4378c0910db70dd40394529896e144403381cd013611d626784d70922001428786c90db61b4c4368588879b0f342a0409b8026136c26780d904c60322033c0670136))) (q (ReplayFast.packedGroup 6 0x1436b4159800a1b52090c0050da5047e00286cc820700143654101800a1b1207fc0050d81039600286c2812b025c087810480f70a4c0f740698242147408f406783fa020415d821080af04dc1238970804f050c21840078016144401382b11216002c01389610e6e009c005800712c2144415887850436143c37981bd0c8d001e0058511056e05244b08006804f002c26d84cf0a22009c13381450566242c005802701fe1e12013c24100f6002c28882c3056605241638985126201a44bb897f1196015c0e7800f004e039404a86fd0ab616ac2b2810100ce1b8a080c0990696041a013c0050d861b1443686c70d7e0264013811100f2014c083853d019f16b42b040698a22002c16182b3058e01a40a480cf01ff128425b818e819f145c28a850f0e661d2c3c8840301e20394224878f02461c1421b85d880d30014034407b8016261403d800b130a144416182b302921c4c16a82c70e2a083414d85170a2a143c4bf81250dc2044415f85d080f712dc251406b80f6075c013805280d31b2c25b820080af14440e6401b800a1b3a005c00b0ab2006c39f88cf00ae1cf41b282db00d203fc2ac87390e5a04c402b873d0e66080c39a808100d6152c2d5855b0b2e151c2d685690576145c16880050d86136c267810102fa033c0d781b104ca11b40ac80db061a0f743a041018e6a156439985170a261cbc0f781d10bd9033e00286c302fa06bc07280d90482252a034c01b0016156425b88ce8037006c3d0801b034201a200dc0690202033c07580d309b6133c13282a1128a006a067c0690202033c290410180d2040400540cf80d2002c25b80cf020203ac2c187aa82031564287842f020503b609f8072819f002c03480050ab21b2c075878480d3002c07680690f6224bc3cb8751010204b400286d10ab2086402b83ff0f5e0b6c035854b0b56165c1bb84b508da0c3418e88a10f5901a628b80ed05a2002c2ac80690f361d543c682bb02c101a600580ed0a2e0b440db8069020209e40bc80cf036e09e40bc808d0ab2145c26384d70a2621ac231830902fa067a061c0c3014d033e2ac80cf0549040628b82d10ab208643c985590f061d2c15d82150f2202041b481370a1e01ac2a385ad0ad2085c080842a842f1e0c3a582bb042a1e4428b85150a1e04944b382a2842b143c49241c980da01bc2194069801603b428b82d1036e04dc2ac821900ae07240348279019e05e62878511005a00ac48e86fd06961732067c08d0a1e05e2034c7830e9601a404080ce83930ddc046851705a201cc0a580c506960a820dbc559000a143c28886cb0d9a11d436240ed8016156425b82a9096e002c2ac8005098e135c26785130a2203b436a878d0f8e09e40e487bd090e06c4237800f02fa21ac3b384650f72117433f40ed896e03b4005850f09ae133c0db808b0392121c0d8800f02f305e402541c981160cdc0e0c04b0022219a0dbc559013503b6005855901da1ec43c384b7080103b60058559000a06dc36a878d04f212dc3e38535057a03b43d241b78016156425b82150382085c2ac81c90f52100c0db8784842f0b2c3e541c988060a8412a814b036e15643ae86fa8383156428b851509ae133c16781c1024a097c183848704d606d20e0c08b09ae133c015804b04d60cdc24381b480af0e044dd400b8016015c07fc737000a03ac361400b80ae1cfc0058739042e1cd428b82d10e5a1ce407f834d0e1903fe0408131019f01ac2a385ad0b0226b202bc05701fe033a0d0c00501d61b42067c05700161ec449787a10f2e1d44040877503f600143688511019e0e0c04681a102ae1d8c0bb84b508da06942b885ad0b02084c0e781d10e0d06862878179871610aa0abc02f0095033e3a8812d000a1b443da836706ee033c0bc80ed81b2052a067c0050da202343cb808103f601ac2a585ab0ae61e1c48881a108e600bc1e487ae80af143c02b842f00ae03b400280ce81db03b402b800b000a055c29186d882af136c2678403048a1c5c1504103800a1b2c43681b681db002c28b82cd00ae03ac002886d0b39015e02b800b042e145c26d84cf05a2055c076877b0f361d5415d808102061f140a3826903821c9a076c1570a2e002c16880ed0846051c26d84cf04d20a8420284068383091c32c40ed8a2e002c168800501da10a436641578a2e002c1688057042e143c0ab879b0eaa0aec040810312ba1f12081c755026e143c288899b00d61a1c3398547020616b42b4815282c309e44e84157801607042c580ec820310d4041802b0e06055a076c51700160b4402b80ed0202092c0e481610efd092e28b82d109b6133c1e687568393020c015851705a2072428b82d102c20aec1e484d7099e12443df84790d1507263e584030e190406002850f0d8a21b430340ed8a2e0b4428a8125020203b428b8515024a04043ab84031162091407286fc81db0aec0b080ed0ded040600286c502021b620e0c51705a2001428786cd02c225743ce41a78a2e144c28888f30391058626d84cf079903b608885d280af015c0b040cf893e1b5202bc00b00ae14440e680cf02ea005c10b84db09ae133c038813f096a09a423680ed028604fc00286c910da1b042ab81a5048e0a9a0b0c5130a2e002c02b8511039207340bf81f7019e02144a140cf8016015c28881cd02ea003c26b84cf019e) (q (ReplayFast.packedGroup 6 0x12d21d5c1b9068a0eac39586a2875706e439c828f0a220d141f28469082a0eac1ea81a10e5611441eb86ae875706e439581b90bca02ac1d543e583720d143958739068a0f9420a84ca87cb0f941ed83d70d610f960dc83e5015612fc2f143e587ca177a25fc4bf0a051166288822d08b10de6172837906a51ce620c84ca8e6f08941cc84c48e6b139c0b6c51102d91cce03882b48e5313bc3944731811a012a2f1c72b0d75130e0ad8072897b0bb416f82a0831b06340bf82b28757129c26183aa87cb1cac25385e3097a0f92228c451094d144e28980fa89970a9c265850f02d91cbe0cb8282867f03dc19f80f28e5b02ac1d6472b889e129a394c3df0a05141e03c850684ff020413f472780fa055202bc20700ad1bd619286f48d8f04e436345c9811217222abc0250aad0efe04083be877b023c1de470d803a25ca2f6c4170e19151604485ec810b02142a246c380561b0a23ac03308e91c9638d872100b51c8e1aa835305d60a9a390c00f038d1c7e1b883528a37146c28c871d854e138443d471b80de1c660e3801706a51c5e1bf85608a9f064c0ec45138a2603f202ec08900b9019e0e880668a5f153c2974715807202ea382c2f708bd18f6382863d105d1c4e20d82a88e2313cc27786bc8b8313f42298486885321ec0ed8880881f00742074083810610a22dec5c105ee16f20cec17f03391c361cd82a68e17138c171845b00311b5e146887a881f01dc20745b78b62064c2db45a1883a1682368c2250989159623c86d084ff04542b2417782ee1b5a0e2c27f03891c260cc82828e0f0b0c15a4705822a043c405470382c2147a380c01b0a3d15960eb8052869b0d342b246fd896e122a1ddc24707751bee25486868df3054421e46f786420c9c3f146f586560cb44314007800e0562379c4410861123e22982b28917123c268848a8ddb1bb44168113101d1bb608a810f1011168e27385a28dd71bac3ea87cd02221f4a375c6eb0fa2044c3eb46eb822a043c3e7454f8012000c2a746e989520a82163c2c70a650b4e149821b05a51b96256851e8dc70e541d4455585ae1552370c51f083e0c1236cc45309191b5e0fd85748a5f14bc0d246d5851e0a12369c1770da308240d246cf883e092a366c011002e09ec12f431387020c4a365c06f09691b2644c81ae8d8f100c08546c5830a071a361c08300951b061be82ed06a516ae14685aa8d7f1444146851e897f12fc1d5468b8a36146445a468788a60a822cec2b3054200f42ce430185f60c0400c405f806e017a18fc7d9107e0c7c420467f87e2085a27ac4f508a2131233dc419054919c627c82188cc70fdc10b464f852a193a32dc34b10c9193e20f864e8cb3089411d4653816e049a0b7c41d02de0492327c1670249156e1b2855a8c9b193c326882102262032327c64f105519460b481248c9f206c08a88068c9b043c08887f88c7b044c408463b929a235405f46198c320bd430746078316063427145ed915a0a5c02c45e786ce0c2209ec207027a24620eec08703ba016a2edc14100e517660a180728ba30e0418b45cd83b6154e0bf81ca88bf113c22f4105826a0264082446580521192056c329074e010c2a980ac8b9312ac02d45c5807a006222cc4590b5f13f427145ad86da11bc18641e783ce021c02d45ab855608b410045a98836092a2d3c39b0495168e254851e8b430a5c255851e8b3f00dc2cec2df0609166644584d10565165e11282388b27105c1cd82a887cb0f9428142e189ba0acc150803d05c20c122c7c419054d163617f88868b17088c11d458388ae115400c416d851e147a0afc16d02be01ca2bfc3d50afb02dc154457b81d2048a2bbc3750ae70e440394571922a24622b7c3690611158e00681988ac30b7419883108abb00dc02c455b85b60c942a745598286023c36d4557822a014a2aac023063e153e186871f0085141e029850702a9153601b805a8a970dd4218447b88f611fc2714549883e147a2a3c2e905ce138a02bc24711b2015a2a2c11900b1150e17183048a8304440a9453d828a01ca29ac2c304410b26164851e897312e428f4527810e00d44b24525855a01ca291c1490de114860a488748a270274064450b807a0c12284c1451285141e29f856a89b30dfc18b44cf85ba131e1bf8310894700ec2a1449f86e60c42248c373072507ae08d851e83d307ac0f4851e88eb022408e805888d70b74182446989ca147a233c30911d511961d380ac88c7220c0cc442f86e60c62214c02b00b107c61c0807283db07c428d81ec8827021402d4411806a022402c440f80a6150446e804085c70b8c17084e2881b010446a82bc880b023c1c9440186de12c21ffc13911c10f3601d8872878304bc48143bf83fa26b21dec14112850eee097857e877300e40cc434d8b561552184c5ad0e010bbe2d685a285ab163c2d042cf8b3e16a2165c5a70add0b1e2d78592857b02644764095825a025215cc4e50a150ace2738464850b144414242a989d20eea153c50f08190a96287840e8547143c20842a189ce118a145c4e708d50a1e27384668507139c234427789d20f0212fc4e90779092e27483b8848b13a41df421989ca141a10bc4e50a110856288828a8423144414342018a220a0a0dbc50f0825001e1a28006834313e4445418f85ca21da0bcc02f10e1001600286d882c3) (ReplayFast.packedGroup 6 0x132043c4a9050a0b4426f821b010e1534141401b800a026c25484e70d7e177c08c811d083e0a5428883610d8625f443d8211055a0aac11a80c8800b026c27384a9052a001420f851f0d86006c07482c51119015602a84c281d3139c2548295083e147c287852b0015001604d8295095200143928037060a005c2bd821b039a07ba002c09b052a1b0c25484e701d210741b0800509ae0a82002c0050af503a604d82950d8612a427380ff023a147c00d80e90d2e058207fc09b052a1b0c08f811901fe086c16882d304d60ad415b411f852a12a4273851f0a1e006c295800b058a048a07fc0351159039605780a681671a0c14e866c8137047c01a88ad01661bec36184a909ce0a5c07f80e5083a0d8426b850f05060d5c0f084e501360562072c055016612a4072828a82430c743f3411f81661c92081c4190746163c080c73d054503fe254845501660a82072c1e5098502ce01b86c30952139c208848f0afe10742bd8297032a07a4002890505fa00640af80b3024500162cf803709520434273805503c207940f48305097605640058103023e0b742848521077a039449981f9024203fc002810106ca0ffa2bfc57b082212a42478055032a15fc25983928bc713f427b84e28aff0e4c1b9848b0b8206ba2bec5ff0c060a7430644f7845e13da272c4e50a3d1046208857b806e22b2208c4110ae70dc438544f78462006227ac3750725104620881e500aa0a5c25484e709860d8425d84e59136002a261c39306ee12ea22fc30508aa0aca208c037052e12a427382b309ae1154370415b815e056c034440782b6052a1d5c7db081e20621cbc09f0142138a0b2c16509850e2609280e3024d0d8620e851e856b0514155c3fb01e90a9603682b484cf134c2be4263871215ca0c5c4f90755013602683f30d661ca41f9804d03161aea026c04d09c2098c20f857f080e099a131c45f05560d84026822d054a098c31f86330c8613c41cb841084c7098c2d5865e88bf0aac203c361009a08b439d43618e52099a152c3610099099e0c5844f009a08b4133863509ee0d8439b864484cf0134111874e809b099c203804d05220a92131c19304c5099e02682ab0d42099c324404d8e52062c155841f052221ec32581b90a9e0134329440787361c82155c18b07e61aec0c582ab0c950d86270872085571d340c586a484cf064c2f183610981098e22f83a7047d062e0c5826307e618920c5c18b04c60a44133822d054b1a9c1a582a484cf098c1338648854b0aac39542678b56199a0c5c4e50315098e152826307e6099c2bd86a90cd20e64212822509ea1ae427c8661112e1a8a133c2a50af6101c20f8266880f098c22785f50c8e0e5c203466187ae10e2323c6610732089427b84c48beb199434e822509ee19aa2bdc2a509cb1394148872109a61384142887b0cf60862133c89709a6099a152c18b07e60a9432d86a8854b196c0c582a48827107c2fa83af04cd0a9632381930b2e1c1422f86650d3a0bd427d88950d29099e05b83f10551062e20c82910e42134c270858b10f6003c362841303161abc218857b00de09bc02d8267019604920c5c41903160a92390c4190522163c15186af0e411d3e0c982388e9b064c382474b8a8e0c623a4c2a1007a066233dc419055a0b1435f868b00de1c6c218867a8e8f01c41c943f385220fca3a2c3f90bad1d0e15982a10d3f00f445183048af70ad4142446381de15ea1f9c69f09520fcc159803d08c51d060be848c8e7f01bc218473d86f60d4a39dc39d0ccd1ce6254848e87530e5c1f182f307511c96254828a8827048c20981268e47003c00b83048b5f139c22985ae898308e426085028c1f186c24b860e8d3f137c22b858a8d2f1a5c1eb83df0e451a5e34f83db0d2d1a7e34f83e10d1d1a5e1ec86968e470f74349472186f610c238ec2850e3308cc11a8018880f1094203470b85be0d4a2fac41f0be91c2620f80b707de09da358c4a908d10ebe26983af11150fce15083f305151226246848907020c42357c149111117d61f885f48c8313bc28145f5816e09da2f2c3f10baf09c428645bd895605b22d5c1930b2d162e0e3887a83ab14ac2f681d48a37064c32444cb89fa1c2a208c44f0da218ca1aec2f707510aae0dc887a83ab14ac1ae84ab0822075415585d684db0f3c40141d5868a09b40ea835d095212ac20885e5055709b4028834506bd09b61ae84ab0be9098e11685ab055613ec13686c504c5104628c818b0a350fce26f888087570fcc445435d89961abc1ae85d706ba0eac1a2864100a20d7a1aec3ab08220eac26586af0b160d741a281d50bc90d761a285bd06b90d861d3845e83ab0bdc395836103aa1c12357c41905221c722c5c4cb01561abc28e858b10f51abe15382eb0e3d178e0c9823e88231c7c00b80110821114625d834f812208820c5c4510e421c94362872305220494038834f00320a9c09388890316134c06580e102ce099c15a45df851a08b4155828489970eac1b8871883b301440ec44518026071a208c2ed05be1c221d5c28f0e720eac108887b09be08cc116845108220ad2228c06d00e20d4c00882df00b207d4150819e858305441604411843607bc20881f287570eac0e184cb08a2076c15982ed0e3d132e26580150e3d132e22982b30542065c25fc2df0031114625d83e586e2))))) (q (q (q (ReplayFast.packedGroup 6 0x181406ac0d50fed037606e87f684b7036c12d426186ee1bca12dc6df0dba034c1c287f904b60984304859f0ff918262a388668c0b03f412987f9070b1fb406288010cee024404687f501fa0aec135826f0c160f7c1f08609070a181233bc0c50ced1cde17288668e6b1fdc12a87f08b8b0b8c2e2472f8fee09543f4460f81921fa20c4c18502fa07b4007860e811705f43f7808b001e012c0c48333050e1a74315472b8fe61fbc3fa81ed03a217ca045c189030a1fcc0c8806f01161fd40f681d10e560ccc143869d0be51cae00b831086730ce4188806f00951ca6290826c8b3f0dac2cf88028e4309543fb425184a21fda258c2bd0fd5002604680090636055a075c0eb0fed0026104836d08f212c423c836d122a24dc18680090ac918e6400858b81e21fda0e2c081026611c40bdc1fb0aea05dc45c817502f61fbc0e787f3038a072c140858a8b4b11c431c44b18b4a12c2177c58105de12c206cc7f701b203743e6832310011b061b686c110091c4e06a87ed025a1faa388c0d90fed1c2e16b85ac8e0700cc05d4701807602ea31cc2090c710e061c083188ddb0dbc1e046e180ee273a362c1630891026e04d819a8d7f022427a46bb8c56125624a86148d23117434846b986ea05bc21846b381161abe018804a8d4f0cbc1504651815608ea31ec63d0ca11a8e26a84df090d193e376864e8d3f114c27c848d1156123a34ec7ef08ba1fea346c415054519ee08881548cdb13e4220888a851b0a34108466b895a0c0c397454982fa0e2228dc51b0c4909f611381bd04f9113e22786d0881713a414b854885d70bac20583588cd312b4159466589d2143c20b851e8cc7146428e81f28cc3214c239883c8353081c0d4465f86e60c5a327c64f0ff9194e008804a8ca3200440f81111049193e41181111039192e0da81b104ae2262262c12f09891926239852e8c8f0cbc4b7464585b60d941864643803a010a31fc02f033e066431ac4ad054118ce0c281ae8c1f02441e445718ae20c3400485748c070b7c39e407b895601ea2fac03d091206b40cc42ed89ba0a9c15182ed0e79139628784e48bbf0a4c4e445a7880620c2070c01f012e043c03e810701c2010a2cfc08d0b1f052436d457f865e133a2b1c097025a041a056c01f0159155e1a0808d09d7110427a44e5883211a2231c4190522118a265c0ab0cb1131603e815311d2010a25fc3ef1089117e17f86e888230f3c4234401844e13121ffc4ab043612ea1d5c4a907530bfc3434389890606c213fc02504fd0a1603c8556810f12b40434265882e169a0fac4fb04de198a0c6c20b080105fe01d830482db0fac38941218dea04843f2415f89a61354053412788aa0bf4150412588be0a2a08cc4df09a20992070c8f90a65001e24084e2800b001c20f8119052e0014329408788ae06541594055831a0732003c00708a612a437d8119091e065c18282dd05c222140ca8297010e0014273805507fe19440e681f302f21c04070869702bd0156003845309521bec08c848f032e0c1416e82e1110a065414b8087000a139c28a841d00aa13040bc80e10dfa22ac26585c104ba12cc0b283fb01f5038613984fd099609342464055883a0a5c22c805509860a940d7848d09aa0a1202ac2971156123426a8428800f046414b80050952001c0f981f702fe13ac0938119000a12a414b81cf09ce0ea41fd869701c1001e08c8297000a001c09380550ca205e408c82970952049202ac4a909ce05b4208400782320a5c25484e7110a07d40cb819502f222a425f80070a3e0e2408c82970952139c0fa88a902f206544428197097e001c1b0841900a907d608c8297000a12a4273812702da07d2059c0b30d19049e20e841907120152092c4e707f61a5c38140e1821a049c09280e101be0eaa1c4c119052e00141c4865109c913b61aa800a89cb001408c8297071213940fa81950952139c1fd869709d607cc0bc870289d7173426044e5871204641ffc4a90e6907d625481f507fe0aca260c1cd03e5104625481f505060ffe22b81cc815f02bc0614389883a1a5c388850284cf07340fa41e5816e05a4034411982321bec1ff82fd0952123c01e8453071207940cc817d07aa099c24443ff83020466318811902d20ffc00280b700d10ffe1c483db0c1d0fce02580f487531444148836087130e24254848f0322130431843898c620b0e28184ed0c5d0ad625482b2846b0524142415f8a2e0e240b04119823212a40af40e1824a0384093422186a611542ce41e9892e18ba0c0c4a90301079620f841d023212a40af81818df61a7c247416f80da1d1a0afc4c30d9612ea0acc6cb0985047e01e82a08233021c1a740ff8d96088205ac06f0441021e002829502de00143278005010e059c14a81248137137c0c08748810f059c0438005013602d414a84a9043607cc0ca81cc816b021c25480ff016a066400b8457060a0a8207fc00500d103a6009856281370a54002804d04360b4403480af0d2e001414a84a9043607cc1408087032a065c20c851509ce015426184bb0d96006437d82e309d6140a043c167010d015635280550d6d021e00284a905660a2c22a8305007601a200dc21b03ed001604d84a909ce001435f811900360b4c1f940558d360ea4356401b81360a5400284e709521afc08c801b010e0b0c288836100aa) (ReplayFast.packedGroup 6 0x100c1b9880509161fc41b985890ff904ae09587130fed04ae095837b002607540e6412b8fd6001c1b180990fe206fc2b3812b100a246448a809300261ffc0e682750d8e200c1bf87fd08f20b6c06c830c8257024c009838306fa200c3ff812b0d8d04f63f580a30126004c14d813d030a159c0a0838306fa061c4014141830a159c09e81450fd60a6c04c87f1014a028c00986df0dba0634236847b0ffa050409b80070126005413c87bb02160d941fe83590ffd063625a813c830f1ffc36382790281061600a80a3014a04f429b87eb026e001c0a281bf001e0d8c03981851006161c04786f10fda26b43fa41858dbe1b741b587fd08f619dc1894145801e01d44a1413d8536028c009800f100a04f403a807306e21ffc250814182761fca09ec80501321fc423887eb026e0a6c04c87f10146001c009813b0fe612843ff87bb002a0d8c1a9413b839a1b540e340998e420262095c2750399026600981ae800f04ac00981af0256001c402820b0131001e1bb8006808b0f3c3f440078256004c0078073000e07343f982030ff206c4022860a800f04ac00a800d00261b7c36e8719027606c423e8006827704ac00780a507461fa425a84830ffa0f3c219880282571fc405ec209017a201208bc13b02661fa406ac0d50fd903c603e8042818b02341ba8067801e01ca032c4c7011a194a02bc00f03fe010623b87f4801f015c3fa80410f9a003c3f8806d00ce031440080f10fd201941e387fd066e181408b406580821f3400787f100da11cc03287fd00220f22078c0410e221f32062c0410e8d019e02087cd0c7215e403380410f9a003c3f8806d1142012c062801100c9031602087cd00ae1fd4033817905aa1fec34e83270935019e02087cd06820cdc40087fd0786019a02bc0410f9a03ac3f6800f0fe204ac0fd808100ae0c6c1a0833710021ff4239857106d6019e401814706710196236847310d21ff202bc0410f9a01b4450804b02ae1fec34e80110e4a184418e88670ff9010600787f100ca01f43f6813f02821fa43f587f9048e010402b855f10f2000c463853700ce11b40d4406580ca003c3f8812b01e21ff423983250ae2081c06287f881e306143ff800f0fe203c44018065025601c41878805027a20040a2894d0ac21fea0a2c00f0fe204ac29880bd0bcd04f600787f101e2200c196804911ba04f43fc8145078a1fa20c2c00f0fe20194095818f06360cbc3fd80230b4a20140c280bd83f602f20c2c12b1201059630381cc80cb01c403280f110060dac1b387fd0ffe0b941a940f1801e1fc4095814702921fa446b87f8818f020403f87ed01d61f32062c145029209b43f44067808e0cac19287fb085a1ff2020c13f09621fa2007c00f00821f3439080f080830314007813f0fda01f40a38803028a1fe409580410a72237447d80c7035e18cc0be87f30fde019c1c287f506de045e25b8804818f1c8400740c5801e1b7c36e802100461fbc3fd817d036206bc27e825d018e1712007c0c5001d026612887f8801f1fa404c800f04ad03162c5824281331fb40a087f90286200c3f58099036206bc062846d0482201415e855f059e063204cc7ed02821fe43f58071030e06143f9821504f2059408b85b4801f003c40280c50e520262007c7cd00fa04ac175800f06320004010852d0fde07fc10280990fea0ccc3f9431980fa003c18c425790020f141e08802848703c407586df0dba03dc12682570c1220043f483c70ff903c60d7808b0ffa0da43f487f701e2090a1b4c14701b6200c1e18800818b0e243fe80c506d10f060a3814902861fa404c87ec818b06bc06287e9079e200c0a481430fda162c04c436987121ff40d78801018a0ce61e387e885d70db41b487fd0ffe062619a818e801f090403681af0c6606d40be87f30fde08141758189001e1f32175c241035e1fdc04c808b01e21ff4121c3c71001026604c88050f9a01f43fc812b00e21b7c36e8243048222ac3f78021036a06bc319804108da120424187f311ba22643fe83850ab60dac3ff82eb1005090e3e6807d04861fbc0108319881a1faa121c099100a1f3403e854902971ff419280490a6222fc25840998f9a01f404c87ea817b12dc3fa409988b604ac3e680990ffa11bc1b686e68133053405e814b08b601c43e686df0dba026400b817d0fde0c6424283c111320da417587fe8133026422d87cd04860da43ff833905ca04ac03887cd1156090431d87fb065e0c42121c0990256090a22dc7cd00c6081410581ff0fe61fe43fa8185028a1fa43f5833306731fbc010870f08190cce45582af0b990c3e10484710aea0a1e184800311c506260a081490fda1bb4401400f830a05f422d8017001e03ac025874d0ffa0ce418783330a7a0a1c34e80f7031214d4395474d835a004c37987e90e9a0f3c0a488028e9b1fa43a4c3cf0db71b6c40147478b161f32394c1850fe605f43f787470906011439487fc8e8f005c1c087fd079e0f1c401880104c30524130473b83f202443fa46f3828a03221d2c6330fe5084e12e84e305c6029413d83a483a30cdc3298868808b011404687cc808b120c3fe807500420c940228539012223ec3fa81f903a2084a307c3cf0c1d19de18d8075011a01243e6460b8fee23dc3f746058da6055c3f7459f826207f418443858406246212dc25b01ba)) (q (ReplayFast.packedGroup 6 0x592058c0b1017200620a0c12d0281012620f804881c304b407040d9866a0362027c4c9009d05d621f86be82bf01dc321407b843601ea0a7c10f0ac5006e255801a829702242ae401b8526006a06cc37301b1051601c8182828301e433d413d83a625b2095c31d0e15013e26884df09ae013a08bc4ab0815042e0d888a908ae0aca077c1f5019103ae27386e480270a4c00940e9914203d206ec1f703da0a3c0e640d9888e101206ac0e90e29031e0a38430818b1a6c1ef8698817f087c00140bd825e0552052c4df046208bc18086e88133186404c82f30c21026617b861881270a74342408b88ba011c16382f880af025c05640078526001a027c5470629012602484170836013c1f8865b0d59013e1f886b68093012420b834b0c45012620d8049009e015c1f7869880af105c024804f07de219434a404f882e0ecc02b804f09321aa424b86fb0d55015e20d8628809f0ecc28c83d5009e126422582a10c55013e24b835f009e10f4253814f0872129421382050491012620b85dd0696106c43285e0808b12ac345404186f61762009c21b0599003e113819304fa06f42a781130479002617f825f09ba1ba2003c4ab0cc9000e14a82d08003000c12080090fe20004009873b0749000e00387e900821f34009807501261fd4001814a801302f40004003800207f43fc81f90fe607fc40281fb0fe209441c640018002000c3ff80570089000e1b380088003012400187f1000e1fa4009807500821f344808001004214b43f782411155000e00387e90026003c00140498026001c3f4800f825e0512001c01300ea01bc02087cd061224644808531126e000c02481a506360c2c23683170ff9001e003800f01921cd404587fd08e6024c3fa81fb00821f3404587fd000e003c064825b002601d406c852e81270244009408b81ba001c00780c904b60904009807500de010436f86dd011e02443f680fd0fea09541298259049e1fc43fc874b03f604c4236868080cb0c6c0c7405786d600260048802808b0de43fe4013801e229c3ff804500261ff2022c00f0a51004e00786db002601043e6800f00e60ddc402846f03fe045c24e40138fea001c0078013008a1fc405f83730ffa11bc402838301490116009800f08e211cc40281f10ff9004e0098805001e011403287f0808b015c009880500821f34007807302561ff4192837106ea1ffc40182db0126166c29d804511561fbc0108046808b01043e682db0126166c29d832509fa01140234057801e02643f880bf11521fbc02b808b00821f340108007001e156c3ff837b014b200c1e7872f0c1d02660098805001e0196039820900821f34007836300ae0194045c6ff0ff90196192852e80af01043e680a50131004e0078012808b01043e680070dbe1b7401180210ff61fbc455817d0b8a0974022404180822014007808d12850106020846d08de1ff404681d0808301043fe858b100203141e1880280830dcc0078041018e1fc4045805700ca200a02bc05701d61fb406a81410ff103561b782ef077d031e02b80eb0fda0194401813301de1fe408587f5018e03541df410b801e11da077c36f01d61fb400781c50081019619b806481ab001c2c28581126e15bc0d286d30ffe05d43f782e5005e006205fc00f0795029603e80d48133031c3fa800f0dfe1ff403e87ed0fd20f1c40080ef0fed024e19285ac80cf04cc2f340138122250a004c00f0aee0d8c21840078fd6019c3fe80990fd209b405f80130132057c03387fd000e0d943ff86c10919001e05287f9027a1fd400780c7001201cc04c87e9026a001c049897b11f205dc12082b704ea042c1fe81c882ef004c3f880990fd204d409e87f5018e02fc23680070d01029609e87f500261fc404c87e9048e029209ec00f079600260048377100902fe004880506ee003c00488050d9601ca052c0c700261fc405f80990fd2003c1b18073011a023c3e683bb0fd9002605280670ffa0db400987f101321fa409a800712be231c09e87f50012159414387cc827b02643f480130fe204f43fb82470ff205dc0078706827b019c09e87fc82ef019c3fe836d01321fa409a80070126090429680a580ce1ff404c87e9001e01d43a44013802602940d8414184a206ba09ec36d017f02643f481350126001c29640a58132019c052847d0fd21ff400a800d0026003c36f86dd079e200c1c184330746178c0d740a582be1a8c24384dd014d019e04c87e9027a02943f8800f00ce1bfc3fa4067818e019c0a0846d01321fa405f824702f61fe2052c0a5017d019e03387cd002a219a033c01506c60264188803f066a019c04780f480cf0d8c0334141802a10ba05fc373002a0c4418d80bf10f214dc19b87cd02561fd40638048817f02643f480bf027b04d43f540bf81321fa404980be8257003c37f40a580261c3a004c0c708f205dc00487ee813302643fe800f025601cc00a838f093d02660528805001e04ac039807501321fc43f5800708f20db40a040a58256029405180150dbe1b7425a846d08f61ff409e800f025601cc03a80990fe21fac0038365028305040968145811e1fb20a0c0d90ae104f61a987fe8257050409587f306c601bc09e87f901321fc43f5800706e614241ba87fd100a200c23c81390f75050604c80a5028a0dd41b881b70fd60dc43ff83751006) (q (ReplayFast.packedGroup 6 0x14c402f883d04c2211c029c3cf01a220a200ec08d0fb2022440b801d00ea08a4029831f0086014c420836d012220ec0ff808f106601d412b405380a62114114883f0112205c19a818f00d70d6c421405380ea02440468089102e023c4198229107e1f6400e832901e201ac299853f107620c4088810300a6097641c81cf03bd01ae299853f107620d4035825b822220c2114c091107607fc04687d90112205c00e808f106601d4323884106da08a4422832301e2095e2988309025a20c2114c64710820db4048883b03fe02343ec8089102e007403a8901011e20cc0998847088209220dec1bd045109561c184b4848b13b428f4241928e0ffa0b5c4dd09be029a05fc0bf02d601ca117c45309f222ac244417182e2004a07cc4fd09ce144407c822d0a8508561f881a082e309cc0b885de8233134426f822f0231026e14c809b04290696254819d897a1c7a0b4c62d0c2606942dc404d86ca246201bc03d006e099a01ac04d083a154c28882910b4606740b48034809b01342a941fb8562002a055c19112a101fe03f81fb015508f6420836b108d08d619f82a084671374335827a82db106c1f5816d04f60bf412540b591ce02d421941e9895207a2027c04f114a0a82080c417020107e60fc88948143027c05040dd895a0372094c21b025100861958020845f192c1344223846a10c2075c29701d506fe1cb81be843f1a3430182a681d3058c362814701d1084e117862707ae1872102c85d064a1f820f8c47108de212a0f6c67d0d120a7433341d990be213c250886083971adc21286ac83871bac191864e8243048437a86f6837306e4238847310b106e6420846f1091003e26e84d3001d066e1a5862083272164239884881d7143c20c80ea82030e6c08082df0545059e36187d8827b060c00240b1851e02c411981c310f504061cd81010bd9045e2888116820701dc09e40b9802a040a045c28101710086010808a81570c94324405f8102167a000c0010156017c25581e9043d0306060840682530a4c25581ed00f503561478015001a1c7202ec28f08510146266820480130de42b98342800302ac1c5805d0156000400483d500a1000600081ca8013117c17f800908ae0ee4392405d845e0146161800181560e2c055805f0c8200041d5805d009a030c158850103360144139883707be146a02ec0ab00be000402680c300ba0a5420f8709016e059c2a6812880bf0904055405d80da01bc0b582b7017d0146061857c801f1d041cf40018156003c1d586fb0e72017c0c880d5018600042cb86368003030c2cb85b3000217ea007c00f00a213c42d885f3089e0894281865104760f5405485ef0b260e642f84051818617aa007c0c3001e140413980ab037201740ec819b018616cc2fe819300a2204a0dcc39d03e202aa007c1b9001e02ac0ecc38b0b560f7c31241b9873a003e06185b30bfa064c00781d9047217dc0dc82230dad07c60cd80c3042607c41f7805d0b6617f40c980511029084e06182130b6e1c142e34213818617f417b872c83e3030c2fd41ef83da07ba0c0c181098502ae0558614835b0c843ee4181811207ca055c3e10c81000602880ab000105f61ce85fe80730a5c0754035806a00e4094414588a61b6416e848881f30bf422983030489030e061838b0186087c254817d0836049c0a280f9010e05b613d80b102d905160068303028a06b207cc21f02fa060407c4145824e139c15084dd09ae13440a241818952049c27e86fb0e72114c2fa417d8a02087c00280c3030205f407c40dd810e0374145417d843e12a4170808709ce13f437d873908a605ec01e81f10b3a0b7422c86d90b8207340be84b3047a0e440a580730cc607cc1518517042616bc126816301e508f610f86fb05ba12dc2e04181843e060407c40c38186087c254823d03d30bfc1f781e883e312a4374850b0565030e06180f883db1bbc0f941e9824e0a8426e845703d906b614582b30606160a0b0c2d307fe0ef400940f983d21852061c501043e001425486fb0e7200f422984fd01f2049c24484f7035a006413d80b1018503e601e845309fa139c391830505c20fec34b82dd0db205f40b085af079a07c412680f884a707140db425180e212d20e5c62b092618ba00bc017039500b607b80fb005a1cc2124c06d0e7d091e07a825301f9087e10f838b09de140c1ef8628848b13a413d85e284870e1c1c7807284830e2c11ec4ef0a0608be1ed83df0d41089e1578072843f185424c862a828b0514122420987d6106c22442038a3212ea049c2030cae080c049866e840719d414e865c822f045c02641e5884a10ea091c41f03ca02dc1f58169040600dc034405b8b42016a034c1230a8a01a2103c3eb0b51081626f84d509b61384364848c8407107c13b41f989a2134c1f6858c83ef12a41f8859883e309740e38212833f0a3c100417d82fa067c0d841ed8162097a0e8c3a700520be20e3c50f09c607161d183a10031067e450817d005e067c229863e814302842d7819e837f1c543808282835309bc27d867e834b0c2c327417782ee173a0c1c4ad0306021c180418d87ba0e6421283d2830f08c406140dd829603720c2c0bb01e9060e0c182a08177005400880ba8307160c0cb828a82ef05dc2e9417b910a1c020bbc29d0b950596055895a8173135426684db09c2) (ReplayFast.packedGroup 6 0x20c086803510760774250883880470ca403e88b70045015e04b883080a7211c004858e8077211c01d800909d500ee19d831b002e210c01d884106ca00cc4138009107e0dd41a087d900e6051c4188829021e023a01dc00900750106151842a80770dfc22083d0802f0104419803b0312005a020c03b06e203644208009008203b442383cf105100ee01d8091108d00ee01d80110e7900ee301883f06f600cc4138831012e014c40b88450012016408684650aa2033c01d883306aa0ff40838061026a02b441480d30fb1014e02988330122211c01dc8450076051c02d4053908a00cc413809d0fb201dc03288410646057c418811300ae01a4029883e80cb02743ec80650111027639b884501a6046a04ac033104e04fc03a8832812321141e18379108102260af887f07fa20c4034c033104e044c04b8531019e041c0048139026e211c41e837b0bb5017e0a68153105200cc32380f71082155c20840179082053401988271062025c087812d002e1f6400f807d00be15b42b588dd11f2010c0838053063d017e0a68841002e1f6403e8033104e20c4096810f06e20d140048155086a0e4c18d886501c1005e4188371006600241a085570726211c2228017102e00ac034805880b70024453405387fa0d4201dc14d00660f5407b4035810212ba00bc033104e00941b58435012e04e408983c3108a111c41980790282141c233856b039e23e4083809507fa09d40dd8357002e20e200ec3c3079e0074422403380b621041b9805f0622016c4208053007600cc01a82e70b5202ea02fc38b0069008e01180f080b7002401981ab102e00ec422810300762114029805f107d014e32388410076211445087d9064622843ec80330296205c323884102be14dc165803b108a00d421a83c71052032c4188141106500ee029803b00b6128c41f405b80b6205c03580530076063a02dc009006606aa029c0350882211c029884080770fd401a40338ee61dc401a803b102e0024019805a80cf22843ec403b9062019c41980890fb200ec41f8035086a05042b688dd02be0c6c048832d1089024601a83b5088205fc42380d105ba20a41e7884080cf00d40338443088e211c1e28844811300ec41f800901ce0cf406680df016d00ee01d807700f202243ec403b806a00ec42280911052039c08684350fb2111c41980bd0ada026646e894c8123027401dc03b1052017e04c8831006a10d4194815f0a6e0b2c0a080cb106500ee1e38841006a0d6c421838b031d00d604880351066038c2868213108900d602f8111102e041408680c7107e00ec18d80a90212210416b812f108a039c3ec815f0e1a14c40e785950b5a212425b8035107504be06380a90076017c082811102120f541a180cd023720a41e388408213205c086831b066e21fc3ec83fd02be14c40678831025a0424083822b0475044608881058122017c05d871e813b0344422405f820a205c048805f013a041440b81118066172423a87710ee607aa04ec09d0e050416063806b107d017e414884300be046c422405f80760cd442083cf00be211a047c023108201f409784c5129a155429881b9019e0c24130883d053e0414418405f80760cd44208365018e20fc07387d900460c6c08885310b2a19140dc8261107a038c419805f011d046e414803b07aa0f141e3884710820dd419b802701f5044602387d8818f00ec19d832f108a21040638103878e20a2063c03b065e210419d88450786211c022c375018d00ee088803b01c620ca01dc03b0012044404880bb01a220a424f8103108100ee0a6819b00121dcc01d811b023a0114234403b807620fc40b800906b605bc45388428337044404883fa8223211404886970336211c422800902220f0c0d08841062a0c5c10b801100e213ec02585128223032c1e28828807700ec4208111108a074c1e1884683a704440cdc3750a96009c0a3802c82230344414803b10820024081c4f5082100ee048803b08d502de35780fa813303343ec4091812220fc04c8843001202dc0d580c586b6205a04cc00906e20e4c25f809107aa099429540918ae60ed41db83b10002210c28682a30335023e25b883a811b191c420403583a6075c41c80351069022606f883280eb03844184067819620a200ec0db10510026044808d102e1f64370808d0fb2002403386470039019e3ec832510810076195883e8013019c046801d0012024441d8089102e02343ec85330a7e0074033808f106601d441c825b020501d603783550ae61c6c132883f013212b4110401d8112205c421801d108201d4197815280eb210c00e8075108100762988595003a2124322846d0d9501d60338391108a007442485d108fe085c0624067803a212404687d9011e20cc0448817012220ec114823d104e044403a884300ce211c38b815386b620fa03ac0911076022440b808f106602343ec801d109208a411e882703120442033c08f10660074424822900ea024441d8089102e02343ec823d104e044419a8537059614c4033820f04b6054a107c091107607f441383d5011a1f640448817041e103c1ad82c1107e0eb41c883b50d1d08f6299853f022a09fc142810304ba20d2114c1330262211c130883c8223210429b82cb003a212404788330112205c048883b00ea044411e8261107a20c415d85408223)))) (q (q (ReplayFast.packedGroup 6 0xf54371861b031a185c23180eb0c0206f42f7404f85e20f54371861e809b0fe41f8801f0c2a187c2dd804d0c19007e1fc84a904e20fc410c8161003d01361f186f8809708c4057403f895200fa01ec159040500a6256803d005200fe37d87390d3e0b74117403d8cfa223c268803e80531ad401486a109e619f401e844b007f02ac15a403d872a1002014c67d006a00a413980ab03ed00a604381b3095a0004313850d0432135426882b5054200f4014803f03da067c023c1db0087251c25d402985621ccc25a8028807f198435a403d8662013a01dc00d04360a4c2ef80d5010a130201ac00102c209c435b403384d60582018c1a1005f12a437d869f06620b74117848e805b0a4c10d81808057217c42887df10b621341b2807e8017002c20a84a900560bb4150402b805612a4005841507160b8410f402b80160e6c1038101001500a602e84ba804712a400fc4d10e85002e00583f700230004318400b8952008c01284d1111612a4011802500160e2c0088453062a00cc224841b083a007c0008725029605fc0b4401f8952008c012838b0022114c18a801f007a00a2012c11f0565008e1c584a9001600cc224841b083a14541c8801f09ce049401582a1004612a401582a1001600cc224841b07160c1416e88850e4604941c8841d00b2067400f81a10a1a222c0fa827102f613540cc83f301de1bcc12886d5027600bc0168177004a0762017c0930c9a1752011c3050e4606640bd80f501fa008c1398259049e0b8a016c1c30c7900ae019838b003e002c224841b0952049426884551116114c18a846100530484000861280470ffc28485de803f0e2c00580330952139c00f82b30e4a135c26f84d1006208242a1401f871600bc1c8804a8017257401583490292002c01980290bbe008c1c58001003d00ae27380290692052400585a10066177c0a3806d010e008c254838b09760944220843f01ba1bec0cb815701f609cc074816d01421c52011c0290066257401181490bbd008e01483490952257403881490016008c128803b0975008e25484e70e721bec0d084f9031619c40118197028a0fa41268542805300ac3368029095202d44ae8251097500ae0e48029016a0e2c00284a909ce12ec4ae83830a42094421f873900560912014c02907160d2401984a909ce10fc25d895d0a46051c220800b005900a60d181c90a42094439c81df051a06440008423088206844a88034803f10fc27384b90952051c47381e3051e19a404387390052137408c81b1003d00ee25484e7087e110425c895d0b32078c473402d859200b201ac5050cf100ce0b182628057077c04d4029862a10b41748282804b0cb40d6401984e6002400c86bc8047114c15085610d3d0086343848f0d3e00f4235401f84e6007635e80b30cc100662388192802f05ac00c40098012009441f400980520c6c019882700461f6400f80090a66011a004c033104e007442283a700461f6400b884305b2008441a800911a60d6c40b86ef021a015c232401d80520cd400e4029803a00a41888011004a20fc00b884300121dc43b9835b0076205a014c37300390096323801c8047228441f80171086007419b86c30189007600e8833004604fc4208025108a0f0c423854b1082009442283c3108e00742218832804b007441980d7004720a4420801d10660f3c2ac8846803b008c0998017108600cc4138025107e00a400e802b006a0c6c1a083350fb2210403e804311ba013201dc5c9092201642a28360806b0074012883f002e210c0118367026600ec40b803f006a1f6404c8918807f01f40b3403b804a20fc00b806a806b00ac00b88430d86205c06d805e80572114012883f002e210c0198827004620c404b810f080611941a6814e803b008c004802b0fb200d400e81c11081007600e8022806b0cdc1a0884107862112015c025107e0cac012803f006620fc011814d001200ac420837300e600d4079402b80c6005c4218367060e15541e78829005620ec25b81b8806b005c42185a7012900ae00481fd03fe20f42848848804b009445087d9064a0232012c831004a21140118017108600cc413840301c21f6406d8829079e0232012c025004604cc0198827086e019c00f80f111d21c9a012c033104e043408a814b102d008e423803b002e210c011836510820094019882700561f641a380748057211c01d80171086008c1b28841004a21140198827066e133c41f83a70056051c26c849f05720054366869301860322015c033029a03da012c8450636133c193883e8047008c424803b108e0534019800910ea051c07b402380a620f40988033104e082c011883f0056205c0128079006a016c0334035804620fc01d8845108e15fc19088408057008c41f884700121dc43b9803506360dd42bd802b029500d6029883d041604c40198827006a1f6400f807d00b722dc0784035804620fc42380090ee21dcc1ba857b02960cf4015c297095621bc1c94023802e210c01d884500a620f4098820b00461f6401580c506361b0a015c03b108a014c41e81310416008c3ec8033104e0e9c1788847006a01e40408817107600ac0f3805b0b2216540958841066e05e40ba8835051609dc348405b802e210c16c8033104e074422e8527106900d600b88430262082c01187d90ade15a41ad88170056) (q (ReplayFast.packedGroup 5 0x4a00ac4ad03c612ec1ba801508a612d200ac51d001618d42b98041032e021c00581c50855003e00784df09c2002c28e8635002715cc020400f8026002c2158249095a137c31a84d509b6003c00a86af008a002c07d80f3076a017c27283fa802b137c2568183013e028c11a400f89aa000c007888f014a09ca007c4df0c6a135400286af001e09bc44583f100b9003e25684df004a000c005805304e6093c27b8127001d004e0a1800d8016152a002c005051e002c12480130306003400a858f0e39004e002800780161ae2002c0050c6a001c0098019028a13e40084019800a12b4159828f0032011c10840198006006400382a50e66002c1c94019800a08b414484ad008e0aca009c0870362021c0d784ad004a18d404380f8800f0014256802503aa021c1298013000a002c22f80068027001425682b3051e18d417d80250e32060c43d81e102b6090a002c4df0daa000c009873309ba07544498005036e0062002c4dd000a012c0c1401989ce16f4005801903d2108200cc4e70026000c39988930b7a002c00c804907f50066038800300de002c0b984e70b7a1ccc22a84ad06ee12ec030824701621082009c4df08a6134428884e70e96114c25a84d10006002c25684bb043a042c2df8227000205bc4478018801f0fec0c2400789ce10842de40038066000c0268003001600d430a863107ce05f2001c4ad03060e3c04383ff06ee000c03d8129000e142425a84530d4e014400780e4800f0ddc0038293095a139c01d824480070ffc1bb8183001a021c1c7800704360a4c2568013000614940e640138016139c02c81a70a3e10841d484b4800f086c14984ad01d6004c003838f0486021c0f782ad0399001e256800b005a05841358013058a0ffc25680eb000e002c01080630e72006c01386c309ba0e8c14186f300b5018e00983ff0526001c00584ad032e06540e2802708a60734259859d0116088c0db402784aa0f940db40138bbe002c0098183034a0ffc1d18027036d004e009826b00c6008600384ad00420902031c4ad0436002c0b884c2807300e417884a900c20194005857d022e0a4443d84d511160f543718062807312a403080650542135c26f80390a3a08042be40658cbe06d430a84b7040a07c43174039895200e407f845080c7002c00f86a080c305e4359828a80bf139c0df405d910a1c8c11b405b8e020aaa013c383004d0156254805480af02a411f4053817204f2001c003017d013e28881fa80070574001404d807e090200fc89307e2007c02683f90c2a013c25482a109a2086402984a9051606442cb40538bf217ec179802f07aa014c37185fa80a7) (ReplayFast.packedGroup 4 0xe25682b30002078c31a88a10c8e00140018007010e07e419d81a1111606c427d81a50025000600484ad056602ac0004009800a002c44984ad09ca000c21582b1034a013c2d1800d0012003c1214013856215f401583d70c3d003e060818280130684004400d91260fe4017800980060ac4256800b00aa00e401e4007800a002c4498028800300140008007095a00241ea888b0b3213ec0c885970ca90026002800b0cfa000400380030012083433986f9057e224c0bb4009800a0004003800301ba0644339800b0cfa1be411c82251126170a003c005000e021c256800904661a0c4ad895101520644334828b0606061c2c14009800a1a0c2f481650d49001e0048197000600141398001000e021c00582b1016621540e581c5034a06da004c003000a09cc00080870e7219a40d9845500121af415880b3003a0e042388856800f001400681470026003c005842b0a1e005c3588409002a0644003818300ae029a00bc001001610ac00680530006143c0028087039a05240a380710026003c25684e7002e06c400c826909a20acc0c889510d05006627f82730e96007200bc087095a139c22986fb004a071c0a5864709fa07cc0d786fc802b051c0368087095a19a4145826708aa00dc2ae811d002d004e00584ad0a3a0054334828b09ba))) (q (ReplayFast.packedGroup 3 0x3400182150c5d002e008888b09a6002c12585a90d9e003c00885d7002616ec31481510c19004e0f2862880030004008400980121b8a005c011042a00440058629002a0cec2eb860d002a0cec1d78013082619642dd80a902a20aa40f2800e802b005424a862e802b00043154013835217fa006c00d001e0aa2005c38b00161aec317400f882e188a003c61f000e17fa006c39b0c4500261ec8614800f132c2dd4003873213cc001400585ea1852001c44d0da1000600185e500021d1413880230431000e000834f112600c425480428003001c00084d1003e222a000c003095a0acc00081e3112612ec1bb803f0969) (q (ReplayFast.packedGroup 1 0x18a41ca83d700020d743154003871600043158003000a048c30f4005800218ac00280088007004400183f71122001a001c011035217fc1f486590152) (ReplayFast.packedGroup 0 0x880010c3e0fc400540018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21138 : (runProg 6 (evenMask 217) (s21138,get4 s21138 0) p21138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21138 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6897,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1141 7),Z2308,(R (R Z5105 u20 20) u84 84)⟩,⟨(R u7 Z342 7),Z1484,Z2657,(R (R Z5580 u63 63) u127 127)⟩,⟨Z606,Z1754,Z3071,Z6116⟩,⟨(R u65 Z845 65),(R u71 Z2022 71),Z3545,Z6448⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7073,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1229 u84 84) u87 87),(R Z2396 u102 102),(R (R Z5170 u20 20) u84 84)⟩,⟨(R u65 Z422 65),Z1564,(R u53 Z2735 53),(R (R Z5773 u63 63) u127 127)⟩,⟨(R Z700 u77 77),(R u52 Z1826 52),Z3317,Z6200⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2126 121),Z3800,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z7590 u28 28),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1341,(R u104 Z2485 104),(R (R Z5276 u63 63) u127 127)⟩,⟨(R u76 Z520 76),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2941 57),Z5964⟩,⟨(R u71 Z739 71),(R u104 Z1862 104),Z3375,(R Z6280 u77 77)⟩,⟨(R Z1044 u5 5),Z2188,Z4931,Z6652⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7793,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1386,Z2596,(R (R Z5472 u63 63) u127 127)⟩,⟨(R u76 Z584 76),(R u65 Z1694 65),(R u121 Z2963 121),Z6036⟩,⟨(R u76 Z790 76),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z3441,(R Z6364 u28 28)⟩,⟨Z1108,(R u43 Z2250 43),(R (R Z5041 u63 63) u127 127),Z6855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6925 u77 77),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1148 7),Z2322,(R (R Z5120 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z364 71) 104),(R Z1498 u77 77),(R Z2661 u116 116),(R (R Z5637 u63 63) u127 127)⟩,⟨(R Z623 u5 5),(R u43 Z1770 43),(R Z3120 u128 128),Z6136⟩,⟨(R u65 Z853 65),(R u120 (R u104 Z2064 104) 120),Z3550,Z6464⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7217 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1248 57),(R Z2425 u63 63),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨Z440,(R Z1579 u63 63),(R u126 (R u120 Z2809 120) 126),(R (R Z5827 u63 63) u127 127)⟩,⟨Z704,Z1833,Z3321,Z6224⟩,⟨(R (R Z942 u3 3) u20 20),(R (R (R Z2157 u46 46) u58 58) u170 170),Z3824,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z7596 u28 28),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,Z1359,(R Z2503 u128 128),(R (R Z5297 u63 63) u127 127)⟩,⟨(R (R Z545 u67 67) u107 107),Z1643,(R u121 Z2951 121),Z5980⟩,⟨(R u71 Z751 71),(R u38 Z1876 38),Z3384,Z6300⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R u43 Z2200 43),Z4961,Z6692⟩⟩,⟨⟨(R u7 Z316 7),Z1393,Z2611,(R (R Z5498 u63 63) u127 127)⟩,⟨(R u76 Z588 76),(R u65 Z1701 65),(R u126 (R u121 Z2997 121) 126),Z6052⟩,⟨(R u76 Z797 76),(R u7 Z1993 7),Z3469,Z6392⟩,⟨Z1119,Z2280,(R (R Z5056 u63 63) u127 127),Z6884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6942,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1203 u20 20),(R Z2346 u77 77),(R (R Z5132 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z370 71) 104),(R u126 Z1536 126),Z2665,Z5666⟩,⟨Z654,(R (R Z1813 u67 67) u107 107),(R u126 (R u121 Z3157 121) 126),Z6168⟩,⟨Z864,(R u120 (R u104 Z2076 104) 120),Z3632,Z6484⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7322 u28 28) u77 77),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1277 121),(R (R Z2452 u107 107) u127 127),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u76 Z470 76),(R (R Z1601 u87 87) u127 127),(R (R Z2850 u56 56) u63 63),Z5841⟩,⟨(R u7 Z713 7),Z1846,Z3351,(R Z6244 u77 77)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2171,(R (R Z4904 u20 20) u84 84),Z6580⟩⟩,⟨⟨⟨(R u38 Z267 38),Z7701,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1372,(R u57 (R u53 Z2518 53) 57),Z5426⟩,⟨(R u76 Z576 76),(R Z1656 u128 128),(R u121 Z2955 121),Z5996⟩,⟨Z774,(R (R Z1919 u69 69) u102 102),Z3412,Z6316⟩,⟨Z1077,(R u43 Z2208 43),Z4983,Z6716⟩⟩,⟨⟨(R u71 Z331 71),(R u76 Z1439 76),(R u52 Z2620 52),Z5513⟩,⟨(R u76 Z592 76),Z1712,(R u57 Z3022 57),Z6068⟩,⟨(R u76 Z801 76),(R u104 (R u71 Z2007 71) 104),Z3498,(R Z6410 u28 28)⟩,⟨Z1125,(R u76 Z2284 76),(R (R Z5065 u20 20) u84 84),Z6888⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6997 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1222,(R u126 Z2384 126),(R (R Z5151 u20 20) u84 84)⟩,⟨(R u1 Z398 1),(R Z1547 u90 90),(R u52 Z2680 52),(R (R Z5692 u63 63) u127 127)⟩,⟨Z693,(R (R Z1817 u67 67) u107 107),(R u126 Z3207 126),Z6184⟩,⟨(R (R Z911 u84 84) u90 90),(R u57 (R u43 Z2095 43) 57),Z3649,Z6508⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7568 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z5222⟩,⟨(R u76 Z481 76),Z1606,(R u120 (R u104 Z2920 104) 120),(R (R Z5856 u63 63) u127 127)⟩,⟨(R u7 Z720 7),Z1853,Z3357,(R Z6260 u77 77)⟩,⟨Z1023,Z2183,(R (R Z4919 u20 20) u84 84),Z6608⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7753 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1377,(R u121 Z2547 121),(R (R Z5442 u63 63) u127 127)⟩,⟨(R u76 Z580 76),(R u1 Z1666 1),(R u121 Z2959 121),Z6020⟩,⟨(R Z783 u12 12),(R (R Z1923 u69 69) u117 117),Z3424,Z6348⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u43 Z2244 43),Z5029,(R Z6808 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),Z1461,Z2632,Z5564⟩,⟨(R u76 Z596 76),Z1736,(R u121 Z3046 121),Z6100⟩,⟨(R u1 Z817 1),(R u71 Z2016 71),Z3506,Z6424⟩,⟨(R u7 Z1132 7),(R u76 Z2288 76),(R (R Z5089 u20 20) u84 84),Z6892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6898,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1143 7),Z2310,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u71 Z361 71),Z1495,Z2658,(R (R Z5586 u63 63) u127 127)⟩,⟨Z609,Z1758,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6120⟩,⟨(R u65 Z847 65),(R u71 Z2023 71),Z3546,Z6452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7075,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1235,Z2401,(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u65 Z427 65),Z1574,(R u53 Z2738 53),(R (R Z5778 u63 63) u127 127)⟩,⟨(R Z701 u77 77),Z1827,Z3318,Z6204⟩,⟨(R (R Z938 u3 3) u20 20),(R u121 Z2128 121),Z3818,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z7591 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1352,(R u104 Z2489 104),Z5285⟩,⟨(R u76 Z522 76),Z1637,(R u57 Z2945 57),(R Z5968 u77 77)⟩,⟨(R u71 Z740 71),(R Z1868 u116 116),Z3376,(R Z6284 u77 77)⟩,⟨Z1054,(R u43 Z2194 43),Z4952,Z6660⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7799,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1389,(R Z2607 u116 116),Z5483⟩,⟨(R u76 Z585 76),(R u65 Z1695 65),(R u121 Z2964 121),(R Z6040 u77 77)⟩,⟨(R u76 Z791 76),Z1977,Z3443,Z6368⟩,⟨Z1113,Z2253,Z5045,Z6856⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6928 u77 77),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1149 7),Z2332,(R (R Z5125 u20 20) u84 84)⟩,⟨(R u71 Z366 71),(R Z1499 u77 77),(R Z2662 u116 116),(R (R Z5646 u63 63) u127 127)⟩,⟨(R Z625 u5 5),(R u43 Z1773 43),(R Z3121 u116 116),Z6144⟩,⟨(R u65 Z854 65),(R u120 (R u104 Z2073 104) 120),Z3609,Z6468⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7298 u77 77),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1254 57),(R (R Z2448 u107 107) u127 127),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u26 Z459 26),Z1580,(R u126 (R u120 Z2813 120) 126),(R (R Z5831 u63 63) u127 127)⟩,⟨Z705,(R u52 Z1834 52),Z3322,Z6232⟩,⟨(R Z943 u3 3),(R (R (R Z2159 u46 46) u58 58) u170 170),Z3854,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z7598,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1360,Z2507,(R (R Z5312 u63 63) u127 127)⟩,⟨(R u76 Z573 76),Z1649,(R u121 Z2952 121),Z5984⟩,⟨(R Z754 u77 77),(R u53 (R u38 Z1879 38) 53),Z3385,Z6304⟩,⟨(R (R Z1074 u69 69) u117 117),(R u43 Z2202 43),(R (R Z4965 u63 63) u127 127),Z6708⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u76 Z1426 76),(R Z2612 u116 116),(R (R Z5502 u63 63) u127 127)⟩,⟨(R u76 Z589 76),(R u65 Z1703 65),Z3018,Z6056⟩,⟨Z798,(R u7 Z1995 7),Z3470,Z6400⟩,⟨Z1121,(R u76 Z2281 76),(R (R Z5058 u20 20) u84 84),(R Z6885 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6949 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1205 u20 20) u56 56),(R Z2347 u77 77),(R (R Z5136 u20 20) u84 84)⟩,⟨Z387,(R u126 Z1541 126),(R u52 Z2668 52),Z5670⟩,⟨Z657,(R Z1814 u67 67),(R u126 Z3197 126),(R Z6172 u77 77)⟩,⟨(R u26 Z882 26),(R u104 (R Z2078 u102 102) 104),Z3633,Z6492⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7413 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1279 121),(R (R Z2453 u107 107) u127 127),Z5215⟩,⟨Z473,(R (R Z1603 u87 87) u127 127),(R u120 Z2857 120),(R (R Z5842 u63 63) u127 127)⟩,⟨(R u7 Z714 7),Z1848,Z3352,(R Z6248 u77 77)⟩,⟨(R (R Z967 u67 67) u84 84),Z2173,(R (R Z4906 u20 20) u84 84),Z6588⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7734 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1373,(R u121 Z2535 121),Z5429⟩,⟨(R u76 Z577 76),(R Z1658 u128 128),(R u121 Z2956 121),Z6004⟩,⟨(R Z779 u12 12),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3413,Z6324⟩,⟨Z1079,(R (R u43 Z2210 43) u171 171),(R (R Z4990 u63 63) u127 127),(R Z6732 u77 77)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z1442 u84 84) u90 90),(R u52 Z2623 52),(R (R Z5520 u63 63) u127 127)⟩,⟨(R u76 Z593 76),(R u38 Z1723 38),(R u57 (R u43 Z3032 43) 57),Z6076⟩,⟨Z808,(R u104 (R u71 Z2010 71) 104),Z3501,(R Z6412 u28 28)⟩,⟨Z1126,Z2285,(R (R Z5067 u20 20) u84 84),Z6889⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7059 u77 77),Z35,Z35⟩,(R u120 Z1223 120),(R u126 Z2386 126),(R (R Z5152 u20 20) u84 84)⟩,⟨(R u1 Z405 1),Z1553,(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R Z5707 u63 63) u127 127)⟩,⟨Z695,Z1818,(R u126 Z3208 126),Z6188⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2115 121),Z3651,Z6512⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7578 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z5227⟩,⟨(R Z491 u90 90),Z1614,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5862 u63 63) u127 127)⟩,⟨(R u7 Z723 7),(R u104 Z1855 104),Z3359,(R Z6264 u77 77)⟩,⟨Z1025,Z2185,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),Z6620⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z7778,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1379,(R u121 Z2548 121),Z5447⟩,⟨(R u76 Z581 76),(R u1 Z1672 1),(R u121 Z2960 121),Z6028⟩,⟨(R u76 Z785 76),(R u38 Z1931 38),Z3425,Z6352⟩,⟨Z1103,(R u43 Z2245 43),Z5031,(R Z6844 u28 28)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z1469 u30 30) u61 61) u157 157),Z2651,(R (R Z5565 u63 63) u127 127)⟩,⟨(R u76 Z597 76),Z1741,(R u121 Z3048 121),Z6104⟩,⟨(R u1 Z823 1),(R u71 Z2018 71),Z3519,Z6428⟩,⟨(R u7 Z1135 7),(R Z2289 u107 107),(R (R Z5092 u20 20) u84 84),Z6893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6900,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1145 7),Z2313,(R (R Z5115 u20 20) u84 84)⟩,⟨(R u71 Z362 71),(R Z1496 u77 77),Z2659,(R (R Z5597 u63 63) u127 127)⟩,⟨(R Z620 u5 5),(R Z1760 u102 102),(R (R Z3118 u116 116) u128 128),Z6124⟩,⟨(R u65 Z849 65),(R u104 Z2061 104),Z3547,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7078,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 (R u26 Z1239 26) 57),(R u43 Z2402 43),(R (R Z5172 u20 20) u84 84)⟩,⟨(R u65 Z428 65),(R Z1577 u63 63),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5788 u63 63) u127 127)⟩,⟨(R Z702 u77 77),(R u52 Z1828 52),Z3319,Z6208⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2131 u107 107),Z3821,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z7593 u28 28),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1353,(R u104 Z2491 104),Z5290⟩,⟨(R u76 Z525 76),Z1638,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5972⟩,⟨(R u71 Z748 71),Z1871,Z3378,(R Z6292 u77 77)⟩,⟨(R (R Z1070 u69 69) u87 87),(R u43 Z2196 43),Z4958,Z6664⟩⟩,⟨⟨(R u7 Z306 7),Z1390,(R Z2608 u116 116),(R (R Z5487 u63 63) u127 127)⟩,⟨(R u76 Z586 76),(R u65 Z1698 65),(R u126 (R u121 Z2992 121) 126),Z6044⟩,⟨(R u76 Z795 76),(R u7 Z1990 7),Z3445,Z6376⟩,⟨Z1114,Z2254,(R (R Z5046 u63 63) u127 127),Z6859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6937,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R Z2344 u77 77),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u104 (R u71 Z367 71) 104),(R u126 Z1530 126),(R Z2663 u116 116),(R (R Z5652 u63 63) u127 127)⟩,⟨Z652,(R Z1788 u3 3),(R (R Z3123 u116 116) u128 128),Z6148⟩,⟨(R u65 Z856 65),(R u104 Z2074 104),Z3610,Z6472⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7300 u77 77),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1274 121),(R (R Z2450 u107 107) u127 127),(R (R Z5185 u20 20) u84 84)⟩,⟨(R Z462 u12 12),Z1582,(R u126 Z2816 126),(R (R Z5837 u63 63) u127 127)⟩,⟨(R u7 Z707 7),(R u52 Z1838 52),Z3324,(R Z6236 u77 77)⟩,⟨Z958,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3866,Z6572⟩⟩,⟨⟨⟨Z247,Z7601,Z247,Z247⟩,Z1369,(R u57 Z2509 57),Z5418⟩,⟨(R u76 Z574 76),(R Z1654 u128 128),(R u121 Z2953 121),Z5988⟩,⟨Z758,(R u53 Z1885 53),Z3386,Z6308⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u43 Z2206 43),Z4971,Z6713⟩⟩,⟨⟨(R u71 Z320 71),Z1427,Z2613,(R (R Z5508 u63 63) u127 127)⟩,⟨(R u76 Z590 76),(R u65 Z1704 65),(R u57 Z3020 57),Z6060⟩,⟨Z799,(R u7 Z1996 7),Z3471,Z6404⟩,⟨Z1123,Z2282,(R (R Z5060 u20 20) u84 84),Z6886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1206 u56 56),(R u126 Z2377 126),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u1 Z389 1),(R u126 Z1542 126),(R u52 Z2669 52),(R (R Z5686 u63 63) u127 127)⟩,⟨Z663,(R (R Z1815 u67 67) u107 107),(R u126 Z3198 126),Z6176⟩,⟨Z897,(R u57 (R u43 Z2086 43) 57),Z3642,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7491 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),Z2454,Z5220⟩,⟨(R u76 Z477 76),(R (R Z1604 u87 87) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5846 u63 63) u127 127)⟩,⟨(R u7 Z716 7),(R u104 Z1849 104),Z3353,(R Z6252 u77 77)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z2177,(R (R Z4907 u20 20) u84 84),Z6592⟩⟩,⟨⟨⟨Z287,(R Z7738 u28 28),Z287,Z287⟩,Z1375,(R u121 Z2541 121),(R (R Z5430 u63 63) u127 127)⟩,⟨(R u76 Z578 76),Z1659,(R u121 Z2957 121),Z6008⟩,⟨(R Z780 u12 12),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3415,Z6328⟩,⟨Z1082,Z2242,(R (R Z5001 u63 63) u127 127),Z6733⟩⟩,⟨⟨Z334,Z1447,Z2626,(R (R Z5531 u63 63) u127 127)⟩,⟨(R u76 Z594 76),(R u38 Z1724 38),(R u57 Z3033 57),Z6080⟩,⟨Z811,(R u104 (R u71 Z2012 71) 104),Z3503,Z6416⟩,⟨Z1127,(R u76 Z2286 76),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7061 u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u120 Z1224 120),(R u126 Z2390 126),(R (R Z5155 u20 20) u84 84)⟩,⟨(R u65 Z415 65),Z1554,(R u53 Z2731 53),(R (R Z5767 u63 63) u127 127)⟩,⟨Z696,(R u52 Z1821 52),(R u126 Z3209 126),Z6192⟩,⟨(R Z913 u84 84),(R u121 Z2117 121),Z3754,Z6524⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7588 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z5234 u63 63) u127 127)⟩,⟨Z493,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2939 57),(R (R Z5868 u63 63) u127 127)⟩,⟨(R u7 Z725 7),(R u104 Z1857 104),Z3372,(R Z6268 u77 77)⟩,⟨(R u53 Z1032 53),Z2186,Z4927,Z6632⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z7781,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1381,(R u52 Z2576 52),(R (R Z5453 u63 63) u127 127)⟩,⟨(R u76 Z582 76),(R u65 Z1689 65),(R u121 Z2961 121),Z6030⟩,⟨Z787,(R (R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54) u166 166),Z3427,Z6356⟩,⟨Z1105,(R u43 Z2247 43),(R (R Z5035 u63 63) u127 127),Z6849⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1472 u30 30) u61 61) u157 157),Z2652,(R (R Z5571 u63 63) u127 127)⟩,⟨(R u76 Z598 76),Z1746,(R u121 Z3059 121),(R Z6108 u77 77)⟩,⟨(R u65 Z840 65),(R u71 Z2019 71),Z3521,Z6436⟩,⟨(R u7 Z1137 7),Z2295,(R (R Z5096 u20 20) u84 84),Z6894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6923 u77 77),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1146 7),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5119 u20 20) u84 84)⟩,⟨(R u71 Z363 71),(R Z1497 u77 77),(R Z2660 u116 116),(R (R Z5631 u63 63) u127 127)⟩,⟨(R Z621 u5 5),Z1765,(R (R Z3119 u116 116) u128 128),(R Z6132 u28 28)⟩,⟨(R u65 Z851 65),(R u120 (R u104 Z2062 104) 120),Z3548,Z6460⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7097 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2403,(R (R Z5176 u20 20) u84 84)⟩,⟨(R Z436 u77 77),(R Z1578 u63 63),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5822 u63 63) u127 127)⟩,⟨(R Z703 u77 77),(R u52 Z1832 52),Z3320,Z6212⟩,⟨(R (R Z941 u3 3) u20 20),Z2151,Z3823,(R Z6556 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z7594 u28 28),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,Z1358,(R u104 Z2498 104),(R (R Z5291 u63 63) u127 127)⟩,⟨Z531,Z1640,(R u121 Z2950 121),Z5976⟩,⟨(R u71 Z749 71),(R u38 Z1873 38),Z3382,Z6296⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u43 Z2198 43),Z4960,Z6672⟩⟩,⟨⟨(R u7 Z314 7),Z1391,(R Z2610 u116 116),(R (R Z5493 u63 63) u127 127)⟩,⟨(R u76 Z587 76),(R u65 Z1700 65),(R u126 (R u121 Z2996 121) 126),Z6048⟩,⟨(R u76 Z796 76),(R u7 Z1992 7),Z3446,Z6380⟩,⟨Z1118,Z2259,(R (R Z5050 u63 63) u127 127),Z6865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6939,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,(R Z2345 u77 77),(R (R Z5128 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z369 71) 104),(R u126 Z1535 126),(R Z2664 u116 116),Z5665⟩,⟨Z653,Z1797,(R u126 (R u121 Z3156 121) 126),Z6160⟩,⟨Z859,(R u120 (R u104 Z2075 104) 120),Z3613,Z6480⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7303 u77 77),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1276 121),(R Z2451 u127 127),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u76 Z467 76),Z1591,(R u53 Z2837 53),Z5838⟩,⟨(R u7 Z710 7),(R u104 Z1845 104),Z3326,(R Z6240 u77 77)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2164,Z3868,Z6576⟩⟩,⟨⟨⟨(R u38 Z262 38),Z7656,(R u38 Z262 38),(R u38 Z262 38)⟩,Z1370,(R u57 (R u53 Z2512 53) 57),Z5423⟩,⟨(R u76 Z575 76),(R Z1655 u128 128),(R u121 Z2954 121),(R Z5992 u28 28)⟩,⟨Z762,Z1908,Z3388,(R Z6312 u28 28)⟩,⟨Z1076,(R u43 Z2207 43),(R (R Z4978 u63 63) u127 127),(R Z6715 u77 77)⟩⟩,⟨⟨(R u71 Z322 71),(R u76 Z1430 76),(R u52 Z2619 52),Z5509⟩,⟨(R u76 Z591 76),Z1706,(R u57 (R u43 Z3021 43) 57),(R Z6064 u28 28)⟩,⟨Z800,(R u7 Z1997 7),Z3472,Z6408⟩,⟨Z1124,(R u76 Z2283 76),(R (R Z5063 u20 20) u84 84),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6961 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1207 u20 20) u56 56),(R u126 Z2380 126),(R (R Z5149 u20 20) u84 84)⟩,⟨(R u1 Z392 1),(R u126 Z1546 126),(R u52 Z2674 52),Z5691⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z1816 u67 67) u107 107),(R u126 Z3199 126),Z6180⟩,⟨Z909,(R u57 Z2089 57),Z3645,Z6500⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7522 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1282 u90 90),Z2461,(R (R Z5221 u63 63) u127 127)⟩,⟨(R u76 Z479 76),(R (R Z1605 u87 87) u127 127),(R u120 (R u104 Z2914 104) 120),(R (R Z5852 u63 63) u127 127)⟩,⟨(R u7 Z719 7),(R u104 Z1851 104),Z3355,(R (R Z6256 u28 28) u77 77)⟩,⟨(R (R Z969 u67 67) u87 87),Z2180,(R (R Z4915 u20 20) u84 84),Z6600⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7740 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1376,(R u121 Z2542 121),Z5431⟩,⟨(R u76 Z579 76),(R u1 Z1663 1),(R u121 Z2958 121),Z6016⟩,⟨Z782,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3422,Z6340⟩,⟨Z1088,(R u43 Z2243 43),(R (R Z5020 u63 63) u127 127),(R Z6764 u77 77)⟩⟩,⟨⟨(R u7 Z335 7),Z1459,Z2631,(R (R Z5550 u63 63) u127 127)⟩,⟨(R u76 Z595 76),(R u38 Z1729 38),(R u57 (R u43 Z3034 43) 57),Z6092⟩,⟨(R u1 Z814 1),(R u104 (R u71 Z2013 71) 104),Z3505,Z6420⟩,⟨Z1128,(R u76 Z2287 76),(R (R Z5088 u20 20) u84 84),(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7064 u77 77),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u120 Z1228 120),(R u126 Z2393 126),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R u65 Z421 65),Z1555,(R u53 Z2732 53),Z5772⟩,⟨(R Z699 u77 77),Z1822,(R (R u126 Z3210 126) u128 128),(R Z6196 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2119 121),Z3756,Z6532⟩⟩,⟨⟨⟨Z141,(R Z7589 u28 28),Z141,Z141⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u104 Z2482 104),Z5270⟩,⟨(R (R Z514 u3 3) u12 12),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2940 57),Z5956⟩,⟨(R u71 Z736 71),Z1859,Z3373,(R Z6272 u77 77)⟩,⟨(R u53 Z1038 53),Z2187,Z4929,Z6644⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7783,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1384,(R (R (R Z2585 u54 54) u58 58) u178 178),Z5466⟩,⟨(R u76 Z583 76),(R u65 Z1692 65),(R u121 Z2962 121),Z6032⟩,⟨Z788,(R (R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54) u166 166),Z3428,Z6360⟩,⟨Z1107,(R u43 Z2248 43),Z5036,Z6852⟩⟩,⟨⟨(R u7 Z340 7),Z1475,Z2656,Z5572⟩,⟨Z605,Z1752,(R (R Z3069 u107 107) u127 127),Z6112⟩,⟨(R u65 Z843 65),(R u71 Z2021 71),Z3522,Z6440⟩,⟨(R u7 Z1139 7),Z2306,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z6895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21138 ok21138)
