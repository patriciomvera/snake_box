import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144024265575612488) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1026920777310191670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978771065200842) (lf 1130494776941264932) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 1116987273641295912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1144019866924826688) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 1130525565012131902) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 111062083518506) (lf 3359035) (lf 3359035))) (node (node (lf 14295408773) (lf 139649520484396) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559963) (lf 1117015860944044118) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007335) (lf 114358336749576) (lf 15504007335) (lf 15504007335)) (lf 3539315)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (node (lf 11880144581317376901187) (lf 1130525561388253192) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1859763) (lf 104463537258516) (lf 1859763) (lf 1859763)) (lf 94567328858156))) (node (node (node (lf 1597587) (lf 123154631229530) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 7379562422871689527354) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 134702523793446) (lf 5704933443) (lf 5704933443)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449))) (node (node (lf 1433739) (lf 864791188308672552) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 9150539933640156676168) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 140202833862863) (lf 1103496271471706186) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490121) (lf 909831590682116158) (lf 3490121) (lf 3490121))) (node (node (lf 1515671) (lf 94565114265644) (lf 1515671) (lf 1515671)) (node (lf 35738356244535) (lf 1117018059967332442) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545429098538) (lf 828747003226963980) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506557)) (node (node (lf 12953313437) (lf 17046683734) (lf 12953313437) (lf 12953313437)) (node (lf 125908377182341) (lf 1103496267310956556) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523800631) (lf 7453232285785140805654) (lf 8523800631) (lf 8523800631)) (lf 1138778))) (node (node (node (lf 13221601413) (lf 1116978477548240924) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 8486457139288823463994) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 16845717546) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 7453277330577507614758) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 1026930672914726952) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 1008916274808094792) (lf 12550824083) (lf 12550824083)) (node (lf 15101321433) (lf 82472499068936) (lf 15101321433) (lf 15101321433)) (node (lf 3490139) (lf 1071967774337515594) (lf 3490139) (lf 3490139))) (node (node (lf 32437673631771) (lf 126456051843126) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200686117039) (lf 1117018059967381604) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114718415) (lf 7453277316283856453644) (lf 17114718415) (lf 17114718415)) (lf 954848892238331932)) (node (node (lf 2617548835) (lf 15435907174) (lf 2617548835) (lf 2617548835)) (node (lf 13490495625) (lf 1103492969312894996) (lf 13490495625) (lf 13490495625)) (node (lf 16712130745) (lf 114359276273686) (lf 16712130745) (lf 16712130745)) (lf 100064618528822))) (node (node (node (lf 900799099506311300) (lf 9150485866255372320796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 1144016568390074426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769429) (lf 138001461477438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457321) (lf 7674755353052736733222) (lf 3457321) (lf 3457321))) (node (node (lf 10134659219) (lf 1117015860944044072) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117009263874195540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603345245797105732) (lf 7453250292487068925960) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424615) (lf 8191291225207982391364) (lf 3424615) (lf 3424615))) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 1130493675550572552) (lf 175926223028272) (lf 175926223028272)) (node (lf 811091) (lf 8781559983183671934988) (lf 811091) (lf 811091)) (lf 9060401192)) (node (node (lf 55528357437477) (lf 7822284278442500816950) (lf 55528357437477) (lf 55528357437477)) (node (lf 182524299526212) (lf 1130525562327777302) (lf 182524299526212) (lf 182524299526212)) (node (lf 2089087) (lf 999900282681540634) (lf 2089087) (lf 2089087)) (lf 900825487919087680)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1008906378532306998) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223433) (lf 134702523777060) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 7231916400593078714404) (lf 3252619) (lf 3252619))) (node (node (lf 774704907278172292) (lf 12885426216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 8486529200181396406336) (lf 16040468655) (lf 16040468655)) (node (lf 15101305045) (lf 1103492972534120516) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 12349472816) (lf 3244351) (lf 3244351))) (node (node (lf 10256632915856606773254) (lf 9371765739143089799212) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150620029082) (lf 1144039658134208598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023753) (lf 7674755336560062316552) (lf 15504023753) (lf 15504023753)) (lf 3424633)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1103466580496564236) (lf 14161633475) (lf 14161633475)) (node (lf 958565) (lf 114359142055956) (lf 958565) (lf 958565)) (lf 1116987274916986924))) (node (node (node (lf 1409359877) (lf 139647037456474) (lf 1409359877) (lf 1409359877)) (node (lf 96218878664867) (lf 8412580091001303466042) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916691) (lf 16845684774) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 122056797306916) (lf 3244301) (lf 3244301))) (node (node (lf 1695879) (lf 1144014369366392872) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1026930672914841672) (lf 11879702701) (lf 11879702701)) (node (lf 139653010940062) (lf 1130525566220091472) (lf 139653010940062) (lf 139653010940062)) (node (lf 3375445) (lf 13154844740) (lf 3375445) (lf 3375445))) (node (node (lf 14564139159) (lf 8486529189186280128556) (lf 14564139159) (lf 14564139159)) (node (lf 34638576148511) (lf 136347495776346) (lf 34638576148511) (lf 34638576148511)) (node (lf 1941677) (lf 90169349013516) (lf 1941677) (lf 1941677)) (lf 3408255)) (node (node (lf 15101075615) (lf 868442) (lf 15101075615) (lf 15101075615)) (node (lf 8412670170696942895236) (lf 1130534357749841932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114800375) (lf 96767089967126) (lf 17114800375) (lf 17114800375)) (lf 15436144742))) (node (node (node (lf 7231862348606289805445) (lf 105563585773596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 102261695627322) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 1130525563669954602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 12349390886) (lf 3195163) (lf 3195163))) (node (node (lf 1187977) (lf 116554004594728) (lf 1187977) (lf 1187977)) (node (lf 65425170161687) (lf 1026930673317609544) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101272273) (lf 6272631650169745866760) (lf 15101272273) (lf 15101272273)) (node (lf 3440993) (lf 111063425695806) (lf 3440993) (lf 3440993))) (node (node (lf 50031738740763) (lf 105565599039546) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866551) (lf 9372063008604333998182) (lf 140200551866551) (lf 140200551866551)) (node (lf 1958097) (lf 909828289194442764) (lf 1958097) (lf 1958097)) (lf 1116978478555529244)) (node (node (lf 6644129827) (lf 17046683754) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 1130525562193559572) (lf 1663051) (lf 1663051)) (node (lf 2056379) (lf 828752501724708890) (lf 2056379) (lf 2056379)) (lf 1116992772475125814))) (node (node (node (lf 352267) (lf 85769021243420) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 8486403099391829803072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622493385) (lf 134703731900490) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244331) (lf 8191327237512327004198) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 1144050653250650152) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9150593983432754987092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603345245796859940) (lf 7969786148149640167432) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3441003) (lf 114362765934666) (lf 3441003) (lf 3441003))) (node (node (lf 10537361549) (lf 125357211287616) (lf 10537361549) (lf 10537361549)) (node (lf 21475369008) (lf 1103478674856214536) (lf 21475369008) (lf 21475369008)) (node (lf 2056437) (lf 7453178241490100633620) (lf 2056437) (lf 2056437)) (lf 125353386082344)) (node (node (lf 94569074278532) (lf 8412580088802280210486) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1130496975293464602) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 107762474844186) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144019867529101376)))) (node (node (node (node (lf 1597573) (lf 123154362794070) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 9150593966940080570422) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101206735) (lf 16845668388) (lf 15101206735) (lf 15101206735)) (node (lf 3449251) (lf 855785095276511268) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 737320) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1144019866924957760) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 13959602256) (lf 1826911) (lf 1826911)) (node (lf 3375425) (lf 7453340386469849055280) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546408279781031942) (lf 864785693569187884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 1144050653250650198) (lf 12953559227) (lf 12953559227)) (node (lf 1876169) (lf 7969930263337716285448) (lf 1876169) (lf 1876169)) (lf 3539321)) (node (node (lf 1826975) (lf 136353669906516) (lf 1826975) (lf 1826975)) (node (lf 5704818755) (lf 1130496974353940492) (lf 5704818755) (lf 5704818755)) (node (lf 2007253) (lf 8191264177221939052564) (lf 2007253) (lf 2007253)) (lf 12483354682))) (node (node (node (lf 2483200005) (lf 1144037459715145824) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 900822185827434554) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308436063486623812) (lf 1130517866820010022) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244303) (lf 7969930278730879074340) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 1116994970222805032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 1144024264971305032) (lf 12953460881) (lf 12953460881)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 999906881764573252) (lf 3490133) (lf 3490133))) (node (node (lf 12416360585) (lf 102266795671606) (lf 12416360585) (lf 12416360585)) (node (lf 96114251522628260181950494) (lf 1026943867457142880) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61030076833871) (lf 828753600296828940) (lf 61030076833871) (lf 61030076833871)) (lf 3539327)) (node (node (lf 12953297041) (lf 126458870415456) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852101) (lf 1103473178103300116) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114783927) (lf 999900282413105174) (lf 17114783927) (lf 17114783927)) (lf 1138794))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 1026922976333479994) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777753) (lf 16443113520) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 999900283486847014) (lf 3375389) (lf 3375389))) (node (node (lf 1712273) (lf 125351037157416) (lf 1712273) (lf 1712273)) (node (lf 105015777091751) (lf 9371981927318366765128) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 7453223270889304653832) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 7674755366246876266558) (lf 3375461) (lf 3375461))) (node (node (lf 85232590957989897410068490) (lf 12482986042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 138001863581764) (lf 140200551833759) (lf 140200551833759)) (node (lf 1941681) (lf 107761535320076) (lf 1941681) (lf 1941681)) (lf 94567328481320)) (node (node (lf 15235063971) (lf 7822257256844736544822) (lf 15235063971) (lf 15235063971)) (node (lf 113263322349706) (lf 1130500273559961622) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056381) (lf 828755800259641370) (lf 2056381) (lf 2056381)) (lf 102263910252602))) (node (node (node (lf 1400971) (lf 1116978477548781596) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 9371900858127027437632) (lf 3288719399) (lf 3288719399)) (node (lf 14564368585) (lf 134704671424600) (lf 14564368585) (lf 14564368585)) (node (lf 3522861) (lf 855785095679164458) (lf 3522861) (lf 3522861))) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 9150621005030519259220) (lf 16711622839) (lf 16711622839)) (node (lf 15906676901) (lf 936849886690279432) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 122059750096976) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 139650862661696) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575609) (lf 1103489669972656136) (lf 12953575609) (lf 12953575609)) (node (lf 2056439) (lf 7453232284685629177876) (lf 2056439) (lf 2056439)) (lf 136348770959400)) (node (node (lf 125355869642884) (lf 8486403093894271664182) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 16442933274) (lf 7449731147) (lf 7449731147)) (node (lf 140204310388959) (lf 7674755346455666966554) (lf 140204310388959) (lf 140204310388959)) (lf 1008916276754251848)))) (node (node (node (node (lf 1204363) (lf 9329000534) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508196) (lf 9371972910223507357750) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1008921229322158224) (lf 1130534359360454692) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178761) (lf 936849888569327652) (lf 3178761) (lf 3178761))) (node (node (lf 1302673) (lf 868392) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8265096218100487585864) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909938767) (lf 16443490398) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522881) (lf 118759067680816) (lf 3522881) (lf 3522881))) (node (node (lf 1237141) (lf 9150539918246993887276) (lf 1237141) (lf 1237141)) (node (lf 12953559197) (lf 1117015860944044122) (lf 12953559197) (lf 12953559197)) (node (lf 61030076801067) (lf 6272568601973985820684) (lf 61030076801067) (lf 61030076801067)) (lf 3391869)) (node (node (lf 12819095703) (lf 15301640278) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 138001058463756) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121147479) (lf 828752501456273430) (lf 8121147479) (lf 8121147479)) (lf 13422911560))) (node (node (node (lf 11074084997) (lf 139647305891946) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 900822187169611834) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 1130534359494672422) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195157) (lf 7453250308979743342630) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 1144019866924613672) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 1117002666804461640) (lf 12550856883) (lf 12550856883)) (node (lf 193520556818512) (lf 7453115184498247565320) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359067) (lf 14899675230) (lf 3359067) (lf 3359067))) (node (node (lf 1777849) (lf 12214517814) (lf 1777849) (lf 1777849)) (node (lf 140200686117051) (lf 1117015860944126048) (lf 140200686117051) (lf 140200686117051)) (node (lf 13503584176538181550126) (lf 7010528436916257636364) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 774704907143184412)) (node (node (lf 1843393) (lf 126459138850916) (lf 1843393) (lf 1843393)) (node (lf 1477229061658452036) (lf 134702523645972) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1693419988264583256) (lf 7969849206241004863510) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 17046757502))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 1144016568389943354) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348809) (lf 1130517867491098672) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 111061815083046) (lf 3227943) (lf 3227943))) (node (node (lf 1812111379) (lf 126450683035688) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1008922871206690900) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 7453232278088559411208) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 118760409858116) (lf 3506533) (lf 3506533))) (node (node (lf 711654513434574986) (lf 12483117114) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9371810785588751483038) (lf 1130484879457419272) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 958515) (lf 114358605185036) (lf 958515) (lf 958515)) (lf 109960223064104)) (node (node (lf 12013887651) (lf 837769593363054646) (lf 12013887651) (lf 12013887651)) (node (lf 5436432453) (lf 16442900502) (lf 5436432453) (lf 5436432453)) (node (lf 1941725) (lf 855785094605422618) (lf 1941725) (lf 1941725)) (lf 102263910383674))) (node (node (node (lf 3020136461) (lf 954857684640038952) (lf 3020136461) (lf 3020136461)) (node (lf 4228243499) (lf 1116998268757917760) (lf 4228243499) (lf 4228243499)) (node (lf 16711885001) (lf 909831586185822270) (lf 16711885001) (lf 16711885001)) (node (lf 3309873) (lf 1071957877793341482) (lf 3309873) (lf 3309873))) (node (node (lf 10182981046450943836164) (lf 125355869110316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 126450683035734) (lf 34638576050203) (lf 34638576050203)) (node (lf 1612353545167495266) (lf 7453340364479616499720) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3391859)) (node (node (lf 121506572181645) (lf 123158724870216) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526449) (lf 1103492968507588616) (lf 12953526449) (lf 12953526449)) (node (lf 2056419) (lf 12349243412) (lf 2056419) (lf 2056419)) (lf 837764098019508268)) (node (node (lf 56628003282983) (lf 8412670160794827784246) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040730831) (lf 1130517866014703642) (lf 16040730831) (lf 16040730831)) (node (lf 1148555360443678910) (lf 828753601907441700) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 109960223342664))))) (node (node (node (node (node (lf 286725) (lf 116557292945492) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1035927976699150390) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712209) (lf 1130496975964553252) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 93469494558756) (lf 3187075) (lf 3187075))) (node (node (lf 702640716170477700) (lf 1144008871808172072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 8412724209487914467392) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275482) (lf 1130534361105285182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 118758665027626) (lf 3391803) (lf 3391803))) (node (node (lf 954848892909928580) (lf 7084369473998944649260) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 1144037459110920278) (lf 105015911276715) (lf 105015911276715)) (node (lf 16040911015) (lf 118756383326216) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 6375596059) (lf 139651399532616) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691)) (lf 1008900883859898412))) (node (node (node (lf 1597603) (lf 9329000538) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 7822284280641524072506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 138001058676774) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 111061680865316) (lf 3326217) (lf 3326217))) (node (node (lf 1695883) (lf 900819985864507432) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 9371900862525073948744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140202833862815) (lf 1130517869235929162) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457357) (lf 972881985465417790) (lf 3457357) (lf 3457357))) (node (node (lf 1777815) (lf 1116987273641672748) (lf 1777815) (lf 1777815)) (node (lf 69823350956091) (lf 1144039658134208602) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630361895557480490) (lf 7453178237092054122508) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539325)) (node (node (lf 15100797085) (lf 15033172058) (lf 15100797085) (lf 15100797085)) (node (lf 1026937276696404162) (lf 1130517865075179532) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986798679) (lf 7969741119849947774998) (lf 7986798679) (lf 7986798679)) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 9371900854828492554298) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9003002018649834406084) (lf 1130514568553513002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 7969786164642314584102) (lf 3277079) (lf 3277079))) (node (node (lf 1187981) (lf 1035937872303685672) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 9150593976835685220424) (lf 1499191) (lf 1499191)) (node (lf 15101321425) (lf 7453160220494521352200) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 972891881070067792) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 12214681654) (lf 50029725442067) (lf 50029725442067)) (node (lf 140200686117023) (lf 1144039658134257764) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114718383) (lf 7969786150348663422988) (lf 17114718383) (lf 17114718383)) (lf 85771235803164)) (node (node (lf 2885984291) (lf 136354877866086) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 1103496267847827476) (lf 14564335817) (lf 14564335817)) (node (lf 16711884985) (lf 118757322850326) (lf 16711884985) (lf 16711884985)) (lf 100064886964278))) (node (node (node (lf 1138699) (lf 1035913683047989276) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 9372062984415078187066) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426865737) (lf 134703329247300) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522857) (lf 7969903258232626429990) (lf 3522857) (lf 3522857))) (node (node (lf 10403094675) (lf 1117018059967332392) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1117009263874228308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603345245797105700) (lf 828759097586614280) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457383) (lf 8781587035567761784900) (lf 3457383) (lf 3457383))) (node (node (lf 15944730714125) (lf 12885606464) (lf 15944730714125) (lf 15944730714125)) (node (lf 21475369022) (lf 1103473177297993736) (lf 21475369022) (lf 21475369022)) (node (lf 811059) (lf 8191327223218675843084) (lf 811059) (lf 811059)) (lf 9060433960)) (node (node (lf 88255274378863047984037892) (lf 864791189785149494) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 182523896823820) (lf 1130534358420930582) (lf 182523896823820) (lf 182523896823820)) (node (lf 69826975227967) (lf 1071957876719599642) (lf 69826975227967) (lf 69826975227967)) (lf 105562176667712)))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 100062672404534) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416017) (lf 138001058660388) (lf 5436416017) (lf 5436416017)) (node (lf 3285391) (lf 96768029491236) (lf 3285391) (lf 3285391))) (node (node (lf 253969) (lf 13422362664) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 9371972915721065496640) (lf 11745452199) (lf 11745452199)) (node (lf 15101304989) (lf 1103496271069052996) (lf 15101304989) (lf 15101304989)) (node (lf 3277119) (lf 909828291610361904) (lf 3277119) (lf 3277119))) (node (node (lf 10256777031044682629126) (lf 7379535393577343860780) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150619963546) (lf 1117019159478976598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2040039) (lf 7969903241739952013320) (lf 2040039) (lf 2040039)) (lf 3449251)) (node (node (lf 1302683) (lf 125358553464916) (lf 1302683) (lf 1302683)) (node (lf 15235375299) (lf 1130488178260787212) (lf 15235375299) (lf 15235375299)) (node (lf 958549) (lf 118757188632596) (lf 958549) (lf 958549)) (lf 1144008872681259052))) (node (node (node (lf 2483101701) (lf 139647305891930) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 864793390150582330) (lf 102816082665643) (lf 102816082665643)) (node (lf 116562394103954) (lf 1103492970520854566) (lf 116562394103954) (lf 116562394103954)) (node (lf 3293453) (lf 130852890460196) (lf 3293453) (lf 3293453))) (node (node (lf 1433759) (lf 864793387331960872) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 1035937872303800392) (lf 12953460911) (lf 12953460911)) (node (lf 1144037465621381278) (lf 1130534362313244752) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391829) (lf 909834889216999492) (lf 3391829) (lf 3391829))) (node (node (lf 1220745) (lf 1116987273641803820) (lf 1220745) (lf 1220745)) (node (lf 69823216705591) (lf 139646433312858) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676909) (lf 7453223273088327909388) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 1286289) (lf 16643981402) (lf 1286289) (lf 1286289)) (node (lf 1026937276495052932) (lf 1103464382010146836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712130791) (lf 7453277321781414592534) (lf 16712130791) (lf 16712130791)) (lf 15435874315))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1116994970223034426) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834291348) (lf 1130534359763107882) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244315) (lf 909828290939273254) (lf 3244315) (lf 3244315))) (node (node (lf 11879456905) (lf 1026937269984591912) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 9150611991234194735176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1013431976714764496) (lf 6493992579054663139336) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490145) (lf 114361960628286) (lf 3490145) (lf 3490145))) (node (node (lf 85231410240267290920763402) (lf 109963645616186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 1144050653250650218) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958065) (lf 936849886958714892) (lf 1958065) (lf 1958065)) (lf 1116978478823964700)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 1130534358286712852) (lf 6107521091) (lf 6107521091)) (node (lf 3113076) (lf 7453223280784909303834) (lf 3113076) (lf 3113076)) (lf 1144014369970962486))) (node (node (node (lf 614411) (lf 9371954881531346681884) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 9150485886046581620800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930389) (lf 138002266783818) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 8781623047872106397734) (lf 3260715) (lf 3260715))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9371954912317672259668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789637) (lf 882806691161735176) (lf 15369789637) (lf 15369789637)) (node (lf 3457387) (lf 118760812511306) (lf 3457387) (lf 3457387))) (node (node (lf 12684861595) (lf 126456722931776) (lf 12684861595) (lf 12684861595)) (node (lf 106115691421881) (lf 1130500272620437512) (lf 106115691421881) (lf 106115691421881)) (node (lf 2007267) (lf 90169885884436) (lf 2007267) (lf 2007267)) (lf 126452897726504)) (node (node (lf 125355869642914) (lf 864791191127326774) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1130500273828397082) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 111061009776666) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 109960223178824)))) (node (node (node (node (lf 1204359) (lf 123154631229526) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9371954895824997842998) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206729) (lf 1130517866685792292) (lf 15101206729) (lf 15101206729)) (node (lf 3514795) (lf 882806693040783396) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590002182) (lf 15033172008) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 9372062987713613070400) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034775) (lf 16443375696) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408193) (lf 107763951239216) (lf 3408193) (lf 3408193))) (node (node (lf 10671546515) (lf 9150485875051465343020) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 1026943867054456922) (lf 12685107373) (lf 12685107373)) (node (lf 2040009) (lf 8191327221019652587528) (lf 2040009) (lf 2040009)) (lf 3187075)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (node (lf 6778560579) (lf 792710508083281932) (lf 6778560579) (lf 6778560579)) (node (lf 2023543) (lf 8781559987581718446100) (lf 2023543) (lf 2023543)) (lf 12483387450))) (node (node (node (lf 4630683653) (lf 1144037459983581280) (lf 4630683653) (lf 4630683653)) (node (lf 837765199746654346) (lf 900822186095870010) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308436063486623764) (lf 1103500667102363686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 1144016568389681192) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1008916274136957000) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359063) (lf 13557497930) (lf 3359063) (lf 3359063))) (node (node (lf 14564139157) (lf 105565330604086) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405495) (lf 9150612004428334268512) (lf 106115691405495) (lf 106115691405495)) (node (lf 69826438324303) (lf 91268860657676) (lf 69826438324303) (lf 69826438324303)) (lf 9060024331)) (node (node (lf 15101075613) (lf 15033253984) (lf 15101075613) (lf 15101075613)) (node (lf 44535120437257) (lf 1130494775867523092) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781943) (lf 1071957876451164182) (lf 16577781943) (lf 16577781943)) (lf 16644104312))) (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 1035930175722438714) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348821) (lf 16845766704) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 14027202705) (lf 7114244136) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1117002666804592712) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913024067) (lf 7969732104954111623176) (lf 6913024067) (lf 6913024067)) (node (lf 3391845) (lf 7969903271426765963326) (lf 3391845) (lf 3391845))) (node (node (lf 102815008792731) (lf 123157785346106) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084410014100092207262) (lf 2056309) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15906513073) (lf 7674728317161321299980) (lf 15906513073) (lf 15906513073)) (lf 1105960)) (node (node (lf 11476983971) (lf 837769592020877366) (lf 11476983971) (lf 11476983971)) (node (lf 13826089098) (lf 134702523662358) (lf 13826089098) (lf 13826089098)) (node (lf 2007277) (lf 7453250302382673575962) (lf 2007277) (lf 2007277)) (lf 1026922978950807610))) (node (node (node (lf 1663115) (lf 1144000075715657756) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 105559156768832) (lf 4228259887) (lf 4228259887)) (node (lf 16711885013) (lf 138003608961118) (lf 16711885013) (lf 16711885013)) (node (lf 3178801) (lf 12349423658) (lf 3178801) (lf 3178801))) (node (node (lf 46731190509587) (lf 11543429164) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 1117009263874359380) (lf 16711688377) (lf 16711688377)) (node (lf 15369543845) (lf 972878683709308936) (lf 15369543845) (lf 15369543845)) (node (lf 3309935) (lf 122060286967896) (lf 3309935) (lf 3309935))) (node (node (lf 10537312397) (lf 116561655005256) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 1130511267736879112) (lf 12953575601) (lf 12953575601)) (node (lf 2023651) (lf 7453250299084138692628) (lf 2023651) (lf 2023651)) (lf 139647037456424)) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 16845586458) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388927) (lf 7969903251635556663322) (lf 140204310388927) (lf 140204310388927)) (lf 1008916277022687304)))) (node (node (node (node (lf 1335435) (lf 136348502523990) (lf 1335435) (lf 1335435)) (node (lf 1333091880732491784) (lf 9150620988537844842550) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 972878685588357156) (lf 3211529) (lf 3211529))) (node (node (lf 1433745) (lf 16643981352) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 8412670170690432434248) (lf 26941055115281) (lf 26941055115281)) (node (lf 69825364451415) (lf 16846143582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 122057602613296) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 1026915279752052780) (lf 10134659209) (lf 10134659209)) (node (lf 12684992669) (lf 1144037459110920282) (lf 12684992669) (lf 12684992669)) (node (lf 61030076604459) (lf 82472767504396) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 14966579351) (lf 15435874390) (lf 14966579351) (lf 14966579351)) (node (lf 6778691653) (lf 1130507969470382092) (lf 6778691653) (lf 6778691653)) (node (lf 8121147447) (lf 90170020102166) (lf 8121147447) (lf 8121147447)) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 1144050653854679160) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 9150485882748046737466) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1130500274902138922) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 7969759143044550311974) (lf 3227925) (lf 3227925))) (node (node (lf 3288473609) (lf 954873077803057192) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1144024264971337800) (lf 12282388643) (lf 12282388643)) (node (lf 193520556769360) (lf 81372987424776) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391835) (lf 936859785516154954) (lf 3391835) (lf 3391835))) (node (node (lf 14564139145) (lf 12214550582) (lf 14564139145) (lf 14564139145)) (node (lf 106115691372719) (lf 1144037459111002208) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114718439) (lf 7453250294686092181516) (lf 17114718439) (lf 17114718439)) (lf 10470121500)) (node (node (lf 15101075601) (lf 15301689444) (lf 15101075601) (lf 15101075601)) (node (lf 14027399365) (lf 1103486372243030036) (lf 14027399365) (lf 14027399365)) (node (lf 206716307161204) (lf 8191210135125922136086) (lf 206716307161204) (lf 206716307161204)) (lf 837769595577647158))) (node (node (node (lf 40134926016521) (lf 7084369465202851627036) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 9371972912422530613306) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 1130525564072607792) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 114360350015526) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 7114276904) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1026937269984608340) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 7969741112153366380552) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 122058944790596) (lf 3539301) (lf 3539301))) (node (node (lf 837756402579759242) (lf 136351925076026) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9371810785588483047582) (lf 1130485978969063432) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 974947) (lf 118756651761676) (lf 974947) (lf 974947)) (lf 109960491499560)) (node (node (lf 15235113123) (lf 9150422830154240180278) (lf 15235113123) (lf 15235113123)) (node (lf 5436432397) (lf 16845553686) (lf 5436432397) (lf 5436432397)) (node (lf 1941693) (lf 12349292570) (lf 1941693) (lf 1941693)) (lf 1116994971229945914))) (node (node (node (lf 80999653353768227677749252) (lf 94564040146984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1144019866924793920) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454554312) (lf 1130514569895690302) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359031) (lf 7453340383171314171946) (lf 3359031) (lf 3359031))) (node (node (lf 10537312403) (lf 126455380754476) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 136347495645270) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400242012121219110) (lf 107761266884616) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424627)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 1130514566271811592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056403) (lf 909828289731313684) (lf 2056403) (lf 2056403)) (lf 900814492802809900)) (node (node (lf 56628540153895) (lf 9150539923744552026166) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972619) (lf 1130525562596212762) (lf 14966972619) (lf 14966972619)) (node (lf 1148555360443547838) (lf 7231871364596804927524) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 109960491778120))))) (node (node (node (node (node (lf 286739) (lf 116557561413716) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1116992771199778870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465225) (lf 1103478676735262756) (lf 5436465225) (lf 5436465225)) (node (lf 3195139) (lf 7969759141945038684196) (lf 3195139) (lf 3195139))) (node (node (lf 774698310208405636) (lf 12214255656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 1008911876761583680) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224209946) (lf 16443277380) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 7674755355251759988778) (lf 3522875) (lf 3522875))) (node (node (lf 1237015) (lf 819749695953223724) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1035953265466703958) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846502) (lf 122054918258696) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 4228112407) (lf 14227783764) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (node (lf 9224480056518695862450) (lf 107762072190996) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035922481624170540))) (node (node (node (lf 7158066364012550996100) (lf 136348502523994) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 864793388808405050) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 1130507971215212582) (lf 6107586627) (lf 6107586627)) (node (lf 3178765) (lf 114360215797796) (lf 3178765) (lf 3178765))) (node (node (lf 1302663) (lf 100061329932328) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 109957203279944) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 139653010940110) (lf 1130525565817438282) (lf 139653010940110) (lf 139653010940110)) (node (lf 3490125) (lf 999903583229689918) (lf 3490125) (lf 3490125))) (node (node (lf 12416376969) (lf 1144008871808548908) (lf 12416376969) (lf 12416376969)) (node (lf 69823350956087) (lf 126450951569498) (lf 69823350956087) (lf 69823350956087)) (node (lf 13355938164155175485482) (lf 828752500785184780) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359103)) (node (node (lf 1581215) (lf 15301640282) (lf 1581215) (lf 1581215)) (node (lf 954873085387358340) (lf 1103500665357533196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7986798647) (lf 828755799991205910) (lf 7986798647) (lf 7986798647)) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 774704903854850076) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 102260621885498) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9003002018649834406036) (lf 1130517867088445482) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 109958276907048) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 9371954905720602493000) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305049) (lf 84671522357256) (lf 15101305049) (lf 15101305049)) (node (lf 3375457) (lf 107764890763326) (lf 3375457) (lf 3375457))) (node (node (lf 50031738724379) (lf 136351656640566) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 9372063007504822370404) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144045712428351662) (lf 882806691430170636) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85771235835932)) (node (node (lf 2886000675) (lf 139653412798566) (lf 2886000675) (lf 2886000675)) (node (lf 14027399305) (lf 1130517865612050452) (lf 14027399305) (lf 14027399305)) (node (lf 1121531563521802424) (lf 122055857782806) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 100064886997046))) (node (node (node (lf 106507) (lf 1116978477548617756) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 900825484362317888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769417) (lf 2007224) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 8191264187117543702566) (lf 3162411) (lf 3162411))) (node (node (lf 10403111059) (lf 136347495776296) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8412724220483030745172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603336999258325028) (lf 96766150443016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 8191327254005001420868) (lf 3359083) (lf 3359083))) (node (node (lf 156132597465100) (lf 12885639232) (lf 156132597465100) (lf 156132597465100)) (node (lf 175926223028272) (lf 1130494775062216712) (lf 175926223028272) (lf 175926223028272)) (node (lf 13651122103079349665842) (lf 82473304375316) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 9328869416)) (node (node (lf 125905692565667) (lf 864791190053584950) (lf 125905692565667) (lf 125905692565667)) (node (lf 182524299477004) (lf 1130493676758532122) (lf 182524299477004) (lf 182524299477004)) (node (lf 69826975096895) (lf 7453340374375221149722) (lf 69826975096895) (lf 69826975096895)) (lf 1008911878707740736)))) (node (node (node (node (lf 1204357) (lf 9060434006) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 1116992771199811638) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396644407632502259728) (lf 1130507971080994852) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3318163) (lf 7453277329477995986980) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 14227767336) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1035933474525855808) (lf 12819226795) (lf 12819226795)) (node (lf 14832803997) (lf 1103500669115629636) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 972878686393663536) (lf 3309887) (lf 3309887))) (node (node (lf 10256777044238822162438) (lf 837764094731173932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224218816401005428890) (lf 1144040757645852758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892553) (lf 8191264170624869285896) (lf 1892553) (lf 1892553)) (lf 3473785)) (node (node (lf 1302679) (lf 126458065109076) (lf 1302679) (lf 1302679)) (node (lf 1017928978064244931) (lf 1130493675819008012) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2040053) (lf 122055723565076) (lf 2040053) (lf 2040053)) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 1035951068658057312) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 9150449853951027707962) (lf 102815948431523) (lf 102815948431523)) (node (lf 1744981) (lf 1130514568285077542) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 7674755351953225105444) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 900822184887795752) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 109958277021768) (lf 12953460909) (lf 12953460909)) (node (lf 1144037465621381278) (lf 1130534362850115672) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424597) (lf 936856486981271620) (lf 3424597) (lf 3424597))) (node (node (lf 1515669) (lf 1144008871808679980) (lf 1515669) (lf 1515669)) (node (lf 96111964126363120197550110) (lf 1144050653250650202) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1957999) (lf 7969732107153134878732) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 1581213) (lf 17046683738) (lf 1581213) (lf 1581213)) (node (lf 1026937276696404100) (lf 1103466581033435156) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16712130743) (lf 12349259798) (lf 16712130743) (lf 16712130743)) (lf 1106026))) (node (node (node (lf 73735) (lf 10469687324) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1144016568389910586) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 138001058758704) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 936849888703545382) (lf 3277083) (lf 3277083))) (node (node (lf 14026940553) (lf 1117009263874179112) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 1035937872572366920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913040483) (lf 828752500516749320) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 118760007204926) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 116560715481146) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 137998105485324) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040730801) (lf 972878683977744396) (lf 16040730801) (lf 16040730801)) (lf 1144000076588236828)) (node (node (lf 11476967587) (lf 7084387493895012302902) (lf 11476967587) (lf 11476967587)) (node (lf 7181393995) (lf 1130488178931875862) (lf 7181393995) (lf 7181393995)) (node (lf 2056429) (lf 828753601236353050) (lf 2056429) (lf 2056429)) (lf 900822189384204346))) (node (node (node (lf 1155211) (lf 8486529180390187106332) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9371846814931498893376) (lf 1433647) (lf 1433647)) (node (lf 15101272277) (lf 134704134553680) (lf 15101272277) (lf 15101272277)) (node (lf 3309867) (lf 7453277332776530870314) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 105564659515436) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 8486529211176512684116) (lf 12953526455) (lf 12953526455)) (node (lf 15369789605) (lf 12349145096) (lf 15369789605) (lf 15369789605)) (node (lf 3162479) (lf 122059347443786) (lf 3162479) (lf 3162479))) (node (node (lf 14832345243) (lf 12885770304) (lf 14832345243) (lf 14832345243)) (node (lf 12953575613) (lf 138001058430984) (lf 12953575613) (lf 12953575613)) (node (lf 2007251) (lf 7453223277486374420500) (lf 2007251) (lf 2007251)) (lf 9060565032)) (node (node (lf 1026915284114751620) (lf 9150449851752004452406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 134702523695130) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 114359544709146) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 109960223211592)))) (node (node (node (node (lf 1335431) (lf 126452897726550) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 8486529194683838267446) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399313) (lf 1103500666968145956) (lf 14027399313) (lf 14027399313)) (node (lf 3547567) (lf 12349374500) (lf 3547567) (lf 3547567))) (node (node (lf 1187979) (lf 15301640232) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 954873077937373256) (lf 16040583343) (lf 16040583343)) (node (lf 69825498701915) (lf 16846028880) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 111062486171696) (lf 3440961) (lf 3440961))) (node (node (lf 12282159251) (lf 954857684774584364) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 1035951066443415642) (lf 12685107357) (lf 12685107357)) (node (lf 136354878750920) (lf 81373255860236) (lf 136354878750920) (lf 136354878750920)) (lf 3219847)) (node (node (lf 12819095707) (lf 737366) (lf 12819095707) (lf 12819095707)) (node (lf 5704851525) (lf 1130500272888872972) (lf 5704851525) (lf 5704851525)) (node (lf 8523817079) (lf 828747003898052630) (lf 8523817079) (lf 8523817079)) (lf 12886007872))) (node (node (node (lf 9463472261) (lf 1144040758250029158) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 8412616119798322495546) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544308434414017740820) (lf 1130525563401519142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293455) (lf 7231889380094826070054) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 900825483422728232) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 1026930672914874440) (lf 1466419) (lf 1466419)) (node (lf 1585320401457315920) (lf 6493884492663606050824) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 13960151120) (lf 3424599) (lf 3424599))) (node (node (lf 1515657) (lf 109963377180726) (lf 1515657) (lf 1515657)) (node (lf 106115691405487) (lf 9150621011627589025888) (lf 106115691405487) (lf 106115691405487)) (node (lf 69826438291535) (lf 7453232280287582666764) (lf 69826438291535) (lf 69826438291535)) (lf 100064618266635)) (node (node (lf 1581201) (lf 136354475212896) (lf 1581201) (lf 1581201)) (node (lf 48933166948361) (lf 1103475377126588436) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144050661371723958) (lf 104463671476246) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 16643981323))) (node (node (node (lf 1237127) (lf 10469851164) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 102261695660090) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603593) (lf 1130514568956166192) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162407) (lf 7453340380972290916390) (lf 3162407) (lf 3162407))) (node (node (lf 1204243) (lf 136347495612456) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 1144024264971468872) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504023779) (lf 828753600028393480) (lf 15504023779) (lf 15504023779)) (node (lf 3424613) (lf 8191327250706466537534) (lf 3424613) (lf 3424613))) (node (node (lf 102815008776339) (lf 125356808634426) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371810785588751548590) (lf 138002266234954) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1712305) (lf 7969876222341210996748) (lf 1712305) (lf 1712305)) (lf 100064618266664)) (node (node (lf 12013854883) (lf 837769592289312822) (lf 12013854883) (lf 12013854883)) (node (lf 13624688778) (lf 138001058545686) (lf 13624688778) (lf 13624688778)) (node (lf 2007261) (lf 7969759136447480545306) (lf 2007261) (lf 2007261)) (lf 1035930178205564986))) (node (node (node (lf 1155085) (lf 11543085096) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1008911876090413120) (lf 7449485359) (lf 7449485359)) (node (lf 15101272265) (lf 138004682702958) (lf 15101272265) (lf 15101272265)) (node (lf 3211569) (lf 909828291207708714) (lf 3211569) (lf 3211569))) (node (node (lf 46731190509573) (lf 11543461932) (lf 46731190509573) (lf 46731190509573)) (node (lf 136352328261814) (lf 9372062998708729348180) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003074083391570215076) (lf 999900281473581064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3482023) (lf 8191327260602071187536) (lf 3482023) (lf 3482023))) (node (node (lf 12684861581) (lf 13422477384) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 16442785800) (lf 12953559225) (lf 12953559225)) (node (lf 2023635) (lf 96766955749396) (lf 2023635) (lf 2023635)) (lf 819749699509993516)) (node (node (lf 56627600613411) (lf 9371846809433940754486) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027448523) (lf 1130514567479771162) (lf 14027448523) (lf 14027448523)) (node (lf 140203773386943) (lf 8781623041275036631066) (lf 140203773386943) (lf 140203773386943)) (lf 1026930675532202056)))) (node (node (node (node (lf 1597579) (lf 136348770959446) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144014369366818870) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1103478676869480486) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 1071957877390688292) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 17046683688) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 8486457146985404858440) (lf 35737416572945) (lf 35737416572945)) (node (lf 69825364451407) (lf 16443621486) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457347) (lf 8191327243009885143088) (lf 3457347) (lf 3457347))) (node (node (lf 12416376981) (lf 1116987273641639980) (lf 12416376981) (lf 12416376981)) (node (lf 864795044787617948) (lf 1035953265466703962) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 58830516477995) (lf 7453160222693544607756) (lf 58830516477995) (lf 58830516477995)) (lf 3441021)) (node (node (lf 14966841503) (lf 868438) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 16442818572) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523800679) (lf 7453223278585886048278) (lf 8523800679) (lf 8523800679)) (lf 1106006))) (node (node (node (lf 10000375941) (lf 774704900767809564) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9371846811632964010042) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 138001058709546) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 109956934729768) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8412724213885960978504) (lf 12282388627) (lf 12282388627)) (node (lf 15101321437) (lf 7453151213295266594824) (lf 15101321437) (lf 15101321437)) (node (lf 3440987) (lf 972888582535184458) (lf 3440987) (lf 3440987))) (node (node (lf 972878684649324680) (lf 123157516910646) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 9372063005305799114848) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911055) (lf 7969759128750899150860) (lf 16040911055) (lf 16040911055)) (lf 819740903416971292)) (node (node (lf 1008911880251736208) (lf 136354743648356) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 114912455598217) (lf 1103489670777962516) (lf 114912455598217) (lf 114912455598217)) (node (lf 1693419988264583256) (lf 107762206408726) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 864791188308672523))) (node (node (node (lf 9740061023700435124228) (lf 9371765730346996776988) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 9371981919621785370682) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 1130534360165761072) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 118758396592166) (lf 3309863) (lf 3309863))) (node (node (lf 3422773267) (lf 136347495645224) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 1035944469373567060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1035953273856082082) (lf 6494019600652427411464) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359079) (lf 7969903274725300846660) (lf 3359079) (lf 3359079))) (node (node (lf 837755303000948874) (lf 139650460008506) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 9371806279240076607646) (lf 1130488177992351752) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 974931) (lf 7674755338759085572108) (lf 974931) (lf 974931)) (lf 116557292929064)) (node (node (lf 8338730055520019054755) (lf 9371783759039157452854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730061) (lf 1130514567211335702) (lf 5033730061) (lf 5033730061)) (node (lf 1810621) (lf 909828290133966874) (lf 1810621) (lf 1810621)) (lf 1116994971498381370))) (node (node (node (lf 95118293082253) (lf 1035922479140667432) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1008911876090445888) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1130517868430622782) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408183) (lf 107763548586026) (lf 3408183) (lf 3408183))) (node (node (lf 14295408787) (lf 11543593004) (lf 14295408787) (lf 14295408787)) (node (lf 1414164371814629418) (lf 1026943867054456918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1612353544697692198) (lf 7674728314962298044424) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3473779)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1130517864806744072) (lf 1597507) (lf 1597507)) (node (lf 2056371) (lf 936849887495585812) (lf 2056371) (lf 2056371)) (lf 954857688331354156)) (node (node (lf 56628540203047) (lf 9371900852629469298742) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (node (lf 1148555359906676926) (lf 91270471270436) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 1117002667811340360))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008922873824018516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1144014369366655030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 1130500274499485732) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 828759099465662500) (lf 3227907) (lf 3227907))) (node (node (lf 774704907479523466) (lf 12482723880) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 9150593972437638709312) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 16845930564) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 855785096081817648) (lf 3211583) (lf 3211583))) (node (node (lf 47832447049751) (lf 9150404810258172526636) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029098) (lf 1117018059967332438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581)) (lf 3408249)) (node (node (lf 6375596055) (lf 14227816532) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 1103464381473275916) (lf 15235326147) (lf 15235326147)) (node (lf 991349) (lf 111060607123476) (lf 991349) (lf 991349)) (lf 94567328989228))) (node (node (node (lf 872488965) (lf 136348770959450) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 864793389076840506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 16443031590) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 118758262374436) (lf 3195149) (lf 3195149))) (node (node (lf 1433735) (lf 1116992771199516712) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 1008916274136924232) (lf 106114751783085) (lf 106114751783085)) (node (lf 123160269275294) (lf 1103500669920936016) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342673) (lf 1071961177267748926) (lf 3342673) (lf 3342673))) (node (node (lf 14563860617) (lf 9150593961442522431532) (lf 14563860617) (lf 14563860617)) (node (lf 34638576148527) (lf 1117019159478976602) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941733) (lf 7231862344203410636812) (lf 1941733) (lf 1941733)) (lf 3383707)) (node (node (lf 1843359) (lf 15435874394) (lf 1843359) (lf 1843359)) (node (lf 1026930679425286276) (lf 1130525561656688652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986667575) (lf 7453250300183650320406) (lf 7986667575) (lf 7986667575)) (lf 15301640203))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 1008908577555529786) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9002984002601856041108) (lf 1103500667370799146) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162395) (lf 882806693175001126) (lf 3162395) (lf 3162395))) (node (node (lf 14026940557) (lf 1117002666804314152) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 8486529204579442917448) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305041) (lf 7453178234893030866952) (lf 15101305041) (lf 15101305041)) (node (lf 3408225) (lf 7453367415764194721854) (lf 3408225) (lf 3408225))) (node (node (lf 32437673615379) (lf 139650191573046) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911309471) (lf 1144040757645885542) (lf 105015911309471) (lf 105015911309471)) (node (lf 1958125) (lf 12349177868) (lf 1958125) (lf 1958125)) (lf 85771235967004)) (node (node (lf 3422904355) (lf 16643981418) (lf 3422904355) (lf 3422904355)) (node (lf 972891882211803272) (lf 1103500665894404116) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2089211) (lf 7674755344256643710998) (lf 2089211) (lf 2089211)) (lf 1008906381149601846))) (node (node (node (lf 221195) (lf 1026906483659063324) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 8265042170506912530496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691900407449987498068) (lf 2056376) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3195179) (lf 7969930279830390702118) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 139646433312808) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 8486511196778003169364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13134604253569890156580) (lf 7453277314084833198088) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391851) (lf 8781650085962545086532) (lf 3391851) (lf 3391851))) (node (node (lf 10537361557) (lf 123158187999296) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 1130496974085505032) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023669) (lf 7453160227091591118868) (lf 2023669) (lf 2023669)) (lf 123154362794024)) (node (node (lf 125905692565637) (lf 8265006136212335362102) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1130494776270176282) (lf 1695823) (lf 1695823)) (node (lf 69826438225983) (lf 7969849208440028119066) (lf 69826438225983) (lf 69826438225983)) (lf 1116998269764829248)))) (node (node (node (node (lf 1335429) (lf 9328869462) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1144014369366687798) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448521) (lf 16443015204) (lf 14027448521) (lf 14027448521)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479))) (node (node (lf 253963) (lf 704552) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 1116998268758081600) (lf 16040452267) (lf 16040452267)) (node (lf 123160135106716) (lf 16845979722) (lf 123160135106716) (lf 123160135106716)) (node (lf 3350935) (lf 999900284157935664) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 837764095804915756) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227823600260169882) (lf 136347495776342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2040037) (lf 8781559980984648679432) (lf 2040037) (lf 2040037)) (lf 3506553)) (node (node (lf 1564831) (lf 14227947604) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 7674755343157132083220) (lf 2007269) (lf 2007269)) (lf 12214951990))) (node (node (node (lf 1409392645) (lf 1117015861950873696) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 7822320309438543102010) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972254741) (lf 1103496269055787046) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 8781559996377811468324) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 102260621656104) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 1117002666804428872) (lf 11879686289) (lf 11879686289)) (node (lf 139652943691934) (lf 1130534363252768862) (lf 139652943691934) (lf 139652943691934)) (node (lf 3473749) (lf 972885284000301124) (lf 3473749) (lf 3473749))) (node (node (lf 1777813) (lf 9372062976718496792620) (lf 1777813) (lf 1777813)) (node (lf 96114251527134608588390430) (lf 8486529217773582450784) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69826438324327) (lf 6272640659568023879692) (lf 69826438324327) (lf 69826438324327)) (lf 3506559)) (node (node (lf 1843357) (lf 125359358771296) (lf 1843357) (lf 1843357)) (node (lf 1646665) (lf 1103472078591655956) (lf 1646665) (lf 1646665)) (node (lf 17114783975) (lf 909828289865531414) (lf 17114783975) (lf 17114783975)) (lf 868363))) (node (node (node (lf 188423) (lf 10469720092) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 1008908577555562554) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856315822162) (lf 1130507971886301232) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3293467) (lf 972878685722574886) (lf 3293467) (lf 3293467))) (node (node (lf 1450129) (lf 1144030862041055272) (lf 1450129) (lf 1450129)) (node (lf 105015777091763) (lf 9150620998433449492552) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 90169080578056) (lf 7181475939) (lf 7181475939)) (node (lf 3539297) (lf 122058542137406) (lf 3539297) (lf 3539297))) (node (node (lf 85232590957989897477251082) (lf 12482953274) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551833775) (lf 137999716098084) (lf 140200551833775) (lf 140200551833775)) (node (lf 1941713) (lf 7453340366678639755276) (lf 1941713) (lf 1941713)) (lf 94560953106439)) (node (node (lf 12013838499) (lf 7379535399074901999670) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1130496975025029142) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056413) (lf 7453232287984164061210) (lf 2056413) (lf 2056413)) (lf 102263641817146))) (node (node (node (lf 1269899) (lf 9371972895929856196636) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 954868681233039424) (lf 3288719403) (lf 3288719403)) (node (lf 136903762026697) (lf 138002669437008) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457325) (lf 7969786166841337839658) (lf 3457325) (lf 3457325))) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9150611997831264501844) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676933) (lf 909828288926007304) (lf 15906676933) (lf 15906676933)) (node (lf 3211631) (lf 118761215164496) (lf 3211631) (lf 3211631))) (node (node (lf 86322065875085) (lf 136352327729216) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1130507969201946632) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007219) (lf 91269397528596) (lf 2007219) (lf 2007219)) (lf 136348502523944)) (node (node (lf 125355399856260) (lf 9371810780636921724982) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 138001058578458) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884026638398) (lf 118757591285786) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 109960491647048)))) (node (node (node (node (lf 1597575) (lf 126453166162006) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1026920777712959542) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206673) (lf 1130525563267301412) (lf 15101206673) (lf 15101206673)) (node (lf 3383707) (lf 909828290805055524) (lf 3383707) (lf 3383707))) (node (node (lf 1187975) (lf 15435874344) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 954873078205808712) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 16443441240) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506497) (lf 114361021104176) (lf 3506497) (lf 3506497))) (node (node (lf 819742003734659206) (lf 8486457131592242069548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 123152416637018) (lf 12953559213) (lf 12953559213)) (node (lf 61030076801099) (lf 7453151215494289850380) (lf 61030076801099) (lf 61030076801099)) (lf 3375485)) (node (node (lf 14966579355) (lf 15033172054) (lf 14966579355) (lf 14966579355)) (node (lf 6778593349) (lf 134702523580428) (lf 6778593349) (lf 6778593349)) (node (lf 8121147495) (lf 7453178242589612261398) (lf 8121147495) (lf 8121147495)) (lf 13422878792))) (node (node (node (lf 10000343173) (lf 136348770959466) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 8486403096093294919738) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307530437) (lf 1103512761730449446) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178773) (lf 93469628776486) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 1116998268757737512) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 109958277054536) (lf 3959873587) (lf 3959873587)) (node (lf 193520556818520) (lf 76974940848136) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178841) (lf 14497022040) (lf 3178841) (lf 3178841))) (node (node (lf 1777801) (lf 116560447045686) (lf 1777801) (lf 1777801)) (node (lf 106115691405471) (lf 9371981940512506298464) (lf 106115691405471) (lf 106115691405471)) (node (lf 13503516619794991923246) (lf 828755799320117260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 102263909990407)) (node (node (lf 1843345) (lf 139653010145376) (lf 1843345) (lf 1843345)) (node (lf 48933703852041) (lf 1130496974890811412) (lf 48933703852041) (lf 48933703852041)) (node (lf 2039929) (lf 7453340372176197894166) (lf 2039929) (lf 2039929)) (lf 16644137080))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1116994970223067194) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882133) (lf 1103496269726875696) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211559) (lf 107763280150566) (lf 3211559) (lf 3211559))) (node (node (lf 1543675923) (lf 139646433148968) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 9372062992111659581512) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 91268592222216) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 114362363281476) (lf 3457381) (lf 3457381))) (node (node (lf 6862900449933387776138) (lf 126456320278586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751548574) (lf 1130480481410842632) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 130857723101360) (lf 111060070252556) (lf 130857723101360) (lf 130857723101360)) (lf 102263909990440)) (node (node (lf 15235080355) (lf 8412553067204515938358) (lf 15235080355) (lf 15235080355)) (node (lf 113263322349706) (lf 1103489670912180246) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007229) (lf 7453277323980437848090) (lf 2007229) (lf 2007229)) (lf 102261695397895))) (node (node (node (lf 24740957921293) (lf 837764092583575592) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 105560230510656) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 16845881406) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 999900283755282474) (lf 3244337) (lf 3244337))) (node (node (lf 1243008891726479364) (lf 123156845821996) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 125351037190230) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 104462731952136) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 8781650092559614853200) (lf 3359091) (lf 3359091))) (node (node (lf 14832345229) (lf 13422510152) (lf 14832345229) (lf 14832345229)) (node (lf 12953559217) (lf 16845438984) (lf 12953559217) (lf 12953559217)) (node (lf 2023603) (lf 7453277320681902964756) (lf 2023603) (lf 2023603)) (lf 837764092583575559)) (node (node (lf 30239724216359) (lf 954863182332723254) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966989007) (lf 1103496268250480666) (lf 14966989007) (lf 14966989007)) (node (lf 1148555360443678942) (lf 6272640672762163413028) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 1035937874518523976)))) (node (node (node (node (lf 1335443) (lf 139647037456470) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 9372062982216054931510) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 837769590141796392) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 954873079279550536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 69825364451359) (lf 16846274670) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408201) (lf 12752191550) (lf 3408201) (lf 3408201))) (node (node (lf 1237129) (lf 1144008871808516140) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 125351439925338) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098570) (lf 6272586616372495335436) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473789)) (node (node (lf 1302685) (lf 16643981398) (lf 1302685) (lf 1302685)) (node (lf 125908377215173) (lf 16845471756) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523800663) (lf 91269531746326) (lf 8523800663) (lf 8523800663)) (lf 1106010))) (node (node (node (lf 11074117765) (lf 10469310492) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 8412670162993851039802) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1130507971483648042) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 96768163708966) (lf 3211543) (lf 3211543))) (node (node (lf 5436219409) (lf 109957203165224) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 8486511190180933402696) (lf 12550824099) (lf 12550824099)) (node (lf 123710025179345) (lf 7674512142180183867400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473755) (lf 999910180299456586) (lf 3473755) (lf 3473755))) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 9371981942711529554020) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911023) (lf 96766418878476) (lf 16040911023) (lf 16040911023)) (lf 900805696709787676)) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 16845537300) (lf 14564270277) (lf 14564270277)) (node (lf 206716307144792) (lf 111060741341206) (lf 206716307144792) (lf 206716307144792)) (lf 900819990092513334))) (node (node (node (lf 9740205138888510980100) (lf 8486403079600620503068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1116994970223198266) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 134702926594110) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424553) (lf 122056931524646) (lf 3424553) (lf 3424553))) (node (node (lf 5570256915) (lf 139646433181736) (lf 5570256915) (lf 5570256915)) (node (lf 135802505322663) (lf 116555346788436) (lf 135802505322663) (lf 135802505322663)) (node (lf 1876069) (lf 93467615510536) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 7969930296323065118788) (lf 3408231) (lf 3408231))) (node (node (lf 837756402512576650) (lf 109964048269376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 1103472077786349576) (lf 1581121) (lf 1581121)) (node (lf 974899) (lf 8191264172823892541452) (lf 974899) (lf 974899)) (lf 116553870016523)) (node (node (lf 1351717) (lf 7379562420672666271798) (lf 1351717) (lf 1351717)) (node (lf 5436383245) (lf 1103500666028621846) (lf 5436383245) (lf 5436383245)) (node (lf 1126034063100707004) (lf 972878684917268506) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 900825487650652224))) (node (node (node (lf 95118293049477) (lf 94565113888808) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 105560230543424) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 1103500668712976446) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522871) (lf 7674728333653995716650) (lf 3522871) (lf 3522871))) (node (node (lf 14295474325) (lf 136350985551916) (lf 14295474325) (lf 14295474325)) (node (lf 1414164371814629402) (lf 123152416637014) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1612353545167495206) (lf 111059801817096) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3506547)) (node (node (lf 2080595991) (lf 13422641224) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1130522262853320712) (lf 5033730115) (lf 5033730115)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795)) (lf 94567328825388)) (node (node (lf 88858040197222780681601030) (lf 1008906378532274230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 1103473179177041956) (lf 16040845519) (lf 16040845519)) (node (lf 9408965512754617893054) (lf 7453232293481722200100) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1117002668079775816))))))
set_option maxRecDepth 524288 in
private def p27822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eec05980bb016e2d9c5c88035205f01b404246759f7606547c980e3176e3f340b082751fc62e44017807b0cea189a816c6670ceb19d41504b8d84762e32815c02900b940a62e485c70afa15c40c78fc705ce0d727d1cfa305413c4e1618fa88def15942e58f130ded185e30b85eca04f161c30b8f84a04b00fc04050238446408632b901f8e2a199a33cc6790cb1404e02890129e9330b45bd901301763d2280ec06d006a0202808c3f52021406e1f88c8ea02f06645cc85c90b8e0d641ae835f05860a9433986030c5a19540498203202d40660288c28a02f05245f35015837e08da809c1c50401404603683d2a017171c2574ff1803e08da7d3c28d046d2e660378fa68a1314247ed8fbb1fe22e6461e4c4d8c8204225cccc4d193e14247f88fdb052217242e3818f06b20d7416e900b1731403e02e80010211403601c8f2aa0172f5402b900b02fe013c05b823d06be09ec034900d201e02c41f382a2a01f17340688556a01b01cc3c3851b18d5402e5f78ff7835a3f3233ac7150ce931366268ff185223f1a284c29100ae3fc40e58ff7031e1422305c60b0125400638186409fdb190433cc7030c61182e30586328a130a440618ff1039600fc0368fed00ae327c2e485c706b20d74058835f05ba3f8c8008239200e08248058c4d04ea0f9c0e580570a122f540278b7701760a8e0498635054618363068678a0172f540bf8beea0133c742ab4bcda0122fec0c38bcca01305fc0c18be08a131424030500780ce01a45f45005817e02ec5be500183963fee01f81e89fe30a440368fed00ae327c2e885cd0b92171c131818f06b20d741af82d105ba030c0588fe31fe2400461e8bd5189a2fbc13d817f00ce0f9c036804f1f4a02ec7fd8b6ca0072fa40bf8bcea00331348008c0a9f4301b40b98fa0a00308ec61e4ff38e2618f27f8c5c7052217241ae82d11fe600d47f84fff806a3ff628680609ff700d40424ff98522015c7fbc2d1040d3fd6378864c9fe717442e6829100da3fb413185c90b8e0d6406181ad01013fc66058fef989a085c5b6487d8b8e21fc441852f10f93fb62e481d3046d3fae161835f1fc1182e305864302113fa613880510b92171c0498fa50c620d7c30483550cb20b0c0ff4fe780da020a7decfbd0ca93f960bf81089fc705a47e645098a1207ba7f0c29f1e8e07fa7efc7130ca93f767e88fdb8ba217342e4826704d601c41468fd69fb309ac7ebc1cd046d3f561fd84ae9fa71c543174fd1831e17242e382871f9f0dcc1ac4fcd8b923f2e037815a9f3f15f42b8805500ae0b9c7cf4fc981320aca7e3c5c90b8e063c1b883589f8b06547c94fc38c861bc432d4fc1821201747dfc63d1f7b1c4c30c46398e2a18e27ddc5c91f6301c47d84f3780e63cda7dcc60d0cb93ede09a8b829f6b1ca4373c71b0dcd3ece32e80930c1a18d27d3c5c91f4d3ec6146823283e33c7465741eb83d6003c0f84faf8b92171c1698fad86e20d527d5c6090c7603da7d4c1c503fd3e9e072815e9f4b0a7c7d1c0930ce61c4c3164fa1807a02027cfc5c90b8e0294053835c9f3b026404d835c9f37072c1034f078b2a17ac78385b89f33004401181e88c23184437084f8877b00ec1de4f978b3a3e562f586178e4a185c38bc7170b953e4e2e48f0980de057a1abc5951e110d561ab80ab06a93e462e485c7052a15147c7c0ad06b119fe29d85f88c2b185433f41d583aa075c2c24da383f6368a7c6c5a908e6163417985c49f173db478146138c261c3a7c4c5970b713e162ca85ec8c1f161c2decf850e32183c38385bc8d931b247c3c6110e1216e27c2c5870b953e0e06881bc9f03100c2ab4f7f8b5a3df62c682f10b893dbe2e584b91ede1c627bdc5ad0b1a0bbc2e24f798d2e0d8a7bbc5a10bd93dd630b869106c53dce348867b8e4e19ea7b8c4b50d563dbe38d86c69edb1c2430886c9096d1bee37d85648d5b1c2c3564f6b8b8e16a42fc46a98d523da639386b89ecf1ae439387049ecb033c1594f638906159435e870b0df53d8622786a90d671c9c3594f5f8b920c2418582bf04613d667ac85849ebb0ac415580b09eb7151c2ef4f59803e008426e4f578632177a7aac28b04613d4e25a87090e161b227a8c58b08aa10742184f4f801a00841d24f4d86123d1403881cd051a08c27a5c33906113d261508f478caa1c4c339430d8b920c4c1864f458b920c327a1c099013a129a7a0c5c71e7f0c5c2ef4f3d8de2190a79dc58909d207462e586d50e161c720e7c1cf03a2161279cc07317023cde1fd83d69e6b0ffc0584f3387ee3cc60c884a69e5f125425c4f2d812e02940de4f2b80a60f140304f298b1a16a42e24f27815606f2792c5c70b922982791c05301960182790c0530782018278fc4c70bbd12a65bd847d17010f46039838307a1129625480ad09490ef602980cd077a018278ec19109863c6e1fb84aa87a30fd41e84f198b960d8438c871b0d253c5e1e684811e2b172c35c8f138e4e1c5a788c28f04653c3e2c385bb09c63c3638386d38e361b4a337c5cb0cde1bd438f4f0b879a121a784c5bb0bd63c1e3828f058e4e1c92076c0ed02b13c0e2c3859b0b793c0621384290049083e0e9828b041d3bfe249842309013bf622c84090771299e77e845b08ba299a77eca6508ca29d277dca79150e11645354ef983f608622dcc5870b71) (q (ReplayFast.packedGroup 6 0xcb283ed0470ced313e1388fc0976709e41378c4e82bb009c0148b8f02ba2eca83dc3d3191d41e61408c4aa0ef02b405585c70c0d3f06026900f0d8619740ff800500063f02807c04d0c421914807507587e6327a33cc679040541ce2e385c9141e0c8c4ea507181260cbc837c63320db1bc4345506b8b8e1724143887ca0d3036c0bf806905f20b1c0a5866120cf40043255065924228aa831c63504424186361866c980f17246038c3b1faf01c47eb468d838a1a34196832f05f2179c2a58bfc8d1b171c344868d0e061b0c32c8635040a024c27b83f3193e0a242a2505fa0be2ff2600c1cd1801417e17c8c4aa0bb07341334fef80da172412682329fbb1a347e2c6c30c9d3ebe01f824f039a07a27cfc62f01253e4e0389002981b40541b44c018b9201c4124823490ef013405a807b00be411c314466181b6042232fc2f90441157e2118493090508662e385c9032a0a1c1ac41f38cc224420adcbf310ee1d3c7e288990abe3e7c0ad883d00de17442be85710b9a17240c58f931fc6004c7ee82e505d607cc8018267052e0de414282090a160864331865f0d361c2c388869512222a3c3848a5e9223161c7d7487782b62fcc037818b1f263f8c00f8fa08cc31984386415b97e620f42af8fef10f601bc44c874f0afa15c42e4818b02b63f8c60581ad035630041758c0d1222182443b8c0698033f441688c07042a30027f7cbf30e9e3fbc0f48fc5907a15f42b8801f03963f14175505b85320da27f7c06f0b9200340c5815e90ef0a14159455f8b8e157c4e4470986460d822afc8990abe161c7d787090e161a5410b81df17e620f4037874f00b2062c7f78f931fc6007c7d0887b20b60da44b6887706f230ea82dcbf300de077c0c58fe31f26007c7d088fc8abf226410b8bf3107a1d3c02c855f1fdd3e862e885cd0b9209ac1348683850608da2afc74f0b8e17244e489c712b23e84177896d06d20c8c34986990e361a6c341873105fe157c2f64fef8afa15c41728fd11fdd400e2e49002a0b31c6c34150578de219aa82ac66d20931b0c3155037818a09541595031817a15545fc502380da031412a9024a02f3f445f550159e721a52801c1d3051608da7e3c285040d29262dd892d8b961c1c38d87188cc31bd433082188e9f250c496874f0b8e0cac4e4492d9f8e1d3c490892d0b8e29245fd81b9094929262e48a5514923c927e3c5c90fb23f1c0c5815a9f8f1d3c49081ad1259184e30986b09f370a147cd474f8b921d3c4ac4a49893629223a7c74f12853ebe2ca85ba9f5b063c7e88fc51fc6007c0068fdb03d11aee38d86ba8e9f3e7c7d08f770e9e1ca27d0c9a9093626723a7c71b0d061d3a7cfc5c713913dd680086688d033dd43404f398e161c225eac63501252e665ea89eb907a2fba355c71b0d5524861af85c913d62484792492d8b922e62488c5c70b92243c4968323122131be0e290231f512e664f58a2a971b01442e48fa903fe40545f44a9186de2fba4f5c5c713d60c841958a9093d7171c50e832313d5248619289d89107167c24b85ec90f701bc2e4887a90fb06541ae487b846a08cc00f80ab1f2521de10e83791fc618245ca823f180d20f60c98b9882bb01bc2e480e302de05723a7c2b706560bfa392c0c31f410a8e39387251f09023e047887482932fa428d8bf4811f0a5c0a48509011e308c108821518162db406482970b9a40342ab4149811e15f42b885c70b920a540c7835d05460b9c0a48c23042a047c5b644a989522d720a4cfbb031e15c42be85c7052a17241ae808f05460b9c5cc900710fa0d641af8f9f110621dc43d87510e9e05242a280b109ee02cc0d881bb202e20f4255849d028a2fea0a4c3e707fa0fe41ff81491f4a02fc6548ca308fa2fe20a4c149093e2fea151c5c9052a171c0c7835d011e3e7c7dd82dd0a06151410483e707f20ffc00f8fc5200e2f342e385c906ba0b741ac835f17aa013c61e8c6f04de02fc151487f87f202c243ec26f04e2306a33ac217180114d6060901c811f0a5c04785352089181e2818544811f023c29ac2951f8d023e09a808e86ff0f5c1fa8556811f14d4047817d04e201447dd85c70b9219d4490887f121e24b410a904b0292127c5b38b5d038a3e4c111801f001a008406a80e30cd207b479c8b590e0613cc5bd860716e60dfc01980068ceb14d4047808b193e3eec7d78fc7014202bc43e900316ce085433a487d83e615e42b8851b171a085443e4b8d82fa2d6c5bd817f07ae2d740108f928a6b327c13880511f763ebc5c68fad2092085409a812d16b62d9c5ac8069038a035c08486430de219ac29a8223206e40c229ac0510c66196c04985350409412664f81f30af215c443ec50510f93eb62e385c905863eb2820c2231fa7024c7e986668ccb1c4c3324b8d8b8e2402304d049171a2e42301c05104ea024c31886090cb218b4301867320813fa6038828d0b9208cc11b8239037e3fa2820c5c90b8e41047d450538cf23ea2828c7030cb1413e0848bcea09b02ec05b8b56a06302ec818851b16f5412e108821516c14126120823d1805411e381861ca057014410a902aa08b142461450438a3630b2820c2c306aa0d7c1524c4d8c12313281fc04f01263fb4088503d826a2d9281dc0bf012540e63938680a06f02ec05b900520222d5a81ac0ad06b940ce03983d2a063) (ReplayFast.packedGroup 6 0x58403c86f7169a2d3c01f808897370a4c30341438c6a2e6c0a143d380e60fec1e94b9b8b8e068c7ea41438c6a2e6c5098c0702850a060d1900a82873e0414081811882050c31a818100ce30a4140804d0126068c2e38fb300e2172411982390c5a1c4c339828118a608541504fef800601727d9c0af095d050e0388067009a024c2e4828318020f2c1198237047206fc647862f0e2a181431687130c4a019c0268c11173e00ac0a14f818c6a3d1e5cd8c9e995b0b1c7e04c83991e0fa42a48c94982f09cc13e8c1e97fb01342e48c291882314c038828f046e08540df82009737171c0d189e694bb171c4f3c3ff095d1bce06d82c7207d18d631a8c9a87970a0c7f7414380f60f2c0a180068c6b32b460b8bfd13ce18d4379850918ed1bce60b8cad17fa279c82486358306019c17c8a5d050a3ecc0398a5d015e0f5c011828504f241d402680931f0218cc31a85e70de21b0c34586f3066214e4161805709ee082a52ecf47016a02f45cd85e71906171c2e48a5d1166016c2868a3c9e8f09e47a34f818b9a3e04039907919553d1e83a804d012618d436186f30c661bc43458057193e179c19882c30a7213dc10649e797fa404483880bb016a02f44f38fd11e8d41c66568c17202241d40c1806720e241da83cc3f507a541de64f8c771852180c6295071a0224122837cc7706b20dbc6334b5580e62d52824cfd118ed404660b8bfd195a060c03382f904f2327c80d9011206302f464a50118bce41d402680930c661bc434590110661406e1fa9032a023179c2e385c90ae215e42828a5d0b8e17248088c2896ab0fd40698b5507ad40460fd88b2995b2ff40398cad015e0f4a7d9c0bb017a3d1e5ca901118b13c962e68556990713dc02b807319060822656cbfd00e6172462082371907008c1ea4c7b85d604841714c3f812618d436186f30a71180e10a8602987b411c3344c25842a309260bcc17193530967a38fa8972b02ec05a8b94982f0b145fec47d191d2e2e000805e96ab005c05847bd8b9201c4147823700460ff41eb42c580e60ff41e941a383160b1405d80b5017a068c5f58b8b17f240442a68b5483470b1405e80bb015a17240c781912066305c61281a317fa32046528caf05f21ef25fec1a3182e02b4819818f0b8e172461e8a5514b230fc2f38bfc987f171c60b85c9187a296416280bb017a30940c68be3195629142268497195a13245274c3d831e068c17c8c768347301c0d14c2598a6153464a4c0b88fa326a601c4c908312e6e5d490111955279e6408c7d173611f44f342c583162fcc162818b03463e4c803817d009a305c0c6818f0322302c60180930c5e1c543248bdb188231dc06d82f902a1305e0568191013e326c23e907a9817301c13c8c76980f3e4c620427b8a3209ea601cc0320ea326a601c54d19360fac64a4bfd8a3631ea13dcc3f04f6320a5f2c50703dd2d560d18f93031605260ad814917f9146613c907885930b0c10342c598a6068c83b8c9f0316068c2848f93113e31dc6038c410a3614641648c03058a2fca164c3f317c90b162e382f90b9229640c581a31f26401c0be804d012618cc378868b06622d540c68bdb058a108c52642c585920b1437b4b55815a027c1e98b54980f2fcc62082f91e4a300e2f38be58322326a5c6c2fb0ded284e80d8c9e93df18b404949e7a02231ea44fcbb304e630fa0d1c18d0345217642e827f0502309242ecc3904fa320a3dec51b14a919567d9820083472f6c2be8571020a30a442e9089063e0b1c17581a30caa1ef44f380b503220b1c44f80db058e09f405680ab013e01342e385c921060be4504820303fe13dc0df81c10a8a08dc6038c0318962e442f39023034227ba504c17d0cba196436187030c8a1a24088832f092e126c4f281a91411279e0be82c704fa068c7e0489f8b9231cc62d837913ca41244e647bd9852217484482c7020a15f42b8831f05d6068c32a827d009a02ec3de89e7032232bc033827d0b92284c62482f9113d284e0be80ad0156027c2e482370466008c11c83d71f4a0fc465249e7809a09f416381a301761ef432a806702fa327c2f383f320e1216e83780928f7b02b405585c70a8a13dc346cf470405195613e818b02fa02ac04f8a13171a195432c87130e0619cc344832f0bce2ff42a58beb01760a920d1c2c704fa062c0be80ad009a085410981a314262fbc5f58be506f2300481887bd0d1a2fa20d1c213042a0b1c0c881a3182e31cc1bc8c5a834702ac2e3908305f2301c605837913ca27bc0a2849510b6068c4f34c0b987a300460550838b92420c4ea4f479e8e0a9242ec85d2113422463b508b8e361be42b25089820a02ac814485d86be30a4082818b0afa15c418f82c705d621745098191182e4222824c06704fa02ac04f804d0b920be40a28c49046e08cc7f781bf04722e9c0ff80b5004e01ec824865ca113171c2e488a9210f0c8c44f4c1780ce09f40be80990156013410a821318b6305c1598c01206e152c11c855518922e9c6578ca9038a0be405a83ed1fa60882842c1c505f208e411050738e0619043304a1383222fea42ec2c710ba062c5f9485da0e6171c8418323028a21740d18a130926281a841c5c70b92277424d89d29503171c2e4907306420c9452c49e58b8e17244f28a810656289a840c04d042600ac02e507f85f2))) (q (q (ReplayFast.packedGroup 6 0x30a45ed8069058e182a37cc3e700b6056c02686f900d2024c31887030c821ef428d8c2d0cf22f723dec04d17c619e461c46f987ce02bc051804d0c0e306c5e7806b058e024c7f6904e8de7016c5f94679858e0422339cfe3175118d6037815f0026033c058414380b6068c2e48bf302863102303c05b034617245fa8c4302873fc40af40dd830a06245f0883d17f5016e06e80bb18a63f4402d40df82420baa02dc0dd0176314c0a180dd017602d405e805b0aaa172462c8c7d19562d3417c907914aa32a428d8ca307f641ea02dc0dd0176016c2a68c5280b7037405e80b5017602cc0a181a30b92316463e8ba3169a0a2417c806d0f9e02c41ff905f115e03740a185cf0b92016c5198a4508ea132a06ec0df20de152406e451d847a243206ec0dd1929139654089e483e3171c0f8414f8f7a320a06fca4f0286422406f814f193e142427285790ae2171c46f88db0a5e141446c414f81ba053c2a48c3120e229820a7d089029e09bc0d185c701be172411ac29506ba0b0c1ac835f009a30920a7c0df052a422406e85490346171c2e4835d05860d641af804d188a01c48018fbb046e30c411c81bf042a09c47f040dfa1120374527814300ce013428e80df1f26227c049862f0e2a192433382350c0e31dc7c0889f0a3a019c2e482f914aa1f440a8814f1e4a001406c8161044208e411e823b206618d432ac51b191d18d65e58ba91832010c31a4607980e037a11ac0dd0a3a019c0269089149e037c7c9889f012618bc38a86670c92171c14986070caa08d463e465581ba050c03385c905f21f440a8814f000a03640b08221047208f411d8549178a2e8c6098a6100860274040460785263e4c2e38c45046b0fe430340df81ba14748448067009a037c42e80930c5a18bc38987150c32192411a8c770286037410e8f810b920be452a90330caa410c61c465581ba1474033814305f20544000804d042a017211acc771852037428e8067009a037c42e80930c5a1c4c33990890286171c10a8c41046a327c46f85c90a5e295419182a4846b01c4049862d0e2619cc2e486790caa0b0c0df8a81046a08e414f4635818e020228ec1811faa320206fc0df0a92422406e81430b9230c428e8c7c81bf152484480dd0b9230c46228c7d04fa01c41478237046606040df823901bd037606e83ed1e8e41222f2c2f9058e275228ec215210503762018a4f0b9a03742ab44e5842a411206fc067009a024c31887030cb2050c10a8fa503fe0b0c54040dd8346171c2e480dd052a0d7406f82d118cd037e5278c5301be18d41388c2881bf068c2e385c9052a0d741618067009a0ffc6148c9b042a09c40c18fe90126414c62040dd949e050c033804d0b8e172484480dd1f26298444f83ff07fa32045a98c8f193631dc620809305f218bc52a8a590e2a14742f28c8681bb42240d185c7211a300463b90890a5a293c0a18067009a171c2e48273012618b431787130e2a1864324866717fa0be452a8a59171605441d9800501be0374110823b0de6294c268859d09f21b7436f87270e361b4437c84e50aca29445a784f316a11bce3798c2897fb293c033804d211209cc04986310e0619648468c410b8e0a3c2a284f717f942360a18067009a172405180af07fe32046148c7704fa0854049862d0c621c4c38186730cb23e8c1528239150208cc1618fa9188142265278c529717050c033804d171542160b08082a1070be4457507ba066328a7c0cf81188241dc63b8c9b20f3171c2e482f90bce296283bcc9f20e30fe464a505f87fe0fe46544c01895e3202527cfd1149e30040d185c7095e326a600c54b18ee293c60082851f26015c0a1813f0346171c2e480cf01621f4441585e720bd293e7e89070948b171c2e48a59149e125c522507198ee30047c9854b0286172464f907118820be452a851b19360fec64750719f26171c2e485e714b20be46204c878c92321c0a84c818302060c6404c019fa2300233cc6790125304613b8fa898033044600855518f941be1f39033142530066008c111f020a02600c54b1801321e06f80dd0ded304663b8c1107da152c64f4c119822068c2e384af18220ffc42e8c2900ce060402680930c5e1c5433383fb190e323a608cc1118ed41261f58c9a982330440a181a30a9641225c5cb8b02a141262e385c91936327c2f38a5910520be462082830b9201c4119903f855e02c2608cc1118ed404602383a6982301348088c018286171c2e48c9b1852327c2f38a5905f231046008c110426237a808c18107ce019c1fe8c8f185209f4049862f0e2a199c643c27d013a028c03383d907b6321c5cf83cb008231048428084a017171c78e468d81263fb40854635834601342e385c9052a0d641ae854506be0b0c27b8c531852085434641438c6a171c0d18143095d3f562e38f1d18f93ece03983d6828718d42e683f707fe155c0d185c7015e172483786350b8e050c05e8f1d19293e061fb8c949737015c14280b0969b2e8c1e58c44838f192433381c6828718d42e381a31faa18d40d185c702860f9c2574143828609e40c08067009a024c31787150c92199c7c081c7191d29862e38b9a8de7013427b8655042a314a2f1c18100ce1bca0e4c3ff193d071e17c82790302019c2e385c908fe146c11387d9044a298400281c30392071c11c85e30296) (ReplayFast.packedGroup 6 0x8e480e872502c22f2406c814a87af0dfc62441a38ba217342e4826703460be41e583db18b232a411e847d12190f2e5d3837f88fa0b7609a82c98ba215f42b882e306f61392140cc170302019c02d8b6516fa2d9c5b58051017e0fa417c81c5012618bc38a86490cce088411c823d04762d5c5b0806d007e1c940618b59010203640b0814a82b7056c5f9424f80b607c210cc51b20c9081602890688393016c2e38b6516b62e0c2548b81058e0862088c2c701b609f402885c70b920be40e289d513ba081424d81110cb9068e62283db1721056e63b8555191e056c0c881c90346093c62041c9831a056e2e4815b00e20a0c11b80150392034c1278c8e84db108c78b424f879632541ed8b9e839317240ad8071050608dc00a854b0292032c0e480b081a7034c1fb80b0846b2dec02d8b7d07b62d5a088c6c30c8a04420adc05b02b607c65b7813518c1056e6478c410a962fcc2be857102b60bac17c85c9046a07c44ea42358b9208d461c851b1242308c1bc8a2a846b0b1c5ed41f18b9207c20d1c2f90afa15c41758c0b034508662f38a0e834713940dc81a283e30f344ec41a38b9227545228c35058e2f820aec57d0ae20bac02d85c916ca2d6c5b784a90bc9056e08f814980b62dda06ec3cd09c9023e23e8c7280b703747e8815d01ba016c0d18f9302920b247f18fdb02b6023c7d6860882b7016c06e82c90a12068c0a4806f0522015c7e685c90b8e0d641ae81b101620ffc16e821917a2061c62d414981ba016c0d185c70b920a441ae82dd1f2608645e681430291016e06e81a30b92016c03986f3107a057c01083d7015e40a202dc0dd0346172411a806f02be007c7d385c9046a01bc0d1815f001a007c0f880dd00b6056c1bf87cf1fc63f6c04781e90c1108d60f882190116024406e805b034601342e385c917ce2fac10a823500e23eec146823704720d641ae81bf1fd508d602d82190116024406e81a30b8e17240a4823517d1086606e8219049e0b241628508849f086403981a30b921bcc0af802107ae02bc140421981ba08641368fd10f79086606e82190346171c2e4829106b23e4c1278ff701ba016c5f4826f202d093e06e82190346171c2e4829106b2015c026824f00de3f340af80d5036202c41f38519012601a403586068a3303740d185c70b920a441ae82c3009a18c43818641021203740d185c70b920a441ae82d100b62e62164cfd101b9093e06e82190346171c2e4829106ba0b4402d8bee843303742be8571049e09b441e87bd043241ac1b782e684db02ec06e805b202d093e06e824f04da0b2441e90288593172406e81a30b8e09b41ac805b17ce09c45488bea849f03740d185c9049e01bc0af801f1f4e0b240f8805b02b6013402c85c70b92146464f87cf07e230a4298853318820854459821f1e911466127837f81ba20f414a90288593093c06e8281051a0b24034806b18850b2602d815b03e203741278281051a0a543e78c9f009a024c31687130c32146428d860318590a0641e902901b9093e0f8805b17d62fd45f3824f07de0fa45fd900b17f1093e10a805b17ea01ac06e81a3009a171c2e480931fd218c40a48be90e060a5432c8f1306b907c606e805b034615f42b885c70b920a1c1ac835d06de27ac17340dd81ba31da0a1c3ff14c103760a180dd02bb0b14039805b034617342e48bf302be00841bf40dd991e03740ae805b02b63e4c64f851b18810576379883d02ba06145ed415d8286037442e86f30f7a20f40ae87d118a5057606e885d02861bcc037883d0f7a17240d1815f003e0354164828102ba0fbc1f883e903e232aa0aec87b047201ac2e4806f0346057c06a8fcd02c21ef441e804d012618b431887130e06189430c86410c6a19540ae807b171e017412786748cab01ac37c4635809a2f4433c8c1e8503195414086348f9f315461d851b18b91be611c8215009a3e8a164c5c9015e08dc37c40dd859229840a182c90de620f43de8c1718a630a406e87cf17b51f466168bdd0f9f085465640dd80b6068c2e384af01b91ef60d18fe3172914662e4806f0346057c0718c3b176e40ac60d42c98286016c0d1804d0b92028c05480af07ce0fe41ff903101ba1bcc41e815f003e035407182370a32314c6478bdb177e01ac049862d0c621c4c38186190c8240ac08482c9185119ce28182088a332ecc44f8c3a828731dc2a581a3028619cc7c982850a3240cc0a446738286016c0d185c90ce601cc1eb8bf30042057a339c54b10ba050c0d1857d0ae2171c379883d0a320bac25782830b9220f402d815b0b8e037431a86551882326c6168bdd0bce0b1c4ee821f0552242232ac5c900de068c0af80d5107a016c0ad804d00d60fc428d8c1b179e0b1c08486430de218cc04980b51fc62e4231ac05b01ba172403781a302be035441e804d189632bc3de806920ea190c3788633012602d433945198b9218d20a4c05b029107262aa84008287016c0a180af0146056c0d185c920ee2fcc0af801f046e310428d8c8f16aa32520a1c3e70152028c2a5805b034601342e480bd028603740e48f930a321bcc41e815f003e03546208bdb00d2024c7e38631058631320e4c05b028603742a5885d0f9d050e05780a300b6056c0e483fb0caa050a3e7c0bd07ce02bc05181a3009a1724379883d02be007c06a82371882)) (q (ReplayFast.packedGroup 6 0x4b46b8437f858e0dfc6cb427b88160f5c205827b00ce06042988e411c7233646d08d3504e60be4026823d044a41cc33445319d2a09f4028818100ce14c417c81c5044e19a433387030e2a196431786871f5241fc1988215053a17842b8ccc3012612741f385699a1a14de0c884ae8a6309f40c085099b4e338410a85088a3b1264049449d84fa127424d85e2881739547488de51cf633e46a7827100ce071410a80bb047a40b4111427b881609ec1ebcdcf198e375c6918dd300a209f410a8065047a31ba13dc40b00ce06041eb818100ce09f413d8e6d1b560be40e280db02a213961e5822684f709f40c0827b06be13940c0806719c2330c17c907f01b63f740a8427b84fa060413d851d09cb085405d8fc109c914766708cb905f208f44e6890306260c2a13dc27d03020f3c27280db04f63384284c0bb1f8109ee13e80510302019c17c827a89cb09f402880671b4e347417c8fa9047a408411243cf84fa060403382150532338466182f901b60f3a205c40b1b9e0b1c6cb440b80ce06041bf83d79c8238e46d08d3504e60be406d823d079f054411283cba0ae19321bfc06704fa0b1c6d58cc31b4e347410a80bb05f2071411e902d044d09ee7d481511f8a1972127c5dd06f508d632c87030d110866745821519dd071e50581679c960b1c6d7415f9fa2023a06ec7130c8d023e0b38c6b011e057c0b3813f0afa15c441e82e50e9e17441bd80dd18c1059e0af808f00b604d45bd8b6f00d6062c7e6816702c23f8c41e805b0b8e2dac5ad904d16ae2d64139804f030a00bc0e3807b0c4e1c54317850901262df41f78f1d1701071e02d8239047a21ec5b3415f838e0a1402b808f00de016c2e4818b1fc6033c0af801f001a08242aa8ffd046907c601083aa8393172434141c7811e20f42be857105d6016c0f8818b1f9a06b409f874f01ba323a0d1c05b16d9050e28982f4811f093c0478c610432023e1bf808f0afa15c40a181a3026a047c17281c7039231d20e3c29300ae15f42b882e50a0608320d1c143038e14720a1c37f05f2071c0478f9300b617442e685c916d6068c13d8143115e289c14c890d04c60b260e582c88287016c0a184a884f7023c164800f04f5068e02d85c70b9a2e0c80481a284f73e4c13d80c300da016c5b580570ba217342e482930592072c5b082630476020448681a11e6a12a2164c29300ae19ca13dc05b16d62dec2e885cd0b92099c5ab823d07ae243a0e3c08f1f2615f42b8854b04f60dfc0e3811f026a0b9463a82c90393072463542c9811e152c7c9827b06fe071c2e883cf0b9a0b241348035019e01b40d680828593033c14280570afa15c415984e506f2003c1e58fc6838f0be40c08f93200e016c2e385c916f62e0c0d1851b1e3a29540e387150c5e1bbc164805b16fa02e45ab85c91706146c3ec83f1019e0a1402b85cf0ad215ec29b84f70412003c011840b07b2020c51c8b7302e614441df844507550f3e09a83ce89cb0de4067828500ae15f42b8811f05ca3ff4106447f831a02c21e7c0570afa15c47cd83cb823e0b921bfcc07011d0cbe0e581ee85bb045407742c98b92284c04987d70a36327a140cfd3044d023e047824f97de016c09a8b5c844301c4788408f811e093a10cc05b026a2dba0adc28f0a89037e029803900c1023e047815b0b9a171c80480de8393172417c821882bb11fc37b40df81be016c16e40df82ba056c02d80df0c122e0206fc57d0ae211f416480df09c9068e02d8b67095241e45c0415d82b6016c2e8837b02ba04d45bd415d82b617441bd808f00b6068c81e815d04420d7c02881c9026a016c2548b810bce171c46f8faf209507261f88221182e0604033813500b62e0482685e7012618cc378868b065e0b0c09081c88443016c09a8b6a8347056c2e8837b00b6068c2988b648347023c0ae815b0b9231040a482f90a3608843128a5482bb016c7db414f80e217442e685c91fb208ca088c3f70aad023e02d8111011e0b72088c5cd0ba2056c0888071051e17241198237039a09ac06181bf002a305c2be85710b8e02b40c6854505d613dc0ae8fff0322063402d8b6509522e048258b5b00a22a0410080db058e2822047c5cd0ba2056c0888071051e17241198237039a09ac0618015182e0604033814f01620fe41ff901906fe068c09a808f0591068e2e4828f00e208dc0e682330472016c5b2900520963e8a0aec015001e016c7fe8b6a822306042be85710b8e0a0405580ad0a8a13dc0ae8c2d188606340c882eb17ba0444652415d8b8e0a0405680ab0a8a0264052818d0322068c1e58fff02b90f2e04c80a500b63ffc5b341a382b617941e5815d0c0e068a140c05b05020b765bd813518d50a060ad82810c060f3c16e86258b8e3c7423e8609826a31ca28ec5d1026a0dea1e7c5c71e3a056c02d815d0952048416443cb85f2056c60b818100ce17442e685c904ce14741e5823d016e24343bb890f08fa0f3c61a8093038a418a28ec05b0b9212a428e8b568c0f171c78e837f80b62dac1bf8c5a8c07171c78e85e5989211f4164805b026a2d9a299c6330125146609282ea8503056c1408519026a308a298c37f186914660ad828114ba0882284c3e920750f5e1e6890c8443014460b818103460f5c17c81c506fe32a41f480c900ce316c05f80930c5e1c5432486670442) (ReplayFast.packedGroup 6 0x8540e2865905320a7408f8cb9043214741e7c12d0c390cc609281c504e208940478093058605941988de51a46365c11e85310446331c334821520a21952198c1c504e20f5c334866b203e41447fa906d03fe085419885e519f10cc610a806904e2014417c81810cb20cc414e85e11f3e0f9c09a8cc3079e12742b443d7844e088c17c823d1a9d0896092808f012608941eb8ce7058639b40e28e9104f2375c17c82270cd241440ff82131c1a00fc3048d7701b2189a1ebc225024a023c04983d71ba6338405d821504e2180c73d818105863f046d34609807a14260b9808287af0494112808f0126071413882c30186142467c82150caa195c80f8223047208ec1eb8e1e8a13071413882c30a12084410a8cd1198e00fc04181730c4e036465e45098186071413886550cae407c113822305f208e411d8dcb07af00fc81742e981b21392170c6550cb63cf43284225811e024c09a811f02cb0b842bb82e8824b373c72a8e391c820be413c8181024a08940968e4a824b395471c8e41011e024c161812519b2373c28486091b41049672a812502c906260c483d68a3b09e428e44e584f2139232fc0690cbd178e13e85e280cb019443b46d58b923d32366ca671df51b2e0298ffc8953016c25446c38b923d2a02ec04d00b9017e026805e89cf1624273414b80ce052a0ffc05103fd088e0348222829b019c0a6415180ce054203dc06500f50806028820084070144101410b809e042a086c04f0219043e027810e8213013c08444358b1610d2219c58b0865089e03482268b77161c2dd45bf8b0e16fa218c58b086113a62c484e889c3162427044e38b12138a360c70b0df51ae638586e08d6b1c2c35a46b18e161b52336c71b0cd918ee381863a8d4f1c4c4f746018e26180234dc7130dd91a6634d86988d0b1a6c34246718d3619c2331c69b0cc51a9636686ca8d471b3436046a18d9a1ac234ec6cd0d491a3e36686a087031bd41c0468b8dea1baa344c6f50dc51a1e37a86a28d071bd436b467f8e4e1b9233cc7270db919d634786a6800f1c5400346538e2a194a2e5c7230b9519ce39085ca8cdb1c642e546678e3e172a330c71d0b95159638085648cbb1bfc2b246058dfa15921c0c69d0701001e30280068c031804003465985f2060413c832c8cab0144608465181b6013c7f2464f8b8e19fa326c0711ea902260368088840f015c10343d580e60f52105c0570415082602b8208841b015c106423780e208da117c071045d08c60388230846701c411945ff8b8e17fa2fec5c70bf917e62e385f88613172418445f78b8e17da2fdc5c70bf511162c88444822f015408b408180da0202043c06d010d13d62c784f48897164422544478b22111a221c591088511262c8844880c3014c03045c58b1a1712187c5c9061d0c2e2e4830a860f172418340ed80de03b20acc06f02b1055e03781568c930f240af41c980e20722323c0391e45190e066900c841f015c107464180b62dfa31ec05b16f918d602d8b7a8c67016c5b9427380b62d5a049c09304e618c60908ea08c4b135c1c6461d997a058c65c422580d234d46b8823d01b2058c11283cb029509ce049827302423a2a139c09304e6180e0908e7484e701a41398603012618940e28121023218743818669044e0be46ee461d8c3a33bc6bd862f817640aa316c31704c5189e061806d210a1392312c0930c1304847254603823e024a28ec06905f2089c33686c30c561394000807a89cb01a40c082f909ca052a092c1251c95024e049851d0bcb04d4750451d8a3a375c7208e6d1b56019c17c827d038a182228ec5e50a3a180a298c531038a01a413982f90c13089c33486078e06190413d460384e638e46e78da11a6a01a40c082f901b608f4112866d0d86193c0a58163025635c22f2c1650a3b14742b8c1351ce9147628e8531826a377228ec1c500d209cc17c82270cd21c0c320827b06ff04d46d7427b83020144163866082cb05946e741bf89863cca0b2ce39006a030403690851b42036c027818105f201a40a5864b0e061904330813502cd024e0498ec8810701b40618082810b01b411c8084812709ec1bf8e411c7233646e78da100d20be40c080db037e05440a5816101760134034827300ea030c29886690cce1c0c38a861d0c8218bc28e80931cca0f9c08584231e62120426084c30d72398c7308727076e194402f802902c9147605d804d04e61472298c06900da089c11281c3047240946ff451d8cd2199c38187150c8218bc28e810a837f0be403482730c9a1bc43358227044a06fc0e182391ff637fa284c1810176013417c806904e6198431e86430c821c4c37887030c3214243358689044a0a6483f4509809a01a480786c30cda3fbc11343d78936126442d833086ff09f41bf8167058e365c6d58cc31b4e019c17c81c5044e19a4381861d017604b41eb440b80ce05840b9814b01b2359a1ebd02b1acd0dfe13e837f198e375c6cb80bb042a06147e0437f84fa0144033818106fe0be40e282270cd2199c33687030e2a1b0c32086590c5e1a1c3278fa920fe0cc41e783d70cc236aa1ebc5e10302019c13e8051042a0a742b843cf8302019c0a883cf01b636aa1bfc18104fa1424736427b881609ec0b3837f1c8238e466c8dcf1a6a09cc03482f90176009c11e82250cda1b0c315807b02c6)))) (q (q (ReplayFast.packedGroup 6 0x1b414383e70dfe02c20b3c167026a0dcc1438277038a04ac15982390446418431586f31af512760b1812b1af50b4e0cc828706de0b4c1a94167823e059a1bfc35906b60c5424e416782ce05841bf83cb831e0dcc1438277038a05fc06d83cb05ee0d4c16184e50ca1059e0c78287026a36bc13b81c500a205fc0b38d4889cb18fc0e3c2b3203e08e4111416780a601a40368535016208e41f390408237020c06783d71cb2046c0e283f302ce33e42988205038d11fe14482b282cf17940e28531040a059a1f9c07504ee07140b182a719f2187417c82270cd2400413d811919850a9e2f28277038a0be41138669200209ec0b3c11f0256359a08dc1671cb2071408d8cf909ca081406c81c79986046465e411b82ce39640e281c71a9e139410280d91a3a046c68b41c782ce396409a81c702e60a0675081c509ca03646bd416782ce058472c8277038a01a402881c719f232e417c818100da089c334901f20023e7c13d83e71986015423f41c79cb209dc0e281c71a9e0be41138669200209ec08f8d1c838f09dc0e285350472088c3349001023e04d4750827b1b5d06260c0817f1b6d059e0b08e5901060a240558277038a01a402882a7037a1c0c261816719f2343c68682f903020fcc140416781060a2405581bd098609dc0348051023e04d40b286f71a9e35846af8d1d05f2059c0e383f30312178a381c083051201a438187130dee33e43858d0e8e07020c7688d091aba1c0c17c811f026a09640b2816706162762153c2a706f2352429a8cee8e2701a46a78d610e170be40c083ed05011c0e68485351ab91c0605784188aa7033c20c85531e3d1bfe0048fe6800b06741a94001800a186402e800100061392002c2f904f2037433286f9000a089a37ec03d1fcd1bee0628085807e021237cc2f90302052a304c35b093b0ae47a24381863614a41344337866e02c2069c287033a034a042c255205d020e04180851d1509960708116810b020c0428e74844b0e043024085810602146ee408381063a52092c027016a049207bc11d1a2d02de0668f2a8107020c13280f71ba6348c0e2823d016e04d46638215044903de0418265010a34ec09a8ce1042a02dc07b81211b4d03de013805d0c3618e406d849d02c603da041cdcf010638e2132c2651d2914ce0bb85098a9e177a132c2651d01097e12f825d0bbd0a7606381791fcd099606182648537008c1d3426584ca04d414d8215010a331a14dc265026a1424663829d025a04846e58d691b2e1bec01f80290c5e035c11c861b010218e437f426f82163fcc31b42658106373a10cc6850ac9024e37c8352810b020c0498509010a085410881c5043209bc1328d491af608f405b8163005e0492132c26f0a66088c830862b04ca02fc05b829b1972190c6954265826a0992299c23d026a32e214dc1351a1102167598215038a0a6c0968084853709bc045829b017e088c3349001026a1824684408586e2030c0c7806d042a08440e2805104de01a409a812119a232f4661803f01b205fc7f38161035e02141e582f706a60b0c328863f1e7a407c299822307ce08e4058801503d10216061803f04de01a405782951a1e02140bf901f1f3e0fcc7988d0c8deb01740138d488cb707147ef866503fe089c16182f706a5142628486f50176020c0e2826f0dfa04b46a4823d004e196a37ec5090dea020c37d823d1aad1bee0e2826f044619a482386fc8797052c1e582268caf00fc7f345098dea020c04986fb007e142432b86fb007e030c0e2826f1af6036431780290c32186c3328639044608e404086ff82c203da32bc6fb007e030c0e2826f06e204b409086ff0cae407c042c08504451bfe061818f01760714028826f00d207fc16186fd0c32186c33286390446089c11c82f701020d4c0b082950dfe036401480f68dff359c6c9817f0d4e0fb41f98d8f037e364237ec62f1b0d1bee14e8e228df30a542fb46f58dea33fa304c609197a036409081391986342c085844d037e343237bc0351fcd1bd609a8eb284cb32e430e826519791bce017816300f50996017807a84c309942ed82608de300fc061825d02ea0202377c0350ddb030c817422584de0892375c4f307511b967b484808dc700fc0638fe68dc301ec314904700b91b76063902e8daf070c015865b844630f402e412580f641541114083810634d411e80b7024a33640138e4b024204b409c8da11ae2398c0bf80db02c601ec03286290c76400407c8455021519662e586278d320d8a2b4c175070f05dc2ef4385870e0e142c24083818630b4615812519b215a410b8dff010605d40bb85df0c0700fc3014083807e020a301c25f205d15a60928cd901760a742b486091ae115a66ff803f018615a40b08fe68ad300a406c805d0c3618e407b429d817609bc11d81c3044b40b41114125826a392a049c08f01260494112829d1bae39b46a08e91038a14c46bb827905f20b0c113866920a207fc10cc12b025a0862298c16305d10cc633986a509690a760478093024a0a746e982251a76180c198451d81a2106224ec12d1ae50cc673d81651b4e04d467082150586060409a8ce1016e313a14ec12504e20894047809305860714198829d1a4608f4111866920a207fc10a83d79bba04d4663429d838a09c41eb86690cd6414483681ff042a0a7408f8cf8853b) (q (ReplayFast.packedGroup 6 0x1d3e0678727831e02c2392c0cf032202c2391ceaf07663b0a141c283046108be1418249039a08ba390ce891d3e063c143837306a50a8e15187048e3f3c342dd471d899e139a38dc5870e3324b4781471582fe036c0a54713850e0d4a385c6a50ce51c0e038828d01611a36027868c8dff05fc0a5906702151be602386f589e607ba379c4db0b6716cc2c246d78a4219d618f821d060d19ae2ad85e88cd30314817466586660ae4183465b83f6391232ac4cd09c518c633c86d08c571a9439746238912177a30ec6b10dd1181e29385de8c0316341d6c31b0a52177a1d1c3a300220eb22f2c0470759178e2bc85de8ae301041c183a48acb1a8433945539e72161c3304535872a1ab421845318cce1396345852289a71af479c85ba893b114426544258d8e12d2210c49509091036350870f0b71102e2ca85b8880b0a341ac43f389b2135c01243d7855240fa1e7c3130bbd0f2e2a180b0872340541b1437d88da132a1bbc45105d303fc22242e188ae16f2169c68b0ccd0b361568556854f162438b428180d601a412d427b8abe09de7c386bc84b7133c2914259883e121a12bc06d018602c2113c00d03d1089627d86890c09088e0208fe683ff010c0f741c78b1e07ba0e2ce99076a3a4a0c4c0cb030300ec7904167830a0b1c0844119808240ba046ceed07d63ba2041c2130ca9014624685de8003020c000808d0232338405e805082830b1c13d8fc303fd04660468570816705dc7f3408d8002020c0a080bd023200040a080b5017a020c04685551ab902360008141017a3964041808d0166084c2aa8188816702f40598eb300da0484774818102c2059a0c0c3cb1b7d05ce1c283a482cf0a1c0c78373037a10443b680b0811b00040a08e59011a020a0a3c3770bbd023604680bd0aaa071476882f9044e19a4800827b1b8e048475d414187ae00040598e59010605040a38167025633bc08e83cf1985059e0a38167025a33ba0b3c0b302e61bda0a3c0b3028e059c30e83cb0bc5059e09a811f0166352424e83cb1b5d051e045808d0166051c65e8cef16f218d40c7837301b20a1c0e2812119860f2c0b081bd0272342c159823904b6096411185df0cd212f48008d0d029b11340854147816604d437b81610796047c6d74141828203c472c8001011a0a9c0a68cee82833964000808d02820a0472c81c5000202340a0813519f20ba465e414182c20fcc0a68141023e33ba0a0c1c50282051a0a6c121026a051e0e28cf919860be413d8f75044d05066a485350472088c3348ea10c0e36ba000c0011d01046e2a085f681ef0a1c067822480b707048408fbd03fd01462aa8e8480033964041811b000237ac143805b04ee0714028817d030605fc07b82130282051c6348e171d7e35240678373056608e41298257024a177c0b084bd0379051e1b7805102fe03dc1098141050e033c15982390242071413b8d1d028e04940b18d66828305040a640f782ce03dc02881810299062637d8e2c830305f41438277210218641b9865a81ef01440bf817d050e09dc1b7865b0c32420402e80270052050407b8d1c82830dbc143903702423672028c277038a01440a0818104260624067828700d2071c5ea9061044608e4112c3730565071e2aa854b1d760fb47604189819e0dbc143805b00d20acc11c82230cd2407c8238f9f07ce0624013812500be10140b183af025a35b45e08d8f04a6154a0c4c5550a9635741f68d60830305040b3c167050e09dc1b9818f0cb6186437a4167838a09dc11282230472089c17b828706de0b4c15980990cb60d4c30c82c300ba0b840138d1c82830a1c13b8373031e059c30c865b042605020b3c373050e42040a0414d8df6385a0a0c0c504ee07140348051206e0acc11c85550a96088c71684e51c5d00060008dea823315546f840018106033c00081810c620622042c3b700be188c33a840c80033b2472c8277038a0be41138669200209ec041811b0002084c04281410232051e0968dae8283050409085e51a91050668e85311acd02160428277038a01a402882f9044e19a4335901f20023fd47cf827b028201541f3806d00b606340588289028e05840bb81750df203640b98bc11b260fb42848d8e828f408c0908e1682830be46ce840b2045000608d8e5904ee071403480510106071c0828001030205346a7802700ba186430d86650c72089c1118141028e08fc08c86011c3e360c1be80f9085a0e44763804709e60eaa0a6c18118f209dc0e2806900a2059c3928d8301b200a402e86190c363f7c33286010c721954809822709a6169417d814101f210842b28615059900060418e590236071c13b81c500d201440008225044e0be417d8c791a9e009c02e86190c363f7c31c8655202616940a681191b05053606e814c844b19a4823805d004e355a000c0831cb2046c7648277038a0be4000822702c219a481190472102388a0a6c0d902c618040a680f909a610941c882248bcb14c46bd41c784ee07142f28db705f2000411381610cd2411c840805d1b3a009c0e34085810a387a2f2c18904ee3f041638ec8838f408c68e41678472095436b8e1e82373964041811b07ae033c0b381c70bc7330c0908cee89cb407c1f68f9e838f33bc0e383cf879e0f2a0e3c36f02fe0a1c13b81c500d201441e5816109ca071c7cf44e5831e) (ReplayFast.packedGroup 6 0x37f410b8e3e905b02a40528057094e397a40ac05700a60edc66b427593de0bc413a8821102a02a404b85130832015c72d48218ece284c22c8760902b2084285882d08b22052410c50b0a262082402c78d03f61ea213ac9ef05e21d7413a477f8422084c674427580ae014c00480150a1e07bc4028cdb1cce38042aa854900561dfc7218e6b042e02ec13a8a3900b9201600480150a1e07bc2858053148a28ac10988051a2128ae0298cd31c6208545154a458eaa1dac0fe8eef149e15545228e98949f014c6814a45801200540f780bb1c4e1dfc8408a39a0fa0a82402c05700a6336c00480150aaa2012515c009002a155428781ef1c1d20b63e381fb105920166748211100a334a407c7bf0a16203a513c2f313dd284e289875893df1d744868eb893ab144c3f54815902a1f040fd8760921b02a405285c50b5212b246cc3251eee20f61b088398d321cc2419c5df091a0e92415c4a70bf5208e10a82131c0d20863df880f83f61fda3aec47908e6170c407850f0eba20240298ced0ed3084c70a475d802e00241d487590eba1da41cc8ea89033014c67682151d11203e02b8e489013002400a81ee900b143c0f747f580ae015419f81648fe702a404b84188fab117422d875908261d9a0e3c5d7038d1f4e7b983628f8b08dc11882b90f870c4c18447bb87063eca3c7c5b10bf11e2e0ea820681d303a408b4787818201823c2c3a1008613d23c1c6670d16147a3c0c68b0d7d199618886648eff1e940f087528efb1c1c36984e08ef30adc0a28f628eeb151c7b547578b920c442ef474d8a7616bc2fb4747888a112c21383a68e8b0e643a1c4cf09c11cf62d8833f0bf51cee1cb84e08e73063c38147378a3e3ed42f446cb899a13841f083f18d3a1b621f2c6670d0e0f921f4c495090107c600681f083ef078414c824683db0c941b140778f260002031c4730b89000639d80010ef21eec4ea80a1012a01b4005801b040e1d5c03b81f703f61f5436585070fa607b40f08ccd1a4a02d46cc806f1b9201cc70b87d50e6e1eec050809f00c60b1c708835d02fe178429d83f11c3901de3bc807300da002c038801b1c6634c4725823d047e38f46fc855503da13cc72683d91c8d000639d878f000201dc1f484770b8a1e1c05180a1013e16ac2d487850a8a0d743c5852f06563a9a1f4c73b0366028404f807107d21d1c10f84770b8a16a41ae874d065639c21f4c73b0146027c03783e9028a11dc2e285a9095e378439c821f1032126c41c473980e201bc6e843e98e761ce41f4821f10451ce618f890d0b52171426085fa87d3028404f80711ce20d742d4868480ef00040d980770e761e243a5807907d2087c41b43e980da01c469b400180ee1cec039807100021e2441383e9106d193e2d7864e800306b400087390e761d0c051809f00de203c253873c80031ce439d81ad0e8a203c3be807300de01c4000847d00da34843bf80790e851d16407877f00e201bc10f8743028a37423a0c1fb04491ce60d6878f0e76028c050809f00de129c39c85a906ba1d046f08ea5065624340a2874c8e831d04410849710551d06249849b10651ce639d85c508e61cec051809f094e01bc39c874110121dd4402473d828a378239cc73b0e72144c2e28451083a1cf43a2477d8142006c10347398146027c253806f0f061ce43c08775828a124c6f047458fe6162c1ca85648e7b028c04a806d003a002c00d8419074a1cf439f80790a1e1fd40f6875b07360784693473d872a102476b468d8e1612da342c4770b8901de39d8775035a01dc342873c85c3166417046858f8a0514036806f00f2348203bc9d50e761dd403b81ad0d1a1a140dc88208d0b161c050801b00de051415b8d950b961a1417f82c7040e3732346c7450e7601cc03883e90e8d197632e84b98d4210c21f4c21f079a39d203bc1ad00ee1d142c387171ed21d1c3a183cd1dfd0ca61cd843080ef161c03b87171ed21f140a2855f0f8501de4ea873b00ee1dd2193c4a70bf901de2cd858700e601b4031807100de19cc33686a50e0e16e422d8819056e087c41e8dd11b4a34dc73a8329064e01dc34683e907de12e23bac77511b21df42cd89ef03721e0a4f7c58708c216f246cc7750e762754050806d003601bc3c082070ea223644f7877513aa028404f807300e201bc0a28dd11bba36546e681fb058e1e146ec835d0a76378c28d878691b31e0415b858700de123439c81451b2a37342e582c711b127be39c831913dd1cee17987b70e761e4c3ba8a0f8b36282e2c38a48939b01b40058071003607bc1344793862e01b403882ad13991cee39d8792941301b4037848d13df03fc0bd43f187e230fa39dc9d5035a0dc4050801b040e1cec3c789ef00da01c403c8d2f1a320b1c69c49ef843e1ec24f5c4cf09c527961e6848093bb0f3429149d98016006c0f449d5813e006408b41c7838e09a24e6c52904cd2486333868309c1093e090824e921f1a2c290490d90560cac3e249098016006c0f742d385a61482481c4951e2d237e82c867c91b31a1417f48bb8e1e3c0a457c495090515962b28430913f35fc6ef81631a9921ee14581d3041121de14287d090bb232c1cb88ba90b714bc7cb483d843e1c5c81c82fc8faf07640ed85848fa3072c10447cf8dba0c6c7f347bd819e0de4159468d81b61a323bbc59d0bd5))) (q (q (ReplayFast.packedGroup 6 0xf4403d87610ede1d8c3b687d5079a3baa0a8c0bb0052014c0a483af00ae01546cf8dc3042a0edc6e0805d0c4218340598d1b00aa015c6cf8271002e00241d384f3054209046cd40b38c92025c00480b30a11019e017813300ce04e40bf40678a9e019a0a6c39908aa3b62033ca59098e014c0a4814d14aa019a0a6c139101d019e128805302920ebc05380a500ae01540258139038a02ec407814d1b86397406b862f04e218647f980dd02ce3b343f98f1f0986055c7798def0306019c32886a702160b0c24c835305ee05420a6c3af0152025c02b8055076a36f472b80d70c5e18647f9841900aa36f402b8e5702ce3b1402981491e3e130c0ab8edb1bd2060c0a642518aaa04e41d780a9002e002440a817f074e13cc7d987cf04261db43b183cd1dd20edc775417f82fe0edc1da8ed682ff3b641d98eee82d710b407c40b980ae2064724407b94a2284c018c2131c1500be029813319da02e40298b4f00a60ebc00b8009005e10b421783a519f500be02980a5002600bc65b8031198a05a40ac403180a600bc65b809700123f9c02980551982035c0bf810b0c7e18e40178cb702c203e40188ccf012e180c0298b75029215a2017c05300aa330406b802f198a05fc137827e805f00bc02980551982035c02b8cd7014e029400981591e12058407c86370c763fcc3148167021633dc045830500f6337c11c823d0f7a339205cc13300a601546608ced075e299c5a98d0116ae340c226845d08aa0ec46828cfb09de02e467b816b169a33120b5c05300aa330406b805719ae059c31f863902d6407c13e8097001209fc65b86f101020944667823919be070432f427f805e058c07c416b80a6015466080d702c205d407c802f196d02e60b5837500a6015466080d7014e02940258157198a019c180835306b20b0c13f85f51a0e1d1c1f681750c1602e465b474785e220943a481450fb50c0602980551982035c04b800905ee0c4c8178cb7005e058c38a80f90c76192a0abc0a50026055a0b5c05300aa33040528013030a05fc67b8cc502af05ac180815689df2d640298b75029203c400485df148a13bc3a34b59802e002424483a496af014c09c8cec96a72d4c5334b5587ba33fa5a9c05300aa330426184c91a0a11346814b518afe1122533c05319da01546608a67169f04e46814a67889a116422e8107105d04ce533813902652d3605280131e122a4618a8158950313243f94a67826604bc6bc4a6199da0ed475448058b3216e23aac3950c27184c218413394c2015c099812d1add04ce5308055026604b46b24133900a2984099812d1ae904ce3aa82150266298452e812d1b1529864028eb70266015c02a8dad1c92206452ec44d0ec11d56029875519d929661d787f28eab04b43aa4a5586ea177a402c8050aaa1d546c583b71b1120162aa812d100a3adc527c3b71d69203e64b83b519091dae1d98c8483ff078c26f83a682671dac099880f03fe293c1db812d1d69293e0968eb683ff07fc3b584c3149d016e109805a94a30a5c10a8a12949f04b475c480f8ed604b44024649802e00242c8858f075118d63248634826704cc407876a826707fc3b58a4f076604cc25f8a50826704cc75a4a4f83fe1dac1d78a4f097e04cc2368a45080e3ab2528c1331d71293e1d7846d148a04cc7584a45802e00241d24a27842638620ffc76b025e07fa407c053026633b20ffc05303fe289c68141ff83fe0ebc0548097144e3b641d98a5083ff203c083882f03fe1daa513c80f020e289c41741ff83fe289e22e881083ff0ebc05480970832005c00483a5087e205402980151a0607fc52287ce902b015c72e88151cb51f3e71383b71c491dae40783af00ae014c00b80091ade32ec3e78d890ed6289c1d384f3148a35aa513c7cf1b12014c65d83b71b161dac1d78a268f9f36342618a4e8a131f3c2844a4f901e014c65d80571ade15546ba8767842a1d9a522c2130ecd289e00b800908da0e92407c3af0152025c02984b10812289c4078419197d203e25883af0152025c51384190812041c0298a45101e3442522c053081204cc6784a27949e29140998a2694a7133427041ff89e607fa522c107101e102408380571dde39742aa8e99042a2912528c4191ddd293e20483af0152025c20c8d88948b1dbc51ccf530b7d289e20483af0152025c51384191af9289e0978409075e02a404b8a27020e203a513c4191d851bae00b80090dd5202627988089043163c30347338e661a9a407c46508b2206a13fc05700a6335c13f827d1a0e17d467b4275802e002427783a6820f09d408385c3104211cc1d78053002e00244078cec921b101c6764821820e289c48685130b86015c3ac850b104228ae0fd8e48944f144c02a81070b86015c0b2831f144e11443ef87f11ef21a9425b490d88f21efa410c4790fed203e1d9850f07523aa2402c05319d91dae3aa83b31b091d560298cba880f0ecc75441fd8a56177a083c80f04ea014c410890d05e220143aa850f1a0602f43b087670e66015c02a804b001200540f78e270a261d642038dc30a16041c3b58e5d210218640fe86a6905b1074218480580ae002400a88051cba143c10981ef1c4d201602b805319b6142c40248219de6203e4108f7f0a2620b413a8053002e0024287880f076e0ec41d38cfa9427015c0298cd713df) (ReplayFast.packedGroup 6 0x2f86341874297bb165c2dd4bdb91f203e447d4bd5807e0222399c5870e652f462c389931316133c57f86610a5e1ac44c6873b0a1a25ca428c851179f0e6c2c586730cc21b8434e86b107c608fc1284bcd8cce1a2c5df4bcb978a3eca5e4c45708c22bf203dc023002201ea5e2c0af013a2e8a5dfc4d10a5e147a42dc31f0b16216c5dbc39b1765216e4df89bd10b6142c4dc4bb3899e24825d4c39b099e162c4904ba78dc22d9428589bc97470acc3c3407b87160e0c03d4b9f89ea14441d24b99802e1efa5cac65912c12e461928658971f133c5c5c39b09c12e0e7c489409703162c4da89b70b2a16f45bfc457132d2dde2308b7696fb133c5bdc39b16f31384786840a96ef162c3614b738a5e2bfa3c3c3f50f0d0c16204830496df0ccc176837a96db15dc314473187ea3eca385c70b0e62162c5b286ff138203e61cd80f896d70d245b3c5b10bf52d964dd8603137127be4f78b3296c3102405c4b5d873620b23b7c85107361dba379c5c905721bca5adc4970d191cc64de86ff138d189e31387308c1305643044b59827e12125abc98712c224dc4c4899113261254192902696a7163c1e747f1802e1fc25a7c4cf169b07442714b49852a155a57fc4cf0f052a362a485f6879f17241e74a818b3e126c30b4a7f8c5612d253bc0ad06b529be38386bb14dd1b2636484b694df29fc77f8a7694cf1ba4358874294bb161c2c489bc94b3119422e8afe94ab005c40047fd802e1ff23efc0170fbd1fe600b87f894a3161c3d94a458b3218ea509c6bb084927be2298b069033168419285ea833f067c0584815871e1d0a272c9bd139613944da48118d421b6213bc2770fa9202622b84631559064e2308463158103960c980e502b10e461c88942900f115c4ce44e589ca1f52401c7070b7d1fce2b085308fcb3c543ea47db88b6119454a47d5883e0fa2269c41f07d2165426947cf8b52046a354c41f04b21aa4218476f899e1dbc27047978f2e046a3a0c58b112a26944df89b9127e107c268859d0a5e1d02391c72319e51f1e5428a6f151e29fc546871d04b23d9c7c446c59ed21b123d7c01103dd1e5e2b385de89cb133c27286be8f0f0ff42ab477d802a029c11b476f8c3a148a151c2a30b711496268852f0a491db60e684f48ecf16644d0476387323d423b0c0a700491d3e350870f1f110e461c88f028e93079c27a47478b0e162c4c84735831602c2399c66d0e0e2442390c0170f2d1c7622f846115a51c5624b899c8e17262c4c786ff8b121b8237bcadb08b22a6a37ac1d3051608da378c5a90bf51bae0c581bc8dc3133c29846cb8b2a16f2361c92d0b7d1a9e2308453133d197e205864d9e06251a324c2f518e1190622f8461130118ee22d85bc838f174c0e34305872e1b2a0a0c27d0281033e06783048c730a1c3a740db81b61bfa31bc2790cbd0196013806486af161c1ab462f864a3dda314c3110d851406029814882af14040ab4035806a1e1a076c19701d90a7601e829c8c431344291460d87fe0a3c058460389a214c2284c0ff089113be23484ca89570ae4171449984ee3bfa153c7a70f5e0a06140867f054d101e19f878e875b078432a4375850a08321b3c01f001a07ba182c37903790c060e5820a8543160c173427f9f7e017a13ac0c7010d09be1ff819d0bea12aa128c39b0e3907fe24484448307168c2cc859f169105fe7a282490da902d601380b48183030437b416b83a6193205ac0b50dc100c64f782150061059e24583ac82af15cc2b585790afe0754142820882a3010404040f98b2e03e2099c133100e116c401413388c2115c40840f9899a1df42dd40dd883e10c2033c707083e019a05cc70b097502ce25f84a680f707a427a40678d5610c2025c42b0b0900be32085de802f0ebc0548097005e019c03d8017080e300c75a401780f6019c01780571c920ebc004801515023ad405e80170c32420437a8e14802f019c017813300aa36b406b83af00f62a0475a80bd002e130475c818707d6054418f84c518ca014c0a4809700123fcc06e81090586012c39082f704ea177c0ab83150626376c040871502c6351a025c0571c92012c10a82710e65005e0178067075e04cc02a8dad00f62a0475a80bd00ae392402580b31d72061c1f580171d1202e4138862f0e66186200bc067005e04cc02a8dad01ae0ebc03d8a811d6a02f40598eb9030e0fac0a88c6500a6052405380a5012e0dcc13a81bd02c203e408482c306a60c5400b843d0bbd005e00b80090752143c23d40f9805e019c1d78133005201546d6807b15023ad405e80d700ae392431f8f3d0c72187c07c9081085a1bac70a415180aa36b402b8e490096059474f827d058e1cd430540b380ce0ebc02a8dad00f62a0475a845100ae39242488107081220bc0598151063e0b1c0b287c682a33a2474f83730fca0d9c80a85be816700bc03383af00f62a0475a840900ae1d9c724407b82660154033805301e204f2033c02f075e02a404b8055002e00241288067027202cc74c8da9076e3a5c20c83a7098613cc74d807b14b902ce09c83af00ce04cc017802900a605240a880d702ce02cc40a862f0c3618e404b801700123f9c1d2816102d5059e1288029075e059c40a82150c5e186c32988090f9e05fc6ac83b71ab505fe0e08017001209040ff4167802e00241d3850f09e6)) (q (ReplayFast.packedGroup 6 0x176c7a2813f04b22f3c4d240d9879214a418983cf091e07bc06c84cf03e61ba412d821d04d205c47a241f38d622e2a06cc9af137a26944cc8461093100ce01985db0a5240cc1ea80af004608c406c80ad037200840d7860881b300cc29383c901b2142c0f9803320660ff406c850b0a4e0fd41e48612824b268c4d3830512ed036601985270792049406c89ba824b0f2401985db0a52149c194812486ff081c282432986520dfc5e788fe86ff2f3c47b867511e90ca65f089bc824b0f245fd4033865200cc32f8125181606cc42a4125865204942c680330cbe0f3c2458854865304942878033024a0f240fcc50b03e7144c0f941f588123b820f9c9bb13662704182897e824b049424e865f006604940f981f503f206bc43841f9a036165420f88551376122c26584510b721c1c355832883eb06bc43441f3835e21ca092c033024a30441bf419389b21db2092c0330cbe0f2411c84d320660f541fa878707160e0c28382970a2213d432384e503be0954124819316522c5c46d8b25156e07cc1ca840903ea07e467e8e7f024a354a269c03306ff0f241bf8b1f16862d042698b308327107c2928b391582064c3aa89108a4b107c3ea84d30e3a1af429a8ad289cb2cac5a58b4715aa107c0c984e486ff0f2406cc0d91352271c26989b281b32cac5a58b3b083e11841cd8564806700cc32f807307920dfc608864b18160c440d9903307aa02bc05680230042142c11881591ebe3d141b885770b8a1144292886b083e0362292c86f10ce1494436464b879240cc1fa83fd0a16184e289864a8a4b107c2c584d10a5e16745df85250dd21ca43608b7d0bd50dfe019858d0cbe162c1e48313079e40cc1ea80af015a0fd41fe80210a1e0b34285837f0916182410e86e10c0621b21bfc313079240cc1ea80af015a0fd41fe802107060b34285851306fe2ea42c586130dfe2f3459746ff883e162c481461396262ad43098b1c86ff0dfc42d464b84ee127c32586d1171d192e7b4867f1805127e4d789a512f626e424a84090a5e3bda13bc9b7137e27141828982806709dc019849d9822052e2c7901b06260f3c245903307aa02bc05683fd0f0e00841c58383059a182412484f481b321145e78866806700cc13b865f079206bc428884280671bfc13b865f06260f2481983d5015e02b41fa83fd00420b3406c848b0996114401989bd1356107c43540338066127206cc609043a1dba019c41f05ee102c38386ab0d7610cc218848104b20364019849f02963eac325449d934a213c267848b093a2dea37fd03307ea0ff43c382cd052e162c336869306d22ea4545437f8b161bfc339821d0d46182412c813f06fe0c2a42dcba916451496268841f0b161aec373908b04b2216c2924925827e08747a245e98a5e16742f446138a5e0e542048ee284ef184c13b83c920660f541fe83830a0e144449289ab136a2fbc4c08495072a3b9a492cb8108c2134c20589a717ea1c1a309c61304ed1f9659e839508be1cbe20f85648c2726b44e589b7083e11842838511138a260c272c3950c263e2213bc2770fca2494188858b0792304c4de89ab136a1394267841f0faa125410e86bd0d46199439789451eee168418f8b770d8119d620f84cf0b2a162c3ea84950d7a1afc35186c10d161cbc15a825b0cea3e12609c59507922f842678c1309a623dc4498c1783c23c3a609c9a308c22dea5f0c9a509a626ba492c9bf135a272c4db841f08c221ae1cd8be10d5e10c23f2c2770cbe0f244358925083e162c60987e5179e23da609c903135d24964d28bcf11e921ae81980af07aa008c11880ad0b1601cc1e489250e2e3da4609825910d604fc18a837f1ebd304e5a28bcf125d24965918bcf12492fee5fd8900980f1e1c8194b7d863e2dde15a830684ef304c18983c904ee26f44d589b5083e1a9c6034277862609dc4d789a3083e2dfc603427788c22df4230859504ee2692435cb7710d5304e18983c9137e26b44e589b7083e1184603c39b08621abc34186870d1609441f1825b03be01d410e82688cbf301c32f8c1180f60f52605cbc52065301e0b0831320660f5405780ad07ea0ff4010838b07060b34304865f09ea2e9e12487868cbf197c1e4858b135226ec20f839b0cc21c5c33386ad1ed21a1c21a825902c60f8a42dc21d180d1d0609f830a8dff1bfc3018b3e8cbf197c0b0807320660f5405780ad07ea0ff401081590e820c441668f5f00f6216a3a0c1610b1640cc5e283d5004240cc05680af07920c4c304821d174e180c28785071385197e3a0865e980f04fc15a8f448e830c440b0903307aa02bc05683f507fa008c010838b059a08c40ac807b0cca3d1410382b50aee14145d487408cbf2ea432f460982b21822601cbbf134e1f544d8465f8b160f5432f807b1805197e0b09033015a0f54010815906260f541c1838b206602b4057858b0792198479c8c070a0e13d42888c0b06b60c2c32f821d08c6180c4be4c0b86260ae40bf8786980f162c601c9a5137e107c78b849b13311826304830a97b72f6c47f4c01843a096a5fec4970bd12fee5e789be97f307ec71f4b839e062e0a27cc4d10a5e13e25fac6e7177d2fce22b8463154d15962c5856497df272c29789c297d714bc4d84be98b5217da3c1c52d0f052f9e2d28be38b1229225e5c07b17950fc61f183f109cd) (ReplayFast.packedGroup 6 0x1c5c7b48f0a8daf0f341f44609891a182235fc4930d191af622d846515611aee2498a131dfd1ad6268852f0dae1dda34ac21d0e81181e24683150b1e17243034665891a03fc238844a8cbf125c53940d9879a036231dc83d0bd5185e055819d1ebd10862cd863a87d31c5c7b486670d16125421083e9027e15842ae85230c2e087432f464b839e07a21c1c5ad05720c541c1460988e60e2224fc2b906920c221e4c2b906920c1a1c5c66d0d260da21c1c30702d6192a1bec38307a907e622786b50d7901ee019837d024a0f2403d838b03f2271a1c5c12513660e2c4d443f597ce250a1c5c5870792127a03dc07b024a0f540a589b3079226ec2c4849f135101ee1ea903300660fd41c18529071613d4056811b0f0e15dc124807a87eb40cc1fe83f506ca0f541c18529071613d40108ba7062614a405680af0b22172402886088c23125430b449f8e2e3da477f899c871303fc22542778a520f3a0fac45b08ca2ab2092c03307120494244846b2036132a092c38920660f541c1850b07ea0ff4289850f0f9e0f2424f8277024a07d4308449f893e09da0fac49501b225f41cb81f48c2326c430889968c970bc42554613864a220a1c4c03307120df6244901b06f90e261c48033079240cc1ea80ad0c261d3408d8577135626d44e1899f09a2124c2118eff0d7e1a2c291821d00f6297478b407b80421644293807b061a0f3c24681588c270e241e489ab136a272c24a80d91386141c52e826d133d14c606285568a4b126c24a8b00871340cc34a83d507060e24019852503721c7c81980af07aa008c1fe83f506ca08c433282cd06220e2c01080ad00e60f240ac8f5f0dfe0c7c2988613093226c44d38495204d14c64df84991371149681980330a4a0f541c183890066192c35d871f099e0c4c1ea8021206602b40578587079214c235dc3d507060e24019871f20660f54010864b062602b4057860907aa0e0c1c5903307fa0fd41e487550a0e1aea3aac21d0b0e0f245b2852909ea09242ab464b87aa0e0c1c48021004640cc05780330462192c38fc48d0a11192e056809d015e192a38ec16b060d1c2e09f8f5e8dff1bcc2bb850506fe05ac148830a8de73d14184828d04611aee2c387171ed226944d78eff13311a5608d8593141519d62cb8599161914c6304821d0a61197e18f830a8a4b1224292464b8c12176c5d146118b3e133c2978bbf0c221ba2309c9010b0e2d3c0f0889c8a6b3c342dc452587ea0df2272c47115ad010e02380430891052e293807a806700cc0a5898e89730a6478c44998a5e2efc7da8776829740cc0a587cf0a1600cc1e48987132626344c2849b01b10b162c685c9057216b42c2414b82960b341624193832608c2194c98713262624194898c859b149c81983d507ea0ff4166807a858b052c162803307922f444c843658a520b32194c49501b10c1638f874284b7108c570417f8b2e29220a5c0331322096c0a5817f0972262a0bfc03316d624dc3a68be71319052e12d803302fe262c293814b03e505fe26780331326096c80d89910e8e261c1e4903307aa02bc056838916e62634182817f09362612182c6f30baa1434265897308a20e5c5bc425b806626444c383c91312096c3a6898d17ba1c1c35d8eff1309096e01989871312264c24a825b0792141c06c898c84b700cc4c48987132612544c885950e8e0f244c586170dc22d5c339831f043a0ae43518b59061d05fe4c98961126e0d6c19282f51d4903665df8fb50bd100ce1e480330e9a0b1406c825b0b1e149c0f98313079e40cc1ea80ad07fa046c3e7878700420e2c1c185fd0aee164c14b851109ea0c7c124817f09ca04fc1b287c684b700cc19480d900660b143a6903307fa046c2fe85770ace164c18f849904b60f540119033015e08c405680211816176c7a281af02b1096e019874d058a0364819811b0aee159c2c983fd0bfa0c7c24c83d5004602bc11883c90a4a176c7a2813f04b614d459c8b0f1652114c18245358b162922292c0330e9a0b1406c9033023615dc2b3859307fa17f418f8bc5093340cc05683d500420f2429483cf0f0e149424c84e48a4b0a5c1b28a8f150a29bc2dd436586c21a4c34a86bb1e7216ec59c8b0f1dfe2ca206cc033058a036419483650973163c29381f306260f3c81983d5091602b408d878700420e2c1c1857702b205fc27a449d87321d1425c86d886cb036480d803320660f54057802300421274118836489cb177424581591e89134e20e8afa86cb046c2bb8b6b0e9a162c1e483650bb2176c2658f4508a204fc2c586730cda1a8c3838259170626aa1b2c3fd0bfa0c7c08d85930aee02b42e48787052e0d9418a848b0f2d0d960ac8f450b9619b42ee86990e0e132c22883650b7225ba24ec03320661d341ea811b0ace15dc06c8021015a0f2429483cf091605641868499843a1c2a0f9c5271795036606c803303e60ca63e7903283e700cc0f982c586720b142fe41f38a4e00cc5b5903307aa2f2c0568787004200441c583830a2213d408b82f50c8e11ec12481f302790366019874d20660ff408d87cf0bfa15dc2b3859306720362182c39b0d51096e12d8bc913dd096e2c586730cda1a8c38382590b722c820f9c11b0aee172408183150f2e05b47a240d987aa00440119033015e162c1e480d904622f6c33986a3178a))))) (q (q (q (ReplayFast.packedGroup 6 0x10862678c168837145c20d845b11e6267420d843108420ca6267858910da0e3c33986610d3a1a8c358832909cd108628b841b070616f220dc4310a2e162418a841b0ce61a8c38c8943133a157c365813f093e2722151c5950545106e21885170d52108420d85890d96162435f89a0883712342678589062a127c1a483c90eda16c409f848501fe0874094844508361482210c5170b121b2c21046a98862193428b466b91e623ac2498f8a8c9b16242f787c7127117be2c487188b7b116c3538984886316f42f085170b120e0c43884308b7b16f412c89ac8b7b145c1c184d590e2135228bc517070616244e387c7133d145e1c189aa84f7116c13d442182ba0b8418a899308c2272435489ac87d3161c33687070c990576210838302f60b845a28b3315de162c5a0831516420fa42f7851702ba2c1a210c383136a0e0c2c482e1062a1084497892b1246133c1f4815d123910861c189c707060b8421083150b7a162436b89aa8b7b19ac596442187062642170c869084216f40bd8ae50b0e0b8457e45bd90d205ec210898b062a16f438d8259142d1c6e230871a8b7b11842c388af069216c424f83c9027e087417085bd0ab615742908af6915f161c2308719127d21a6210817b0bff0e0c4de45218ce61c5c351867f090617fc29044d58b12135238eca6715a917fe248852d0bfd108621089890dca162417089968dcb0e0c4da442188421b9412c88690dc3118437046e588420e0c4cf86a7138e107443544218706264412c858908411b862c485bc8cbb16842d38b028c2f06c4058425190220942243c6db0cc63be2206c6e50da10e0e1c1840d02f626ba1c1c40d070626ca242c2b90e3a12aa1c1c40d062a0e0c30b89b71346265c2c4842309363c5a1c1c40d062a121432e82b907060c7c24385890e2e3c1433f86b50dc22a044cb46e18a162c52243c58916362c0c2118717079a3da4243465d881a16242428967136e268c49e8997064a2a02243c487124a1b82242c65d027e10342c48717090a268a343c6f10f02129a32ec65d091a1f542c18ae08cbb0c542c685a9150a0ad434384cf081a144c2c489a3127a265c4c489790846169c22a83990cb91a3e34786d88d2b114c5ae415d8e2e3da433687290b3e220c2af815d063e04fc15a83088cd70f345e745ef892a162c33685ef0e5219aa2f7c4950cda1c5c3948f690cfe17bc4578521063e1a52313c62711052b8607f84730889197e24a865e95ab133c290490f851e3daa42dc667099e243a40ac1fb09f51e067b583ff0de11aee3c0851e881b05ec20689bb081a144c0bd897b134a10241e6899908b21aea206c513081a25fc2c4840910b63dba206c40d072e1abe2c48bb2881b144c20685890cc21ac44b988150c110f861e683e0881b144c0bd86af0b1610344bd46af8b162ea4206897e8d530f341cd80dd0d521abc09f868b18023d12556c45f09392a8e1cd88da8f8f108c3e34a858b921bcc7a2801f004610ac3eb4a138b122d3a242cf690cfe1212274c39b01ba204427448d9872a3b7c76e83db1aa909ee2cc827a917702b420c47f38a5a12445f44777815e0a3c19346ed8b0e1b2a212c45f08491b561ca840908be3dc406e4485879a3c2c24285610922147c2968be88d8b007c011842a8d0f0d241c14607853223620bdc50f02f5108649b8421130912ce19c877688670e547a844318d9626b2141c1cd050505ee288817a84b30c54524417b8c0e19040bd8259086626044c889ab138e107c1e684308867181c0bd82590c821d1c21984b309ab1c6449d44b38e8e12cc38c89348967107c1ca843101ba0f3435088bb1285109620f8395081210c406e83cd0d561c5421244338c0e05ec3208747125a3c0c49b42598c8225e449e89b5131209644d14431872a102421883e10d0e1aba206c45f16c109661ca859b04b10ca61e683e107c612cc11f87f30901096620680dc82f7181c320874705720c542e4817b093e04fc5b5849104b20ca44d5892d09a90ca678a86ec84b325cc4c3898f0d8a26220bdc6070c820ca4542874705721724339866d0d421a8c383817b09aa26aa0bdc315083e09643978433027e0e3c0788a130daa1bcc27a800f0bb205ea26ac977072a3e242b284d5134d09664578259079a2722542c979134629ce1ca872e8653181c4c3898f079a141c19446ed883e120a0bdc6ed02f529be20f8f0a9493127c0a9834916d61e3c2d9c541094d135620d858f09aa16ca457c41f115d0cb65758465154508d611a832c9427160426c86f292070a641b048db883a15923edc4010161190648186410fb6236a4f7c2bf060d240e4f78bf3120527be56c8ae908ba2a62481cac308aa2c0246dcae108b22a8238ac715139121ce22d897490e326ac22d89948c2f16a419c87411ed60ffc253809f0c2d1b161e684090d8921be81983fb07fa2fa2436c48d08a20e22434c59b10cf166449c46c5896a1b14242485b9352124c4ce485593463c2c4d948518b0e1b0a427c309061601c415f484580de01c418542c18bf20ffc79842bf857e0b04012484389b207723bbc30b061201c42bb8776907b2db43a047d581fe123418a817b0de606ac007902e8f8f124c78b4797879a1aea30bc1970c2d1dde19c8f5f06161dbe14785f88edb0ae41a485b10e3a0baa3aac0af094d1d0619c85fa8dff) (q (ReplayFast.packedGroup 6 0x126628384988487087c1214499835e134c24c89cb0bdf1af44db449982ba06b424c44d38a0e1b540d684d30b1e149c26a84998e6625bc4ad83231356270c4e383cd093113562e4831509a9134e36a815d035a1bb44b789b512b60c8c26986911e0a220c4cf45e780de01c47a2419f8a4e067a2f1c19d061114862908e6f1a8608fc70745218a4208ec1208d3c8a4334b411e8e048a13025405082b287df0c844a34319815e0c6217ec21f05f90e2604c88ba84370a6410d435794aa1f7c3fe801706ae0c943df436181563f2218cc09d056509ee04d80af0f8d089e00f8226840b358c77283df1de907a657d83cd161d067e0078023173d042e06b810a82ef0ab4135408d87de02320bac28d046d04fe0cf88fe8083010401a8177027d05be355876f104504fe18c85270b1e177c0d182cd06e2023a033c5250c9a2c62020c04102de019c246858f0a4e172418a84d50fca01fc03681e91f5e079428485831e023d1400b87fd027e09ec3f8416f835e019c020817503d205bc2c1871e83d31234293858f0bc613d20b7c067091a0104036803f03d20794102816f089210a478080a51e110816020806703d209540f2803f02ea141c03685270b1e08141aa8389091a03fc09c84490abe3c02102c48d040a3ebc01f848d00da0d843fe857a86c3123403685210e221a641b08a550af73c042844361891a03fc2248f0100ae179a102cc070ef907a60b4858f0082019c01f85270a0e05d4419836113960d8401f81e903963ebc0b084a50af604e4299812304090d8601f81e9091a008c3c381cb1f5e17bc01f81e903963ebc24685210e221a644b883610af603fc09c84490aea2404171905b0fb622ca2bdc48d088615ec2ef45ef92221c4434c85e782c212941c4813902461b9410285e706c617ba1c4c48d07111e1e2a5877d0f0e3eca299c52515f6125c58c422986ae409c114853290db14bc3fb47ed99e63a3410a8e4e8fcb1724293858f062a13540ae47db90da39ca094c2e302520baa3e2c29104111c565318321143d19a606286688dab21444e5457186460d8a269c8ff1206226a1b0c7110d320d8444e82991201096612c84d315c5019e0d780668a672fac4d943e593062cb43f28af480cf01d432080670daa190437642298e2a125429789a680cf26dc3b7806707c90106293858f0082172418a8051045109ee3f5827b0fd908a628380410b92149c2c783150a6615c418a8035114208a42ab415385ea0b543e284a502a61f6a450c571062a05dc3be46bf918e102447040418a0e010225dc6bf097521c619189ce90db0c8410f8a1c90d322a445983211171208e4c980dd1359202640490871141197e32f8ccd104637e2419d02f013602641ac46698e32155a0cfc95b043e271a020c041033e19a44194831857620c22afc057014e157a3bec77d0bbd20ce0cf88550a4e20cc2ab485580821b72419c19f008240bc38cc09b013a151232fc7190cbd067e279819e90630af4012482987ee1062102ce771ca236c46f082051d492026192832b11551f5614982088efb3e4404746e59bc639e47298ea7040a36ca1f2cad707ca2bd20cfc37d033d12ee516832b13d9101620484ba870f393c70d821319e5067e18d8527033e098c01a858f045318d41c3419f80820c6c293858f033e02bc0568405046d067e3be807d008201b43ea848d01fe067c222846d008201f412686e50a4e1f1a0cfcf010452067a3eac24d00821b9403e831b0a4e163c1d28023046e0a3404784d50f8f10642ab43e58b1610241f24719842e084466a46e58636149c372854b04c51b96293858f051e056c11b80ad07fa10160118405011e20ca36bc8311052124c40f46d5936a26444d589810dae1b52196c7190dca0cb23b7c993072a260a033c5bf135a019c4c9476d99e602d46a6471b86460c944e9471995ae2bd422f8b3c8dcb118c2308ac48daf26ac24d899e8cbf38f44118ce28bdf197c2f746cb94460cac4f046bf864a0c8c4ed43838b2a0e0a354c1ab00c119d60d5819e884b10944d6466b918e233422a88d48b6b16d42c2464d95c6139c55c45ff8b863ab22f7ca7d14ea126c75c44e78812139a2f5c96712be25944b084950da910964db8983084a264a2dec8e103f62cd22afc055014a0d640b245218b76244433a451f8b2e2c3228bc93306562522273c39508be3b7a26ac48b0bbd0cde19a8336890b11744ce442190122a7c22e8ade824b0f4c092441b899e147a1f4ccd3042a38021c1c59f0b4228121bbc8390bd50b861a585430bf1096e25085fc84b3107c12d417b86961dbc183415d82ba05ec4d7817b02ba26ec12c82e10b0e05740bd831506522bdc36b8b088653161c522425984b20b842c3815d02f624fc38c845b13310b860bd85ff02bb0b844d9841b0b060574246837708360b8419482b9056a24f42cd89a3099e16242dc87072116108c4cb432987060b844da415d82ba0b8420d82b911ee24f42cd842085c3106c2c182e1091a0ddc194841b0706271c15c85ef12850ca628b841b05720ca447a88f308b619aa194c2e10a2e106c15c838309aa0ca432642e185c2145c20d82b90b120e0c2de86cb07d110c62488f168837106c4d9841b11ee10c424285950843108444944858836162424289971346108c3ea813f1e2a2152242c41b05c226da218c41b0dc9) (ReplayFast.packedGroup 6 0x2f5c0868f3d0c3e017c05e8413191509fe1dd8b7517b2324c08680bd04fd200e09e83c118c520060908c648ffb1a9c4cb47f9912626bc0f088f68fe316444c447eb86ca057213ec4cd124108d600e858f0b22002c1d5420384fa0b1c11a82028fd3169440a47e78322062c41e40518b220c6c02847e583c227aa2ffc5ff1dbd0b662c2850503aa0b6214dc00f05350b6614882d9040d0a261ff82888bc7065c2f147e38b1e15a429581188fbf069419f878f036a0f2a069cbe901a63daa3a2c46d089513862ec85dd04cd103620f84cf073613841e6840c8a6b1d1423185348fb7011422147cb905a10747b047c7884627920bdc071051e05ea3dfc28f046d1c8e2d281fb0e4507b641c81ec8f7307844de479f927e0784475464b8072192a16bc20d04120b5c0ea428b801a0a2a17fc2b705fd0a2e01083a683a7074c145820682af055c43b84f48c5b14a43164293852608323c8c489082613ba3c6c6890e591b96188830b031605ea271c4cf0d061a2c37284e28efb162442d47738a521d5a386c18f1f9d1b5e0ea820a8d9301c403682610ea1042e0c3844d02151aa61b685de8d3f11cc794467b8d561a7a2e0c5291e8113fe27f87330f4613fc2e08497020e1eca2e0c81b002e275227fc017100213fc40f87a308b6201438786a50dae12da27fc51310750ba62c18308826704cc2d486d7020d04ce27f8f2d0b8219ec2ba845105d204ca33dc4ff1e5a17042ba867b10351a3641c85708cf7114417486a88b831e8c2e0810714a21a322e0c4ff0cf61b243d180a7014a1c3440d85a90b5a0d6c3be881f064a005c3df84790b823a8a386c70d0cf61e8c24988248e1b1e8c24b85a90b5a16ac3e580170f7e11e424b883500ae01543e387728d931e8c3f381070b521fa424b87e28cf719ec3d1879d09261e7a33dc67b0f450ba624682e88cf7164c36444ff8f3a1e8c3f287b90fb6164c2d787a90b621e3424887df08b616e4382867b0e1a1a2427f831f06721e4415b82ca89ff17f429684fe8fcb164c3ed87a30f3a116c2dc845b1ed91f7e0fd87528f731f6c3d1879d08b602a405284ad0f72125c02b8e5f00aa37141518eb9058e0bb43c647db8f461ecc3ce81070b52125c3dc46d78f461b5c24b849510191dce6d187728f8f015c24b844d106a1dcc0fd8e5c8f7f1fac24b88008f0f12347ab477d8f82125c3e5476f80ae01543b6c5810ae60b9a3b0c63109f91c8e15b832105951c5636986e70caa1b9656a81df043a098a36acb5109e91af61c783c68d5304cc4058453105d0236248808c8d0b171c41046358b5a0bc4342460b809e182a100c3b3005a017a001c05d000608022f3c4d502b915ee2c4866c8a7f12d431585ec893316a42fb82950de110a62a48f6a874b01141d2417b81a221fa075c5f9051e05ec18580eb02b10f3e14a83ce87cb11b40ff43cb8a820f2a1e7c18f06af06dc058432d850e2d2216ac4a102350a261448724845f0d0c1a080b0845315d42bb80ee840b0c8c4a5416f81421d82033c5810ae60b92017c507005d01062148f08805f01040d68499063600bc102822900ce10940f281e7091a28240b7855f0af508a624680ff0272112a0b7c1ad02de1264020831b00ce081421281e5005e28240f3848d0af5081624c831b005e0104246839d0a4e163c279826b0bbe06241ea863482df0d5c52a4067805e12342f340338a7e08da017c50709320c6c0208527005e099c13581cd006606bc117403389320104293831b005e09ac0f3826710f605bc11c81610b1e135423d864107ca12942998e9d1cd2358c19686a91a2500be24c831b008200cc0338205035e191c24c831b0a4e00ba102c5270b1e0f3c2124067891605bc1f280330082155423d8641094a019c102403389e6126418d80410a4e163c01983cf0da900ce01985270932010418d84eb033e134a0a9c715152500ce24c80330a4e010418d8269045a122c43d8f4f02de1ff411c81ad02c2163c275818908f6190411482d502a500be2c7847b0c8200ba0b7c1af02dd1a46819808e82df010424c831b02de1a4436a81e50a4e163c23d8641045e099c323802e845f08bc35e46d5884a149c13480710b1e13ac0cf8fa10bbd1a460b785e78932149c5a9432d842a02d20b7c499063608e4020852702c2122c0b785e708f619046a6832d03ca1af43238cf300ca13cc2aa8722865b149c19684248bd713640cf45e782de122c02085e7006611ec3208d4d1d7a0f747574357802e0d5c43687f880670f4c01945e7893205bc245831b0082149c0b0847b0c8213cc196c23904d209ac43d8189045333cc70d876d0426393a0b7c48b0c8206b424582290082126418d85e7084a05bc29385eb03ca1af414b869082df0cb40b746bd84ce08dc04d80af051e1f1a212c52704d209ac27a82a909b208da114c48b04521092326c493096d08a624c831b035a0bd424582b902da0c2418f822882df05bc40145e78c9a126418d80410a4e179c01184f309a51a46606840a8bcf193424c831b0082179a326cf4f035a12642c782d50c99147e0c1851e85ab0bd415c85cf06360e1416a816d061119361d283d5001e00240f384eb02a710ac0a945e78a4e0e9400781e709a709a413582a9046d054e24c80410a4e0c6c13582af04d208ac0d682f50572179c24585cf0b1e16142aa854b02a5))) (q (q (ReplayFast.packedGroup 6 0xe4c4e3859908ba25fc288850d036e06e44dd8899138225b42dd87070e221b4c34c83ad06c60da447e829704ee155c4ac83cb064627221c9c51312fe0e4c28789ba8727267428589c1099a168c39d86d10cf213f444c81fb0c6a250a186c99d03220c344e485271376162429485db09221ec44d484af084602bc0dc896d150219cc18f83230d4625643858482861b128c3d687b1061a150c2f880f0861b06e4186831f12da149c4dd85890cb10c3629389bb0c9e1dd43c789c107ea271a17cc8051339040e0818eee82130c5c084424780f219bc12342e58b12162c54d42c384d6098418987be85470b94173829101ad09e62668b8a83af075c2fd42559ee60b2a126c33903ae1d02103c45b10090806191888283c7140c14941d786f60a242fc41d592f6071e1cd8972838721740e183951181070e1cd885c8383032439c4093812617ea0cfc321065629b20ccc095013e06f2071c0e302b105ae0b5819908e62c420ccc16b033211cc2724199833205ac2448451033e11cc20487971659067e2398b3c833305ac2398b4a82fb1574307416b8b0e114436141698e36278a0a9c3fd0f7505062998b3c825f12940ce864e822716644ca411195220c1a087c5750b060b92084c2ad06f5040e1d98d0281e30b541ab40e188ae2d72040c0c70101036e14a872681af075410440b387ee02ca05ec7c302d60c3a048c7d7046d020e0cc811680cb014c06580b080bf02c41e581110235016e50c8a8b0642296a022c04513d20cac5144045864a0c8c4eb402b8976054a009c02303ae067c1d54007903e0ab42c68c6505ea0b0c009824d00da024400385670ade0abc1548239025a04e409080450962069c0d7805f02b20c3401582eb17360f9c208882d17be016c63f8ca701ae02f4623806904f100ae258856705a21c34015875305aa18e2015c02b042630cc2aa854b185e30dc1f6808480bf2ed45d5805f02b22eb202fc1c30586194431f8645203e3ee431b8064808b31942c682ad024204e409682f50586004c1268091055e08e40228bc7176a2eac22981c300be05840b48bad0ca2036c32282f91f7201965dd82d101062ec202fc0cf0dd605f40c78bad021e2eec31f901f0c6d011663281391046325a009c0910056001c15680e1002602f402f86191fe601145cb8139025a2e145d280f108a606bc2c682f50586048407d8b870ca22e22022c01307be0f6c02280e1047201940038103025a004c1ed83df177a0df45e0410382c2058c07d8bf0808b318c1be8c688027038400385910472044c097810300220114084855507aa004a097c16100ca0422089c1130aaa2f0a089c0e1000e08e42aa8ba100ca05840b18bf701f7062c0ac40e18aaa324c1d980e0812303ec5ce811301f6303c12481c701220f6c1ef83d51911004e0098c8a8227155464941098aaa2e8207dc255181d03861d780d590363212048c58f0b22022e02383aa809b0114081401387ba3282003c013025a001a009c007103e0ab4157858f06ce3024015804d002600641eb83e701f604bc0de8c71096210440428c6c809b02b400380e101c62fb42c783671812207c0098019003e0aa431c8bd30ace15bc1728c5f040e308410981c10281001e089808b0246163c1b38c0f01aa163c40f808b0552004c00c83d70c3e19242b68021001a007c2c88725000e0ea42a58bd9009a18641008c84809b16342c7851507ce3fcc34d8c9d09ee15ac2b3837f058604240488187030a14e4151876b0b1a2602003c81f00560354010800d003e163c2c882a904720ebc02f861b075614341048c270ca600ac0268591042607040f18c8507360e4c3af80068e4b022c009801907ae187c6494649817a04e4636461f8b1a1644207841108f5022e2b6881f00b2163c1b380d5055a305401586490586045409e8bdf00b6042479e861f0116017c05e8555194d022e40f8021001a163c2c883af0752155464683b3194d016e16180910116061402d8c7f05a230ca324c58d0c9115b640f801300320abc15482ad0e4a209405881138ade15b4089818b01dd20962c68591081e1044320472588a2163c1b380130032175411c88250962132c39283e7105a2ebc5e1802b010920b60148c93010b02f404248258b1a164432083af0ade15b441280ef0242208c5dc48258dd605840b48065170a208e22980f0903f2dd43f8c13518c9114e2c685910fe2114c22d89908fe316343f884571369071e0118011038d206e2c7859107452056263851c901b0c94438480b93fa290c1908a708fb32934503832114f512b61fb838909591aee065862f80760182315c62b1e5d01ce10f807300da01c403780791a76347c1e681450fb10e2e2c3838a870301b4038838088d311a40ff41ed83da18ba305c3cd0d76120213cc2790c15200e2c48afe900305146ee442f80da01c411fc42f047e32c411d8cb4847f08f411f8cca8143028404f800106a51ff600e800b074d1d2603b857180e201bc185c311061510be6598cc9048233721bbc52b07421d22062c269018a3f9a13fc32306ee15c2086c39b132103d609182e481e303c42c685910ffa2612079c0bd0176315a078c1b908a203c42c68591100203cc17a8985133e10bc231880312e903ce161880108a206bc078858d0b2226144cf884d085e118c07a80f312ea200c09a827f16e2) (ReplayFast.packedGroup 6 0x2a2070c5b30bf102a6146801581c200544bd85a905aa0b8405484a300121e641ab40a980122fa4378834d036e0f2c3f780a90ff50fa636f87e881c326044bd82e50cc21ab407089748753124c1d4427584ea14c40434243873619842b286ad0aba183c1214329957e1a54555428d95962af41948aa882fb05f42b2424395861a5455740e7899a039a112c4cd056e16940fd87790fe6089210cc9f10c8a217a073c2b70b4a0864073417f846e1efc14685f8826727ac12186da802b0054172817f152e2a6c54f813308620f341f48be882ff0054172817f08422edc55b4421873602a413e850b15990bee1788f2882ff2ad420f817f0e9a124478b8ac882ff2ad420f8ac7159213440bf843117d105fe1e687828267108c54a401585ca005455a8a971572198435680e11549005600a82e502660bec54f8aa1079a19cc351817f153a1d3424884810aba282a17dc2fb0e9a12441cd840d15a6108439742fb85ca0bea1f4c52d10050bee20f839b07d20f34267840d0e86081c24886d10d0614b42fb8f690cfe164c537852305f618121f4c27d1599081e1e6861c826700541728a9b1596107c56483cd0dfe3c5c248874d158e165c2688b8d0c05005651a8a3b146628bc1cd80150e5d02a61cd83cd081a1fcc30e40a58b2e282a02bc3a10f0a1122029caa107362b2a00bcb8b10222d7200aca3108ae28ba004c01700120bcc004805302661d742e240098ea61c8402984ff001204cc02b400980a61ecc00b84ff0fea04cc3d1874f014a16e438786a5002e002400a84b7092217ec1b987090f2d02963d1845b0f39015e00b80a9014a0dc4415405584222d8a029c1b9002f014c226801700aa0bc43d985470f4a1c8423884750f46165c370879a80a71d4c3ce855f0f460054004801700aa151c0f782f100ae014c3d9820708b61c4434c865b0bce0fa232dc3690f29179e02b8053042e084466d455f802e0154178844d0b461ecc390805308260f1c1c785470f4a0c1406e444d889a1ea22a3c5110e41140618d8262889b1434390405580aa1c820a1c44d1b75029e22d83a880ab050c00bc795002e161c02b8055014e059418f8658814f005c3a78a0a812f166450540178f66015c02a801705421dbc162855f0eba3ca200bc795014e0294289809706b614042858017064a295200bc01700ae1fdc32d87588a03144c5cc41078b56171204bcf290b52163428080a5012e002400a850f08ee041c248809317d2152c2a381bd03de15a42f3831504d51e5e02b80530cbd1dde209855689df122427747758912132a3b5c21719b51d7e2268db8849b0c4419c884504991d3e2cc859b0f81024614680908e6b12342254727819204dc317844a8c3b1d0c30e841a80df01bc39a472583aa0e544c5470d812a0182121c67104850d762fb835c865f00e4197806101361f440e58be48e170c4c18347098a2207ba226cecf089a3b32197c511065d1c1607e84468ddb17e425746eb831e06f2361c03903dd0cbe01c832e8d67064426540f98bf603e4265406385e216b4031469b807e07ba187c4170aad0446088830e8c1b01c4306468f892a124c558468186720c44183467b913a0784480466f9a6638fc11e8e36851317e414485fa8ca711346da43b988aa3d4433d83b88ca3167424a85ec84ab09541b14645828a1912326c7d30e45192607388df0e451916190868101cd18fe4068a3c8c6f032406f462d9c363a341088e4e86b301b4130432d865a0d62311c20910f60a14130457d821e0a4415043ef864a0c8c49842ff87de2572151c3210cb1039e19082fe80b716041514045808a016a048c5770ade15f42c180908107039c04141f9892607e230fc3830b4e287a0fcc42303f21f1a080c533165903f607e81010049186e4228f5e81f3034407c46198b3e2ff228fc0ab0a3d070602981c08adb0ab431644fd8b6e13f20bbc52902ed0d2e063822281d70d2c075453f8a52134a29cc527173d147e1a0877689fb165428f4177862e05da259c311096513965528abb092e2aca25dc1eb03de073427044858186088a241c58713550a862ba82a08207040c24183b507623402241ced7076e33ea081c1031db1114e4868eb4889f0a4410640dd81ba26cc18689c7133a116c2cc85b90e1e1a9432689a888171a3c77e43fd892e14fa028c52900a10fd624b81ec87db169c26681fb09f90f3e29d8406861b144c18643a99eda20121c9c4950a7d0e46266873a84cb167c1918709107217b2074c0e904ca111217cc4cd0fd107f62c781fc81f30fe406d40dd8f5a1ec417c839301ba271c3e786f1079e2fa206ec3a905f20e4c07c897f037203744b684cb133a11742a485f70bfa16c418f83908753114417c83930e9a270407c897f08ee11b44e3899d131e1d3c21943938726271c07c897f090a0ea2186c30d12fd0f9e2948f3e861b143c28589bb138207462c484cd03a21cea06ec0f912fe0be4244898f1352118c1ca80dd0d421c3c7c489c10e9a0c3207cc47508260be42658489131e144c4e3850d0a22270407c89ba8757164431143a98dda2722186c40b13910be61c989c7133a166430782f908260ea44bf42f98726271c17c830d100e263a186c2f9061a26721d4c393090a271a17cc393138e0be438286b3092226744d485990846113a186c7b10f5a0c340c884890b22)) (q (ReplayFast.packedGroup 6 0x148e176810885071c843f981b909f61fbc141852282bf0b340af44fb8fe606e439985ee850713ec14145b78b6e00ba3f9c5070e421fcc0dc87f7834a1fd639e8369094d1fce27e860e8fdf0c445b741d7867e16c40eb47eb8a3e08ca3f4c73313051f8e4ca814510991f7e70d8cf3042e3a323ecc7d908ca21ca3eec035031209823edc5dd04d51f664cb845d12f11f4e7088e4504223a1a0c6c13d031a045a3e6c0c90c5d1f061208d5a8dfb031437e809b046d089611287c28d2b1a5411b47bb8a2200ba043c0870e3209d23d9c54902051ec603684e70a421b223d6c58503ba090a270c6e309c10ace7a184a70566028c02f47a987f20fdc2fe47a5908201e444047238062335c1088ce48d7b1af438e45b98b7227aa33ec66d0cfa1c8a3b0c5a503f61d841d642b78b8e1f5c0bf4255856e0952165c21105951e8e0f0814087d3133c38a83e884fb0e6c13e479d8f3a28142d18a1a8f3b16942d38b0a8f3701e448e479783f605146e7474b8b3e167458240538d96014a039c8370e961f743c48073104d08861108fb10bf11e561c2804a89f71174232881283b7133427d40e3832a076c07147878b1209f2071c6f30f06038a0cacf45032a038a3c1c0ab046206523bfcad3079a2ae20cac307032a3d12074c18d01d11de67628ecd076a33da3b7cecd1d8a0ec4765471b815e29da1c6caf315e214bc57a432b8aea15cc1c641698fb205a4195871b1449031606282628d970e5c1ca8aee8a67202c3658323064a27420a0c5891699040629981410202124c588476b8a4e13d23aec39515c91d6627985148eab1ce44724753866e05d23a7c48d07450f4e81983d302351cfe29384d909e91a3e3a78eb68cef298475b44e789ce1dfc66982151c1d139e721876b1c010a961d18102853f0e8c229405d84e20172141c7fb0f9a1dec39f80730fdd02ee1a0805e80bb02ec10a82a520fa0172001c0bb04e20a7c33b904720a2000a124c2490505139648c84e7124d0c8619084e50d1e2b12014c029004e34523a7ca4f19d91ce61e688dc8e6b0784099472f815e40d21dcc39507711c8650785870cda1c1c43385ba8e1f134429787e88dab14a44e6467f8aee1efc04885f88c3f17742ed86d488c300d40c4826a88b711844c2845b1311180e1ba82930aad09ee1ba820d052609ea2e8c48d0a221c3a2e6c88903c223b227fc5c700a11126209844880430064010430d868e0c32277c5c90c05028619c80a085b7166430f40138396004a048c3030121020e16d8082839317442e6826b039209a2240c571090103ae05580ea8027003c009420381861f8a0c2c18504050eae29483aa874b16141c2843b074911862308b7e8893128c2774155862e14a433f856c80430c4c010800d09fe112411581550161166e2cb85990b36280a388c67f04c51c3e342802e8e13030c1334705879a087c03c8d3a8e070dec0d2828c8dcb0c6c0fe46e18b32165c4cd46ad8b620bb4171434f869e150c3c746958136088a1b5c36b0bbd19961cf866480f73cdc03d468387123e0a33fc65704cd19d62498b3685af0a1416b465b813a02b40de43298b620d44194464986462a02322c3cd179918fe1a8863e821f043c06b4545815a15120fac1f51581173e2c885850b9e111231fc40f082a02c228cc51905c50b9e09c812305cd0d161a28347016118e6131869b04cd18763ed84448c2f067405843698e7a0ffc20340db836e036a19ec33d01610c86272849509362a9a0cfc49503d9039e07389df01ce067c51040e78c7e0c8440689f4802b00542f38f8d01cd0c3615c819b032e02f4175422581ca0baa10cc5891241039e073897b12be16242e5869906d2222c14c88ee81cf179c073897b12be162418985290cb2199c18f8f6b0a5a152c271830c81cf179c00a806312be039c4bd8219126a1624190888b097223ba10cc5891442273c456890b03c20a642e58f190cc60c7c77c864f146d039e00a85e712f6018c2e380510a16252c425893512ee051410c822501cd18362538092843308645344225828a1624324822508462992073c589116a228c45e88c30846039a302c5910f0d179e2f389808c0701440ae45e7812e25d21d4c45b075116e6368867f15a916ce121844481f303e42fb455f828a3c2a1a9c75506a5121e04d8f2687b70dcc14443d9890e157c1ed83d91a89157e75583df1a91121e6a58ebb07ba3ab2050c33f014208ba194c4a30bf50b0616085fa85cb23044628207117d0ac61c78734855716a407c8be884b7113417341a985620aac0d483cb04b602c20d8c3390ae206c40d083cb064e17f41fb87ea81c30ce4070874083ab17e42bb8680802b00544b940a983c20eb414c8486802b0054054897b05ca198435886ad03aa142c19441d583aa294a004c0090c1901be004806e849b002412640f9801203e22a3c0090e090a26004828881fb002407e41d78012075a078c00901e1036e00480da80bf002402f45318012185a1f9c00907e5148e00487de81a70024069417b801205ea27fc00913dd08be004822e879700241e5448180121b9222bc0090ce90cde0048336889b002441842bf80120afa224c009109d10c600487388843002438143d7801218e21abc00907ad095e0048256851b00247ae40b1801202c2012c0090049090e0048f008153005432082e50486) (ReplayFast.packedGroup 6 0xc2e44781e111e50bf624582dc85cb08342d7878a811b165c04642a5898620a212bc41909120e8a128c45b0cfd07c61ff80b083b3143c1d1419b8a2a1554279865e800b16a45f480050bf1058e7cc82270855054e82c82fc8013108400486ec823f12243a24021804202c40ac822b0615039e37a834f03b20da439e817f04420bac0cd81cd04ae05da060c2a5002902362d2859d143d02162c385110a0e24b42dd40298996122c16e80290996122c2ee85d90eea14b404281df011a18dc060850f0a9607ac384821d12f616e406e40c18f6613cc1d1408d818202140ef877513562644046841f04a20372060c085005226f44c0863709e61eca046c775132200a44c08395099626ac20f848b10ae1d1c06e83cd0dfe19cc0b1869d07c50216042808d137a1dd40148085011a014c29689ab040e0372046c0290a96023400a80c10eea142c2968635052613ec0e182e48183132c24585dd0bb20324060806104d606e409a811f0c6a003c00685c50aee25d4379835501ce050e0a1875e811b132c014854b0eea0e8c24585dd0bb2040c06480c100c209ac0dc81a7026a18d4007800b001a0f2c2e285770de60d543b78169008a14cc24e80dc810b143c3ba85eb0a0e1f54014854b1302021440b881f0e46226a042c4cb0bb2122c014854b1302301c081804d818204d41ec4029809a00a426585b70916121404282dd0bba17642a5851104d6144c3488e28809b132c24585b7090a02142ee85d90eea152c16e851104d6144c34884e88053132c2db81530916121404287750f720b74258851103e2144c1e0804d0d22023466780291c491ee6265848b0b6e121404285dd0bb2152c13545b7836e132c245808505ba17742ec85110a260f1c2db81350a9609ac3488e14810b152c265848b0bba17643ba8511004607ac0458709039a07bc01c83c6805300a40424619892e29fc30c461787ee185a280c5290a011ebe2c487ae8c17108c30546918d22226a274c991135613a44de46918f7223fa0a4c0110292171c2e48061013a3e74348482b8a0e1c62346c68d0401209615c870a904716244bd481f9c4e38941db8cce902f03240c047e98a1e14443f489808b7716ec488859715a10816102895e85af079c0f2802480cf15cc2c082d700cd06262888527102613d41de81890aad204e32186470aad187e5678ad70a5e2b4a2e6c5cd12d1156e07f82b18ab60ac4428423382ba08ca12ecb27141a07ec46e421193e6229c18b82f50636176c28a825d0c3e38541088e490f060d2c30142118426084467681891d11187e18b82f5114e09742ed87c909b213d475484d7072a27ec07e861e84bb094c12e830109e63a246a38e491d5208541ef8ced0c863ad237cc29b0df1204628780149013063c0c886f08ca739741088e268287194c0a1454d901221a2069c54d01a520367a188288f07074c1ba82608de71e0c0ac86f28e03026c38042438486111a405cd5b1c4e090474c4807889e0a4c7b542bd857a3d62335c66b100d091e43082471225201e46388cd0f9a2352123c299048d2016268855c900710241dc47fb84ae09aa3f2c52b10f608240ab809b0e21012602484f48fc73bc468283b31db5136629584d903ca13d21bbc57f06ee090a384c7090e211f361ca88da8f97125c27c460b8926182a0afc361063212ba009c52702ae004c10441478a4e163c0af81468bd3134430544f98b3e17a43c684f887e716644cc425b8072049c12d404980920fca3d7c58b13151b960e586e48ecf0f346af45618aca158410c41d7862e075a3b0c89103c223d2087c5ad0b1a043c0b2443587321c9a128c251086909f62c4827c88170e5c2058390893b107422a849c8ebb095c133472788be1674353c4970f9519fe4da86a7132112ae2d884aa87370e6c33f4345868a008238bc6af01b904f63e6813c8dcb1f5443b855682ab06d40aa454581561512370ca1301b912ae1a484aa86b301c41ac402380461eba356c1ad05b90396072813c807b00f4269455d89360e0221ac39b086907de03c81f685bb0b74390855d0692282c32786e08abb03742c38a0b0aba16644a789950fc61bfa2adc58717c6156c490467f872e2a722dbc0c104460f1a2afc4cd0ec107660ec867e8a7f171c30240f1834e03c20aac2ad02a9119619f86ac825704ac39343fd8b3e0ff216bc2d705d5118e26883818846182a158c45105610b76399876714150a0e19985228407244438386d30fca03720fac131089505f61cb875c82f3118c1ca817c82e3141c28887210abe171c23281f50a4e0a0c02886e50bd6080c27a857f0b02135c1c0831b149214fc03f817102f20b7401242038b8e01442f5831b1492080c29f42b39e860022141c46503ea1c842af82830a4e200c1a785b10ff60acc08d84568abf16dc0fa4465835e07d6402885109fa1c842c385110dfa07d438b8a0b1ed215742cc859708ca218c2af8af8900b13f439083290b620d3c0788803941616642cb8816889b0e841ce84370b62171c2c7844d09d616123fdc0ad06a23cc45b346fd8b620d245b5878f061a0ffc253403d807a1bf20faca5903e91196523846514611fce2888851141616642cb8aab08c62b723f7c65b07ad13f627e8a0a8bdf02bc7c744fb80621c8c667405b8afe15e402d42838a2206b439084fb080e0cfc291854b0505)))) (q (q (q (ReplayFast.packedGroup 6 0x176434a84d28087010c0f743e984121f4439f42d185a21a3a1ebc4cd0f450e0e225803b0b6507c60c881f085b70e0c16d8b108397072c34d430b89e21182124c30b1331041e1798106842309ac01c84ba820f0f5c28781071332223c7bd89391e52268412488f304220372124c317055a14a406e852f07d1041e289850f07ae041c44588950372102c1294107820e0f5c0dc82530f960372083c50f07ae041c7948f7b128e26fc0fd855f049224021f9ce5d19ae0ed472b43e78b1a0f9c29482ad08b90f5e0dc810707ae143c4dc43d7820e094c1eb83f308b2144c4be43f3820e0f5c79489c50b122d6c12943d7820e266a1e4c44f06ea0dea144c3d705110ace2c4889485631dfc51d8801157103fe07f81af05b903fe22d82b101fe0b72158c2dd07920ac415943c98cca1f62159c3f31415065e2d88313093e0d241e48b6b032e0acc2fc447f879602c42fc82870aad11b65138cf088c716a430640058a963dac143800488c314a40f541c5838a339222ec4c50c8910ce40481bc87db0c6c2db43df86021e0a02dc57300b50f3e2cc8534875b144c40842a581a20a92132c59704c90e2e2cd879c865b01c43d8432987821182071c58101c5016e2b5805a85fb0f043ee4003842a000a177c549101a17da154cad715a6270c4028ab884e716f4508425f89e6088c0bb42498212113c7244225887a0e8a0ebc2ef03ad05e6124897904a626d411281790b0d089605289b1044a094c4da855b05b9094e052850b13610926052850d1361091e29780dc834f0c7c41240a5814a094c123893d01ba134412489af0e761b4433c81a71125092628780a4848f029428780dd09a202944d782470b0e2e2c36c86a10492094e28989788493161c3b18996848f018c052c0a51369089628389ae8407080c4da850f01ba26bc3fc8a1284230eb4318870e8407080c05289b084071c8428389af11ee224c3fc8203079e193c4b383490532254c09980dc8407141c44988f7135e080c4db41a787da265a0cac6031c91060e3cd886482af26ac0ab899e82bf0be43188a5282af1f1c06e414b8026145208dc50f0f750446297870f0f1a2062072c03507b1022e15c8224810b037429789ca8057052c79b40138026144431b850f0a4e00ac2ee848b098e131425e80290aae09240dc80850bee17f42bb85b1031e0bd43898f45032a0392042c50709fa143c01580130a2213cc26384c50c6e040c4c0402b8372004c015854909861324288863709e6143c04285f70b620bd439086771301021601585070a22004c264863709e6143c3f48677025a112c3a380850116270a042c0850e662682042c45d0b7e1c1c35587330866264a015c0130a2218dc27985070a1e149c0158557010a036c4ba818314162602042c50f002602142c785270056155c288863709e6171c2a1825f0222046c17a83290b6206dc06d879900bd046e00984f307b104462938c06810b004c293802b0aae144431b84f30a1e02140db81a701b60f2c3ad87e10ef61ffc14c838a810b149c01585570026144431b84f30a1e077c3dd8bd5010a036e3d9813908a502163dd8511010a091a015c0130a2218dc27985070a1e149c0ab86fb01b6208412980f70056132c09c812302ca1c8422989808057004c27985110c6e152c37d80db1042094c07b8111005617e2088c01309e6144431b86fb01b62084129815e81b718cc31e83df04e500ae2bb824904a60d8407b8227035e044418e40138a1e141c37680db0236004c265877505fa270c3a3808a802706e437682110a4e14442ab80db034e04dc2628139024611b40b880131eca19ac1428ced0ed23922009c5070a4e155c2c7827705520cb400981650e4200aa108c11b01b61bb40dc81a7036e16ec0148475026e04e4091846d0a0e14b4293858f02e217ac4e1826508c609dc3ea832d0b72068c7248165104207ec108446388fe17ac0b885070faa197c335411b81b6069c4f381710a0e270c0dc86ed0a4e155c25e80db034e0a5c248858f095e0c6413b811b08c613e44e5446389a2099458881e90a5e1cda132c59d0b462c4208dc265161d036e37681b9034e06dc283852701b61244260811b0a22118c2fc878f0ae61c8430182f503121a3c7248ced0ed2231a231c6ed0a4e06dc0d380db0922046c2ab84a107ae05c43db411b8a0e14b41e58171138620dc41384631039036e0b886f30bf617dc08d87b701b51bce0dc81710dda141c29385730b6213d4301881705ea39246768e150426226a376c1b9034e06dc0d785070a4e104426181710dda157454685730b6213d42aa854905ea0d2c40b85fd0842113c130865f11ca1e9439c8d568ddb1cc41e8867f89ae13d2045c9cb011626aa2aec1710a0e270c4e589ab01ba1344297855d133d00ae0158e9e848f231c489886114d601e414c8b93048d19ee27d88408c8b131c25e80290aad16ee26284bd005111be3cf8884874f19ec4df42df85be035a045c64501b9011e02383a708de022a132cb4b151e099452f45b991d222dc13f88b08b6f01fc13345878b0e16dc57245878b72144c2c345b98b0e2a6428581d115cd16de28785868b4b08740aa41fd8b8e0c5c0fe81b5034a0f2c2fe83650a220fdc40a45878b0e2ba2073c2ad0a520c5c19f83690e7a16c41a7819101ce1d722c3ca0b0b322b62274c50b100d) (ReplayFast.packedGroup 6 0x6288806b0a1e00b400085270026141c0f98019007e00ac17785570dca14b402b80730c6e040a039c9d901b61bbc09d825b08c100ae2938507000207cc00c803f00d6143c016801302e213d439f89c300e60bbc2ab80810a5a00aa040c5570faa036c377812702761db423040738afe1c7c22184470bba038c03980fc8033149c283850f00d600b400983a1073a1d640b880190102025c37786dd0232020c2ab8f43052614b402b82d10bf5025e283875902e2004c4c088ff02f2267c22c880a8113235447086bf08b23bba041c17109f6226a00cc759003601c400c806d012a1dc43c4816f030200c411f40818b8e00b42c784eb086e1614287801308a2141c3ac817113860e741d0800100d6113415f838b05ea1b5c1108e4903f207ec32f89070dde01be744837b1a8d01ae01680010026152c18c836100bb129c2fb405792ea025c01589c2805b00040f985af0ae616c42d482f50e4215d4009802d0b5e16a42d885f1052639241d48eb8805b144417a87210026062401684f306021c7c7248bd5075211844068eb8805b3acc3aa8e1519da084c10b8e4906ea3a22015c97515a61344035400180020e7c1d085270a7e004c2e3858f0a0e143c275875902e200ac2ba858309e202ac3f580730f5a1fdc106402b80560004275839f0a4e004c2e3858f005a16142e380570bba1aa416040578b8e177c21e82c101060dc409e402d802602ac293853f0aee00b425986810462007c0d28158805b00040158817002602ac2e3858f0b620b942bb837d073e141c287875902e2149c29f83a101120e743f580731086009402b85dd087a00b42a0854b0be6093c0da806f01dd00b62d880ab1386017433d8557071220347e585fd045204bc0908e49056200b444f405d8f7a0dcc0d440578a4e0004287839f0a0e1d640b880130056205c05585c70b1e16c41728593088a11440fc8057028e171c32f855706d620342fe40578a9613ea015c5270a7e0004287839f0a0e1d640b8858f08821d5c00983a101121fac1be8280800300042a0802b036a028201fc4270c4900b622c82728057004c16080010ae6164c2d485110ed6282c4c08637004f152406d40018a4e004c055819300020ce40ea4001802602ac28383e9080e149c0c9853f0a1e00fc1c580570a221dac40980010aae020401582cd141617f420389c3025e07a412e835f004e33ec5aa8cb6804f0174013802d1aa10176126805d0cde249a12ece931a7e0f7474a402b80262032000c001068600ac2fe40018aaa101c000828d00560b34200402b802602ac29380570ed61bec203850f0a0e14fc1c581930056282c140403f807e015e2b985f7005617e41a184070002004c05585270a7e3d0c02f861706de09d41ec403f880e143c293853f002602ac28381930a221dac3c2803f07160b3402b834306e6155c406835d0aea111c228860f050107a652b8b2904ba248c10f8e36825f21940f4812e849b124c6828e9b00ba397a0fcc8dd11ca23540fc88e080af149c3c285f90aea015c22385dd027206a2055c0ab015e0d042a18326838f154c262406980d23e8a0bac0950c5d05be0b7820880131284004415f8026065a097c16115f613dc46a833f06860ce42278a051f961e5c525411389b205d2069c52f02bd03061cb81c6817711cc0834077892a126c4ff400589be00140f587610176178403b80050a120d8418c81131c2a034c2d485510b8611fc065881e817701dc00284df12ca23d40f5876111220a6470540779012041c00280770376130427c40778b52142c00284df03d6041c3fa880705e6093409b807707b6197c44840b38b86114a002c55b0bc202cc40485a905aa14a408983af09be1634002847704ee0c4c24486d501820d5c108400581761784059855b0a52044c2d486350a1600142ab852d0a8604bc49d89a7072e057a097c76501e102ee05985c707cd02ce2f08113016604bc4ca81790816269a059c0b30f4202ea059c2f1016502ee2f08113075e1a1c2ad85a909be118c04e80bb0166170c24c84ff0865126609a80c088c71784089855b09be0d5c23185c30165118e29484a709320ebc2c6810708c609dc189821102061be43fd4211806a08422afc54917d1156e2f081130a630ebc2a482a517d102ce79485310a923dac5f4819d016514c6437869f0bc2044c1d784df0746039422943c98b863922089c9ad02260f2400a8513135513e63e780a10de104be097874c879314444088ab88227044c505437b847a09047014203893e1b0a0d4c5b106f61d240d485b1040612442fe87490a821c0a1d4c9c304ba09cc24984f8840716a41d4889b0b5e16c42d483c91c920ea408485930a62080c29ac1fb12890ea62d885930b5e16a429880a702f1080e2d485af1386080c1d489a68a630f244cd8a0b09f3281451588d489e31d0407083110bc500864228020854f1c3c36f86890dce1cb435a407990ae01e447f428181ba215c4d5895b0e0a23fa035cab915a6182c561406981ba0a040358069054e1c1c37384f10f56188406e44f18a0e1e9a269c6570dc6141c33444c98026123a153c2a7098b03fc2df44bd8b12172a19ec477020d0a9e3da850f054d06860d0853086770cec19e40bb86860ab429480ba897714a41568708893f4174135448b8ee228ac3e4446185ea0f6222dc5d9018a)) (q (ReplayFast.packedGroup 6 0x4c017802d130219044c88a73135500be00980270a1e14440bc8981133e102422c80b90d063242015c02b004e143c28384fd1386272c2ce896f12b6021413f402b8056027428880130a3a00ac157802e8057141c01584f303ca046c18987e50a22143c01380130cae00ec04f80ad071240cc2308347068a022c19582d68077046c0138013037900be29585570a0e1c6401d402b8a22143c283801302e201ec01e831b0ba200bc2f5802b0c8211ec2e385b1069e057c1778209007e139c2a5878f1302163c081868f09d63d3c1678794807f14ac1948035084900f6283850f02e2270c00980a50a1e05c428889810a1e05c44cf8409007a01ec01f878f0a960d642a485110a1e004c22c8eef1d6a11ec226813b01b500fe287855c807b004c013850f0a2205c418f803d007e01245438a930d9a29e420483fc8093004c013850f0a2205c418f803d007e141c4e18363014a267c34b86a508b2101201fca6b15862b5c3138974807b143c0b88511130200f4275807b069216c42e38511007e004c2c7804900ca10fc21d83a505de0adc16782fd0d1d01962ee803d007e01ec013801300ca06641d0844d0b650196283850f02e200f4275807b0b62144401f80270026006c15d844d05de022403282fd05a20772032c87b049613ec32d81c080930e842e3852b0b1e1a1422d80c508721f5a01ec07b069e0d242d885070a5600fc26c876b07d215fc2c082e70886111c2ee803c807f01ec283850f02e2144400985eb0056190423d87c5007e0d241a880650226012401a8261019e3ada032c07b007e0d441a485b10a0e17ac3e285110026143c23d864102e200ac0bf82fd0093139c0678386807f144418f8027002605c428785070056190423d85eb0f8a01242958081007e01940cc87ee8093143c283817113860994288807b004e004c024803509ce0a5c2aa806b00ce187a040c34b0cd2088a03dc50f004e0bd429580130a0e144413d807b102e01ec0b885110a1e141c0098e4904e60204041831b0ba200aa041c511002605c4287850700f6392413980810d7e009c3418eb4810339244e181fb033627cc204846c80f7141c26c820b0a1e009c17a81711c92270c039c5351135012629580130a22136401f80650aaa0a5c3b581c90a0e188c08d82dd0a1e009c0398049063e01ec03540498ae61604024406580ca098203dc5110ed6135c2b9858102360b74287850700261554040807b1f6617bc024c04905c5020616e861f0afe0f6403381310276111c32088d90719019e25281010fc501262b985810afe163c28c80670252047408a81030ffe0122039c11b05ba143c2838265138501ae4e5863b12dd019613583130aae1c0411b403f8a960b0a01dc0270236141c00985450379009e3c9802700ca00ec19d8522807714ac156803b0aae00fc41540658a560ab401d8557004e0a0c01f811b062e027402bc7110f7e012e0078fe7093d00ee0138511050600fc08d82ad062e004c295806509b21c0401d809d046e1c4201dc51100261472013c5110a1e01ac01d802706ca01ac0f3806509b200fc08d8013062e1e4c295858f0bbe012c0848139025a015a025c04b007e046c295858f062e177c013836500d613b403284d90a0e143c00987930122123c1bb85b480d7009c1b2806509b2100c01f811b0a1e141c02580130a2205e418b852b0b1e05dc27a80c70afe15e42c085df053a3f9c24782dd0e020e240068447138608dc0ac845102d60234184831f0726283446e82a71651019601f811b09e60d2c0bb4027804e13cc0bb8549007e046c283852b0cd2097a013c51100ca14ac156803f00960a3c08d83170f26004c2c784d9004e04ec098803502ee053c0f385df00af090c2474027804e015a032c057007e141c2a4811b0a221c6412f845300bb18dc01a817680af144401f85070a5a143c009817912ea0c8405382a8809700fc15683170a5615b413385070236195c3718668807f1e4c0fe83390a561e4c15681fd068600fc2ab81b5079500fe3c9804b0026163c2e0852b0b8e18140fe80ab007e3f5c0bb834b0225012e0d6858f0992170201fc2ad09c215b201dc2ad0a56171c166802f011e134c7ed402d89fe000200ec50f00ca16c400085c70b1e007401684ed044e3e64025402d8b62020400e8013069e000428886410a0e00b401d8527010500ee00d89d904121194284832c805b1444016800b0e1900b60168511006a02042d8806b0442004c00086410a4e017c06680cb007613b4290817109ca260201dc527005a00742d880010b8e163c2c2816309e900b6288801d0b6200042e3858f007605ca00ec5110b62171c2c785830b0200740c4864b00e6150404a802c803b004c2d885810102149c00e805f013a00fc2a5805c807f14442d880130a0e025c27980a11116163c2c180010c82171c1a780d70fda0b3c3c7803f00ad02862d887b30cee0b3c2fc40978a4e02042c085b1003a020e02f809d00590076000800b003a276429c405f869e16c4058805f06d20c62040c35103222d9a039c0df0c5e1daa035c0130df9019600980010a2211ea02bc7b3130100fe00087f2805b026404d80010a22004c287864108f6141c2f58171041208c4015802d0dde0194290891d12321f34489402d8c8211ec14484e68057222c46688d50d7e0ee200cc39d0cfd) (ReplayFast.packedGroup 6 0x2540f740bf88120192053c64f0bf617e44e184910a5a17a2048c06508ee1224095810280e3240444e894712e202a44e2401b872a0192004c4770186144c06780bf0122006c17d81af1e52202403281e30a96029c2d48135036e13ec0a8800900e21d441e540cf8a92030e289850f05f6142c40380650122041c794813517d23dac18f80a7098603dc40f84fb0b9a0acc32c40718a4208fc1db8d5906f63a5a00dc513019e10a403280cf1e52155405380c3003616a407880650186033c7948555014e006c0388091052213ec43a40c7872e0192038c0c3038a029c2d48071018e131c155800901aa39f411d8e2081ab03541da8e830476389a06acccf0476337a038c1c500e2333c1208cb680e301b41da87c11c4d01b671082411aa1006e0e2801b00e201b47fc832d09f61b2421783b506f63542067c0c30199029e048850f03d502460538be9037e0242065c3bb2021029e2a480918196029c23b80cd09e602441d786f8819b040c1e38064819711dc061c1351e51029e05382af014e16a423b85551012143c28982d506ae1ff4032800b00c2040a053c5a906b2029c13080c5036e002423b80f88013128c00440a788ee029c2ec85dd04c60d6426388090186032c25080be819702c4210890e814f11dc2e380a7012212141ac83af055600d40df8102818b17643ed40bf80522fa2052c42709b60292003c00705bd02e60038f5a815b001c15e40ab800e035a053c00702cd029600382d88143001c2b4409f800e1dca04ec0071e7d025e0038384812b001c0e7408b800e177a041c0070b0901a6007801109b9008618b81b5034a0cdc0104005800a01a2040c45300c900160458095010224ec31a808312a205e40408005135a15ec39482011329020e040808309de261c13e850b134d02564488081000a26b404a811101b902564d3850b0101024628980648107020c00989a5010601a416e8589135618d4002893b172226b2047c39900c9022e04180131349022600382768107020428789a5000a020c49d89ad00d205e41fa89948107020428789a5000a26b40bc80630a16144c4c389a7132a10d4032406980d22592040c9ab098a3ce4241866080d301a435689aa80d3041c23b851300ca02ec1298995130e143c28589a5134e00141cc8727135901560f0821a809f162425e8f1904323cec30a85630595001e3f8800680930ec403240078ace001c024804f0a9217e2027c04f00aa001a024c049009e001c20983f7033a129a003c049000e174c2ab83ff009e159c79885370982150c1e3823501e1015620984a50091013e027806500aa0ed406a4055809e01942c7858d0b22206c5b880ff0d95013e5ba8065009212442c7858d0b220e8c40780d507661b2c64984bf147205f2024c58f0b222dd40248065009e0e8c407404f82723192024c049078601242098081192d01260248089192e048c5ec4049800e174c2ab858f009207ac11c82c91932013c0c38007192631445ba8c2701060fac138821500d1012604480070ba6155c2c785d70b1a022c02480550a0621ec131806b181d0126082858d0b22023c04881c700922332048c58f0b1a071c471408f800e174c2ab852d0b1e14ec286850300ca22542c68591011e233424e88e4811f159c2b785910e420bac18f8f07119e0f3c473408b800e174c2ab858f0b1a1644045853b0a1a140c032805511a2235446488d311ae0e642ca83048117163404581c711a9022e00385d30bae015443d8263181e163c124408988a216442ea84cb0b1a0942041c00701e602fc5b44055810601545af821517fd015610b80548107001c5b48c050426307203dc0d10861014e0e38052800f020c0038287050a01ec2b3856f18f5020e1bc8c64810316342c88250800f001c7b2407b800e163417a858f03d63024035c1c70d2101962f3850b12fa179c28780dd010201ec297806b00ca25ec2d2877c81030374041888b0dbe020403d870f1269020e2f3850f0af625ea040c07b0b3a01ac2f3850f12f6208c266808301ba0b4c0408f95043a069a041c24700f5019603d824700f616742f3850f104603744bb8065035a0202032c5e70a1e25ec032858d09aa13bc0608206810308147ca407b80f6260a035c5e70a1e01aa03dc8110bcd01962f3850f00ca25f4294806b91de25ec1eb888a80cb142c2f340158b0e00541d786f700ca27e446581c715de13a42858aed03f6019e1e48e5c802b071c5778513002901962c381c715de0bc428983ad0dee1ebc20483311d6a12442af401780ca06e400b40658b5216c439085af1386019c01e801700ca267c4de89ab021a037424e83cd130201ac0d7869100f20fc2035c413138614a417a80730329019e009801680cb16a40328990802f005c032c5b10e4100f626684d11681005e01e85a9132216a44cf81790b5e270c0328017137901962888803130101264e18017899a005a01ec5a904a1007e19c8571036a06b40dc87e7009215dc34086290a3e0564058801f0f5200f41184049867215c418887410bf203ac0f8403f8a1e144c00a803f054a041c1798f8d026e0a7a01fc03f0a1e144c3788371020e04dc5f4854908a6005201fc6f1020e0db45f4858d0b8e143c1df83a3087a3d6a01ec3cb06c900ee19c84810fce05ea017c62b0ca100b609d825a8057071c015850f0a22))) (q (q (ReplayFast.packedGroup 6 0x25e32c85cc812704fc0e8815e810b00f400e808480bf00f400e805f010b144c039c0dd0126057a02fc5d9007a16c4039878f0bee0d4401984a71e86028c02f40738a9200f4039803b003a14540328063074604dc0594073807600f400e80578b623df428a404d869e00ec2e385c3021d00f601d803d0aee16c42d4803f004e04fc010870b041e021201ec04d007e0224019848f009a00fc019803d00ae202407040578066013401f80570a960abc2fc834d0379015e0198529009a00fc189803d0a260bbc032803b011200ac2e382110aae015c04c868700e6029404b83030c71025e11284410872025c26e85ce80af00cc294803f0a260bbc2ab854105c2015c04f8191016100f6294804d007e0c4c015803b0066009c28a85f90bf6152c01e8f43043a1c42026c033005602740af80dd1426077c01d813f069e1e1c1c7804d0a92155417785f906b218fa026c00501ba00ac04e815f14ba00ec05680e7009a1454066845108e204ec053886b063e2e52026c3d30099027601580330a26019403182f11e520e8c17783d301390296289829a813f17dc2fd834d079500f6296803b0a2604fc06e8a5d007a0b4a049c06b1425015e01583130da900fe01f80570b5200cc160880906a6024a01fc03f00ad027607280b2811b0194030808b81660332039c0b30f65015e01d803300ae149c288827b0116015c015851100ca000400b8221007604fc019808d072a01cc09e8e3509e637da046c13f01ae040c0fd847b0c823972045c03b027e015c015800103be17ac1058511002e08840198073027a190423d8e3a810b0bd40398e4880af00ec09f8a5d00ae01ac0108085021a044c33e8114810b008407b80db0546038a036c4cd0281015e370815e80a7380c694823d1c15012e0368e9280771434002874d0a0e019424880330a16057c06e803b0e861b4436c8f690d3a058c20483e08077031c0af4033800a002406e803b002e00cc2fb84910026057c20681048067002400280dd0076005c1e6813b014e004c0af852d0a7617d420d813f0dd21ac41c88065082611d4019403b800a0024009815f007614b42a1853b027e037426683cd08361ba4358839100ca1e4424885f10702049c078403b8012004c52e803b0f22124433986a3029d00ee004801302be01941cb803b0a52001406e83cd14ba06bc02585f7092219cc78b869d0846051c1f1404b80ca0024009815f0b5e074409f403b81ba002402580210075012e004804b0b5e052c0048575002611a40f5806b025a3852025c3d3000a002400983cd03d601ac711403b801200ec01385f8807700242d885af027e052c209879108921ddc250860305ea05441ab4033805217da013c021063e00ac52e865902290086010800300760ab4013852900a60e8c019810908ba027409a8632806700840dd82ad0a5200cc2ab852d004e00ec0018053004206cc0af83170e22087438e80dc806700840d983170f260ab42948411082e1c440258752804300ec01084030006009c029800502be03743a186d90d3a0f82010c03b004e000c1d1805d08f60332001c03b035a00840dc828301ce12940808027062e0ab41af8529047200cc045821105da12ec67a8e8f0a2a13dc00186f51c9100ce1768c72804306e4002803b062e0ab40138529004200cc2ab829504de145429d853d00ae027c045887d02923f6c7d9808480af09bc18b821100ca04043f1843d019500ce06882ad004e00ec18b8529035a008402b808d013e084408e80dd024a0cd42e48403063e00143c984190e220fe428a822d02ae00cc06580a50aea15fc1bf40cb88820a2c1b8818c814b151c19580a480671144019408d8e5e3e7420c4085806a12a202bc03b004e20343a6851480670e4c0b54021821200ec09c812d036a00840d6802702aa074c28a805702ee088c7f38447001e15d42bf80330a09015e0e6803306ca1c047eb4021834a04240d6803b00ca0c5c3c982ad004e14a417b809f003e0554116821103a614540da8021049e04e427b853d06ca20a4080805700460d9c065815905d2151a02bc2ad06be05dc11183f309f61de40c28dc48077037401d8529055a1ddc1b2840f082a02140d68056810b1e4c0d2822f064d015e15683170a5200ec1b284150e220874286802702be1df4042813e807700ec013815f0a5a0c5c294850d027e0ab438a86df0f26063c0d681b500ae0f2c199808d00e6076a01dc1b5021214a4156850d007614b4013815f062e06b4388821d027204d435e403b862e0ab4294840f082a06b43848057045600ec0ad411d81ba00ac52e8101000a09b408e41678e7601920b1c7c70239057e0e389bc814f071c053403d838e00f2039c1c700e501e60e3807882af071c16d4151838e122a0a7c1c702ad051e0e38182810b071c042413f838e270a09ec1c7027d04ee0e382588203071c080412f838e1492094c1c70f6d049e0e3881c8243071c233411d838e2c0208cc1c7133d04560e3896e8227071c4ad410d838e2512082c1c71321040e0e389fa81ff071c58840fd838e2cf207cc1c7139503de0e388b081e7071c47f40ef838e215a075c1c71135038e0e388b681b7071c45340d7838e2332056c5b106922d9c186864f0572171c3e1802b01da02b40ac402d865e00b206ac0350c8e080a033c45900cd033e22a80648187) (ReplayFast.packedGroup 6 0x76001812b0aea1714096844b003e000c1c7850f0aaa007410580dd004201145c886af127d011601d84fb111100264c2804b0012011401d858712c20fd449b40458002264a004c0030012264c0258937007625844c28325008a16245408004808b0114001404b8006012c31a8586809700ec0018985002a009c4b085ad05e200042e2804b096e1b3c34c8363063e017415c80f480bb00ec4b089930d1a2532025c001092e264a005c00b000500fe2ce859f133500ee00185130006143c001804b00760e8c19e817905e6000401f8985132602fc24b8ead095a3ac201fc0030a160004025833d02f2041c228805d007d017e2cf86a680bb000c08384510ac1012e01d80c10e490116287898a807f26644df874b0d4d00ee05d8002806f0764001402189f60aca009c0030a26000c00284890002123401f8012802f142c00140158a26000a009c4a502f2004c24984951341004e05f8ef0801b143c001c005001a00540008003002600ec09f80d901b900362838003802a001408c800d008a000c0af85890c92044a006c00d01e6057c2c480030b9619c401b80ee8007000c08a4015800203e2001c015002e000c03940158a0e005200cc0c70f0d00560108005002e012c00980010a4e017c00c801507aa021c02e405f8002012c0098005094a00ec7cc801507aa2f5403c876701b9017606e84a5007601e43b3404b827e005c001805e802f000400b87470095005e3a3801680b33ae46ed847d1d65015e4cd849b0ce901562e687f9074e067c2374053805633b2026cded00563312025c0f902f204641288b5a808b06bc006815c8037006c2b2403f81761a0a01ec0270c3100ee09780fd092603fa00bc0170372045201bc1f701d5005e00680f30cda1a4c00b4033876a0192015c3b700c9009e22c8064803f13cc37c401d8a1e0292003c007089d0056000811a800f0a44003400d80020034089800501f2008400a8a5d022a0c8c5408118802b0034009802102f2044c07c80150229005e82d80ea802b1a3408c400d81ba00ac0af8a5d099e199c345800d043a2774002400d8002008452e815f0cc2133c08a80f9004e0c4c18382b5057204342d083250d82001400080f906261724308841f02f20eac082400b877a0f1405b8037026e041c005811f0c121a0a005c3bd001a002c2858555078a190c05b800f026e041c105803500ca143c00a8017003e007409a862c803b01942878455003a258200fc107003e194c22a8961053223c200fcbf90f3e382a00bc065002e115443c81c30095005e0e18ed8802b142c00a88970a1e223413e88d0802b143c006800b0a1615541de83c50c8604dc083801712c2005400ec91715da078414c839b1c11005e000850f001a002c2858555078a190c05b800f026e041c1058017003a246c03283bd140207ec71f82990b9a0e546fd401d8b1628544948b3f15120c9425c4017801a002c28583c5016e003c09b8107041601941cc899b00b2005c52986db0cc6258c02a8904802f07ec09a8e48802b2b6c48a80a913ed00464b188d7064a2292005c00d0a1e00042858555078a02dc321803500ba003c0058037018a188c044813707060ef400a83550021005603281690a6605340224011802204d43e9401183863b12006c5ad05e204dc2e24001800200cc00a803f09de005c287851300ca007c18a85310b521b542e3852907460b8401d801d0356115c3c0808d001a0044034842b01060c0c13480d50115007601f8001003e005c019850f0a2613bc1d1807f00fa023200ac0170a2601942878001002a13fc1d182f10a623ca409b8452802b014c00b850f006600740318014803b00f40298017003a018c478401d809a007414c873501b900f6029801700c6223200ec053002e007401e80631299007600b851300ca143c000803b09fe007451f81d11481014e00b851300ca014c22f8a730009014e0198178803b00cc0cb4017802e00fc029801d007601aa029c00109fe0414015815f007609f409f4017800200cc18a84ef002e00f4294802b004e057c2fc80dd0a5a152c27187470ccd01360268115000200cc010815d007e0d3c1b481290341013600080330a1e013418d86d500a606c40eb803e80a70134000800509fe144c032803312c2014c20f8179155a0372029c001009a13fc4b085130a1e171c300874f00ca00cc541845f072a102429885fe809b143c0008033003e0d3c01e8057009a17340f5823312d2195436d8671129223b406e821f0266091414b807500a5015e0d68000809b00ec4b5403d800200cc0ae401f800200cc0ae803e8003015c036804d003e00f401d80330a2a0bd4000847b0c823ada02bc08500da019402b804d007600cc287880702f224fc4dc81fb00ce2662042c06d00ca0e5c38b406d807a00ec288851300d704fc02fc15f00d601b202bc05f00ae019428980ea80bf03ac287889480af00cc0bc80570816223a02bc03b112d007e026801f007d013601e803b003a021402b833f0a2a041c091804c80af017c2e380930172021401e801d00760c7428a8b6b05720d24042803d003a0d3c2d8803b0b8e015c2e184ab017a03b4055409381ba00ec01e801d010a1e3c1a4840700ca024c18f8099013a173404b855906c623e44aa81530d2502760f582f11c29026601e801d0f1e101c18f85891426)) (q (ReplayFast.packedGroup 6 0x1c00b8074800f000c03880730106091c004806b05f21b7c3698278800b1074067801a800700840098005000e000c01181750895001600a800f003a13bc009800d011207ac00b80010012001425280551c52029c02b8021002e0004004809d041a024400580110a9238ac1238ccf00622272008c00909f60044015401d800206bc00b8009003e00f442980dd00fe00740888846801f00040074023804e004c0018383089602a4317400f8012012c00b800f096201f40138023000a129400a809f006a100c026899b005e281c526864d1139003e025807d005a005400b899b006610b42448065015a00a4261800e80530194014400f801e001422581ff07a200e401b8ed31daa11f46f340398316010201bc1210d6e3fcc7678db502163602019c04d12a627fc581865d048e09fa016c02d006601f40028035894a029c767403380fa019426180ad028500b603e8027002a00a6011802a804b005c12389b9004a16245c8824700e9009612380171281000e0988002804704d4001402180d2000a007c12d0005002e0c780788013022c00140078006009c00983c103e9000e00080070042005c006800b01a2001c031800b0832000c003800f001615540d18009004e021c05780230cbe082436280aa8047001c0318027007d002e0038063001e009c01b808080130034003802700c6000c04385e50046242401680810246000c0038023010e242401685550616068c0f5805b01a2002404680950186002c0b2804700f60fb401d400b841221ec1f6809c8013000c2be87d10541000e00b800700c6003c004800b0002003401282b3113a000c0148033006a070c3368e130e521fe423780970c26223a01ac00109de01f40514033801a01740034029801a068c11c852900a20e8c0e18ceb0346058405a80a11a89000e0128009001e00340d1800703d6008c028800303863aa2012c009001e00340d18007004a07ac0118099000602040028731054a05b402c4025801a001c02e800b001e0034012865f0aaa0202012c20d04161c0414d8080801f04dc0034009800e009c006800f002e002c0128009110a05e4447807307ea0112004ce49000e11440008029001224fc04781791272017c4a3402983f6266c0bc89c507ea01d2012c00b013a0832007c063000d002e0108007802a002c003806e801715540124007806600a4012855500ce15d400b80bb1d6e0124007800d001607ac003888e801f3ae4021800e8067130c012c017001a3ad400a80b3006a00a40128e15007202ec0078097006600fe0e183a31d5100d601a806e80733ad400a80290166009470a80bb001e00fc006846f012e092419280430bda181c39488f911f61b4c2668166804b037c4ec8f99044e00e405480248087126c00240338eea12440f68884805302ec00a80170066002c75a8029006b3adc35d80b68053003401a8093005201ba01ac0df007202a40f74029801614a42ab802907fe00d40ad82608067014c04980b31d6a00cc00685550a521524033806f061e15d4208825707460a6c044804300fa197c051405380a602ec05281d3001a005400b8529039600d43018501069600ca029c0bb00c20f7a024c0350066014c058403380663ada007c0151d6e003c02485551d690126007804901661aec754400f801e01860428066801f024c4e28093113a01dc05c809b01262274006801500ce021c10583010536003c03080330fbd02e605c820d0177021c03340b98126227403bce4903f6024c0338087128d01be0378eb700163ad403b80b780923aa203bc81700df3adc049800d002e019c0598575010e3ad42a7803304f61c0401b838905360a2c72480790026187478d811703de3a7c0028dad0cbe0b1c44e80771d71001e02681a30126197c43d800707be01bc74f8905064a247a059c0531d6d02c642a8eb4815b004c074403399da00cc754409f805602b4053809e80573b2c766802b19ed012e02582ff00d901fe00f807e8153003405440ad9de234140158ef281530344064829b0199029e24981788147028c74f40a5802e0dd201dc03b0dd5015601d8054802300ec0084047807617ba001c0470005028e01d854c813f00ec0b4409d8076121a04cc6010005025e01d85cc81273ca4001409180763d92046c2c50005022e1788002810f16b400140858b56000a041c03b12c101fe01d884880fb00ec1aa407980760d6a03ac03b12d501ce01d888880e300ec4b4406d807625c2035c03b126501a62e1800280cf1714001406588d6000a031c4790005017601383a2809b00ec4b1404b80760fbc28b401d803a20fa022c001113900f600f8858804f11cc001402188ee000a00fc00300760074000850f12e226844df80630026142c44e894700e227142d381fb0112257417f8254803b000c00a8017003a143c00f899b0032266200fc0030a1e05e4013849701ba02fc01e84b50a5e1b1c2bd89b8803b000c00b8015003a007c2618090803f0014001803b002a1224235801f02561acc287828b05360e3c00b85e1003a18d407d84af015e1c6c1ff83fb0042037411b8045028a01346ea8df30a3637d2022c957110e25540698930804300ec0448f650aae176c30d401f802e0054261801d800618d4244846b02561dd400e84430c3a0f941c7812d0a1e155414d80dd03de082c32f86af1129) (ReplayFast.packedGroup 2 0x3001a0054000888d112a223c0678aa2800300540018001001a262c00289988003000c0008007002a264c0478716800f002400184df004a001c00a801700160c9440c85a10e561ae417c898d011e013a005c0191281001e000806d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27822 : (runProg 6 (evenMask 217) (s27822,get4 s27822 0) p27822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h35 h38 h46 h54 h61 h64 h76 h80 h84 h90 h99 h102 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5475 u107 107),Z940,Z940⟩,⟨(R Z2024 u99 99),Z6352,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3317,Z7497,Z3317,Z3317⟩⟩,⟨⟨Z294,(R Z5071 u84 84),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5631 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6592,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,(R (R Z7667 u35 35) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5207 u26 26) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1476,(R Z5800 u107 107),Z1476,Z1476⟩,⟨(R u116 Z2643 116),(R (R Z6864 u35 35) u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3841⟩,⟨⟨(R u7 Z719 7),(R (R Z5361 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1680 u35 35),Z6020,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u121 Z2962 121),(R (R Z7138 u35 35) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4624 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5509,Z1044,Z1044⟩,⟨(R u57 Z2091 57),(R Z6410 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3357,(R (R Z7539 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z325 71),(R Z5089 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),Z5670,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2435,Z6654,Z2435,Z2435⟩,⟨Z3658,(R Z7735 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5288 u109 109) u117 117),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1554,(R Z5826 u109 109),Z1554,Z1554⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6922 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3878⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1758,Z6082,Z1758,Z1758⟩,⟨(R u57 Z3031 57),Z7221,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4919 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z5546,Z1088,Z1088⟩,⟨Z2180,(R (R Z6468 u35 35) u99 99),Z2180,Z2180⟩,⟨Z3425,Z7582,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R Z5132 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R Z5689 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u80 Z2487 80),(R (R Z6757 u35 35) u99 99),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3739,(R Z7758 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z602,(R (R Z5322 u26 26) u90 90),Z602,Z602⟩,⟨Z1588,(R Z5858 u117 117),Z1588,Z1588⟩,⟨(R u120 Z2859 120),Z6986,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4084⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1860 116),Z6146,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3106 116),(R (R Z7273 u35 35) u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5000,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R Z5583 u117 117),Z1123,Z1123⟩,⟨Z2254,(R Z6536 u28 28),Z2254,Z2254⟩,⟨Z3512,Z7618,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z415 65),(R Z5176 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5759 u107 107),Z1388,Z1388⟩,⟨(R (R Z2581 u52 52) u54 54),Z6823,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3787,Z7809,Z3787,Z3787⟩⟩,⟨⟨Z652,(R (R Z5342 u26 26) u90 90),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5976,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2945 57),Z7026,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z877,Z5433,Z877,Z877⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z6224,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨Z3211,(R Z7359 u28 28),Z3211,Z3211⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5481 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2041 38),(R Z6362 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3322,Z7514,Z3322,Z3322⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),Z5638,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2386 126),Z6606,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,(R (R (R Z7690 u28 28) u35 35) u99 99),Z3609,Z3609⟩⟩,⟨⟨(R Z514 u12 12),Z5221,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1496,(R Z5806 u107 107),Z1496,Z1496⟩,⟨(R u116 Z2695 116),Z6869,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3860⟩,⟨⟨(R u7 Z725 7),(R (R Z5375 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z6038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7153 u35 35) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4646 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1050,Z5515,Z1050,Z1050⟩,⟨(R u121 Z2119 121),(R (R Z6424 u35 35) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R (R Z7549 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z329 71),(R Z5101 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R Z5674 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6680,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3707,(R (R (R Z7741 u28 28) u35 35) u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z582 76),Z5298,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1565,(R (R Z5833 u109 109) u117 117),Z1565,Z1565⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6952 u35 35) u99 99),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3882⟩,⟨⟨(R u80 Z794 80),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1762,Z6100,Z1762,Z1762⟩,⟨(R u121 Z3045 121),(R (R Z7241 u35 35) u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4939 u26 26) u90 90),Z87,Z87⟩,⟨Z1103,(R (R Z5555 u107 107) u117 117),Z1103,Z1103⟩,⟨Z2187,Z6484,Z2187,Z2187⟩,⟨Z3443,(R (R (R Z7590 u28 28) u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5148 u84 84) u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1360,(R Z5694 u117 117),Z1360,Z1360⟩,⟨(R u80 Z2498 80),Z6794,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3760,(R (R Z7776 u35 35) u99 99),Z3760,Z3760⟩⟩,⟨⟨Z615,(R (R Z5327 u26 26) u90 90),Z615,Z615⟩,⟨Z1592,Z5868,Z1592,Z1592⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4114⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5032 u109 109) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z5593,Z1127,Z1127⟩,⟨Z2279,(R Z6546 u28 28),Z2279,Z2279⟩,⟨Z3521,Z7627,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),(R Z5192 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z5772,Z1392,Z1392⟩,⟨(R (R Z2586 u52 52) u54 54),Z6835,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3805,(R (R Z7818 u35 35) u99 99),Z3805,Z3805⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5346 u26 26) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5986,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2950 121),Z7062,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4166 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5437,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6248,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7370 u35 35) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4594 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5492,Z971,Z971⟩,⟨(R u120 Z2064 120),(R (R Z6376 u35 35) u99 99),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3333,(R Z7522 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5649 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R (R Z6633 u35 35) u99 99),Z2401,Z2401⟩,⟨Z3614,Z7699,Z3614,Z3614⟩⟩,⟨⟨Z519,(R Z5243 u117 117),Z519,Z519⟩,⟨(R u126 Z1530 126),(R Z5816 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6874,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3864⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5380 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u38 Z1717 38),Z6056,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7160,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R Z5523 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2157 u46 46),Z6432,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3385,Z7557,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),(R Z5113 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z5679 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩,⟨Z3713,(R Z7745 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5313 u26 26) u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1579,(R Z5839 u117 117),Z1579,Z1579⟩,⟨Z2837,(R Z6961 u28 28),Z2837,Z2837⟩,Z3886⟩,⟨⟨(R u80 Z798 80),(R (R Z5398 u26 26) u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1829,Z6118,Z1829,Z1829⟩,⟨(R u121 Z3057 121),(R Z7254 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4946 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z5560 u109 109),Z1110,Z1110⟩,⟨Z2242,(R (R Z6506 u35 35) u99 99),Z2242,Z2242⟩,⟨Z3451,(R Z7594 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5159 u84 84) u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1372,Z5701,Z1372,Z1372⟩,⟨(R u57 Z2518 57),Z6800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,Z7782,Z3775,Z3775⟩⟩,⟨⟨Z625,(R (R (R Z5332 u26 26) u90 90) u109 109),Z625,Z625⟩,⟨Z1598,Z5922,Z1598,Z1598⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z7009 u35 35) u99 99),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5421,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6192,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3199 126),(R Z7333 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5052 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5616,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2283 76),(R Z6554 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3534,(R Z7643 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z440,(R (R Z5198 u26 26) u90 90),Z440,Z440⟩,⟨(R u76 Z1430 76),Z5781,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2599 116),(R Z6843 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3823,(R (R Z7824 u35 35) u99 99),Z3823,Z3823⟩⟩,⟨⟨Z687,(R (R Z5351 u26 26) u90 90),Z687,Z687⟩,⟨(R u80 Z1638 80),Z5998,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2954 121),Z7101,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5449,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z6266 u35 35) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3254,Z7383,Z3254,Z3254⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4608 u107 107) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5498,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2078 u102 102),Z6400,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5665,Z1193,Z1193⟩,⟨Z2412,(R (R Z6642 u35 35) u99 99),Z2412,Z2412⟩,⟨Z3619,(R (R Z7714 u35 35) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5275,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1542 126),(R Z5821 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2732,Z6905,Z2732,Z2732⟩,Z3874⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R Z6064 u28 28),Z1726,Z1726⟩,⟨(R u57 Z3021 57),(R Z7205 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4268 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4720 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5528 u117 117),Z1076,Z1076⟩,⟨Z2167,Z6448,Z2167,Z2167⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z338 7),(R Z5126 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5685 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6725,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3733,(R (R (R Z7751 u28 28) u35 35) u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1583,(R Z5848 u117 117),Z1583,Z1583⟩,⟨(R Z2850 u56 56),Z6973,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4056⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5403 u26 26) u90 90),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6130 u28 28),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7261,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4310 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4951 u26 26) u90 90),Z141,Z141⟩,⟨Z1116,(R Z5565 u109 109),Z1116,Z1116⟩,⟨Z2247,Z6516,Z2247,Z2247⟩,⟨Z3501,(R (R Z7612 u35 35) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5167 u84 84) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5754 u107 107),Z1378,Z1378⟩,⟨(R u121 Z2542 121),Z6812,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,(R (R Z7799 u35 35) u99 99),Z3782,Z3782⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1603,Z5960,Z1603,Z1603⟩,⟨(R u57 Z2937 57),(R (R Z7017 u35 35) u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5427 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1925 38),(R (R Z6206 u35 35) u99 99),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z3207 126),(R Z7353 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5063 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1143 7),(R Z5623 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2288 76),Z6577,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3550,(R Z7651 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5202 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1461,(R (R Z5791 u107 107) u109 109),Z1461,Z1461⟩,⟨(R (R Z2634 u35 35) u52 52),Z6850,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3835⟩,⟨⟨Z696,(R (R Z5356 u26 26) u90 90),Z696,Z696⟩,⟨(R u80 Z1649 80),Z6006,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2958 121),(R (R (R Z7130 u28 28) u35 35) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4200⟩,⟨⟨Z924,Z5467,Z924,Z924⟩,⟨(R u71 Z2013 71),Z6276,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3259 u128 128),(R Z7491 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4554 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5476 u107 107),Z942,Z942⟩,⟨Z2030,Z6356,Z2030,Z2030⟩,⟨Z3318,(R (R Z7505 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R Z295 u102 102),(R Z5072 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),Z5632,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6600,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,(R (R Z7669 u35 35) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z491 u90 90),Z5209,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1484,(R Z5801 u107 107),Z1484,Z1484⟩,⟨(R u116 Z2646 116),(R (R Z6865 u35 35) u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),(R (R Z5362 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4636 u109 109) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z5511,Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z6412 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R (R Z7546 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z326 71),(R Z5090 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),Z5671,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2437,Z6656,Z2437,Z2437⟩,⟨Z3675,(R Z7737 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5290 u109 109),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1557,(R Z5827 u109 109),Z1557,Z1557⟩,⟨(R (R Z2744 u54 54) u61 61),Z6926,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3879⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1759 u102 102),Z6084,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z3032 57),Z7223,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4921 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5550,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2183,Z6472,Z2183,Z2183⟩,⟨Z3427,Z7584,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5133 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,Z5691,Z1341,Z1341⟩,⟨(R u80 Z2489 80),Z6758,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3756,(R Z7759 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z606,(R (R (R Z5323 u26 26) u90 90) u117 117),Z606,Z606⟩,⟨Z1589,(R Z5859 u117 117),Z1589,Z1589⟩,⟨(R u120 Z2860 120),Z6988,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R Z5410 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1861 116),Z6150,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z3117 116),(R (R Z7274 u35 35) u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5024 u107 107),Z194,Z194⟩,⟨Z1124,Z5586,Z1124,Z1124⟩,⟨Z2256,(R Z6538 u28 28),Z2256,Z2256⟩,⟨Z3515,Z7619,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z418 65),(R Z5181 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5766 u109 109),Z1389,Z1389⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6829 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3789,Z7811,Z3789,Z3789⟩⟩,⟨⟨Z657,(R (R (R Z5343 u26 26) u90 90) u107 107),Z657,Z657⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5978,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2946 57),Z7031,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨Z887,(R Z5434 u107 107),Z887,Z887⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6232,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z3229,(R Z7361 u28 28),Z3229,Z3229⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5484 u109 109) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2043 38),(R Z6364 u28 28),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3324,(R (R Z7515 u35 35) u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5642,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2390 126),Z6610,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3610,(R Z7691 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z515 u12 12),Z5223,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1497,(R Z5809 u107 107),Z1497,Z1497⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6870,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3861⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5376 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1704 65),Z6040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7154 u35 35) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4648 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,(R Z5517 u117 117),Z1051,Z1051⟩,⟨(R (R Z2131 u107 107) u109 109),Z6426,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3378,(R (R Z7551 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z330 71),(R Z5102 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1217 120),(R Z5675 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2451 u109 109),Z6688,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3708,(R Z7742 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5308 u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1566,(R (R Z5834 u109 109) u117 117),Z1566,Z1566⟩,⟨(R u126 Z2816 126),Z6953,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1763 u102 102),Z6102,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z3046 121),Z7242,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4940 u26 26) u90 90),Z88,Z88⟩,⟨Z1104,(R Z5557 u107 107),Z1104,Z1104⟩,⟨Z2188,Z6492,Z2188,Z2188⟩,⟨Z3445,(R Z7591 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z366 71),(R Z5151 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),Z5696,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2501 u128 128),Z6795,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3762,(R (R Z7777 u35 35) u99 99),Z3762,Z3762⟩⟩,⟨⟨Z620,(R (R Z5328 u26 26) u90 90),Z620,Z620⟩,⟨Z1594,(R Z5871 u117 117),Z1594,Z1594⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4116⟩,⟨⟨(R u65 Z840 65),(R (R Z5417 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1876 38),Z6168,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7314,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4366⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5041,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z5596,Z1128,Z1128⟩,⟨Z2280,(R Z6548 u28 28),Z2280,Z2280⟩,⟨Z3522,Z7629,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5193 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z5773,Z1393,Z1393⟩,⟨(R u116 Z2589 116),(R Z6840 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3806,(R (R Z7819 u35 35) u99 99),Z3806,Z3806⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5347 u26 26) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1633,Z5988,Z1633,Z1633⟩,⟨(R u121 Z2951 121),(R (R Z7088 u35 35) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5439 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6252,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7377 u35 35) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4596 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z5493,Z973,Z973⟩,⟨(R u120 Z2073 120),Z6384,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3337,(R Z7523 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5652,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2402,(R (R Z6634 u35 35) u99 99),Z2402,Z2402⟩,⟨Z3615,(R (R Z7705 u35 35) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z520 76),Z5256,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1535 126),(R Z5817 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6878,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R (R Z5381 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1718 38),Z6057,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z3018,Z7162,Z3018,Z3018⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),(R Z5524 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2159 u46 46),Z6434,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z334,(R Z5114 u84 84),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5680 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩,⟨Z3716,(R (R (R Z7748 u28 28) u35 35) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5314 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1580,Z5841,Z1580,Z1580⟩,⟨Z2839,(R (R Z6964 u35 35) u99 99),Z2839,Z2839⟩,(R Z3903 u84 84)⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1831,Z6120,Z1831,Z1831⟩,⟨(R u121 Z3059 121),(R Z7256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4947 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R Z5561 u109 109),Z1113,Z1113⟩,⟨Z2243,(R (R Z6508 u35 35) u99 99),Z2243,Z2243⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5703 u117 117),Z1373,Z1373⟩,⟨(R u57 Z2521 57),Z6802,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3776,Z7783,Z3776,Z3776⟩⟩,⟨⟨Z628,(R (R Z5333 u26 26) u90 90),Z628,Z628⟩,⟨Z1600,(R (R Z5926 u35 35) u99 99),Z1600,Z1600⟩,⟨(R u120 Z2920 120),Z7011,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5422 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z6194 u28 28),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3204 126),Z7337,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5053 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2284 76),(R Z6560 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3545,(R (R (R Z7645 u28 28) u35 35) u99 99),Z3545,Z3545⟩⟩,⟨⟨Z447,(R (R (R Z5199 u26 26) u90 90) u107 107),Z447,Z447⟩,⟨(R u76 Z1439 76),(R Z5784 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2602 116),(R Z6844 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3824,(R (R Z7827 u35 35) u99 99),Z3824,Z3824⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5353 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),Z6000,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2955 121),Z7112,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4186 u84 84)⟩,⟨⟨Z917,Z5452,Z917,Z917⟩,⟨(R u7 Z1997 7),(R (R Z6268 u35 35) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3255,Z7384,Z3255,Z3255⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4614 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5501,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,⟨Z3352,(R Z7527 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,Z5666,Z1194,Z1194⟩,⟨Z2413,(R (R Z6644 u35 35) u99 99),Z2413,Z2413⟩,⟨Z3620,(R (R Z7715 u35 35) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z574 76),(R Z5279 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1546 126),(R Z5822 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2735,(R (R Z6910 u35 35) u99 99),Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1729 38),Z6068,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z3022 57),(R (R Z7208 u35 35) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4730,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5530,Z1077,Z1077⟩,⟨Z2171,Z6452,Z2171,Z2171⟩,⟨Z3415,Z7574,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z340 7),(R Z5128 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5686 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6741 u35 35) u99 99),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3735,(R Z7754 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1584,(R Z5849 u117 117),Z1584,Z1584⟩,⟨(R u120 Z2856 120),Z6976,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u116 Z1856 116),Z6134,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7262,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4316⟩⟩,⟨⟨⟨Z160,Z4953,Z160,Z160⟩,⟨Z1118,Z5576,Z1118,Z1118⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,⟨Z3503,(R (R Z7613 u35 35) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5755 u107 107),Z1379,Z1379⟩,⟨(R u121 Z2547 121),Z6814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R (R Z7800 u35 35) u99 99),Z3783,Z3783⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5338 u26 26) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1604,Z5964,Z1604,Z1604⟩,⟨(R u57 Z2939 57),(R (R Z7018 u35 35) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4144 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5429,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1928 38),(R (R Z6208 u35 35) u99 99),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z3208 126),(R (R (R Z7355 u28 28) u35 35) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4414⟩⟩,⟨⟨⟨Z268,(R (R Z5065 u84 84) u109 109),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5624 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2289 u107 107),Z6580,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3572,Z7654,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5203 u26 26) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1464,(R (R Z5794 u107 107) u109 109),Z1464,Z1464⟩,⟨(R Z2635 u52 52),(R (R Z6856 u35 35) u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3837⟩,⟨⟨Z703,(R (R Z5357 u26 26) u90 90),Z703,Z703⟩,⟨(R Z1654 u128 128),Z6008,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2959 121),(R Z7131 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4208⟩,⟨⟨Z926,Z5471,Z926,Z926⟩,⟨(R u71 Z2018 71),Z6284,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3260 u128 128),Z7493,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4500 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4560 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5479 u107 107),Z943,Z943⟩,⟨(R u38 Z2031 38),Z6358,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3319,Z7508,Z3319,Z3319⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),(R Z5634 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6602 u35 35) u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,Z7673,Z3596,Z3596⟩⟩,⟨⟨Z493,(R Z5213 u107 107),Z493,Z493⟩,⟨Z1487,(R Z5802 u107 107),Z1487,Z1487⟩,⟨(R Z2665 u99 99),(R (R Z6866 u35 35) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3858⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2964 121),(R (R Z7145 u35 35) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4642 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1047,(R Z5512 u107 107),Z1047,Z1047⟩,⟨(R u57 Z2100 57),Z6416,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3372,(R (R Z7547 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5093 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R (R Z5672 u107 107) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6664,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3677,(R Z7738 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u76 Z580 76),(R Z5291 u109 109),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1560,(R (R Z5828 u109 109) u117 117),Z1560,Z1560⟩,⟨(R Z2745 u61 61),(R Z6949 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3880⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1760 u102 102),Z6086,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z3033 57),(R Z7228 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4929 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5551 u107 107) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2185,Z6476,Z2185,Z2185⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5134 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1353,Z5692,Z1353,Z1353⟩,⟨(R u80 Z2493 80),(R (R Z6772 u35 35) u99 99),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3758,(R (R Z7769 u35 35) u99 99),Z3758,Z3758⟩⟩,⟨⟨Z609,(R (R Z5325 u26 26) u90 90),Z609,Z609⟩,⟨Z1590,Z5862,Z1590,Z1590⟩,⟨(R Z2877 u117 117),(R Z6993 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R Z5411 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1863 116),Z6152,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z3120 u128 128),(R (R Z7275 u35 35) u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5589 u107 107),Z1125,Z1125⟩,⟨Z2259,(R (R (R Z6542 u28 28) u35 35) u99 99),Z2259,Z2259⟩,⟨Z3517,Z7620,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5188 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,⟨(R (R Z2583 u52 52) u54 54),(R (R Z6832 u35 35) u99 99),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3801,Z7812,Z3801,Z3801⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5344 u26 26) u90 90) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5980,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7046 u35 35) u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z897,(R Z5435 u109 109),Z897,Z897⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6240,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z3230,Z7364,Z3230,Z3230⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4590 u107 107) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z5486 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2055 u56 56),Z6368,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3326,Z7516,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5643 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2393 126),Z6614,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,(R Z7693 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z517 u12 12),(R Z5227 u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1498,(R Z5810 u107 107),Z1498,Z1498⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6871,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3862⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5377 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1706 u99 99),Z6048,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7155 u35 35) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,Z5519,Z1054,Z1054⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z3382,Z7552,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),(R Z5103 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R (R Z5676 u107 107) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2452 u107 107),Z6700,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3710,(R Z7743 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5309 u117 117),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1574,(R Z5837 u109 109),Z1574,Z1574⟩,⟨Z2825,Z6955,Z2825,Z2825⟩,Z3884⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1764 u102 102),Z6106,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z3048 121),(R (R (R Z7250 u28 28) u35 35) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z5558 u107 107),Z1105,Z1105⟩,⟨Z2196,(R Z6496 u28 28),Z2196,Z2196⟩,⟨Z3446,(R Z7592 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z367 71),(R Z5155 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R Z5698 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6796 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R (R Z7778 u35 35) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z621,(R (R Z5330 u26 26) u90 90),Z621,Z621⟩,⟨Z1595,Z5878,Z1595,Z1595⟩,⟨(R u120 Z2914 120),(R Z6997 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4120⟩,⟨⟨(R u65 Z843 65),Z5418,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1879 38),Z6172,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z3197 126),(R Z7322 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4376⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5042,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5597,Z1129,Z1129⟩,⟨(R u76 Z2281 76),(R Z6550 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3524,Z7637,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5195 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1426 76),Z5774,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2590 116),(R (R (R Z6841 u28 28) u35 35) u99 99),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3818,(R (R Z7820 u35 35) u99 99),Z3818,Z3818⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u80 Z1635 80),(R Z5992 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2952 121),Z7089,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R Z913 u84 84),Z5441,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6254 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7378 u35 35) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4602 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z5494,Z976,Z976⟩,⟨(R u120 Z2075 120),Z6386,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3339,(R (R (R Z7524 u28 28) u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5663 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2404,(R (R Z6636 u35 35) u99 99),Z2404,Z2404⟩,⟨Z3616,(R (R Z7712 u35 35) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z522 76),(R Z5268 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1536 126),(R Z5818 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6894 u35 35) u99 99),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1723 38),Z6060,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z3019 57),(R Z7178 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4706,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),Z5526,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2161 u46 46),Z6440,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3388,Z7570,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R Z5115 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5681 u109 109),Z1235,Z1235⟩,⟨(R (R Z2475 u46 46) u64 64),Z6720,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,(R (R (R Z7749 u28 28) u35 35) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5315 u26 26) u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1581,Z5845,Z1581,Z1581⟩,⟨Z2842,Z6965,Z2842,Z2842⟩,Z3915⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5401 u26 26) u90 90),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1833,Z6122,Z1833,Z1833⟩,⟨(R Z3069 u107 107),(R (R Z7258 u35 35) u99 99),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5562 u109 109) u117 117),Z1114,Z1114⟩,⟨Z2244,Z6512,Z2244,Z2244⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨Z387,(R (R Z5163 u84 84) u107 107),Z387,Z387⟩,⟨Z1374,(R Z5704 u117 117),Z1374,Z1374⟩,⟨(R u121 Z2535 121),(R Z6808 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3778,Z7791,Z3778,Z3778⟩⟩,⟨⟨Z637,(R (R Z5334 u26 26) u90 90),Z637,Z637⟩,⟨Z1601,Z5930,Z1601,Z1601⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7012,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5423 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z6196 u28 28),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3205 126),Z7339,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4404⟩⟩,⟨⟨⟨Z247,(R (R (R Z5057 u26 26) u84 84) u90 90),Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5618 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2286 76),(R Z6568 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3546,(R Z7646 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z458,(R (R (R Z5200 u26 26) u90 90) u109 109),Z458,Z458⟩,⟨(R (R Z1442 u84 84) u90 90),Z5788,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2611,(R Z6845 u28 28),Z2611,Z2611⟩,⟨Z3830,Z7843,Z3830,Z3830⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1644 80),(R (R Z6002 u35 35) u99 99),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2956 121),(R (R Z7121 u35 35) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4196⟩,⟨⟨Z921,Z5453,Z921,Z921⟩,⟨(R u71 Z2007 71),Z6272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3257,Z7394,Z3257,Z3257⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4616 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5505 u117 117),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6406,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,(R Z7530 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,Z5667,Z1199,Z1199⟩,⟨Z2415,(R (R Z6650 u35 35) u99 99),Z2415,Z2415⟩,⟨Z3627,Z7727,Z3627,Z3627⟩⟩,⟨⟨(R u76 Z575 76),(R Z5283 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1547 u90 90),(R Z5823 u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2738,Z6911,Z2738,Z2738⟩,Z3876⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R (R Z6074 u35 35) u99 99),Z1746,Z1746⟩,⟨(R u57 Z3029 57),Z7209,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4904 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5531,Z1079,Z1079⟩,⟨Z2173,(R Z6456 u28 28),Z2173,Z2173⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5129 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5687,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u80 Z2484 80),Z6742,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3737,(R Z7755 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5320 u26 26) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1585,Z5852,Z1585,Z1585⟩,⟨(R u120 Z2857 120),Z6978,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4064⟩,⟨⟨(R u80 Z808 80),(R (R Z5406 u26 26) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7265 u35 35) u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4319⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4965,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1119,Z5580,Z1119,Z1119⟩,⟨Z2250,Z6532,Z2250,Z2250⟩,⟨Z3505,(R (R Z7614 u35 35) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5170 u84 84) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R Z5756 u107 107),Z1384,Z1384⟩,⟨(R Z2556 u117 117),Z6818,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3784,Z7804,Z3784,Z3784⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5339 u26 26) u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1605,Z5968,Z1605,Z1605⟩,⟨(R u57 Z2940 57),Z7022,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4150 u84 84)⟩,⟨⟨Z859,Z5430,Z859,Z859⟩,⟨(R u38 Z1931 38),Z6212,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3209 126),(R Z7356 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4416⟩⟩,⟨⟨⟨Z287,(R Z5068 u84 84),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5625 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6584,Z2310,Z2310⟩,⟨Z3574,(R (R Z7660 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5796 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6858,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3839⟩,⟨⟨Z705,(R (R Z5358 u26 26) u90 90),Z705,Z705⟩,⟨Z1659,Z6012,Z1659,Z1659⟩,⟨(R u121 Z2960 121),(R Z7132 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4216⟩,⟨⟨Z935,Z5472,Z935,Z935⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3261 u128 128),(R (R Z7494 u35 35) u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4562,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5480 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2035,Z6360,Z2035,Z2035⟩,⟨Z3321,(R Z7512 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),Z5636,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6604 u35 35) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,(R Z7688 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z512,Z5220,Z512,Z512⟩,⟨Z1495,(R Z5805 u107 107),Z1495,Z1495⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6868 u35 35) u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z6034,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7152 u35 35) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4644 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5513 u109 109),Z1049,Z1049⟩,⟨(R u121 Z2117 121),(R (R Z6422 u35 35) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R (R Z7548 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z328 71),(R Z5100 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R Z5673 u107 107),Z1210,Z1210⟩,⟨(R (R Z2449 u107 107) u109 109),Z6674,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3696,(R Z7740 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z581 76),Z5296,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1564,(R Z5830 u109 109),Z1564,Z1564⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6951,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3881⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1761 u102 102),Z6092,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z3034 57),Z7232,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4937 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5552 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2186,Z6478,Z2186,Z2186⟩,⟨Z3441,(R Z7589 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z364 71),(R Z5136 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨(R u80 Z2495 80),Z6773,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3759,Z7770,Z3759,Z3759⟩⟩,⟨⟨Z611,(R (R Z5326 u26 26) u90 90),Z611,Z611⟩,⟨Z1591,(R Z5865 u117 117),Z1591,Z1591⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R (R Z6994 u28 28) u35 35) u99 99),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1866 u99 99),Z6154,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7278,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5591,Z1126,Z1126⟩,⟨(R Z2265 u12 12),(R (R (R Z6544 u28 28) u35 35) u99 99),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3519,Z7623,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5189 u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,Z5769,Z1391,Z1391⟩,⟨(R Z2585 u54 54),Z6833,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3803,Z7816,Z3803,Z3803⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5345 u26 26) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5984,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2949 121),Z7047,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4162 u84 84)⟩,⟨⟨Z909,Z5436,Z909,Z909⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨Z3231,Z7366,Z3231,Z3231⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4592 u107 107) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5487 u109 109),Z969,Z969⟩,⟨(R u120 Z2062 120),(R (R Z6374 u35 35) u99 99),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3331,Z7518,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5648 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z6632 u35 35) u99 99),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3613,(R Z7694 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z518 u12 12),(R Z5231 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1499,(R (R Z5812 u107 107) u117 117),Z1499,Z1499⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6873,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3863⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7158,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5522,Z1070,Z1070⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨Z3384,Z7556,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5107 u84 84) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5678 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6708,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3712,(R Z7744 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5312,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1578,Z5838,Z1578,Z1578⟩,⟨Z2836,Z6959,Z2836,Z2836⟩,Z3885⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5397 u26 26) u90 90),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u121 Z3055 121),(R Z7251 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5559 u109 109),Z1108,Z1108⟩,⟨(R Z2210 u35 35),Z6500,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3447,(R Z7593 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5156 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1368,Z5700,Z1368,Z1368⟩,⟨(R u57 Z2512 57),(R (R Z6799 u35 35) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3764,(R (R Z7779 u35 35) u99 99),Z3764,Z3764⟩⟩,⟨⟨Z623,(R (R (R Z5331 u26 26) u90 90) u107 107),Z623,Z623⟩,⟨Z1597,Z5898,Z1597,Z1597⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7003,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5419,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z6188,Z1885,Z1885⟩,⟨(R u126 Z3198 126),Z7326,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5046,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5613 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2282,(R Z6552 u28 28),Z2282,Z2282⟩,⟨Z3531,Z7639,Z3531,Z3531⟩⟩,⟨⟨Z436,(R (R Z5196 u26 26) u90 90),Z436,Z436⟩,⟨Z1427,Z5777,Z1427,Z1427⟩,⟨(R u116 Z2598 116),(R Z6842 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3820,(R (R Z7823 u35 35) u99 99),Z3820,Z3820⟩⟩,⟨⟨Z683,(R (R Z5350 u26 26) u90 90),Z683,Z683⟩,⟨Z1637,Z5996,Z1637,Z1637⟩,⟨(R u121 Z2953 121),(R (R Z7100 u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5442,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6256 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7379 u35 35) u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4484 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4604 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z5495 u117 117),Z982,Z982⟩,⟨(R u120 Z2076 120),Z6392,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3341,(R Z7525 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5664 u109 109),Z1182,Z1182⟩,⟨Z2407,(R (R Z6638 u35 35) u99 99),Z2407,Z2407⟩,⟨Z3618,(R (R Z7713 u35 35) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R Z545 u107 107),Z5272,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),(R (R Z5819 u109 109) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2731,Z6895,Z2731,Z2731⟩,Z3873⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1724 38),(R Z6062 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z3020 57),Z7182,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4716 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),Z5527,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2164,Z6446,Z2164,Z2164⟩,⟨Z3412,(R (R Z7571 u35 35) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z337 7),(R Z5125 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5683 u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6724 u35 35) u99 99),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3725,(R (R (R Z7750 u28 28) u35 35) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5317 u26 26) u90 90),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1582,Z5846,Z1582,Z1582⟩,⟨(R Z2848 u56 56),(R Z6972 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3918⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5402 u26 26) u90 90),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1836,Z6124,Z1836,Z1836⟩,⟨Z3071,Z7259,Z3071,Z3071⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4950 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5564 u109 109),Z1115,Z1115⟩,⟨Z2245,Z6514,Z2245,Z2245⟩,⟨Z3500,(R (R Z7605 u35 35) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5164 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R (R Z6811 u35 35) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,(R (R Z7798 u35 35) u99 99),Z3780,Z3780⟩⟩,⟨⟨Z646,(R (R Z5335 u26 26) u90 90),Z646,Z646⟩,⟨Z1602,Z5956,Z1602,Z1602⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z7016 u35 35) u99 99),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5425,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6202,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3206 126),Z7347,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨Z261,(R Z5059 u84 84),Z261,Z261⟩,⟨(R u7 Z1141 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2287 76),(R (R Z6576 u35 35) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,(R Z7649 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5201 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1447,(R (R Z5790 u107 107) u109 109),Z1447,Z1447⟩,⟨Z2613,(R (R Z6849 u35 35) u99 99),Z2613,Z2613⟩,⟨Z3833,Z7847,Z3833,Z3833⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1646 80),(R (R Z6004 u35 35) u99 99),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2957 121),Z7122,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4197⟩,⟨⟨Z922,(R Z5464 u107 107),Z922,Z922⟩,⟨(R u71 Z2012 71),Z6274,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3258 u128 128),Z7489,(R Z3258 u128 128),(R Z3258 u128 128)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4618 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z5508,Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R Z5088 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R Z5668 u117 117),Z1203,Z1203⟩,⟨Z2417,(R (R Z6652 u35 35) u99 99),Z2417,Z2417⟩,⟨Z3653,(R (R (R Z7734 u28 28) u35 35) u99 99),Z3653,Z3653⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5284 u107 107),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1553,(R (R Z5824 u109 109) u117 117),Z1553,Z1553⟩,⟨(R (R Z2740 u54 54) u61 61),Z6920,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3877⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1752,(R (R Z6076 u35 35) u99 99),Z1752,Z1752⟩,⟨(R u57 Z3030 57),(R (R Z7220 u35 35) u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5545,Z1082,Z1082⟩,⟨Z2177,Z6460,Z2177,Z2177⟩,⟨Z3424,(R (R Z7581 u35 35) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5130 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z5688,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2485,Z6743,Z2485,Z2485⟩,⟨Z3738,(R Z7756 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z599,(R (R Z5321 u26 26) u90 90),Z599,Z599⟩,⟨Z1586,Z5856,Z1586,Z1586⟩,⟨(R u120 Z2858 120),(R (R Z6985 u35 35) u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4076⟩,⟨⟨Z811,(R (R Z5407 u26 26) u90 90),Z811,Z811⟩,⟨(R u116 Z1858 116),(R (R Z6144 u35 35) u99 99),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7272 u35 35) u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4322⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4997,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,(R Z5582 u117 117),Z1121,Z1121⟩,⟨Z2253,(R Z6534 u28 28),Z2253,Z2253⟩,⟨Z3510,(R (R Z7615 u35 35) u99 99),Z3510,Z3510⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5171 u84 84) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1385,(R (R Z5757 u107 107) u117 117),Z1385,Z1385⟩,⟨Z2560,(R (R Z6822 u35 35) u99 99),Z2560,Z2560⟩,⟨Z3786,Z7808,Z3786,Z3786⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5340 u26 26) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u57 Z2941 57),Z7024,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4151 u84 84)⟩,⟨⟨Z864,Z5431,Z864,Z864⟩,⟨(R u38 Z1937 38),Z6218,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7358 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4422⟩⟩,⟨⟨⟨Z290,(R (R Z5069 u84 84) u117 117),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,Z6586,Z2313,Z2313⟩,⟨Z3579,Z7662,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5206 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5798 u107 107) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2638 u35 35) u52 52),(R (R Z6863 u35 35) u99 99),(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4220 u107 107)⟩,⟨⟨Z938,(R Z5474 u107 107),Z938,Z938⟩,⟨(R u71 Z2023 71),Z6350,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3263,Z7495,Z3263,Z3263⟩,Z4508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27822 ok27822)
