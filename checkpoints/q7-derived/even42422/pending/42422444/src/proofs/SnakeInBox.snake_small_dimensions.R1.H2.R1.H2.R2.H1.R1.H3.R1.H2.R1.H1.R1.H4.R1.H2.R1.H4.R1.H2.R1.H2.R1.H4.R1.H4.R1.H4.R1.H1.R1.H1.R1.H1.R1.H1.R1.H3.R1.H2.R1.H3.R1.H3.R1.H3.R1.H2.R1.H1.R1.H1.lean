import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s38998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116554273030155) (lf 8191264186018032074788) (lf 57349)) (node (lf 12013838499) (lf 7379535399074901999670) (lf 12013838499) (lf 12013838499)) (node (lf 6778691653) (lf 1103466580228128776) (lf 6778691653) (lf 6778691653)) (node (lf 69826438324271) (lf 666607516339306504) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 106507) (lf 8412490002516081475612) (lf 1071964475802632260) (lf 106507)) (node (lf 24741897609229) (lf 864793388808405050) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 138001058529300) (lf 5302214727) (lf 5302214727)) (node (lf 991320) (lf 8191291192222633558024) (lf 991320) (lf 991320))) (node (node (lf 1812111379) (lf 954863182198259752) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1008911878103760960) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 1130507971080994852) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 936825693676290060) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 136347495776296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 1035944470984310868) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 16443179078) (lf 15101321425) (lf 15101321425)) (node (lf 9060433960) (lf 882787995034877974) (lf 9060433960) (lf 9060433960)))) (node (node (node (lf 1597573) (lf 136348770959446) (lf 999900283486847014) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 864791191127326774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1130514566271811592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906513073) (lf 693629114103578632) (lf 15906513073) (lf 15906513073))) (node (node (lf 774698310208405636) (lf 8412580074508629049372) (lf 7969876249829001691198) (lf 774698310208405636)) (node (lf 130303739076749) (lf 102260621885498) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 1103473178237517846) (lf 5436416017) (lf 5436416017)) (node (lf 69826975227967) (lf 8191020978444014092300) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10182981046450943836164) (lf 900825483422728232) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 9150539933640156676168) (lf 65425170161687) (lf 65425170161687)) (node (lf 136903762026697) (lf 1130500274633703462) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 6494001592850987663380) (lf 3244337) (lf 3244337))) (node (node (lf 10537312397) (lf 837764097147093036) (lf 10537312397) (lf 10537312397)) (node (lf 96114251527134608588390430) (lf 1117018059967332438) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876069) (lf 1130522266477199422) (lf 1876069) (lf 1876069)) (node (lf 94565113888779) (lf 7010528444612839030810) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1409392645) (lf 1117015860944044039) (lf 882806693443436586) (lf 1409392645)) (node (lf 127005338427555) (lf 954863183674900534) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1130493675819008012) (lf 14027399365) (lf 14027399365)) (node (lf 2023651) (lf 7969741112153366380552) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 1008892084881145884) (lf 8781623064364780814404) (lf 1302673)) (node (lf 7449468967) (lf 1026922978078392378) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 738667309400621068) (lf 3318163) (lf 3318163))) (node (node (lf 1237141) (lf 1117002666804314152) (lf 1237141) (lf 1237141)) (node (lf 9076626847213796245654) (lf 9150593976835685220424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (node (lf 3244369) (lf 7674728321559367811092) (lf 3244369) (lf 3244369))) (node (node (lf 1826975) (lf 8486457131592242069548) (lf 1826975) (lf 1826975)) (node (lf 4362584112) (lf 125352782102618) (lf 4362584112) (lf 4362584112)) (node (lf 61029808136231) (lf 134705073340486) (lf 61029808136231) (lf 61029808136231)) (node (lf 102260353220619) (lf 7231871364596804927524) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 188423) (lf 136348770959466) (lf 972874282441424944) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8412724203990356328502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263322349706) (lf 1103500665357533196) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147479) (lf 972878683709308936) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 1116978477951549468) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 105559156768832) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 1130514567479771162) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 828759097855049740) (lf 3260687) (lf 3260687))) (node (node (lf 1777849) (lf 125351037190184) (lf 1777849) (lf 1777849)) (node (lf 32438948806682) (lf 1117009263874195540) (lf 32438948806682) (lf 32438948806682)) (node (lf 15034212558) (lf 1130507971886301232) (lf 15034212558) (lf 15034212558)) (node (lf 9060024331) (lf 828753600967917590) (lf 9060024331) (lf 9060024331))) (node (node (lf 12953297041) (lf 8412724198492798189612) (lf 12953297041) (lf 12953297041)) (node (lf 4765294659) (lf 1117015861346893920) (lf 4765294659) (lf 4765294659)) (node (lf 136354878750920) (lf 1103503968992739416) (lf 136354878750920) (lf 136354878750920)) (node (lf 1116998269764829248) (lf 101166076182564) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 548869) (lf 1117009264881107028) (lf 8781623046772594769956) (lf 548869)) (node (lf 15235080355) (lf 8412553067204515938358) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 1103473177297993736) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584176538449985582) (lf 8781316786604770230280) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155211) (lf 7822239228152575868956) (lf 122058139484230) (lf 1155211)) (node (lf 26391299260428) (lf 864793390150582330) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731143) (lf 137998641971220) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 10134659219) (lf 1035927976698888232) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1026926276613275712) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 137999715713060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 8781559983183671934988) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 819749695953223724) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 123151745499222) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764496) (lf 134704134553680) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 125353654517800) (lf 936831191234428950) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1597575) (lf 126452897726554) (lf 8191210143922015158310) (lf 1597575)) (node (lf 125355869642914) (lf 900819986804178998) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 1130522262853320712) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 828752500516749320) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 8412616103305648078876) (lf 999903577189695550) (lf 253969)) (node (lf 8707709976289488486540) (lf 102263037804602) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206735) (lf 1130500273559961622) (lf 15101206735) (lf 15101206735)) (node (lf 69826908110910) (lf 7453160222693544607756) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14295474325) (lf 1026926274868150312) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 1035937872303800392) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1130507971215212582) (lf 16711950553) (lf 16711950553)) (node (lf 3309887) (lf 7674593213570546450452) (lf 3309887) (lf 3309887))) (node (node (lf 121506572181645) (lf 864785693569187884) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405471) (lf 126452293746774) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778552356) (lf 138001863196740) (lf 6778552356) (lf 6778552356)) (node (lf 864791188308672523) (lf 909828290133966874) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 9463472261) (lf 123154363039840) (lf 8191210146121038413866) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1008906378532274230) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 1130500272888872972) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 828759097586614280) (lf 2056403) (lf 2056403))) (node (node (lf 1433739) (lf 8486511165991677591580) (lf 972891874627551302) (lf 1433739)) (node (lf 12819243183) (lf 1116994970223198266) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547396) (lf 1130534358420930582) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227913) (lf 8191093036038052151308) (lf 3227913) (lf 3227913))) (node (node (lf 1515671) (lf 1008922871206674472) (lf 1515671) (lf 1515671)) (node (lf 136902151184567) (lf 9150611991234194735176) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034767) (lf 1130507971483648042) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277151) (lf 972858889278636052) (lf 3277151) (lf 3277151))) (node (node (lf 12819095703) (lf 94564040491052) (lf 12819095703) (lf 12819095703)) (node (lf 4362584112) (lf 136347495776346) (lf 4362584112) (lf 4362584112)) (node (lf 15504007335) (lf 1103496271471706186) (lf 15504007335) (lf 15504007335)) (node (lf 102261695397895) (lf 6494019616045590200356) (lf 102261695397895) (lf 102261695397895)))) (node (node (node (lf 1237127) (lf 136348771008632) (lf 882809992917844030) (lf 1237127)) (node (lf 96218878664867) (lf 1008906380545622070) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436432453) (lf 1130534357749841932) (lf 5436432453) (lf 5436432453)) (node (lf 8523800631) (lf 855758700689211400) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 900814488306286632) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 1116998268757917760) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 1130522264061280282) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 855785093665898508) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 8456454184) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911276715) (lf 1035944469373599828) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 1130514568956166192) (lf 123160269275294) (lf 123160269275294)) (node (lf 85770967367708) (lf 8191102048734865047574) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 1843345) (lf 1008900882987483180) (lf 1843345) (lf 1843345)) (node (lf 6644392003) (lf 125352782151780) (lf 6644392003) (lf 6644392003)) (node (lf 58830516477995) (lf 1130534363252768862) (lf 58830516477995) (lf 58830516477995)) (node (lf 109957203165195) (lf 999900283352629284) (lf 109957203165195) (lf 109957203165195))))) (node (node (node (node (lf 286739) (lf 123154362794070) (lf 792724798580326438) (lf 286739)) (node (lf 2751766563) (lf 837769594705231926) (lf 2751766563) (lf 2751766563)) (node (lf 1026937276696404162) (lf 1130500272620437512) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911023) (lf 828744803935240200) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 8486322014807327686684) (lf 972891881070067792) (lf 1155085)) (node (lf 95119232770189) (lf 8265042167208377647162) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1130517865612050452) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 6493920523659648335884) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 864793387331960872) (lf 12013756563) (lf 12013756563)) (node (lf 3355738132) (lf 105561572851776) (lf 3355738132) (lf 3355738132)) (node (lf 66526963769417) (lf 1130517866685792292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162411) (lf 675621312663830548) (lf 3162411) (lf 3162411))) (node (node (lf 1946320908) (lf 8486322023603420708908) (lf 1946320908) (lf 1946320908)) (node (lf 69823350956063) (lf 8456454230) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181492323) (lf 138003608961118) (lf 7181492323) (lf 7181492323)) (node (lf 9329000488) (lf 8191327228716233981974) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 1597587) (lf 136347495645195) (lf 936839987327451174) (lf 1597587)) (node (lf 125355869642884) (lf 900819988146356278) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 1130534357481406472) (lf 48933703852103) (lf 48933703852103)) (node (lf 679987) (lf 7674584199774221926408) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 954848890023739420) (lf 8781650082664010203198) (lf 385035)) (node (lf 3288719403) (lf 102261695660090) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 1103489670912180246) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 105561572507688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1008916274136957000) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1103492970520854566) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 7969786154746709934100) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 8412616112101741101100) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1026943867054456922) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906676901) (lf 1103503967650562116) (lf 15906676901) (lf 15906676901)) (node (lf 100062672109575) (lf 7969849208440028119066) (lf 100062672109575) (lf 100062672109575)))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 936849889374634032) (lf 10000375941)) (node (lf 26940786663433) (lf 1116992771199778870) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882211803272) (lf 1103489670241091596) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1728691) (lf 7674638242969750470664) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 1026906484061798428) (lf 1071978764487606342) (lf 1695879)) (node (lf 16040452267) (lf 900825484630753344) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 1130496975293464602) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 8191102043237306908684) (lf 3178765) (lf 3178765))) (node (node (lf 14564139159) (lf 1117009263874179112) (lf 14564139159) (lf 14564139159)) (node (lf 1531963) (lf 1035937873914544200) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 1130514568553513002) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211631) (lf 6272586621870053474326) (lf 3211631) (lf 3211631))) (node (node (lf 12953313437) (lf 1116987273641639980) (lf 12953313437) (lf 12953313437)) (node (lf 12953575609) (lf 1026943867457142880) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1130525565817438282) (lf 1892581) (lf 1892581)) (node (lf 102263910547514) (lf 828759099465662500) (lf 102263910547514) (lf 102263910547514)))) (node (node (node (lf 9740061023700435124228) (lf 954848888546983964) (lf 972881985465417790) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 1035927976967716918) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5369315396) (lf 1130488178797658132) (lf 5369315396) (lf 5369315396)) (node (lf 16712130791) (lf 882780298453483528) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 1008900880973791272) (lf 1187977) (lf 1187977)) (node (lf 12953460881) (lf 1035933474257322048) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 1130494776941264932) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 936849886958714892) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 1117015860944044072) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 8486511196778003169364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332622901328) (lf 1130522265537675312) (lf 53332622901328) (lf 53332622901328)) (node (lf 94567328481320) (lf 882806692101259286) (lf 94567328481320) (lf 94567328481320))) (node (node (lf 1335331) (lf 1026915281496997932) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1117019159881777254) (lf 14161633475) (lf 14161633475)) (node (lf 58830449360938) (lf 7674476113383164837896) (lf 58830449360938) (lf 58830449360938)) (node (lf 109960223342664) (lf 7674728330355460833316) (lf 109960223342664) (lf 109960223342664))))) (node (node (node (node (lf 1106053) (lf 126452897726550) (lf 101166210400294) (lf 1106053)) (node (lf 55528357437477) (lf 864791190053584950) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276495052932) (lf 1103489669972656136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958065) (lf 7674521149379438624776) (lf 1958065) (lf 1958065))) (node (node (lf 95118293082253) (lf 837755299711893532) (lf 1071975470918910040) (lf 95118293082253)) (node (lf 97318390243469) (lf 900822188511789114) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065200842) (lf 1103466581167652886) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1941693) (lf 666609715362562060) (lf 1941693) (lf 1941693))) (node (node (lf 1946329107) (lf 1035930175722176552) (lf 1946329107) (lf 1946329107)) (node (lf 34638307680279) (lf 8265096218100487585864) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449987498056) (lf 1103512761596231716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3309867) (lf 828752501322055700) (lf 3309867) (lf 3309867))) (node (node (lf 14832345243) (lf 7822257251347178405932) (lf 14832345243) (lf 14832345243)) (node (lf 69823216705567) (lf 1117015860944044118) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 138001460543550) (lf 15504023779) (lf 15504023779)) (node (lf 837764098019508268) (lf 828753601236353050) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 872488965) (lf 9329164378) (lf 8191327237512327004198) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 954863182601158710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 1130485979237498892) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 828753600028393480) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1008892084881113116) (lf 7969930296323065118788) (lf 647199)) (node (lf 3154468903) (lf 8486511182484352008250) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 1130514567211335702) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 6272631652368769122316) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 1008916274136809512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 109959619231816) (lf 135802505322663) (lf 135802505322663)) (node (lf 51683154018330) (lf 1103500667102363686) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162443) (lf 7231979442191768993812) (lf 3162443) (lf 3162443))) (node (node (lf 6375858207) (lf 954857684774584364) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 123153758814298) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808365607) (lf 138002265882694) (lf 61029808365607) (lf 61029808365607)) (node (lf 1116992772206690358) (lf 7969930273233320935450) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 13221666949) (lf 126452897923174) (lf 7231979457584931782704) (lf 13221666949)) (node (lf 1400875) (lf 1035927976699183158) (lf 1400875) (lf 1400875)) (node (lf 7181393995) (lf 1103492968776024076) (lf 7181393995) (lf 7181393995)) (node (lf 2007253) (lf 882806691161735176) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 9150620974244193681436) (lf 8781623070961850581072) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 8486457142587358347328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 1130507970409906202) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))) (node (node (lf 12416360585) (lf 126450683002920) (lf 12416360585) (lf 12416360585)) (node (lf 32439015923739) (lf 116554273046612) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 1130525563669954602) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342703) (lf 7453223278585886048278) (lf 3342703) (lf 3342703))) (node (node (lf 15101075615) (lf 1035922479141044268) (lf 15101075615) (lf 15101075615)) (node (lf 12953559217) (lf 9150621011627589025888) (lf 12953559217) (lf 12953559217)) (node (lf 16711999689) (lf 1130522267685158992) (lf 16711999689) (lf 16711999689)) (node (lf 105558888153099) (lf 7453277329477995986980) (lf 105558888153099) (lf 105558888153099)))) (node (node (node (lf 9740205152083120300038) (lf 85769020833820) (lf 909834889216999492) (lf 9740205152083120300038)) (node (lf 837765199679471754) (lf 100064014712886) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465227) (lf 1103475377126588436) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 936823494653034504) (lf 2039929) (lf 2039929))) (node (node (lf 1712273) (lf 94566456066088) (lf 1712273) (lf 1712273)) (node (lf 483379) (lf 8412724209487914467392) (lf 483379) (lf 483379)) (node (lf 4353854988144777773126) (lf 1130500274499485732) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3162395) (lf 7453340366678639755276) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 1117018059967332392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227823600260169882) (lf 1026937270387376212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510280784) (lf 1130534360165761072) (lf 6510280784) (lf 6510280784)) (node (lf 109960223064104) (lf 999900282413105174) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 3422904355) (lf 1116987273641803820) (lf 3422904355) (lf 3422904355)) (node (lf 6778560579) (lf 1103463281693196296) (lf 6778560579) (lf 6778560579)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999)) (node (lf 109959619084299) (lf 936838887815823396) (lf 109959619084299) (lf 109959619084299)))))) (node (node (node (node (node (lf 90117) (lf 1008922873824018516) (lf 7969930278730879074340) (lf 90117)) (node (lf 15235063971) (lf 7822257256844736544822) (lf 15235063971) (lf 15235063971)) (node (lf 6778560517) (lf 1130488177992351752) (lf 6778560517) (lf 6778560517)) (node (lf 69826438291535) (lf 7674512142180183867400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221195) (lf 774704904928591900) (lf 111063023042630) (lf 221195)) (node (lf 26941055082509) (lf 864793389076840506) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103486372243030036) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 8191327221019652587528) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 100061329932328) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8486529200181396406336) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 1103489671851704356) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195173) (lf 972854491232124940) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 8456585256) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953559197) (lf 1117009263874359380) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 16845832262) (lf 15101305049) (lf 15101305049)) (node (lf 123154362794024) (lf 7969876227838769135638) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1138823) (lf 9060728918) (lf 1071957877524906022) (lf 1138823)) (node (lf 125905692565667) (lf 9150449851752004452406) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 1103496267042521096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1712305) (lf 7674539163777948139528) (lf 1712305) (lf 1712305))) (node (node (lf 774704907479523466) (lf 8486367050803601473564) (lf 8781532989073698357310) (lf 774704907479523466)) (node (lf 6936768500368374268044) (lf 1008908577555529786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 1130494776001740822) (lf 6510223377) (lf 6510223377)) (node (lf 69826975096895) (lf 8781316788803793485836) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10537312403) (lf 954868679756480552) (lf 10537312403) (lf 10537312403)) (node (lf 65424633159703) (lf 954873080621727816) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 134702523793446) (lf 14564368585) (lf 14564368585)) (node (lf 3309873) (lf 828753600833699860) (lf 3309873) (lf 3309873))) (node (node (lf 12684861581) (lf 7822284272944942678060) (lf 12684861581) (lf 12684861581)) (node (lf 96114251522628260181950494) (lf 125352782102614) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778798148) (lf 1130525565012131902) (lf 6778798148) (lf 6778798148)) (node (lf 94567328989228) (lf 7453250302382673575962) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 2483134469) (lf 1117015861950873696) (lf 909828291207708714) (lf 2483134469)) (node (lf 819750800901554310) (lf 9150539923744552026166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 1130494775330652172) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 8191102041038283653128) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1026906483659063324) (lf 936859778536783942) (lf 1433745)) (node (lf 7449600047) (lf 1035930175990972474) (lf 7449600047) (lf 7449600047)) (node (lf 116562394103954) (lf 1103503964563554326) (lf 116562394103954) (lf 116562394103954)) (node (lf 3350935) (lf 7453223273088327909388) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 109959619084328) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 1008916276150272072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135106716) (lf 1130500274902138922) (lf 123160135106716) (lf 123160135106716)) (node (lf 3342673) (lf 8191237155624174780436) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 954857686116761644) (lf 10671579287) (lf 10671579287)) (node (lf 4362584112) (lf 126450951569498) (lf 4362584112) (lf 4362584112)) (node (lf 531485236082262086) (lf 138003608223814) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 102263641817146) (lf 747687702794911780) (lf 102263641817146) (lf 102263641817146)))) (node (node (node (lf 319495) (lf 9060728938) (lf 999895880608301104) (lf 319495)) (node (lf 90068884478223274941366282) (lf 8486511180285328752694) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13826089098) (lf 1103503963892465676) (lf 13826089098) (lf 13826089098)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 819749693805658152) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 1008911876090413120) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 1103496268250480666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 7010555458514021908492) (lf 3293455) (lf 3293455))) (node (node (lf 14564139145) (lf 126450683035688) (lf 14564139145) (lf 14564139145)) (node (lf 105016045559979) (lf 116556688965716) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269275294) (lf 1103489672657010736) (lf 123160269275294) (lf 123160269275294)) (node (lf 100064618266635) (lf 747680006213517334) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 15100780689) (lf 8486511174787770613804) (lf 15100780689) (lf 15100780689)) (node (lf 5033730115) (lf 9150621013826612281444) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 1103512765085892696) (lf 61030076801099) (lf 61030076801099)) (node (lf 105561572507659) (lf 909828290805055524) (lf 105561572507659) (lf 105561572507659))))) (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 828755801064947750) (lf 155659)) (node (lf 12013887651) (lf 8486340043499488362550) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 1130494775062216712) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503584176538181550126) (lf 6051207670890045292552) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 819740899860201500) (lf 130854232637510) (lf 1269899)) (node (lf 97318390292645) (lf 9150449853951027707962) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1103492969312894996) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 100062672109608) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 9150620994035402981440) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332425) (lf 1103492970386636836) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 7969930265536739541004) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 819749696221659180) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 125351037190230) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 138002669437008) (lf 1859683) (lf 1859683)) (node (lf 126452897726504) (lf 972859988790263830) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 1204363) (lf 126450683035659) (lf 882796791127900198) (lf 1204363)) (node (lf 1026915284114751620) (lf 8265042165009354391606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 1103503963624030216) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 7231862342004387381256) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 8486403079600620503068) (lf 7969903271426765963326) (lf 385041)) (node (lf 8707709974640019669132) (lf 1008908577555562554) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206729) (lf 134702523662358) (lf 15101206729) (lf 15101206729)) (node (lf 69826907979838) (lf 6051225687487578062860) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 14295408773) (lf 1035933474257109032) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 109958277021768) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 1103489671985922086) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 7969741118750436147220) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 9150449846254446313516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372719) (lf 136347495776342) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 1103492972534120516) (lf 15369789637) (lf 15369789637)) (node (lf 900819990092513334) (lf 936849887898239002) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 10000343173) (lf 123153758814219) (lf 855785096081817648) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1026920777310191670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 134702523580428) (lf 14564335817) (lf 14564335817)) (node (lf 2056371) (lf 7231916385199915925512) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 9150593952646429409308) (lf 999913472794427462) (lf 1695883)) (node (lf 16040468655) (lf 102263037968442) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547348) (lf 1103472078994309146) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260681) (lf 8781388846397831544844) (lf 3260681) (lf 3260681))) (node (node (lf 1777815) (lf 1026937269984591912) (lf 1777815) (lf 1777815)) (node (lf 16711622839) (lf 1026930674659786824) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 1103489672254357546) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 999880487445512212) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 1008900880974135340) (lf 14966579351) (lf 14966579351)) (node (lf 532528) (lf 8456585306) (lf 532528) (lf 532528)) (node (lf 16040911015) (lf 1130517869235929162) (lf 16040911015) (lf 16040911015)) (node (lf 102261695397899) (lf 828755800930730020) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 1368199) (lf 774704900767809564) (lf 104465953243198) (lf 1368199)) (node (lf 102816082665643) (lf 8486529194683838267446) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436432397) (lf 1103464382010146836) (lf 5436432397) (lf 5436432397)) (node (lf 7986798679) (lf 7674701293364533772296) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 954857684640038952) (lf 1187981) (lf 1187981)) (node (lf 12953460911) (lf 105561572687936) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 1130525562596212762) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 882806691430170636) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 1026943867054456872) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 1117009263874228308) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966964382) (lf 1103496269726875696) (lf 14966964382) (lf 14966964382)) (node (lf 85769020735499) (lf 792716002487304214) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 1843393) (lf 8486529189186280128556) (lf 1843393) (lf 1843393)) (node (lf 13624713411) (lf 1117018060370149476) (lf 13624713411) (lf 13624713411)) (node (lf 60480320979018) (lf 5460866824533992112136) (lf 60480320979018) (lf 60480320979018)) (node (lf 1008916276754251848) (lf 1071957877390688292) (lf 1008916276754251848) (lf 1008916276754251848))))) (node (node (node (node (lf 548883) (lf 123151745466379) (lf 7969786164642314584102) (lf 548883)) (node (lf 3020202019) (lf 7379562420672666271798) (lf 3020202019) (lf 3020202019)) (node (lf 954873085387358340) (lf 134702523547656) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407076245678) (lf 7010438362724686807048) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3020038157) (lf 819740901202378780) (lf 999913478834339920) (lf 3020038157)) (node (lf 103915460059277) (lf 8486403096093294919738) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1103500665894404116) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 828743704692031500) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 900822184887795752) (lf 14161240211) (lf 14161240211)) (node (lf 294932) (lf 1116998269160849472) (lf 294932) (lf 294932)) (node (lf 12691792317210438565960) (lf 1103500666968145956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195179) (lf 7969669061156398088212) (lf 3195179) (lf 3195179))) (node (node (lf 10537361557) (lf 819749697295401004) (lf 10537361557) (lf 10537361557)) (node (lf 34638576148527) (lf 1026943867054456918) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024035) (lf 134706147819630) (lf 6913024035) (lf 6913024035)) (node (lf 136348502523944) (lf 6272631660065350516762) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1597603) (lf 136348770959450) (lf 972868784883286054) (lf 1597603)) (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1103463281961631756) (lf 44535120453641) (lf 44535120453641)) (node (lf 64877763379250) (lf 7969732104954111623176) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 647179) (lf 9150539909450900865052) (lf 936856480001867844) (lf 647179)) (node (lf 3288719399) (lf 1116994970223067194) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1130511268676403222) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 8191048000041778364428) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 954873077803057192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 1026930672914874440) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 1130514568285077542) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260743) (lf 882806691967041556) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 900814490588217388) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 1035951066443415642) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369543845) (lf 1130525565414785092) (lf 15369543845) (lf 15369543845)) (node (lf 100064618692662) (lf 882790194058133530) (lf 100064618692662) (lf 100064618692662)))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 972878686393663536) (lf 11074117765)) (node (lf 26940786647049) (lf 100064014549046) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 7969786148149640167432) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433759) (lf 9150611967044938924060) (lf 8191291228506517274698) (lf 1433759)) (node (lf 12819226791) (lf 9150485886046581620800) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 1130500273828397082) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 1220745) (lf 116556688949288) (lf 1220745) (lf 1220745)) (node (lf 34638576115755) (lf 1117002666804592712) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701855) (lf 1130517867088445482) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244399) (lf 6125057705276382412822) (lf 3244399) (lf 3244399))) (node (node (lf 15100797085) (lf 94566456410156) (lf 15100797085) (lf 15100797085)) (node (lf 12953575601) (lf 9150612004428334268512) (lf 12953575601) (lf 12953575601)) (node (lf 15504023753) (lf 1103512764146368586) (lf 15504023753) (lf 15504023753)) (node (lf 900825487650652224) (lf 7010555471708161441828) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 9740205138888510980100) (lf 85767678656540) (lf 999903583229689918) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 9150620988537844842550) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 4966613004) (lf 1103472078591655956) (lf 4966613004) (lf 4966613004)) (node (lf 16712130743) (lf 7674728314962298044424) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 1035922479140667432) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 105560230543424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 1103475378200330276) (lf 65427317907527) (lf 65427317907527)) (node (lf 3277079) (lf 972878683977744396) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 123153758814248) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 9150593983432754987092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510329944) (lf 1103503966308384816) (lf 6510329944) (lf 6510329944)) (node (lf 100064618266664) (lf 101165136658454) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 2617548835) (lf 1035922479409578028) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 136347898544234) (lf 15235375299) (lf 15235375299)) (node (lf 1941733) (lf 7969624018563054534664) (lf 1941733) (lf 1941733)) (node (lf 109960491778120) (lf 7969876235535350530084) (lf 109960491778120) (lf 109960491778120))))) (node (node (node (node (lf 1138821) (lf 126450683002891) (lf 909828290939273254) (lf 1138821)) (node (lf 6778331173) (lf 8265006136212335362102) (lf 6778331173) (lf 6778331173)) (node (lf 1026937276696404100) (lf 1130511267736879112) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040730801) (lf 7969669054559328321544) (lf 16040730801) (lf 16040730801))) (node (node (lf 95118293049477) (lf 9150422815860589019164) (lf 1071978769453793374) (lf 95118293049477)) (node (lf 103915728511117) (lf 954865382698156090) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 7453151215494289850380) (lf 1810621) (lf 1810621))) (node (node (lf 5704425491) (lf 102261695397928) (lf 5704425491) (lf 5704425491)) (node (lf 30239992635415) (lf 8412670170690432434248) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622493385) (lf 1130534359360454692) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326251) (lf 738671707447132180) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 837764094731173932) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672799) (lf 123153758814294) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (node (lf 864785690750451723) (lf 7453232287984164061210) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1409359877) (lf 1026943867054456839) (lf 8781623047872106397734) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8265096208204882935862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1103466580496564236) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007251) (lf 7231871349203642138632) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 1026906483659030556) (lf 8191291225207982391364) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1008908578226700346) (lf 4228243499) (lf 4228243499)) (node (lf 5704933395) (lf 1103496267982045206) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 6493992581253686394892) (lf 3260675) (lf 3260675))) (node (node (lf 10671546515) (lf 1026930672914726952) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 8412724213885960978504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033282596890) (lf 1130522264866586662) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195211) (lf 855765297758978068) (lf 3195211) (lf 3195211))) (node (node (lf 1302683) (lf 954857685043019820) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 1035953265466703962) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 56631493189671) (lf 134704133701702) (lf 56631493189671) (lf 56631493189671)) (node (lf 1116992772475125814) (lf 8191327230915257237530) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 13221798021) (lf 126452293746699) (lf 882802288686039088) (lf 13221798021)) (node (lf 58827831877675) (lf 100062672404534) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1130514566540247052) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 101164197134344) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1035913684658733084) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 954868681233039424) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1130511268944838682) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 7969759128750899150860) (lf 3162383) (lf 3162383))) (node (node (lf 14564139157) (lf 7114244136) (lf 14564139157) (lf 14564139157)) (node (lf 34088820293674) (lf 1008922871206690900) (lf 34088820293674) (lf 34088820293674)) (node (lf 69825364451359) (lf 1130534359763107882) (lf 69825364451359) (lf 69825364451359)) (node (lf 3252619) (lf 7969732112650693017622) (lf 3252619) (lf 3252619))) (node (node (lf 1286289) (lf 94565114265644) (lf 1286289) (lf 1286289)) (node (lf 12953526449) (lf 1035951068054077536) (lf 12953526449) (lf 12953526449)) (node (lf 2040037) (lf 1103503968455868496) (lf 2040037) (lf 2040037)) (node (lf 1008911878707740736) (lf 7969786163542802956324) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 13490004101) (lf 1116978477548240924) (lf 936856486981271620) (lf 13490004101)) (node (lf 1417261) (lf 1116992771602710582) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130496974890811412) (lf 5436465223) (lf 5436465223)) (node (lf 8121139288) (lf 972852292208869384) (lf 8121139288) (lf 8121139288))) (node (node (lf 14027202705) (lf 837769590141796392) (lf 14027202705) (lf 14027202705)) (node (lf 417827) (lf 8486511185782886891584) (lf 417827) (lf 417827)) (node (lf 4353854987594686316566) (lf 134702523777060) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3195163) (lf 882782497476739084) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 125352782102568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 9150611997831264501844) (lf 12953559227) (lf 12953559227)) (node (lf 15101321437) (lf 134702926594110) (lf 15101321437) (lf 15101321437)) (node (lf 116553870016523) (lf 855766397270605846) (lf 116553870016523) (lf 116553870016523))) (node (node (lf 6644129827) (lf 94566456573996) (lf 6644129827) (lf 6644129827)) (node (lf 5704851525) (lf 1130484879457419272) (lf 5704851525) (lf 5704851525)) (node (lf 69826438324327) (lf 828743704423596040) (lf 69826438324327) (lf 69826438324327)) (node (lf 116557292945492) (lf 972867685371658276) (lf 116557292945492) (lf 116557292945492)))))) (node (node (node (node (node (lf 155653) (lf 1008922874092453972) (lf 8191291207615796346916) (lf 155653)) (node (lf 11476983971) (lf 837769592020877366) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1103472077786349576) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438291503) (lf 7969660047360073564168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 352267) (lf 9150359765465805717532) (lf 114361557975110) (lf 352267)) (node (lf 26391299309604) (lf 8412580091001303466042) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 1130507970007253012) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 8781623031379431981064) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422773267) (lf 100061598367784) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 1026926275271098432) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 1130511269615927332) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 999876089399001100) (lf 3162407) (lf 3162407))) (node (node (lf 837756402579759242) (lf 136347898544168) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12684992669) (lf 116556689129556) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 134703731900490) (lf 15101305041) (lf 15101305041)) (node (lf 125353386082344) (lf 8191237156723686408214) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 1204359) (lf 8456421387) (lf 7231979452087373643814) (lf 1204359)) (node (lf 125905692565637) (lf 864791192469504054) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1130517864806744072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857723101360) (lf 7969687068957837836296) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 774704907278172292) (lf 9150449837458353291292) (lf 936853181466984510) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 102261695627322) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502259728) (lf 1130496975025029142) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 6272568601973985820684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14295408787) (lf 105558888153128) (lf 14295408787) (lf 14295408787)) (node (lf 531458844581576742) (lf 1008916274136924232) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 16711885013) (lf 138001058676774) (lf 16711885013) (lf 16711885013)) (node (lf 3244351) (lf 7231871355800711905300) (lf 3244351) (lf 3244351))) (node (node (lf 14832345229) (lf 864785692495446060) (lf 14832345229) (lf 14832345229)) (node (lf 106115691405495) (lf 126450951569494) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778798116) (lf 1130534361105285182) (lf 6778798116) (lf 6778798116)) (node (lf 94566456066059) (lf 882806692369694746) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 2483200005) (lf 1117015860944044043) (lf 999900283755282474) (lf 2483200005)) (node (lf 1035923583015338118) (lf 954863185017077814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 1103475376589717516) (lf 14564270277) (lf 14564270277)) (node (lf 2023603) (lf 765686708141637640) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 1116978477548650524) (lf 972888576092618822) (lf 1695889)) (node (lf 11879702699) (lf 9150620990736868098106) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7674584201973245181964) (lf 3178761) (lf 3178761))) (node (node (lf 14563860629) (lf 116554004594728) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 8486529204579442917448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 134702523826218) (lf 1826911) (lf 1826911)) (node (lf 3178841) (lf 8781532965983954173972) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 9150539918246993887276) (lf 12819095707) (lf 12819095707)) (node (lf 532542) (lf 1117019159478976602) (lf 532542) (lf 532542)) (node (lf 531485236082262054) (lf 134706147213382) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 102263910252602) (lf 7969741127546529169444) (lf 102263910252602) (lf 102263910252602)))) (node (node (node (lf 581639) (lf 9329164394) (lf 7969930285327948841008) (lf 581639)) (node (lf 90068884532267570048622602) (lf 1008906379203444790) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13624688778) (lf 1130525561656688652) (lf 13624688778) (lf 13624688778)) (node (lf 8523800679) (lf 1071957875511640072) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957257) (lf 837764092583575592) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681310224) (lf 1026926274868330560) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834291348) (lf 1130517866014703642) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 7453277316283856453644) (lf 3326223) (lf 3326223))) (node (node (lf 972878684649324680) (lf 7114276904) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105016045559963) (lf 1008922871206723668) (lf 105016045559963) (lf 105016045559963)) (node (lf 15034212510) (lf 134701986136112) (lf 15034212510) (lf 15034212510)) (node (lf 9060401163) (lf 7674593214670058078230) (lf 9060401163) (lf 9060401163))) (node (node (lf 15101075613) (lf 1008900881645305900) (lf 15101075613) (lf 15101075613)) (node (lf 5033746499) (lf 1035953267077333092) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801067) (lf 1130534362850115672) (lf 61030076801067) (lf 61030076801067)) (node (lf 109960223178824) (lf 936849888569327652) (lf 109960223178824) (lf 109960223178824))))) (node (node (node (node (lf 286731) (lf 9060434006) (lf 828759099599880230) (lf 286731)) (node (lf 15235113123) (lf 837769593363054646) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 1130496974085505032) (lf 117111478853765) (lf 117111478853765)) (node (lf 110621361574202983892762670) (lf 6124994647185017716744) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1400971) (lf 8264961085922410414108) (lf 936859785516154954) (lf 1400971)) (node (lf 103915728511147) (lf 864793391492759610) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1130514567077117972) (lf 14027448523) (lf 14027448523)) (node (lf 2056413) (lf 6124985642184786214924) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 1116992771199516712) (lf 10403111059) (lf 10403111059)) (node (lf 409636) (lf 1035933475868033088) (lf 409636) (lf 409636)) (node (lf 66526963769429) (lf 1130514568150859812) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 8191327223218675843084) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 8264961094718503436332) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 7114276950) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 134704671424600) (lf 6913040483) (lf 6913040483)) (node (lf 126450682626059) (lf 999881586957139990) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1335435) (lf 9329000538) (lf 7674728331454972461094) (lf 1335435)) (node (lf 125355399856260) (lf 8412616117599299239990) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964805) (lf 1130525561388253192) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 738665110377365512) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 900805694495195164) (lf 7969930293024530235454) (lf 647185)) (node (lf 8707709976289488437388) (lf 1026922976333479994) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399313) (lf 138001058545686) (lf 14027399313) (lf 14027399313)) (node (lf 69826371108926) (lf 6272586616372495335436) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 954848892909928580) (lf 105560230330408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1117002666804428872) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 134701315047462) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162439) (lf 792714902975676436) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 900814489246040108) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 8456585302) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789605) (lf 1103496271069052996) (lf 15369789605) (lf 15369789605)) (node (lf 100064618528822) (lf 999900282681540634) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 11074084997) (lf 1035953267681312868) (lf 882806693846089776) (lf 11074084997)) (node (lf 26940786663461) (lf 1035927976699150390) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399305) (lf 138001058463756) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 792708305905909768) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 1008892086894460956) (lf 999917870841004102) (lf 1302663)) (node (lf 11745452199) (lf 1116994970625966138) (lf 11745452199) (lf 11745452199)) (node (lf 46734747664404) (lf 1130493676758532122) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293449) (lf 828753600296828940) (lf 3293449) (lf 3293449))) (node (node (lf 12416376969) (lf 1035944469373550632) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 1035937872572366920) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034719) (lf 1130511270018580522) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342687) (lf 7969930269934786052116) (lf 3342687) (lf 3342687))) (node (node (lf 14966841503) (lf 1026915279752052780) (lf 14966841503) (lf 14966841503)) (node (lf 12953575613) (lf 136347898544218) (lf 12953575613) (lf 12953575613)) (node (lf 16577781927) (lf 1130522267282505802) (lf 16577781927) (lf 16577781927)) (node (lf 102263910383674) (lf 7010528450110397169700) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 1122313) (lf 837755296490520604) (lf 909831590682116158) (lf 1122313)) (node (lf 102815948431523) (lf 1026920777712959542) (lf 102815948431523) (lf 102815948431523)) (node (lf 5033730061) (lf 1130485979774369812) (lf 5033730061) (lf 5033730061)) (node (lf 7986798647) (lf 7969849198544423469064) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 94563771711528) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 1008911876090445888) (lf 12953460909) (lf 12953460909)) (node (lf 65426915254343) (lf 1130534358689366042) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162391) (lf 101164465569804) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 1035951066443415592) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 116556688998484) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1130517867491098672) (lf 1843297) (lf 1843297)) (node (lf 94560953106439) (lf 7969786155846221561878) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 15101075601) (lf 1026915280154820652) (lf 15101075601) (lf 15101075601)) (node (lf 14161584323) (lf 1117019159479009382) (lf 14161584323) (lf 14161584323)) (node (lf 60480320978986) (lf 6051162634893771505672) (lf 60480320978986) (lf 60480320978986)) (node (lf 1026930675263766600) (lf 7231979450987862016036) (lf 1026930675263766600) (lf 1026930675263766600))))) (node (node (node (node (lf 548899) (lf 123154631229526) (lf 855785095410728998) (lf 548899)) (node (lf 6778298403) (lf 7822284278442500816950) (lf 6778298403) (lf 6778298403)) (node (lf 1026930679425286276) (lf 138001058430984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958125) (lf 7231799291609604079624) (lf 1958125) (lf 1958125))) (node (node (lf 3020136461) (lf 9150404801462079504412) (lf 1071971072872398928) (lf 3020136461)) (node (lf 130303739125901) (lf 900822187169611834) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1130525562193559572) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 7010429357724455305228) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 102260621656104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 954873077937373256) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498068) (lf 1103503965503078436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3244331) (lf 8191029990041315360788) (lf 3244331) (lf 3244331))) (node (node (lf 10537361549) (lf 9150404810258172526636) (lf 10537361549) (lf 10537361549)) (node (lf 69823216705591) (lf 1035951066443415638) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181459523) (lf 138004682702958) (lf 7181459523) (lf 7181459523)) (node (lf 837764092583575559) (lf 7453223280784909303834) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 7158066364012550996100) (lf 9060728922) (lf 999890383050162214) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 900819989488533558) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 1130484879725854732) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 8191093033839028895752) (lf 2023669) (lf 2023669))) (node (node (lf 385031) (lf 954848891365916700) (lf 972885277557702724) (lf 385031)) (node (lf 4228259887) (lf 102263037837370) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 134700241305622) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 8781343810401557757964) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044238822162438) (lf 109956934729768) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 109958277054536) (lf 105015642841255) (lf 105015642841255)) (node (lf 51683154083914) (lf 1103496269055787046) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293511) (lf 101165002440724) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 9150485875051465343020) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 123152416637018) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003074083391570215076) (lf 1103512763743715396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 100062672109579) (lf 972862187813519386) (lf 100062672109579) (lf 100062672109579)))) (node (node (node (lf 13221601413) (lf 126450951569419) (lf 999900284157935664) (lf 13221601413)) (node (lf 26391030841380) (lf 1008906378532306998) (lf 26391030841380) (lf 26391030841380)) (node (lf 6107553867) (lf 134699570216972) (lf 6107553867) (lf 6107553867)) (node (lf 2040053) (lf 8191147077034557440008) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 1026906485403975708) (lf 8191327257303536304202) (lf 1695903)) (node (lf 16040452263) (lf 900825487046672448) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 134702523695130) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301))) (node (node (lf 1515669) (lf 123151745466408) (lf 1515669) (lf 1515669)) (node (lf 34638576115739) (lf 109959619362888) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909938767) (lf 1103500667370799146) (lf 52232909938767) (lf 52232909938767)) (node (lf 3285391) (lf 6493992586751244533782) (lf 3285391) (lf 3285391))) (node (node (lf 1581215) (lf 1008900880974168108) (lf 1581215) (lf 1581215)) (node (lf 106115557171377) (lf 1026943868799320160) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040039) (lf 1130534361910591562) (lf 2040039) (lf 2040039)) (node (lf 954868679756480519) (lf 7231916400593078714404) (lf 954868679756480519) (lf 954868679756480519)))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880736284) (lf 1071961177267748926) (lf 79791760605864921497911300)) (node (lf 837765199746654346) (lf 1035927978309894198) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5369266188) (lf 1103473178103300116) (lf 5369266188) (lf 5369266188)) (node (lf 16577781943) (lf 7969876220142187741192) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 94565113888808) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1116998268757950528) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130496975964553252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 1071957875780075532) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 1035953265466703912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150619963546) (lf 1008922873220038740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510329936) (lf 1130525564072607792) (lf 6510329936) (lf 6510329936)) (node (lf 100059182333963) (lf 936849887629803542) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 2885984291) (lf 9150620983040286703660) (lf 2885984291) (lf 2885984291)) (node (lf 1017928978064244931) (lf 1103458883646619656) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1941677) (lf 8190984947447971807240) (lf 1941677) (lf 1941677)) (node (lf 1117002667811340360) (lf 8191237164420267802660) (lf 1117002667811340360) (lf 1117002667811340360))))) (node (node (node (node (lf 1204357) (lf 136348502523990) (lf 936849888703545382) (lf 1204357)) (node (lf 6778363941) (lf 8412580088802280210486) (lf 6778363941) (lf 6778363941)) (node (lf 56630687899719) (lf 134699301781512) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941713) (lf 8191029983444245594120) (lf 1941713) (lf 1941713))) (node (node (lf 6346382602072256233604) (lf 837755301054070812) (lf 882809985267433534) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 9150539925943575281722) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223439) (lf 1103472078725873686) (lf 6510223439) (lf 6510223439)) (node (lf 1126034063100707004) (lf 7674512144379207122956) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5704491029) (lf 1116994970222805032) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 8486457146985404858440) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 1130496976098770982) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 7674584206371291693076) (lf 3178801) (lf 3178801))) (node (node (lf 103914386186381) (lf 837764095804915756) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 1035953265466703958) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (node (lf 94563771711499) (lf 8191102050933888303130) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 2483101701) (lf 1026943867054456843) (lf 828759099868315690) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8412670160794827784246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 1130488178260787212) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 747672309632122888) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 1035913683047989276) (lf 8781587035567761784900) (lf 1187979)) (node (lf 7449468971) (lf 9150593969139103825978) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1130517865746268182) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 1035937872303685672) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 8486511190180933402696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1103503965637296166) (lf 15101305045) (lf 15101305045)) (node (lf 3342667) (lf 7674701299961603538964) (lf 3342667) (lf 3342667))) (node (node (lf 1302679) (lf 8265096202707324796972) (lf 1302679) (lf 1302679)) (node (lf 860289795624386718) (lf 125351439925338) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 65428391780423) (lf 138002668585030) (lf 65428391780423) (lf 65428391780423)) (node (lf 100064014286859) (lf 8781650062872800903194) (lf 100064014286859) (lf 100064014286859)))) (node (node (node (lf 1105927) (lf 136347495776263) (lf 7969876242132420296752) (lf 1105927)) (node (lf 58827831894059) (lf 1116992771199811638) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 1103496267310956556) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 909828288926007304) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1116978477548781596) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 9150539929242110165056) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 134700509741082) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 8191120057635816423436) (lf 3211535) (lf 3211535))) (node (node (lf 1515657) (lf 136347495612456) (lf 1515657) (lf 1515657)) (node (lf 34088820293658) (lf 1026937269984608340) (lf 34088820293658) (lf 34088820293658)) (node (lf 105785658228184424395685918) (lf 138001058758704) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3187075) (lf 8191093041535610290198) (lf 3187075) (lf 3187075))) (node (node (lf 1581213) (lf 1116987273641672748) (lf 1581213) (lf 1581213)) (node (lf 869299194305118384) (lf 1117015860944126048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876169) (lf 1130525566220091472) (lf 1876169) (lf 1876169)) (node (lf 1008911876090232843) (lf 855785095276511268) (lf 1008911876090232843) (lf 1008911876090232843)))) (node (node (node (lf 900799099506311300) (lf 85770363011100) (lf 972885284000301124) (lf 900799099506311300)) (node (lf 26941055131685) (lf 7379562422871689527354) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130500273425743892) (lf 6376005711) (lf 6376005711)) (node (lf 991350) (lf 999873890375745544) (lf 991350) (lf 991350))) (node (node (lf 1204243) (lf 864791188308672552) (lf 1204243) (lf 1204243)) (node (lf 417811) (lf 1008911876761583680) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 138001058660388) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 7969876222341210996748) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 1117019159478976552) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 1026937271729553492) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 138001461477438) (lf 123710025179345) (lf 123710025179345)) (node (lf 9060401192) (lf 7969849206241004863510) (lf 9060401192) (lf 9060401192))) (node (node (lf 11208532131) (lf 1116987274044571692) (lf 11208532131) (lf 11208532131)) (node (lf 6778593349) (lf 1103464381204840456) (lf 6778593349) (lf 6778593349)) (node (lf 61030076833871) (lf 7010429355525432049672) (lf 61030076833871) (lf 61030076833871)) (node (lf 116554004594699) (lf 999889283538534436) (lf 116554004594699) (lf 116554004594699)))))) (node (node (node (node (node (lf 286725) (lf 1035944471588290644) (lf 8191327236412815376420) (lf 286725)) (node (lf 12013854883) (lf 837769592289312822) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1130493675550572552) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503516619794991923246) (lf 8191020976244990836744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 614411) (lf 7084369465202851627036) (lf 118759604551750) (lf 614411)) (node (lf 24741830492172) (lf 8486367067296275890234) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989319) (lf 1103489670777962516) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 5534689831825006821388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5570256915) (lf 1026920777309929512) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 134701180829732) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 8191264172823892541452) (lf 3211559) (lf 3211559))) (node (node (lf 837755303000948874) (lf 7822239236948668891180) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1564735) (lf 1117009264277127252) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 138002266783818) (lf 15101272273) (lf 15101272273)) (node (lf 125351036780555) (lf 909809593067552790) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1335431) (lf 123151745499147) (lf 7969849215037097885734) (lf 1335431)) (node (lf 94569074278532) (lf 7822320307239519846454) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768159698950) (lf 1103500665089097736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947))) (node (node (lf 139275) (lf 900805693153017884) (lf 972881979022819390) (lf 139275)) (node (lf 8707655931444491223180) (lf 1116994970223034426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448521) (lf 1103478675795738646) (lf 14027448521) (lf 14027448521)) (node (lf 69826908110942) (lf 675616914617319436) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 117108525670547) (lf 105559156588584) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091763) (lf 1026930672914841672) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 1103486373450989606) (lf 15101272265) (lf 15101272265)) (node (lf 3277119) (lf 747678906701889556) (lf 3277119) (lf 3277119))) (node (node (lf 103914386137229) (lf 8412580083304722071596) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405487) (lf 1117019159478976598) (lf 106115691405487) (lf 106115691405487)) (node (lf 55531914428452) (lf 134703328313412) (lf 55531914428452) (lf 55531914428452)) (node (lf 837769590141796363) (lf 101165405093914) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 4630683653) (lf 1117015862219309152) (lf 1071957877793341482) (lf 4630683653)) (node (lf 1035927981061849222) (lf 100061598629942) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 1130496974353940492) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056419) (lf 7453250292487068925960) (lf 2056419) (lf 2056419))) (node (node (lf 1302667) (lf 8412724189696705167388) (lf 999910174259494982) (lf 1302667)) (node (lf 11879702695) (lf 1035930177333149754) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1103512760656707606) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 7969732107153134878732) (lf 3211529) (lf 3211529))) (node (node (lf 1237129) (lf 116554273030184) (lf 1237129) (lf 1237129)) (node (lf 12953526455) (lf 1026930673317609544) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 138001058709546) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277145) (lf 936830091722801172) (lf 3277145) (lf 3277145))) (node (node (lf 14966579355) (lf 954857687458938924) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 126452293746778) (lf 4362584112) (lf 4362584112)) (node (lf 531481387455791142) (lf 138004682096710) (lf 531481387455791142) (lf 531481387455791142)) (node (lf 1026922976333217803) (lf 8191102056431446442020) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 1122439) (lf 136348502573176) (lf 8191327243009885143088) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 9150593966940080570422) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263322349706) (lf 1103512759985618956) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800663) (lf 7231979435594699227144) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 864785690750451752) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132547092496) (lf 105560230510656) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48934106587207) (lf 1103500666297057306) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178773) (lf 8191147079233580695564) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 136347495645224) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 1026937269984641108) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160269275294) (lf 138000521019440) (lf 123160269275294) (lf 123160269275294)) (node (lf 85770966990876) (lf 7969741119849947774998) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 1581201) (lf 9150593961442522431532) (lf 1581201) (lf 1581201)) (node (lf 5570650179) (lf 1117018059967381604) (lf 5570650179) (lf 5570650179)) (node (lf 61030076604459) (lf 1103512765488545886) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223211592) (lf 972878685588357156) (lf 109960223211592) (lf 109960223211592))))) (node (node (node (node (lf 548875) (lf 6040502283) (lf 7231916401692590342182) (lf 548875)) (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1103478674856214536) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911055) (lf 6493929528659879837704) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 8412535038512355262492) (lf 999910180299456586) (lf 1663115)) (node (lf 97318390292621) (lf 900822186095870010) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1103496267847827476) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 6272559594774731063308) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 100064014286888) (lf 14161207443) (lf 14161207443)) (node (lf 409620) (lf 1116998268758081600) (lf 409620) (lf 409620)) (node (lf 66526426865737) (lf 1103496268921569316) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 8781650055176219508748) (lf 3326247) (lf 3326247))) (node (node (lf 1946370060) (lf 8412535047308448284716) (lf 1946370060) (lf 1946370060)) (node (lf 69823350956079) (lf 136347495645270) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 134705074077790) (lf 7181475939) (lf 7181475939)) (node (lf 9060565032) (lf 7969930271034297679894) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 1335443) (lf 136347495645191) (lf 7969876236634862157862) (lf 1335443)) (node (lf 1026915284114751620) (lf 8486403093894271664182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1103512759717183496) (lf 40136939708425) (lf 40136939708425)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 9150485866255372320796) (lf 8191327250706466537534) (lf 253963)) (node (lf 1433647) (lf 1035930175722438714) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 1130507970141470742) (lf 15101206673) (lf 15101206673)) (node (lf 3162371) (lf 7010456379322219577356) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1116998268757737512) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 109959619199048) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905947) (lf 137999849930790) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211591) (lf 7674638249566820237332) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 900814489514475564) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 136347898544214) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676933) (lf 1103500669115629636) (lf 15906676933) (lf 15906676933)) (node (lf 1008906381149601846) (lf 7453340374375221149722) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 13221568645) (lf 125351439925259) (lf 101166881488944) (lf 13221568645)) (node (lf 22542605918217) (lf 100062672371766) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270217) (lf 1130507969470382092) (lf 14564270217) (lf 14564270217)) (node (lf 1859763) (lf 7453277314084833198088) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 8486529180390187106332) (lf 1071975465952673862) (lf 1433735)) (node (lf 12819226795) (lf 7822320312737077985344) (lf 12819226795) (lf 12819226795)) (node (lf 48384216432660) (lf 1130494776270176282) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326217) (lf 7453232280287582666764) (lf 3326217) (lf 3326217))) (node (node (lf 14563860617) (lf 116555346772008) (lf 14563860617) (lf 14563860617)) (node (lf 136352328261814) (lf 9150620998433449492552) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701911) (lf 138000118366250) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162479) (lf 8191327227616722354196) (lf 3162479) (lf 3162479))) (node (node (lf 1302685) (lf 94565114232876) (lf 1302685) (lf 1302685)) (node (lf 106115691389105) (lf 8486529217773582450784) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 1103503968053215306) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 102263037575179) (lf 7453250307880231714852) (lf 102263037575179) (lf 102263037575179)))) (node (node (node (lf 40134926016521) (lf 864776894657396764) (lf 936853188446388286) (lf 40134926016521)) (node (lf 102816082649251) (lf 1026920779055136822) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436383245) (lf 1103466581033435156) (lf 5436383245) (lf 5436383245)) (node (lf 7986667575) (lf 8191210127429340741640) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 94564040146984) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 1026926274868363328) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 1103473179177041956) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 909828289194442764) (lf 3211543) (lf 3211543))) (node (node (lf 50029859659795) (lf 123152416636968) (lf 50029859659795) (lf 50029859659795)) (node (lf 102816351084699) (lf 8412724220483030745172) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 1103500667773452336) (lf 53332690018385) (lf 53332690018385)) (node (lf 94560953106443) (lf 855785094336987158) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 1008911880251736208) (lf 9150611975841031946284) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235326147) (lf 126452293779558) (lf 15235326147) (lf 15235326147)) (node (lf 60480320782378) (lf 630578719320277000) (lf 60480320782378) (lf 60480320782378)) (node (lf 1035937874518523976) (lf 882795691616272420) (lf 1035937874518523976) (lf 1035937874518523976))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082390) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 864791189785149494) (lf 3020234789) (lf 3020234789)) (node (lf 8412670170696942895236) (lf 1130507969201946632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958097) (lf 675614715594063880) (lf 1958097) (lf 1958097))) (node (node (lf 80999653353768227677749252) (lf 819740902544556060) (lf 999917876880851032) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 9150485882748046737466) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1130534358286712852) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 7231790286609372577804) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 1008908577555300392) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 954873078205808712) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900403601495457864) (lf 1130525563267301412) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3260715) (lf 6125057704176870785044) (lf 3260715) (lf 3260715))) (node (node (lf 12684861595) (lf 819749698637578284) (lf 12684861595) (lf 12684861595)) (node (lf 69823216705583) (lf 123152416637014) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181459491) (lf 1130511271360757822) (lf 7181459491) (lf 7181459491)) (node (lf 837764092583575563) (lf 6272640667264605274138) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 1089541) (lf 8456454155) (lf 7969930279830390702118) (lf 1089541)) (node (lf 56628540203047) (lf 954863182332723254) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 1103464381473275916) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056437) (lf 8781388844198808289288) (lf 2056437) (lf 2056437))) (node (node (lf 385055) (lf 85767947468828) (lf 999906875724578884) (lf 385055)) (node (lf 7449485359) (lf 8412724206189379584058) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 137998776188950) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 6125057699778824273932) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965446) (lf 109957203165224) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 1117002666804461640) (lf 105015642742935) (lf 105015642742935)) (node (lf 51683154083866) (lf 1130517866820010022) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342663) (lf 936849887495585812) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 900814491930394668) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327646) (lf 1117015860944044122) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (node (lf 100064887128118) (lf 999883785980395546) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 11074183301) (lf 1117019160485757030) (lf 1071957878195994672) (lf 11074183301)) (node (lf 22542538801160) (lf 1026920777310224438) (lf 22542538801160) (lf 22542538801160)) (node (lf 6107521091) (lf 137998105100300) (lf 6107521091) (lf 6107521091)) (node (lf 2007269) (lf 855785093397463048) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 1035913683316555804) (lf 8191327260602071187536) (lf 1695919)) (node (lf 16040583343) (lf 8412670166292385923136) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 138001058578458) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 765688907164893196) (lf 3260685) (lf 3260685))) (node (node (lf 1777813) (lf 125351037157416) (lf 1777813) (lf 1777813)) (node (lf 34638576050203) (lf 1117002667207360584) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1130522265135022122) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309935) (lf 738672806958759958) (lf 3309935) (lf 3309935))) (node (node (lf 1843359) (lf 1026915279752085548) (lf 1843359) (lf 1843359)) (node (lf 12953559225) (lf 1035951066711900256) (lf 12953559225) (lf 12953559225)) (node (lf 1892553) (lf 1103500669920936016) (lf 1892553) (lf 1892553)) (node (lf 105562176667712) (lf 792723699068698660) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 9740205152082650513412) (lf 1026906483658653724) (lf 107764488126532) (lf 9740205152082650513412)) (node (lf 837764100167843978) (lf 1116992771199942710) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 1130494775867523092) (lf 1695823) (lf 1695823)) (node (lf 136356019617974) (lf 8191237149027105013768) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1450129) (lf 1116987273641295912) (lf 1450129) (lf 1450129)) (node (lf 450611) (lf 105561572720704) (lf 450611) (lf 450611)) (node (lf 65426780905495) (lf 1103478676735262756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326231) (lf 7231979437793722482700) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 125351439925288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224218816401005428890) (lf 8486529211176512684116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332622901328) (lf 1103512762401538096) (lf 53332622901328) (lf 53332622901328)) (node (lf 102258474024971) (lf 972878684648833046) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 2886000675) (lf 1035922480751755308) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1130480481410842632) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 5534689829625983565832) (lf 15906676909) (lf 15906676909)) (node (lf 109960223506504) (lf 8781532974780047196196) (lf 109960223506504) (lf 109960223506504))))) (node (node (node (node (lf 1335429) (lf 136347495612427) (lf 972878685722574886) (lf 1335429)) (node (lf 6778298373) (lf 8486367065097252634678) (lf 6778298373) (lf 6778298373)) (node (lf 56630687883331) (lf 137997836664840) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941681) (lf 828747002958528520) (lf 1941681) (lf 1941681))) (node (node (lf 702640716170477700) (lf 864776896402423836) (lf 7674728344649111994430) (lf 702640716170477700)) (node (lf 103915460010125) (lf 954865384040333370) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 1130493676490096662) (lf 6510223433) (lf 6510223433)) (node (lf 69826975227999) (lf 7969660049559096819724) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5704425477) (lf 102263037575208) (lf 5704425477) (lf 5704425477)) (node (lf 65425170161703) (lf 954873079279550536) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 1103478676869480486) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230797) (lf 9150422824656682041388) (lf 121506572230797) (lf 121506572230797)) (node (lf 96114251527134608856825886) (lf 125351439925334) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007363) (lf 1103500668712976446) (lf 15504007363) (lf 15504007363)) (node (lf 1026915279751708683) (lf 828755800259641370) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 4630585349) (lf 1035951068658057312) (lf 7453277332776530870314) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8486457137089800208438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013061) (lf 1103472078054785036) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056439) (lf 7674593206973476683784) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 1116978477548617756) (lf 8191327254005001420868) (lf 1187975)) (node (lf 4228243495) (lf 1008908579568877626) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1103500666028621846) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 7010501415318493364236) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 109958276907048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1008916274808094792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1130525563401519142) (lf 15101304989) (lf 15101304989)) (node (lf 3178833) (lf 882786895523250196) (lf 3178833) (lf 3178833))) (node (node (lf 1564831) (lf 8412670155297269645356) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 1117018059967332442) (lf 1581121) (lf 1581121)) (node (lf 65428391780391) (lf 134704670638150) (lf 65428391780391) (lf 65428391780391)) (node (lf 864793387331960843) (lf 828753601907441700) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 73735) (lf 136347495776267) (lf 936845484885590064) (lf 73735)) (node (lf 58827831861283) (lf 100064014581814) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 1130517865075179532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 936849886690279432) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 85770363551772) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 954868682575216704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 137999044624410) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 8781415867995595816972) (lf 3244303) (lf 3244303))) (node (node (lf 1777801) (lf 8456421416) (lf 1777801) (lf 1777801)) (node (lf 34088820228122) (lf 1035944469373567060) (lf 34088820228122) (lf 34088820228122)) (node (lf 105785658223678075989245982) (lf 1103486374122078256) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3219847) (lf 6494001593950499291158) (lf 3219847) (lf 3219847))) (node (node (lf 1843357) (lf 94566456442924) (lf 1843357) (lf 1843357)) (node (lf 1597507) (lf 123153758896224) (lf 1597507) (lf 1597507)) (node (lf 2040009) (lf 1130534362313244752) (lf 2040009) (lf 2040009)) (node (lf 1035933476472012864) (lf 882806693040783396) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 1138699) (lf 7822194192156302082076) (lf 999906881764573252) (lf 1138699)) (node (lf 26941055131661) (lf 7822284280641524072506) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 134702523645972) (lf 7449747535) (lf 7449747535)) (node (lf 8121139288) (lf 7969930263337716285448) (lf 8121139288) (lf 8121139288))) (node (node (lf 1543675923) (lf 900819985864507432) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 9150593972437638709312) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1103486373316771876) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 909804095509413900) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 126452293746728) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107357) (lf 9150621005030519259220) (lf 12685107357) (lf 12685107357)) (node (lf 15101321433) (lf 134703329247300) (lf 15101321433) (lf 15101321433)) (node (lf 5771689995) (lf 8191210135125922136086) (lf 5771689995) (lf 5771689995))) (node (node (lf 11476967587) (lf 7084387493895012302902) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 1130485978969063432) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 7231790284410349322248) (lf 69826438324303) (lf 69826438324303)) (node (lf 116557561380948) (lf 1071946878650204196) (lf 116557561380948) (lf 116557561380948)))))))
set_option maxRecDepth 524288 in
private def p38998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a62eb807ca3cf012405051e580e202ec8c1d1830d89478e27a8138a3c30b4c03591df8656090a8eec7550dfd476e347868b05a602248e882a50d120ee407581dd0139476667e91d79aba094c60a51d5843a25da682cd05180e10bc68449198d12096c48f85fb1231474e47a88f90bf623ca8e8c689040a09e28e5c5b7084d472610d8b92a3871a241e7832b076926c618a83bf238d08c611891af1af11af635e86f3026108c64d882310d1e1a2c16d82a5059e468c6ca51998566018c34480bb230e1b7c1df86b9076a1c2418a8238936306fc4d851818112027a8acd1590e0944368c091871bbe45f48c849b1a38608c414c8d79239230c48cc910d04a226c46a0510da38647346769199062a4724618805f04620a646bc82911ab60ac48e586b10dda1c148c68d41066e332488691cf835e04c28e5d199238608c414c8d79239230c4071805f0522356c158827b0d12192c31f86c50e3a01c48e582df00760efc64b83b902aa0b4c1a051cd832a46aa8ccc68923320ed28e5c05f028201c401d8c96a39305746ca45d38ba608b28e3c2df223608e28e2c75d0e09470e11891c1a35e46f28dfc75f0df546f6347868b0d120aa4156808d059e46e28ddc2ad237307fc13c51b7892615aa8dac75d0e5946ce37d91b18ebe1b728d7c1bf0d120b248d6c3d3077108c61188d94a3571a248d4c08b030945ee325863f00d201ac1a0917a846308c48d151a781820bca8d2c6b10d8a01c28d1c689037e0f441dc51a183ee46828cdc1c522c108c634486b522ee356c11882c91af209f468d827f18d20b4c6a081f7055e034c18a832d1992014c113802f22c233b40d78103233646840ac8c30a343018c12881310472467e37987550e15466e6768103035e018c64b815d186200ec12880e3232b04c403891938dda45663ae86c48dd31d7c3744231a32a36541e78d79037e08c48ac86890452346c1268d4123260cac1de5195837e1a241dc91938462456416982c91a8235e412682291a3545de3449165811a464a886c0fd020645921dbc08f2219097e360870c846323e44778231039a45dc6f44231846223d434488e50ee246546ad825d04be1db43b788f9076e192c31f838723320ed41dc831505a60b246a083411af208e438486b90dbe466c05d80e3233b0574618519ba2fa1ab28ccc3d11b29465e38680bb0d821b8a8c4c689231146563449193859e09d28c8d0f11bd10ede1db8ced035e3324118d18b1b2908a6114801f0461462e344832d0d6b0f441da43b7835a02bc0549159076e1a2404581850312064c0c58195003a00bc64b8c690082025c36986b50e3e462c115821b1a35462e0d680b701521a248c583b9077e0f4c16f8d78a31f022c8c4518d83ee08e28c5c1ad0192035c8c5856b1bd1462e34481b7036633246769189821a06228c3c2df230b02ec38e91838eba1b6a8c0c0e705be1c7435886db017611ec6e3517f80a202728bec4871b8d45ee34480cd019e0ef28bcd16b1a3545de2ab88eca2eb1a248b9c0c101860ef28b8c06b05a645ae0fe8242a2b345ac8ac86851b2945be03582d303fa09128b5c5dd22de27f44fc9159136a057c61888f70ba227d42c886650b8645ac2e2516f870e44e48b7866113a545be8ac916d89fa19ea8b5c43304a2377c3118d78a2b3176c8ac5167804200cc1135159a2b227f42e889f50cca459a8b4c04f21e5459e4fe83870d5145968b08ceca2c7199435451618d12457e0458188a2b345548ac89b70ba645764fb915b8cbe19f28accde522af14244e951558cba19f21dbc38713e20edc4f791398cba1aa24d8c32b1b290ede1db852922aa18fc31b9138876f275c4f889e10a9637a40e689b101ae159a1dac3b701a60ed28aac98f13e20e1c8a9c6690d51454634482d70c2644c606a83b89363073489889b10779453e10382090ca54536292914b8caa0d3434351498cbe19ea8a3c65d0d5526c64d889ef139a19844f091458a0e19fa8a1c0f903dd26c689e84fd139a151429289bf096a14ac4d885d513d64506335841d09f144fe24d8624a27b19cc89dc65522730d2c34351378ce619541a48686a26344c44d39135870e0f12899c1ff00a608aa898c3870a8a0e944f8898f225f19a4355512d85ee08d4192512b81ee0bca178c68906e60dd4183827285d70bc417580d8a253185434e5127859a09ca892c501224712d42645121803a00c42094efd9dfa0a0c82e4201840207fc88c511f86e6446404681ff059e09ca88ec2e122371c143ae871c86ef1a241be8376a2331a241bb51178396158a000c009000a000423d843109de108409991158e66444e3aa86f2a223032c0688034840708041018652a21f023c616910d8926119a885c49701b1442624791069e2b3d3c78a84ef1e95441e0e08562a20b43c42b25103817e03340f7510180ce113403e50ff81a607ba87ec689159543ee03380f300f943e6033844900f943de396875d0e7d43d62c2869c8acb30842988c2c88c3023c1f584608ac3159406a8560a1e7019c07a844300f943c60e090ef8b0243b6247856688c3123423050eb88b214d2874c20504e1439e22c853aa1cb044c0c150e38cc619fa870c4bf098200d2858c67f0c560c32814d0b12152170481450df840a0b3412550dd8a8e436e25e85349453436c51485111491436e28385091455) (ReplayFast.packedGroup 6 0x9d401780d322c1474e0dd91cca313070c8c4419b81161a240cd48e581161a2401c803b189e32140cdc10b0336061a3b8c2ff072a0d722b2c0eb22fd07b616d86470c7e07b411885d30aca474a3b6c2f906b91ad666885e719c1159616d81ed0ba61ad4692824d04a233f460a80f105b61a2c905862483db1ad4325863f0d120b5c0df83bd25060d040f68d2504a2051c60a45598aca300a0f6d177037e18fc32582d70d120ef435a9283068246248f8920507720efc8bd88f911ca23bc3b8876d2512184c06c85b701b607840f6922710d6159c2ac816d19d54a2623b84950922125c943918701ce37746e5853119c94a1e0b8855b19d54a0e34482d7037e0ef435a917b22ee0cdc2e58613048a11dc2488497005e466c8f891fb0d120ef419b83b9077e32b40308d471b160ac40739200a4c3124406c520585620acc68e51e380c235646a79205036e478a92cc3e5002d483e2438d2ea40f1a240e4832d0779462e1298cf08d6b0b6c35a918b00fd47be2e586128d6b1ad48c5c2d72345443e344834d06960ed24edd20f0c251ad60ae86b49343119c385c48d0c491ad635a80af035a0acc03191770d121c2c4ed88f5133a27ec128926902e2156c6068c0303ee4584131802f003a00c407e810b0e2a08ac8878bfb0eb616cc61086b718360f8c02380168e171ad405780a9046245dc8c591a30192035c38591ef181a0944903470b8466191c31f85e70e1609448e9470b835a2ffc61081af08ce300c01891608d6b08c4159806322ee462c4d086b5250609440ae815517fe30345fd808503ee03fc09886f30eaa1c5c385826324c2496235ec6bd0e154a16098810301fe31c2385c0630dc21c2c05d8603047d4a0e11882330c8e18fc8e9c5cf23a51ad634483150d694a061319271817646c438947118eba1c424d0c8f9049a1a244d0925f85f20c3292ad25f24aa311a35cc68b227d1ac603182b701761b7c35c87090db61ac438e9270a3330234167868904ea09e413d81f1233149c63449271231949fe0fb85c1047d49f6031918d047a17046a7527b817649e68e8918ca4ef1d6c384527582623292936c0e301be2fda92cc0e324b2179c6105269849a0944603525f850609fc67a52538eb61b2290dc06304a2494a03fd18b0ba601fc934868b194649b492f407f8d1201fc0418085199e34740e2921aa4bf174c651925f00c208c493782b70d1202ec36f86b90de20f441da8315026149ce2f38d32a4e30c541da83bf05c9484e35c9212a4df1224697526d836e47f469f526b80c202ec8f38138a4d3038c933c15d1815497e07e810324bd499627a856b1a7d498e07380baa4c3038c06f91ed243e2fda92fd19b199d497606a83bca4b7023c2315259a2ee036c07180df181a311c024925781120282903d177038a45840858c7b2356062c15b91cd188e010404b86d3240e0b8292ac27d1881494e01d8070a4a31a24325863f037e468c1a083bca49f34cc2e08db8a30b4614170524d862a4632925cccf0b82337a924c0530139491e0a38c0c8e0f1c1c922c75f0e2547468e88708a487018c91052419a66308491080e3223948fe02a80a0a47b0224024809ca4771a3c3468049009606aa91cc0390d8201d411d86c5002a1ac43968422a43f123490f51f7890a12246dc46c38e6e02ec36186e48d831c1438686b10d821b1439a91f6a46f1ae491ac6df017548ce05d86db0dbe1ac435c86c50e6247de8fb8074a4630f8405d84230dbe48be3ad8730a44f07248c4868907720ef41df831505ca1c7435886db0e0a02ec11e9226a45b0a4413a522b8e1a1d2c39a522980c60194697522782e2333a912c1f104f1488e8c58d90a44307dc11d521f8112118a90ec3e509ea109a90dd161059e48660178278a42f018c3448239231a07c46a19215859e09e28ecc5e707ca14c422f5189811646223d1c08504fe037c8fa45d38ba646f48bb91d90f46351a909c6f10261484623f848b1aa643c46ac520581fa040c8cd8cd0989b040c88247a3a40a08c42e991d9237a0b4c34481bf07720ef419b87a31899483603880050261482e02691008f4732b4035920b035e018406f827f077e0af404287a3241a0364907c4772401483634580f90c491e8e04787a30bce361a905ccd7241307748d552078ebe1c7a902d1d91ab9477e047848d01b1476616991a28ba70b4c03591d903fa477c0df85d2a407479c05d5105a20a02ea8ffc75b0de1479e37891d18eb61b7a882c6bd0dc1174e16980eb23b207f4029808923a201ac118868907720ef406c83bf066e47348f3827b23e209148ff8cd71aba0adc23b81fd00d6174c6568061220a038c900510580c211dc60f8c0d240612342479105184230b42f384f51719480e15b91ed240302ec37182e30e471b0439151ff995a06bc66b51fda1e218928fdd1f919d606dc64d51f9835e06cc66251f78012108a2e9c5d300f947d615b918700c2019465b51f38bce32e28f8c083010a33428f6c0e701c630928f3c1fd00a6089a8ecc2d30112474403582310d1e1a2c34482a5037e0ee41de83bf06560cdc07580d9239a47648f68d47195a357466b82bd035e020c23b808900c2461c07191e7182947be66881af194947b66ae91ed19f945fe04481a122fd47b613e8d46a3b71d7437651d985a61a241de832b23b601248ec51eb8092)) (q (ReplayFast.packedGroup 6 0x4bec1768d2101c60ad490052fb8d12286457b839515052a360e08d3f01a604bc9288d290376333c344835725f62a34541855715014bee069812f24a234a415d81c11a7e483c0e892fb1a424bf61ed8d24a5f706ec6678083035a0304063805f01c6480413d827f04fa310c9248cf0a5f3017c127803d00e14bde9298720a51b034c063868903e207dc94652f58b6e184a979cd5b2562346a978c0d5018e118a977c2bb056235820cdc0390076310c0cd8c76a5db118c6dc52eb8586356a682c0d5018e017c0368d0d08ce34241ef83eb09ea341421052e9a56645ac67a51cb81aa034c06680c71b36119c6cc803307be13d48e5824aa2d7034c066916aa2f30c5406980cd22f132ce06a80d3019a031c02f8467196e00cc1ef83eb049632cc2db92e7885e108a972c5b704894b8e352860aa41b035406991eea32b017c906874b0e1a08e400880072329483602f86cd0dea4832970c48b22f947468e8823ca5bf1a2452f838b140d4b7605d83a10dc21d5439352dba562352406a80c70c3236942f392d988c6366a96bc0bb0db61d7438e82e4a5ab0efc969c27b05e54b4695d8c38a59f121c65b52cd9ac20c7465452cb8d120b2494152c9820606bc0428357063a05d495692c7a3fe1bf2962ca21151146c600b80bb23621aca961c6e304c21c663a5871899f31a2467c8d43237302348dc472983ee1ca41ce83a106ae1a9430c8cec8e531c94394875b0e961c24371823f017616dc245917d0596184a960d2c119d94ac60ff92b0a5830d5c6ad52bf83fe0aa295ec2c51a391cde3958736a5770224344828f04e94ae6029829103fe089a95bc6dd017546ce1ab80bb236605d295acd4306ae3582959c08d10c94ac6344808d051609da8f0c1fd23c14abe02f80dd012e01cc92986d4a55b040c09852a186ae098294bc4bd0a8e14da94ac54717a9466e344919aa38301ac952519b838a25be16483b88edb021413041858dda0e644b7876d030a4624045868f0c9618fc34581bb239a47041a2823310ca0aa416d8254830b1bb48c4876d2336489c045896f0732192c31f8689037606148e68cfd03ba076c95083451a024a5c92a929519f14a868d7832b19f20944678519b8dda0e6495082272312192c31f802f03fa466c1a252ab85ba0f2a950c08b0d1200740dd8188a52b0b1c179476d8dda022c4b7820f0eda06ec8b091cd005e4a1410b89fa98e30e2c1e1476da2aa25bc10786ed2312022c1cc806d0d1206ec8b091cd005e31c410b928513f626744fc876d069226a2942c68f0d161a2415682ab23af0b1413c4c718c9618fc19f91af23ad1db61c5876c90cb1a2443247178eaa1c5a376c6ed18e2055466b4aa58e321b663a586d890c703b414c82f28ddb0e6418a896f022e335c0a4815d02c2326c6018ce900c200ec4318cd9036a4a14376875d0d8a2a94669929500e64a3e072928ea52b10f4947c62319c92a960718073086a337a431c32b235e218a46fc08901da0a649244893a35e334a432c205059a09e2431cccf04a2334a3dbc42f19b51ed62b685608d7f1c6400b874b0d7d1ece66286a519911ec6163824287330e644318aa525561ecc51092950d1e1a2c3d88c71231206ec8b091cd18da00bc61a831d190231dc1ed8243059a31f43da8c7a8f634aac552839510ca288494a868925421ec23dac2a904fe4a3a3d8d2ab154a0e544318a21252a335c34686370c92077446f816109be04745c2439990c64aac5528a21252a1a243d88a790f6a296c3db83970732224c0ee81d503d606145328c710a9600ec675856721e211dc6728cdf01ca10cc8c1c0bb230601ca449c893154a29e43db8a5b14424a543448c03037606140f28a650a96158461648938f6e218c5528a21252a1a3431b86890c9207740ea815f1126061426f8c71023a2902431c11725591ece43183950f654ab694c92aba5562a945109295255a33ac0f58560a55b1a2455892ad21f94aae34487cd255606ec0c252ab954a28840ee9294a54b0b1c8b54abb84a63332552c76d254a336434487cd25624aac0c2868d0c6e19249578da109be2a6c55281df15752a9634484ff15494abe3448d7d156243f49578abb0a9615846d152af8a524abc1a752ab8d122ac495590fca5631a2455890fd02164584955c1c7255a368a952c68912de0ed495281c5077a0b4c16492b1255634946ae824d19f94ac6344876d076a4abe34490fd069a455456452ad8aae2a92955ccd7255306fc8d7919b239a00bc00e91bd044d01fe03f8d2086bb0bfc1ae52a78aae2eaa4b7c689123625bc496898325470e2c1e2496f92de4a8c66c92a587a2335a951c7910d124a860dd81dd030925be4b7812f0d12246c4c1864b0c7e0e1c1ca890b068e0cfa94fc6e30175330666c9189195d25be94e81490d12246c17c929d061e045c3c88c9b03760614344891b13061a3431b864902c207740ef8cc109be24b44b7894f07161434657910f13014a76656929ba312335a94cc2f9061d4a3613c8d4894430efc3448a21251a43f294ac68925294a5e344899d13f60e2c4d4529594422a22947c689251e2672949c0630d12463411c922519a14a461e78cd6a51f27ec1ca8992944328841c483951621288653c838b14414a361c68a0ca517199c2a786aaa513366c2428da4a44f022c3449226a50707141de522784ee) (q (ReplayFast.packedGroup 6 0xf9c8f881ad01aa031c67e90fd0bce179465980bb0dbe1d6c3988a8d06424bfc67081bd08ce326c66f83df07d613d43db8420951b32cc35285fb03820354063805f1ba2119c6e183df07d62a32659c48b23950c861ab8689156a06ec1e092b323e206b402f80bb0dbe1b843ad87550e621c9c1d18315037a0c8418c84bd15510c861e08cb319710c6619083190c6543f68f881ad0d12334490881bd038202ec6528d590dbe040c352875b0de2353c27a813907122aa267ed1f1035a1bb4510831519fa48440de81c1194a3564081926b09ea353a67ec1ad06ae43f43528cfd0e261d7c36e80bb239712240e08dc299fb1a2413282dd12350fa60fd81f90c650f9e95991f1035a0d660e08cd91b4a35246d181bd19fa32bc05d81030dba1d7c37d873b2396179c298845f07ce2f2c0bd83e90d3e0d6431951cb835a33f405d86df0eb61cc48e583151b324b6e27a926aa3ef47dc6e384811ba9072e6d181cb195d4b4636d80baa59f487c6cd5293a41a0f02947d2ef056a35221e0c1bd078149268f88cd103ee23ea8d2d1a50db5465e30c8cd2a21b10cc2524cfd890e366267accf505820b0c6944cf59a820afc6d24a8da5ce36ca512c5311ad11e8e6a48d510d4a14c45e347298d121a941ab8ab507462b2c298852f0bca34cc18fc31f062f0c5c31946d98bce2ac21e0c1c1078206ec0d680d3018e017c3448c9b1946331404186d9259e1e8c652827903fe327c127872919920b0451288fb01c603749688ca8944b170465b4729878206ec64d81c1198a031c06a868901a61e8c6528279194607fc64f824f259e1b6404181ad00be184c2db89ff11f60afc39448fba32e08ea3d1c3c1038233149678ca30db206ec64d8083035a0354069805f05721e8c66486130b6e23ec11d870d0e961b8c05d89ff81c60394654861b197923ee128861919511e8e1e081c1198a06ec64d80d325e232e429885e717961a94394d251195d1b6606980c70d1207c40fb827919490f06325863f025e2a341e087a3070e0c741a2872919fa23ec4ff80dd03820c7436c8103063a0afc06a80d3018e017c344924906ae076411e82390b6e07c40f9861304f233e467a8d5b188e1a9446f81d1144907660d6870d0e121d2c3ad86f50e4a04e41d0854f0aae4bec0ec8a5493ff06b418e82bf0e52465236cc6891b2235d41ed92fb0db227fa47dca8d07821e8c18e812f0c9618fc1c383450e5233f415f805f01c64a3c88681c11bd2020c15f8689252635641ab88faa52706b406a80d3018e1a2413c8275006609ec2339187090a3742886c05f057e0c7439480e3251e33f404181bb035a034c0639249221a1a9424592dca21b1a2488692c104f609d2947c0d501a6184c2db9281a23608f267ec2bf037606b406980c725fe4a4c38287090eba1d6c38e872507421a94676861919a6038c1724729863a0afc0dd81ad01aa017c128824f19fa4bfc66b8cd3199a0f6c958928f0f521ca46684cfd849e094418e81c119fa4c1c6c883db1ae933f6069924906ae33e467e83db25f628940b6854b110e074c50d4cfd9a8e4ac467e52498d124c0450347a3951a04bc0dd80d303824c2c9878cd901061e8c128824f1afa35841ed92808f4706ec9878cd9151a4a3409780d303824c2c1e0805f261a35f43d192491b4a186496680e325b549260dd8cd901064a3409781ad01a6017c160848b24924b3498a823b0e1a1d2c371873501764c6406e8d9b189e14c495d8af325bf179c6a452498582017c07192d68f4706ec66c8083251a06b406080d3018e017c34481d107b64b3407182b325b63694245918704f609d46a487a304fa313c9248d00a5b70acc06a80d30c2616dc11d911ba2360b921e0c12f0376034c96f81c10782494466c43c181064b7c1df8a8d025e034c98583c104a2093c9289281835a0304069805f251a358468082f32562218c30c92db04f635246278da50572037424592808783034c09792df26162a3406a80c70d124c3c98683c105660ae4160931325990f06946805f262e08ec386874b0e6a4c646cd848307814c6606a80c708ce36641ef84f5090e109a98bc0d501a616dc3098da5262b17046cc43c1810606b402f86e30176038c1e0530da51a06b402f9315261a08e298ac0d501a6031c34482b305720b046b093139a92369413c92bb0066313c30d84671b3a4c462358d9aa61f04bc0699250a61b1c343a586f525594c2e9288da2a5bf0efc546812f0376192c31f8387063a0d1496f92ff03824c1c98546d981060afc06980c700be1a241ab816d1ab209e413a92bb03e209ec632823901ba00e404b86d90e194c2e344890f26130e2c47d530781060afc0d680c101a6017c128824f1aea345c17992b110c6186413d86231ab231946f48ddd03ee0d5c06e847f24e20982982c1f706ae09ec13053038ada129297fc1c119d54b7e18e92df0d124c0c982838b25fd4c160dd8a5309ea337a981d2df26020e2c0b6889703a629a42a38a52a6031a2450892ff8aae2812546c12f0376035406980c70c9618fc3448ccf24a207041a28d291a7e2a3490785311a66119c697803309ea09e468e8357140a0e34554520f8d124b7c1c4838d15692a360e08d3f241e034c09792511a52192c31f83450376333c04181ad01aa031c02f8689151a347413c8275006609ec2338d330a62) (ReplayFast.packedGroup 6 0x1afe13c84331a6607fc15f8d0d078302ec127803d03971b7c9298074815706ec0e580e301ba03940558cd3187a339490f861b246502ae0e580e501c6035434481bf038202ac92d86bf144a0f046298da31ba237a41ab86d898a70f0435f80d524b606fc3448cfd15622ad48be86a518a545f635f868919fa2ad40e580e301ca02ac51281bd1992377c55084eb0a9e37942c38aaa99fb06fc05583c106ae36621e0c3c1015645f2512cd670c3636f235fc0ab01aa496c6dc80ab038214c46e143e78b0e12c2055c1c1037e06f40e580e501ba0f0495986890d7e02ac5128cfd06ae2ac45508ab523b2179c352832107ce33128eccde909ea332267ecda3195e36946ce8c4f09ea487c6298b8c944b35246528d591ab613d43528b9081571afc0e081bd037e072c07280dd01c60f0495989ff144a32cc1ab83e7064214c40558d7487cf218c1f388df98ca487c6ee43e78d120f9a431cc69243e377a190cdd51ba21a9497340ab87824acc0e580dd01ca07044ff81bf19660d5c0de8a2502061afc05581bb23e2034c1f285311bd231942f383211a2e237c0e888629967368c6ce8c4f0a624b3a512d2e91872487c65e49ff9ab2311c6a98531243e354235fc1c1037a06fc0e580e501c60f04959868913fe1afc5128cfd0c364ad46598d7499fb1a246ce8ddd06ae32ce27a8aa0944b072c07181c101ba32cc30d8c491aea487c5124cb3839603540e080e5018e37742988cb28d7f350c30d8d528643017c01e81f50d7e099a0e5c1bb0396337c0e5832103760f0495991f1035a017c94981bd037e07048ec8cfd01761b743af86fb196e353c6cc810306ae05ea980c00900e51b9637280baa5db0d5c1f4c6890bce14cc56582670d420fa2974ccc50a6232e2949c0d5039607040638dc30a624bb28ecd17d057636628bed2b31a9d45ae8bc917c99fb33f49708dc299fb186c6e1847d1b79072e0dd83c1256647c40d6805f252633f40e58ced19a24c3415e80ba98a7179c6cd41cb8396314c94983c1256606fc5468d491b4a45ac65784f51b36179c2988b8ca2fb352415e8da48397314c67e929303760f0495991f1035a017c09781c9039635246d282bd01761b743af873b22d647646cd516b83760f0495991f119fa06b402f8c53252636946a482bd0176035406980cd018e3416233916b07d6365a629ccfd25260c840dd83c1256647c40d680cd00be0e1c8bc80bb0dba1b7c370875f0eb61d5437d87130e621d24980930d037a07043d98c531a0a05d498980110202040c1308c6d04f64c3c2b28c9f050230e2682c1c1037a0f0495981bb01aa031c02f92c106ae45f46a98ca51ab2354421984f508ce0f7c21047b3a3e21a246828ab502f6040c3d94d05a5820d5c6528d590d4a13d42af4c53831606ec1e092b323e233f40d6805f252645e405d930d038206f437087550e4e1b7c3ad87310dba1d7c38986fb064203340b6931318a64c5498b92e9263209ec1308d0503ea327a98cc0c1018e028a974c68925d231a41f38c38a62f4acc8bc88df254a4ba463483150d4a0e8a98ac689012206349748c9707ce31b2629c1ad078206ec95991f119fa4a4c8bc805f01764c340e0931518a534160dd83c1256647c4130826503ea346c68b85e71a094c5601c9301262a10d421981571bb14c560dd83c1256647c467e81ad00be4a4c8bc9182a6271a246ad8ca507ce3562987c64b0c7e4a940aa833ea61b33f494983c10376035406980cd018e48cc233916b07d6336a985c43300e5314e62980d50182031c231809f18b614c46324c5387824acc949917919fa0c840dd91f1035a030406980cd00b2014462392d518a54c1e2e8822ca603188c19052ff8b6e4bc612482f3062a0efc1ce52d580be02ec37087550e4e1b7c3ad87310dba1d7c389842f07c2108c2db8245049207c418a826125aa0e72975c01f04894ba66628c9518ca040c0c68174a5cf1a2455a8aa90a624b7627a8cb8a4670f0495981bb24230614906c6b519d947d662d8c690a62472e2f3845ea2fb06b40de81c1194a356427a86a50a62157a8bcc2bb25d545ae36f875b0e620f7c019805f085e4b9421150fd862a090a67ed2930912121c0e08de89967118c6e54a8d838206fc6d147b58f6a12923dbd1c31b210c861e083210f6e358490685d28f6f0c843db8d6688bb0aec1ab8013002a05ec22e82668f6f06ec1908cd307824acc6a18357241a35e434481bd038232a46ba83e789ea1a94554432187824834190439fa4b636e21acc05f24650c860dd83c1256647c40d6805f0ba64a3c1ac832107824acc2e9928f0f6e32cc0e083c10ba64acc94783210f6e06ec8f881ad00be02ec36d86e10eba1d5438e8727073e1a9497f8d5906ae0e7418a916b07ce345a1cfc1bb07824acc8f885d3251e06b402f80bb0dc21d54393832107420c541cf86db0eba1b140de87b7151a4ba455dc03d04a601c2546c1bb07824acc8f881ad06ae061412d916b157647d23dbc1bb07824acc8f881ad00be356c96081c11bd245f405d86db0dc21d743aa871d0e4e0e748bc83e784a609f416f432187824acc2e9928f037647c40d680d5018e017c1f3832119da4b040de81c1199237a4081917d01761b7436f875f0eb61bec398817b0a6237542338dc707be0fac27a8421085e36da190c05f03760f042e992b3251e)))) (q (q (ReplayFast.packedGroup 6 0x5a48d08d510632366c16982c902e64c3218cc531234235440b482af0046375429792e10366020c02f868906ae1a9456585e50fa20b1c6b480e301761b843aa87270746361c18c814925d11f4601185311baa1a948d08d5106ae34cc98f831d0fa24ba298fc3870c9618fc3448a11263b0d1496cc1490679468601192e1010606cc0b482af00be14c41628d6901c603244328dd5059e366c352924f19fb02ec371874b0eae182a0b9c0e319f905a601185311baa05a46a882bd02e64b840d9808300be468405d80e30c4635a28d0c0230a6237540b48d51057a06cc055805f0d121b7c3ad86f10e120c846cd83bd07720c5439492d91a650c866dc835706421f460a48d86863f3754323863f0d1246820b4c0230a62375497081b3010605a407180dd1ad24aec62d4173804614c46ea92e10366020c02f8dcb01ca0c7c15780bb0dc21d5439387d11aa205cc6cd82d305924c366998d69234b094435841738d1605cc163862482e714c40b98dd4a343173c9278ac68fa31a2c1628624863f14c46e580e50046375429792e10366020c055805f0d1246840b48d51057a02ec36e86df0dc21d7c3ad87550e261bc43848727063e01ac3e88d9b077a0c5496c47d19baa1a2c34483570d4a1f4406c80f70c490c7e15e80ab0d1234cc18f8d9b077a0ee418a8728863f34cc0fb82bd0366020c1ab86a504ce0e8c2f2831e82d3017c344808d02d1468601184988e53017c8c682511b0e0f3c6b4417383660af4394416990ca09e469981ff0582343405d824f007a4692011c6d90c2e05cc6e885330046020c02f8ddd01ca11e40b482af05960b5416b82d11aea34fc6d18d5904a207dc0d880bb0dba1b7c3af875b0e261c24133918d0bd20c7a0b4c1731ba2377423c80e50156017c34491a102d2356498680b7036247e46d183bd077246bc18a8337077e35d469f931984a2446a986c6130b6e05cc6e880ab0d1211746d183bd2632370c91fc47900be0f9491f445d8c2616dc23c80e50106017c15d80bb0dba1b7c3af875b0df61c4c398845d1b8649ee02f923f8866108a0b4c1731bba039401180830156017c347868b0d120234432827504f234fc13d802703fe036468b82ef049e35d415682b3230a02640b4886ca34305cc6e88ddd019603146e183e5086648fc6d1927b1ab2468498691f8a237446c8c651a18d1202ac1dc81731ba20394011808300be46841588d7526370f3c6c851a188f2468298cc3151ba211e4072808300be1cc4399875b0eaa1b7c37980bb057234fc96cc337255a4ba293dc0ab0d120ef418a8ddd01ca020c02f886504f234fc0f881ff1a2e093c01e80750d8a1d74357801702de49ea91fc1731b8610cc06280cb08f20394011808300be06c41e08d590576468605d86dd0ebe1c4c22c846908d609946d98c6518a709ec91f43c180be1a2443282791a7e07fc15f83c11a2d05ce30b81729893038c06e8c4882e705cc16b80d7019214c496c817305aa0b2c15780d7019214bc29881b30046020c62984632341072e0e580baa62b10bc1ac52e783ee4a4e12888faa343017c6e58d691a66039423e81f704a202ec47d86dd0dbe1d7c3ad87130e12099c11c8591063d314e0b982d10366314a0b9c617262a496c98a861302e64a4c29881b31b364b9c9748103235e02ac34483bd062a35a42e582b1234234ca98ac173252614c40d9808301561a2423b84951b72366c9738dcb077a4ba40728315020613d493582b119f94a4e29881b301064a4c92d80ab0d12366c6e58d510772039423e808d10ca09d469982ed1ad209448cc529381061a240658477092a366c6e58d5101ca219413c8d3303fe3434127919919fb46bc6b441738c2e05ca3ccc689011a09e4013929282e71b640b982bb0f3214c40d980230106017c9748dcb0206039423e80bb0db61b7436f875d0ebe1d6c39f86fb0e261cc40ba93191b9611f406580d1018a36e4219925919fa09823ccc531004602ac347868b0d1201a498a84910c364a4c92d8d511ad203e406c808918b60aa413f8798a5271a3c3458689011a09d413c80d903fe4a4a98ac02302e60aec36c85310366020c02f8dcb01ca11f405d86db0dbe1d743ad873f0e624c5498cc6130b6e36e498bc47d01ca017c21984a50a8e109298ac0830a62372c07281b300be11f405d86df0eb61cc436e875f0e261bec36d875d0d8a01a406580c51b7210cc92c826119fa05d4972c00500e5496602f81f1002a07dc21192e51a6533f60c5827b0146025462d41738a6206cc04181732466314e6298d4e82e7372c23e86bf1b71008e0b8817319fa008c06782d724b2368a011c0231b46468c6c840238d120d5c92c8d59004e008c13c53138052036267ec6d919f94c3e13e81ec99fb33f42988d9b05ae468c6c3530da40e364293dcddd010611e49868d59057249ea986cddd08f2020c8cc8d7525764b3e2358c64a4b3020c055868f0d161a241ab8d59011a21941688275246609e469f8dd103e207fc15f8d17007a49646ee8491259d496602f80e508f202ec36e875f0d6649646e152e79b360b5c9038d8699fb14c41ab8cfd1a9e48cc6dc52cf81b2186c949c0ef055948ce344917d811a0b4413c8033092a119a67ec35702e2185c629c4870a62020c36c86bf80be1a246a88dcb011a219416880e50d7d1b66047849508c5) (q (ReplayFast.packedGroup 6 0x21946a092f925e527fe18e919491bf237c6dc84790c2e36f246fc48108f6185c6e54705856a0afc69046e380be1a246978d4f1ace0234168827904a207c411d452f81560c5a22bc6170d7d0c5e24b856a82d3040c18e926a8047008c0b483171b86115c29783a31b461b8c91191f88dc737a438282bd0912020c02f81f70dc6170489f88fa874714bc04181b106ae0e8a297c0dd01ca237a1d1c08f07461ae49a08ddc874736cc6f48dc309120af402f80bb0db61d7436286df0eb61cc44ff806b0dc21d5439386dd0ebe1c4c05582c726663774297927b0b6e091412481f1062a099c2fd83a28a5f023c29749ff9bd2370c244805f1a7e1704980842288af008c0b48de9062e370c244808f010635644328d3f058217044ff84571b4606c468b49ff82d2356418b80e313fe0b146ba4d17811e219469f8db31b86345c1ac913f84a235d26d9cdc3085e10cc6d984611bb9345e6e1808f01560b141e093330866377218bc169062e038c6ba80e50c463772659cd3f1bd2191c31f86891b861f462e787b78b822b0a358c2c525750c5e01181691bd2374424283171b46115c6ac85e70d621c1669f87b70ba51ac601181691bd2115c6ac808302ce1a243718d7504a2260c358928712351b8e055868905924c6c1dc44578156017c344808d10ca0b3c8bb8d3f04f20ef41dc827b058207c40ff8315077e345c12782390e0a1d7438e82df235e35d218bc02302d237a4242808300be06c416180bb0dba1d7c389831725664bb46ac4317804605a46f48485010606c402f82c301761b743af87131a7e0c5c6ac85e706ae07dc133431782d234fc0118de9090a020c0d8805f058602ec29984571aea094418b45bf8bc618ca2dcc66f0c650c5e04682c301761b7c3ad87090d12461413d827703e223ec11c85bf0b720c5a22bc08d0dba1d7c35986db0eba1b440b4808300be1a2416292bb04ea09e4632827b03e200e418cc09708ae05ae0b5801682d3008c0b483190fa21b8c89f80dd01ca48dc659513f8632008c0b487d10dc6369415e808f25c206cc041805f01761b6c36f875d0eb61cfc398913f0ba6366443193411b3944fe01192e1010606cc18c81690fa21b8c6d282bd00be02ec36f875b0e621b6c3ae873f01560b1c999913f2652218e047805f10c546860479320a27f36748e18d8a90c710cc252854726291b8e0d9808306ae218c1639325011e218c06b846700660b1c15d92e100be02ec89f86e10dc61a943aa874b0e4e1d5c1d1860b062a01ac2db824690c74c5c06e80e510c61a948d08689158e247c03785d715314c5e15d9317265e4c7a990c52f24f544fe345913f011e4d046ef5317a5c2017c05d86e30e961d5c37087550e4e01ac98b86a507460c54990860aa62f02ac99992e100be02ec37087550e4e1b7c3ad873100d6371c6ef932d07460c5498b93218b6e092298bc05f01761b7c3ad87310db61d7439f93168fa305a4993816926421f4407180dd01ca32cc8d793228fa30c6401193211b4a0af40b4808f25c206cc041805f01761b7c3ad87090fa24cec99f933126831234231533fa5c2020c0d98da5057a017c05d86df0eb61cc436d875d0e7e4cfc2e09316a67f34a403fc07f1a494cee6d28d991a5e46946b347d180464b8404181b306324c846d282bd00be02ec36f875b0e121cc40b480ab26664cec99f808303660af402f80bb0fa24ce299fc0ab0d124cb499ecd9907720f3c6c1533ba66236f23e8c7d126514ce60558689265734a499583b88fa31b8c3a58757057a1f4299bc31507794cce0479332a6630af4055805f0d1234dc6ce81f70b820ef418a823ea65346bc6cc5321804618fc0b486470b9e0c640d980830d120d5c15d93310d4a2b1c997932101ca4ca2990c6a525c2017c05d86db0dc21d743aa873f0e4e4c841d1532f891a496a990c08f08c61a94344863f0c8e173c56392e1091a4cbc2e093211a6d4cbe344932f1a5d4c86344843326421292998d33101ba039443153319a820aec31f86470b9e023c970805f01761b6c36f86e10eba1d6c3aa86c50e621c9c998930d266b0fac23253319b8e023c97080ab26624cb46ef9333891a03ec989d31308cd4cb602f843326594cc63448ac707464cbe11a891ea65b023c2ab9315884214be1ef84648633008c29783192566352491bd1af0ba50c66011852f1b4a05a404792e10366020c91b831901ae0abc16782c508ce36646948d6107d617040718251262a365a18cd237063205a2995c3cf1a490c66047868906314ca669b85c11b7936961188da4a46f14bc0b4802325c206cc041805f1ab634746a482c1265627fc91b9328a65705a4993c08f264d4ca637880ab0d120ef418a91e3194a481c6a3452f82d2023c297932781ae118a992c0e301ca4c8e624921f1ad94c862a38aa8a63f1a2c312530d80be35046e38d791b6e094401f842f00e914be0b4802313fe4ba429741738d122a642eb8172a5d34acc97080830366017c8bc80bb0dc61d2c3ab8d5b0d4a182c8d0c5b702e701ac0478173048927fe04780ab0d12036c07180dd01ca27fc13c802701b212346b692bb18bd14be0118169011e1a2429783190d4a008c970808303660e1c67a805f01761b8c3a587571a9e34743e8c5c10c1514be04786891ab60c6613c8173806611920b4c53100464b840d980831baa) (ReplayFast.packedGroup 6 0x379492785c103f3472c0fc52f39a3a1ac46214de5804610cc3448de91baa345c27483571bca11a454784451b6d107e1f2841f1ba237543528bc6a4b3108421283df07ca2b2c9278dd498ef10cc23d80230106017c323863f18ee368c69481b30c32369467a85cf0b8202ec5e386db0dbe1d743ad873f0e6212942a78424993f313c3588d4898ef10cc23d849b0106017c0d8861919ea126405d86db0dbe1d743ad86c50e62496464f814100e6002401d927b192e170463b52818062119264fc0830362017c05d86e10eaa1d2436e875f0df6035c065802302ce1a243d991d907824ac413c84f5193e07c49168ca2a4b31b7c3ad8731019610cc23d805f2629115e02f86dd0dbe1d7c3ad86fb0e6205ac21041f99a3a1ac42358c4282d706c4011808300260f940bd835708ad008e011816b03f2038c07290f7235e44328e1c0bb23ce04ca8bdc0ab00be1a2416b83b9077a184c1df83150b6e359c6978251250107e601180ab03f215aa87bd0f11b39376619b83bc9b1743c48d78d9c9597023c2334ac3a2f603623dad0f7094907e6011868b091e125c31280ab01ae1a240b5933d0046125c247868b0c4a02ac06b868902d6008c24781f91b3a0ee41e78d8a83f3008c24b848f0d1618940b5802309262b0c0fc8d9b2386361a0fcc7b502d6008c24b8da503f210cc2a286890bce2b2c54a85df228e2b223dac477010605ac01184971b4a07e415e805f02e202ec36d875d0e7e1ed2561c16b004607e424980d701561a246ec8ac31b360ee41e78d869587008c24b863f0c8e173c0b58da501ae02ac34485e7158617049954dd982d6008c24b8da503f20af4249847701ae020c055805f0d1205c405d86df0eb61cc4384933903ee170491f823f266e366a0fcc023092e123c345862502d6008c24980d7019602ac0fc846b1bb21ac48d78d489bb305ac8d78c4e83f31a246a88d9b04ea0bb41dc416b804605ac07281f921e236f23e8c48f1b7907e6011816b01ba039492c808901c644346ec835701b602ac3e892ed08c607e2976c06b058e03623e8c02309261f4292cd0f118bd07e630c90f11b96377c2f381f8a21b43c46b64dd9a1e2373662f86b11aa5246e6ad86b118d11f460b580e501ba038c056802300be1a3431b86890c92123c2978dcb1ada317c1f286b11aa60d5c2f381fb0ebe1cbc3e88421152a15842ef857f159237642778503197a2a6c0a084de8fa31a24037891a83f71c4c0fd41f98c8e18fc34487d11a6d05ae01180ab236e008c055816b08ee15aa0b5c16b057606c4041805f01761b743af871303f237340fd8db89b9b07e401186b981560fa42b545bd80be16dc47d82511acd05a60d8808302d10fa624b8dc683f3008c05581f90ad5099621a84331b9a15f46e541f982d60aec04181b100be02ec36e875f0e2609940fd81f900d617e436f875b0e620d5c01180d7091e372c219925904c209ec35c8433018a035c03580830362017c05d86e10eaa1c9c36f875b0e621b6c3ae86c5063e4bfc93d431f80be4c020fdc3570576020c1f441f984ca17e40b582bb010606c402f80bb0dbe1d6c38486dd0ebe1c4c1ab86470c7e1a242e781f91a660c7c92781f711f608fc128838d1ad2361c1ed8a8683f317e431f86470b9e0d5c15d80830d1214cc2f38267158607ec0fc85bd0c650996011910d04ca375495dc49718830b548f74265804602ac6208264a21b44340b582bb010606c402f80bb0dbe1d6c38486dd0ebe1c4c1ab92ed1a6635a40fb825104ce48842c885eaa21b05ac15d80830362017c05d86db0eba1cfc01180ab25e60b1c1328dd5092e185c2b38dcb0ada4432132c06b02d60aec04181b100be02ec36f875b0e621b743af871306ae008c0558689257648fc2db845908d64bac3e682650ad609ec0628497014231a2979d2ed0c323752976c16b0576020c0d8805f01761b743af871306ae008c055845904ce15ac0fb84971a814aee055856b0a5f123c24b8dde82d7008c297816a9b67023c24984628a5f02ac8db416b804614bc8fb8db3058606c4011808300be02ec36d875d0e7e05ac9598d4f246f4acc91b9287815615aa91bc48f1aa61ed621987b482d736cc16181b1004643bc0b59237004606c40418d2f0586017c05d80ab18820234344827504f61b6c3ae871d0586359c12882e0a46f0b0c04181b100be02ec36f875b0e121b6c3ae86c5246e34cc9278d6904a208ec0038070a46f020c02f80bb01560c646908abb1883035c2b54abb811a1b6c3ae86c500be1a2413c81ff157633c218cc08d00be02ec36f875b0e6202ac34485c1247e15ac06b848f04f235b40f8929282d70234041805f01761a2416292b10d6209d413c827b03e205ac6dc86dd0ebe1acc36d875d0da2020c02f8d0918ae00f418c416b8106017c05d86dd0ebe1acc36d875d0da2310401e922d1a66310c1f2816aa45b017c2e0824f11f5310636e875f0d661b6c3ae86d10106017c6868c4107ca00e40b5c16b012d43be16180830362017c05d86df0eb61cc46a88d1d1a9e02ac2e0923f21de354a6d9c0230a5e47dc6ad808d10ca35041c38cf50362020c02f80bb0db61d743628d171af209446e380ab1b6610d42198de51bbe488e247913f8afa159a6d9c08d0156017c3448075007200f42b58c691a36035c9164d178db61d743628d5b011a))) (q (ReplayFast.packedGroup 6 0x41430c916b01761b743af873b020e3414041805f01424acc1638397020a18648b580bb00d6008c05586891a2e36de1ab8ab50f8a1a9406c80fb1bbd04161cb80a12566020c02f8105064245ac05d8db71b3a123c6d14db78dba1d7c39d8397064202849598023010648dc1d1848f092614bc9788dca8643125c2488ddc820b0e5c05082c72566008c04180ab00be37948b580bb0dba1d7c39d8105020f35246ce8da526664bc46cd41058106017c05d86dd0ebe1bec2a280c5072e0284163806b00461a2468b835715622ad496a817b0d4a1a8c6db8107020a377c23083210bd218ca68bc6e10eaa1d241cb80a1058e4acc01180ab0d12345c6a986a50abe4ccc55a8bcb09e613c46a883550b7d37960418689092a12446e58d9d257a354a1cbc0ab1bca0e5c8d7845d8ad649621cbd1af1bca0e5c22e92c0905320a46cd52c1815615ac6e1445d872e18649608d98872f379405092b30046020c02f839708ba45ac05d86dd0ebe1cec6828d491b4a4bc492d8d9a9a0b1b743af873b01424acc05584638ad60e8e01180831bd235641d192f11ba1117605082c725664a1c6d180230d12356422e835708c637421cbcde501420b1c959806b0046020c02f839722d602ec36e875f0e764b046a48da525e2366c0478d04a583379405082c7256601ac011816701561a2407b80d90f8a20e435292c0872f379405082c700d602ac1cb80f701b202240479311189d0e5e05082c71bca184c2db806b0046020c055805f0d1203dc06c808f0f8a20e40b583970175118e3e284629bcb46bc6f252f187ca472a974c42100260f9409c8cb895571a2455a8aab0a9e2a8296fc4f5026537966f28d9901424acc30c8de500461a246e392df1a9e0d5c55885e71b86124c6dc52dfa5661a243528ab506ae353a6f2c0a1015637940d881af25be32ba6f2c0a1256618648b580230106017c05d92e90dba1d7c39d92f11b4636942498d9b07ca3792978c0a1256618648b5808300be02ec37087550e4e1b7c3ad87310dba1d7c38986fb25d20314163806b004648dc1ab817b0026004493d82610b6e09ec9785237a566356436d875d0e7e48da974c4330c32028401180830156017c05d86df0eb61cc49748da526024b7e96f8d7ca60332bc27a8b8d084a17ec5c852e98106126c2a28499018a032c05082c700d6008c34492e906ae2ad496a86a5266a36da974c0a1058e4ba296fc06b06621ec4017813ea57b0d5c15d8ab1156a02ec2f486a30dba1d7c20fc6fb083e05ea92cc1b10366368a8e8c0230d12115c1ab854f156905ae36f875b0e621b743af86fb247e49ec0b58d9a814346bc0504d09a3a202ea416c2b9231920a604692df1059028605088290c463672414c023015620a423b856b1a1143be23b925b23ed342623b861925c237a42449314905320a405092870046191c31f86890196035c2478497092614bc3e88d371b96173c2e08bc3155e2f1c2f3838b21de2bc441ac2ed04e920a6050802301561a246848619105234fc69b8d410d4a03ec55a8835107203641ab92bc905306c4041805f1a12186467a88290175489607d8c769053008c05586470c7e1a242e79315244a17044148aaf178e0d5c35293011ab1489636e875f0df606c401180830d1237a468b8357156a05ec55786a3020e04142dd86329a13028430c8cf51a1206c4041805f01761b843aa87490046191c31f85cf244a34fc69b8d411a771a942af8bc709d2107469d844b167148960d8808300be02ec36f875b0e12035c06580230d1249642e08aaf178e0d5c1ca86a51ab2489411f52598362020c02f80bb0dba1d7c37d80230d1237a46ef8d17091a0c841ab8ab1156a05ec2f486a3083f041c08286328143107c0508477250d02860508d29083e02ac2b580230106125c2498d991b4a366c2e083e5247e37943978d0d8ebe1cea050c0a108f611fc30c8dc68143107c05580a10ad531de04682c501b107e602f843324b102860d8841f0046020c02f8497092633d405d86dd0ebe1cec0508d2f1a6635041f281f88143020c0d8805f01761b743af8713092631dc21980a098ef020c0d8805f01761b743af8713092e124c63b80a1814236e263bc0830362017c05d86dd0ebe1bec36d875d0d8a008c98b80830362017c05d86df0eb61cc468b90ef0b824ac41ac923f049e343220fc41f18ee366298dc47d1b8531de63b841f004602ac30c9314a62f0d5c972d2e502f54c563448dc31b8e1a9455a883506ae353c980c2c526014c1602f80bb0db61d743628075000e23ea980c689011a09d497fc2ef01b131de20f8c771b314b662358c4e9bcb472c6a4846b0d62313a6d4c05b082931de20f805f18ee34222afc6a50abd342601186891b8634bc6e386a5156a0d5c6a792b11a12093c4b44c77836211dc04184951b7234bc15f80bb0dba1d7c38980a1857e0314065808308d211ac6d48c570d6201546a793050141107e011808300be191c31f847b086631dc30c8cf50b9e107c6d18d291b4a06cc2e080bb178e1b6c36f875d0eb61cfc39884a50a9e496220fcc770c3233d4219847b0046020c0b380ab00be192c31f81b101761b7436f86e10ebe1d6c3aa86fb0e621d2492c80f7083e023c23380290062036416287b325b204fa20fc6df0eb61cc436e875f0e7618fc32385cf08f6008c041841f24f6) (q (ReplayFast.packedGroup 6 0x2aea22ec023020a0e5c31f86470b9e107c041805f19ea02ec36f875b0e121b6c3ae871d04ba1a24128845d011a4614172827b241e09dc18a81f1047111763448d5b24fa17045578395178d107e0d890f724b10e5e20f861704ba041401186891a6e0e5c6ce441f8c2e097408286891a6e354c6ce82bf011a0b4413c8275036207c413d841e84bb041405080231ada097422e845f9ace174c6908d790d1e191c31f868b0d1217042e78bc3155e258c127845f04b2179c12d8d6913b2487c154445f9a860b3c67c425d8142359c0508d610362020c02f845d1af20b0c05d86dd0ebe1cec0828d6d004602ac22f92b31a86097417384350746488c6b8445f9ada0f04247928688bb028408286171ad90416082847b08fe1ae498d445786ae0c74503439784a20e5a082c49b01421a2c082862480ff094403f441f8106017c05d86df0eb61c240118251230e08e418a920e820b04140558689083e0b5c1de84570656360a22bc0a11ace115c8bd82b31a5d115e055868905ae0ef418a808300be125c6978dc304a20acc0d99199017649e46a7441f820a0284011808300be1a2422f8457256631049478497092a49646dc8dc31b32353c05d83570dba2ac455a875f0bd21a8c20f4457820a117c05586bf08ba04146cc810508be17e405080230106017c34482b501761b743af86fb0dc60d5c5588ab502f600442de8aaf0b22115a2dec5bd1a5d1b8e050808300be041422f82b501761b7c3ad87090d7e353c16886130b6e1b8a35fc0230106017c34480cb01ae125c92c8d2f1b320afc12880bb0db61b7c3ae875b0e3a1c248c282e504f6483c13a8315231a353a22fc0a11acd115e33285c2820b126c050868b020a18921e0c63f0c8e173c6b08d211af235d40b5c6a50b822f1a082c1050866008c0b582d70c26175c2ea8b3922aa2cda0b5c105188202ac22e84330142020c02f816b25de02ec36d86dd0eba1d7c36286fb04ba0f041ab8d2904a201e21e0c0230106017c972425d8106017c05092ef01761b743af86fb0db61d74362825900464ad4972416b814209740b58705056634a20b5c25d020a10cc041805f01760f0491982d125ea05aa1e0c08300be02ec36f875b0e121b743af86fb0db61d7438e86c5004634746a4825100ea0014003817b04720e24172425d814235846a192330d7d041624d80a10d16189408280d701561a2424b825d24b237648fc425d892a125c08292b301ae10cc05080230156017c344845707720ef41df831506560cdc22f83c105621b245c6825d15410f0621980a10106017c05d86df0eb61cc437892e90d9236441e092dc8d9335d427a8ca888bf35646a88ca507ca478c27a86f70e6e108222bc495092e041406280d701a2032c21980a10046020c02f845725de02ec36d86dd02d61d743af85b70e7e1bec97584a508be37446d1846b06ae31940bc818b013d117e36f875b0e6210cc011805f0ade47446d08d9b07ca11a4210845f1b2d115e24a8497020a4acc21980a10046020c02f8d491ab2350c6a882b501761b6c22b875d09d21cfc6ab8469094a353422fc54f088a2ce2082c49b01421a2c082862485cf358468b8d78820b035c05080ab00be1a2424b8105016e06cc92c8d3f1aea0ee41de8251077e0c540a2911b1ab1051606b80cb0d1209e413a81f104f6471a082c49701ae028404180ab00be1a2408283bd062a051469f8d7504a20acc05d927910710516050814504b20b9c90282b91a410b9e0a280ab01ae1a2408283bd062a0ee41df849508660284041805f01761b7c3ad87310e120b9c1e087291a650f06041805f01761b7c3ad87310dba1d7c39d86db0eba1cfc219802307ca48fc22f85b713b6096c252856d15550b9e06b805f1ad20f942108d5d09ea481c65441458d12035c055810507720efc24a80cb08660284041805f078209e413a81f103fe09ec41c8145056633c401e825300ea1b243ad872105cd051606b80a10106017c6908d6919f20f9401e824f00ea1b143ae872d0d5e108400b84f509d204046548d71028a31f241cc0d701961a2405583b9077e0f0413a827b092a017c05d86df0eb61cc4384883913b6461c2db8251247e34ca41cc0ab01ae1a241de83150196348467c824f242d0f0602f8d431a3a0acc12892d6820b125c06b80cb0866028401180830d12041469f8d751b4609441e08d59072f0d5c48a4105892a035c06584330142020c02f8689072e041413c81ff0d7e34a46b08d010566094401e81ca8d7f17e424d80a10046020c02f87050d7e02ec1f286dd02d61d7c39d845f105316442f64397892a031406584330142020c02f92ef01761b6c3ae873f094a47446948d9b1ac211ac2348251230a313c6298d96820b0314050808300be350c6a48d1d056a094405d86db0eba1b1438e807505c200e401d827b188e45fc63d40a181560b6c0508105072e20a451290ee90530e5c23b82c709020e7c999861b23ed0e7e92d8dca872f11dc23d8479073d04161cb8105036246bc6c59258820b46bc082839701420b1c959806b05b6008c05587d1144a20a49608db7107120a66ce8da501f64ccc41480d89b6f1a246db48399ab635246a986a501f620e406c47d18fa2353c6828d991b86345e34483570d4a2ad2682cdc7020f12446de4105a35e0e5c05082c72566008c04180ab00be) (ReplayFast.packedGroup 6 0xfa606b80cb004606141f4849308c6117a3e1c0e508ee035c06580ab00be1a2435e9189031200bc07e82791a9e34bc65b8085063a44123d9c4770046061402f8749010a02ec36f875b0de21e642f38d330e5232e23ccc05f19921ca46a0474988ee035c065805f064234746528087063a02ec8f392748d7b008c66f417381ae0344065861900460614055868902e646240c4802f021609e48bc84f3048a16dc35e84930e5a1cee21980e508ee035c065805f00fe0c8464680850076460a35ec6190d7a05ca279c68901ae032c0558189005e09e407e918900460614325863f068a1af424984f30e5b06d46648cb90d73179c65244f3a2f2039423b8023030a017c27984f1010a02ec36f875b0de21ae402f85c119921ca618e813089e718fc32385cf01ca11dc06b80cb00be01fc6ea8d33064232e40fb808509e51af634480cb01560624018849b08ca12622f2d1cd18d1157e01180a10c7e191c2e7917900be37a46ac8d3f198a02142e081f709e70c7435e8a7489e3356c2e08d1c86a7356c68e8ca50d4a0c7453a41738866039423b80d70046061402f8ced05861ca495991f119a21ad42f28493014233ac05d86a50db61b7c370875d0eb61d5439f87310e92218c0b9855f06a613cc27886328e53008c67682c30866039423b8185199e170439486b509261b8a394c02300be4ac43588ccd187a093c91c46e3804633b466785c10c7e191c2e782c301ca126c23b805f0142126467586a510b602ec36f875b0e624682361c2bf1a391afe0458189004a03dc06c46a3804602ac06e80e518be473467241058046125c050849508ee032c0558689020a33846e88d332312062465c80fd063a4b6a2f4d1b50d8916f601180ab0d1233646a482e781160b9a22fc02301561a2466f82e71a9d0c8601180ab0d1233846a882e7a4320622082c02308b20612050c1b5037233148c48cea80ff017c04386c3247d008e055802300fe036c07180e5014204146248d6d0112117c16b849123462b0a082d1af014301fc07280e3004602841908105221a0b9c6ba43c19a523694323863f0b9e36642e08bc2873f05241a24321804601fc07180e501420414624910d1a86022443283c11acd0416011807f01c6037407280a10c461a246b68d9d1bbe37341ab8d17156237742f38dcb09260e7a050c07f01c6041430d8d67020a124430d807f01c602ac07280a11ac20d5c190445da37e1cba190c07f01c6039488680230d1235740a486c91541041603f80e501ba038c06d802301561a246b68d9d18be3734165835701121f0c06c84970642245403f80230d1a1a240378a8f1556149c2c4407f80fe43bc30b8104872f15ac6d1425d84fe266a082c1051b7a01fc0828481090e372c6d98ddc82f3483c97d4107a466237a050cd6d1a860b443cc407f8142008c12e8179020e08c42e9807f0c8e18fc4b489650bf6173c4b1414580be09440a2410782f2097408280ab0d120b5c1de83970562117430b8315010634dc19b8c41197a041c1908103035e4b6a22ec25d072e0ac40558179083f1a241d1c2d7077a0c541dc83bf00be4c621cbc17905ae0974082861701561a241de831507720efc02f8d53011a21948bb82791a6e09ec0f882510566471a0bcc25d020a0284011808300be107c1cb92b3251e02ec36e875f0df61c4c22e85e9074636643e8928f083e020c344835715621f140bd8179263e0044080818b04c209ec13f827d24b616f4231c5e71b710e8e2f4845d020a107c041805f04ba02841cb92b3251e02ec36e875f0e76008c1d18d9d1b4a4bc49978d9a874717a422e8105083e020c02f825d01420e5c959928f01761b743af873b0e261bec01180ab0d120d5c3e2817b02f2004c00881010316098413d827f04fa4c7c1d185bd1a2e118a2decc9718d2346c02b85bc87471a2401183570f8a2ad404180c5091e12341d191f50d4a027464b80571a3517a61cb92b31a8e353c1cb92b3020a354c6a4845d083e020c02f825d01424a3c05d86e10eaa1d2436e875f0df6008c0b390f102921eca22ec105083e020c02f825d01420e5c959928f01761b743af87130df60b542f486a308ba3672351c1050046020c34483570f8a05ec0bc80110202062c130827b04fe09f430b8c9118be34446208057018a02722f4c2d52566354c22ec49123dd0e5e082841f04ba020c02f839719ea02ec36d86dd0eba1d7c36286fb08ba17a46cc8023020a09643e8868906ae2ac492d86a30d7349cc6a046a3820a107c041802306ae05ec002805f04a201c22f4c45d1b321174697845d020a107c041805f072e33d405d86db0eba1c7412e802304a21a8c2f48dc712d21a242fd8ab107160b92351c45d1a9d17a604680bb0db61d7438e86891a1223ec18a81f1241e09dc13d82de88bb041420f808300be0e5c67a80bb0dbe1d6c38486dd0ebe1c4c37d86db0eba1b1412e80a1263e11742f483571a52369412885c1244117a631f86470b9e028401180830d122ac455a87c502f605e455780110202062c2fd8261192e4c3413d827f00b231a42dec0ef013911761cb8cf5020a107c12e808300be1a2422e8d291a923694128808d0b8223ec0f8827704f6461222ec023014204141cb931f0c7e191c2e7841f0106017c67a80bb0dc21d543a4825d08ba350468e85bd250e34ec69f45bd81ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae437985e723b204ca379c05f25be356235cc6b919911afe02f8d511972374404284f523850d4e6b48d430bce35e2082c0cb02e6008c67a810506a6028439d84f308c50d4e0b980cb19ea0414344808b0156062407e802f23121c7418c856b019633d40b981050116462438e86890156062401780fd063247dc02f874901761b7c3ad86f10de6032c0b98cf5020a46243a48689011602ac0c480fd0c9618fc1a2871d23ee0d4c35f92270d9309ec36447498c7e191c2e780871baa32e46e8924f09ea206a364c25100be461235fcd69259a32a4364808724d50d4e082808b23121c7434480ab031200bc07e831923ee017c35f835308be35a404281f7249e4a4a18cc68901ae09e43d941058c7e191c2e791f700461a2c67683e919c2333c08291fd014104162e080870046334c12880e3063233ac352897e8197032c62081730196041435e91890e3a1c146b38d2f0e7607e63a48cb6820b032c62080cb020a462439d81730e3a192c31f8705068a07e416886bf1ad21e666998cb90e9309444ff473b804602ac2b580a08e3b02ac8e68c488d7f0f9424080870e0a1a2404580ab031203f48c4805f01761b6c36e86df0eba1d7c3ad86c50d661bc438486a30d7e1bce651926502651afe344808b0156062408580fd2312017c0fb8017007631f46368251063a4632351c689011602ac0c4810b1a8631ec90d8d1c83f31a2404580ab0312009401791890c26036413c85b701b6185c2b58705004602840fc8d691a6632e46e8825109ea0c7448141f980be021c240807f1aa634dc9738d6c820b032c0118ce1188205cc0118cd3015615ac0118ccf04a204141688cd103ee120404382b501c6061402f8689014202ec36d86df0eba1d6c38e870905c20b9411c825b071a116455a41058046061430985d70c2e33942198459126d032e0b980230156017c34480cb01a2035c23b8491092e1a8c05081f92312062401780fd021609e42de81051ace36e465b8c89010e02ec36d86df0eba1d6c36286f1243604c487e8d2e820b05cc34480d7019602ac0fc8189005e034408286b58b9609122ded2ef251e350a297c6a300be31ec6a9803b2615041634480d7019602ac0b981f9031200bc13c810b01fa4624011849701421244351847700be1c143a4808501761b6c3ae86c50a5e04146b48d3324363232297c6a31a6e324490d8d6c820b0f9423b81730e0a008c24b80a109221a8c02f868901ae032c05581f9031200bc13c918901fa042c3a4808501761b7c3ad87310c9618fc1a291ab030a10cc39d8105084216dc907817908d61b244ed825b239a07945558c6483f3008c24b80a109221a8c23b805f19a633846728ceb19be0ad4043843307ca02ec36d86df0eba1d6c39f8731094a10842b784f519d2326c0a88cd682e7008c0c280ab00be1a2430c817319b233046d2808b0312239401881f9010a0af42f38d9b08ce366423b848d09261a8c6ce8da3086606dc8c141f982e616f41628d4882e71864055817303f24acc163852f24b60fa20fcc173004602ac34481f90d6a023c2338cdf0062062235ac1f90c3233d40b980ab0c9618fc35e91890a5e0d142b582c50d12462401181850142117c2af8d4f1b8634cc65c86a5063a284412d82e9132d157e344808b0156062407e91890046061402f8087090a179c68e8ca5063a04c437987550dc202ec06e91cd188d117e01180a10d12022c055818901fa462402f8d5b1bd21e6404292e10de61d5437086b5017507e60b980ab0ad618fc30c86470b9e33d40b980230156017c05081f9011e119c01883df07d6458466d8ced19d6492c21784890d4a108c42d87310eb61b7c05d80dd0d46487c61e41f98c7e186432385cf19ea05cc01181850156192c8fb81f90abe46242978345058a0d4c04286bf0bce493c6e88cb90d4a117a35fc689011602ac0c480fd2312008c0508cc923b2350418e926b0d6b03742f2455f8c7e191c2e78023015633946768ccf19d60fa407d86a50b820234162885901b107e630c91f70046028467a8173030a02ac02f864b0c7e1a2407286b5011646240c4852f068a03f416283530abe021405d86df0eb61cc437881f90f3213d48f946b581ca47dc0118ced199e33842e0807e8a5f1a2435f43e9804648420b9c6190046061405580d702e6118c05083e9256645e435a852f1a091ad606b80d10c324acc35a91890d12032c0558189005e03f423184770f620c543e193330d46377465e8d5309ea1f16042926a8f87188c24c46b5804606140558ce519da4ccc35a43e9804605cc23180d701960614055868907d2341466f8189005e09e4297cd4f0bce36e49998dbc88c7035c0658023030a02ac344848f0a5e124c6728dcb0312179c01782791aa50fa631f86190c8e173c0b980d7004602ac1f493331bbe339469b8ddd0b8246243528cbd08bf13d45d443e98046028430c8cf501ae032c0c280ab0c9618fc34483e9231206241a2802f01fa09e43d980dd06a617942f391cd18b50d4e31f86470b9e3564278835287d311dc06b80cb004606143448ced199e338435a808725621ac413c8ccd187a07c406e922c82e711dc06880cb0c32008c055805f0d1203940b983e90142117c95991790d7a46240c4802f01fa353c65b808501761ec436f83152425117e011817307d2028430c8cf50f85) (ReplayFast.packedGroup 6 0x1a2418e8cb719921ae43db43198d120c820cdc3570c9618fc1a283190a62066c6f443538c3207e4325863f02e60d146a48d511a3a329418e835286ab1a9452f43539ab6191c31f86891a9e173c2788a0b14b229d453883550a661a842df431982f207ac18c432188b2283218cc689140e2aac69f831d198908c6325863f068a008c3448c0b17fe305c2ac845682e705cc30c81f9028e06120fcd20d0dd9066e2f38cb2830b008c323863f0d12302c60b8c2118620d5c2f385cf0f6e307a0b9c023248d05166ad86470c7e353c2e784f10f45041608282bb057234a2082c6c31a91032e22c8178815714c46c84023819646bc05580230632032a055c0cb004602ac959814508c647348de810503da4aa492a41058046032c23185d30156051404582d300d646ac34483b9077a078406c8497066e041465481b71ae90516065802301561a2416983bd066e4acc08291fb25760fa2011c0cb01561a240cd808f004646240c4803108ce035c92840238336023c0b98105015202dc065802301561a246678cd3030a334416783b9077a09e41df831500660514233418582e6008c6698ccf04a2066c66f8105017202a405b80cb030a017c323863f03f208c42e7924b123223cc91091bd0d82487c2198ce483f3041405480b7019602ac20f419b819602ac344819b0116062401792150d12066c04580ab0312007401781730196008c0c2839706a647348de81ed044e49520cdc173020a02a405b80cb004602ac02f8689199e334c128819b011a45dc167827904f60ee41de81f11361066e0118105015202dc06580ab0d120fa41d18cd0820b032c0cd81f9020a118c18cc6d90ba507e618c80ca820b066c04780ab0d1204140c4803108ce035c0fc4105833605cc065802300be191c31f8ccf19be334c12882b3020a08c42e784890b8249243c691988337032c0cd8319863246bc38e419b8196066c055868905a60ee495983212412032c0118cd10562224a190c0cb033602ac34482d3077201ac02f845f011646ac0c480fd03c2036423b84f301760214043832089e7032c055868905a60ef418a805f0dbe1d6c3788131019602ac34482d3077a0cac011929c88c746bc065445f8196066c055868905a60ef4195802319ad066e065864b0c7e066c18c91890e3a466c96583cf06810c6607180cb0046224a0cdc0cb03360abc18c918924a10c6634480cb01560abc1dc8023199e0acc9488cd28337032c05586890336022c0c4802f242a0c640b980cb0046061402f806d0d12117c11883530912121493785fd0bfe353c128891f04b6490222fc19b072f032c8c482d724a10c660cd80cb03f20b3c18c8085010e354218cc023030a05cc065819b03f20b3c16b83530462017c05d86db0eba1b1435185e7234a34ca0fcd18924a2032a0cdc1730046334c6708ccf0336120c23c8ceb21e233920cdc2510046338404380cb0156017c34480bb23321b7c1f48cd10eb60b5c384924d077905ce06580230156192c31f868905920ee41de83cf25360d02065c02301561a240658cd901160624018817308ca366a0b9c0230196330466c8689011602ac0c480fd004a00bc0b9871d030a021c0cd8d29256635242de85e71b4a0b5418c81f9036e4aec6d141f980be07e405d4319890236620fcc05f0dbe1d6c37890fd0261066e01180cb19823364055819b036e368c87b91cd25b1066e0b980cb1ac2008c66c8689011602ac0c4810b190a1c7490d86c50eba1b6c159808700be02ec23b8483072d032e0b980230156032c0cd92b30b7a1b640fc808f004602ac34586890632337c0c4803113410c6604780ab0d12117c18c928103110c6601180ab00be334c64d91f119da038c24480bb0dbe1d6c398831915960f7c1f58cdb085e108427a856b19d5117e011805f2312334c8f88ced01c6122405d86db0eba1b1418c8acb07d6336c01f842f00e50c66345870a8337032c01180ab033607e68db80a0833705cc38280230336359c66f8d2f01c646240fc419b82e6032c3828105011e02ac325863f0d12066c8c48189068a00c423384f3091a124c65e8d371bbe377418e86a509ea294a0cdc705020a008c02f8ced19a6333c925848901c609440cd8acb07d6336c21793050d82003411d419b8046123424986e319c9041601180ab00be12549198acb00620fac8b08cdb19a6337c66791f1007e10bc071825100ea1b143ae86db017611ec30b8ce4819704146dc80cb0336041401181852566371c2f38d4e8337041435e9189033606d465b419b82e6032c0828cf50d7a1c748c4819b0f32359a0cdc0cb19ea05cc08286bd0116462438e86890156062401780fd0632117c0cd8483090a11e48c88dde8337489c13d80870d12022c055818901fa46ac0c5871d2312017c05d86db0dbe1d743ad86d10d8a1bc4231852f0336025c62180710522462a297c0870d91118e02f8ca90e52348222fc55f250e117a132c27b05c1041606581730046061408292b307d2462438e872d07d21a2404580ab0312042c8bc91f700be1afc2978d51191a021401d80bb0db61d7436280730866099423185668a5f02ac2b5917900be021c05d86db0eba1b1401181850d12022c05581890216123c231852f08d6179c2f246bf87d21a2404580ab031203f48c491f70046061402f86bf010e02ec36f875b0de2)) (q (ReplayFast.packedGroup 6 0x1864959916b04c207e434783550d1607ec155804901ee02240ee809e83f703dc163806b0c9618fc17983a107b6007c19087b083f30d5c0d892b323e2008c3448c21186205ac2f390f1156207ec3af86dd0ea207e40118c2501c22fdc3448c310bce1f3424280f7058e01ac34686370c92181c2db8245003e00cc2508469013e2a5460d81a10bba111426f841886ab05741aa43a187b603dc163806b0c9618fc0a3833f23d209221cfc1bd01b10e5e019841886ab01ac325863f254a0c860a3833e84c3010c01192b3181a05746a3425d83fa08b2118c0c1018a15aa0fcc68923ee02ec03287c90bce371a021c04303b3335c011815d1805010e02183968337008c0ae8c16828b0b4430940ab80ce013403e40438156010c34591fd02890616344835706a905ce2998632828b051401183a2828b0514021802302e616f461641738c9618fc29881f9073e05e20b5c023181a156468b8c2c828b010c011868f07ba05140ae8c20828b010c34783dd0156008c0a2926702d605cc1df8063030a05740118559185a1a944b492b924d1061624281730e0a06c4041815d004630b493686a501761b843aa872707420c540a4832082e7008c0ae8c10828b010c34783dd0046051423c8c0a828b02ac0b580ab00861a240a2818506ae179c13085bf156105ae011919c820f0234347868b0d1246ec13a40ab8046041c05583a2820f1a2c347804302d60234168868904ea09e40ff82ad01d607c401387050c9618fc06a81bd0c260d142db817323d607040de802318161564616926917fe018c907823b02060c740ec40ab8d161a3c021816b011a0b44344827504f207fc15680eb004e1c140d88083020e0364248849724520f040cd815d015607e20cdc68905a2023413c81ff04ea09ec0118c0b23da49a48c24173804e007c01191e9182105ae0d8864b0c7e05ac06980d50c2616dc0b98d331aa206f40e083451972066c6e8417382d603540698613018203340de81c102e609748f5823084bb0304066802323d630320b9c04309e60974118856502e505ae011816b074730840ae8d8682d7010c0b5855f07d20e8c2dfd0f10a6216f60ae8d9088b71a3c0ae83dc87d343c40218023046215640a481f884bb0d5c02187050362020c347868b0d120aa412e83e904fe037c4cd8795133a14c422d8d3f017607dc961425d80461a242ac825d17ed159687883c1804630441e08d748abf43c4279cd590a6207e4011815d1819118e37080ba82d7010c0b5846302ba349223cc3c11a7d118e021816b062e098222bc47924c5107e22c899a84c3018c38281b102e6107c1ab81f70782377423c80f1010635d407380bb0dba1d7c37d871304c209ec91e8565031632540808174883f0f046ac41738d1e1a2c34482a902e60d5c1f4846b1ada377413f853113350fa663283c18a620e8e0ae81f98d1e192c31f833d07ba05e20b5c7050362020c0118c0b184a3034608806301ce11e41ab81f701761b743af86fb0e26098413d827f04fa2fdc603808900a615940758bfb013a04040c5817480871a240b580c701a6010c67083a303f21ac413c8c3d003e008c601846d08d6336c8798ce487470b6c8cb439780460c621aac5e725890d4e03192c88643008c6058bff18621564616831d06a9066e18e8103057e018c344835703ee281c508823f0aae0c8438641739aa611ac6234043810605ac914861923ee05cc6cd8d291b4a366494683e50b8206f465781030336179c6a48c9f2562340402180170d661d7c397921d1519066e30c83c10a6207046d141738c4618fc0b586190c8e173c06980c70c961a240b98d331baa493c0de834519720c745058a7506ae0e2c6a88835143d05ce0b581c10c9618fc0b983450c32191c2e7819b028a1ac41a9845708c614c420f92fd02f105ce0de816a828b05146ac416b82d618646768ccf19c2336432586470c7e173c66f85c102e60d1464d831d07d105ce0b580231806053466b416b82e609640b58c9f256234040218d2900c618649448da51b36020c67a8689011a0b1413c81f11b320f942e08397195e040c0d780170d661d7c36e872f0176487407090f71b450e5e0118c1702e6023434482c5074609e20b5c61919ea1a240b9808d058a09e401386b10c96191c31f91f70b9e0e5c1a2816b0a8a13c42798d33197237549278dcb18b60c7452c8a7101c205a4297c4bd21d513ce358863f0c8e173c12c835308c613cc20fc31d083d118e358825907d2118c279d2f308d634da1f4c3e914b1118e2e08dbd08d6315a1f4c45914e10d4e6ef846b123505ae3448173011a0b1413c80270d6218640b580f30f8603620b5c02318420d4c278816a872f18fc3448173011a0b1413c802f004e1ac4325846309e20e5c1f444f181f6119e24780d888c718643448173011a0b1413c83a302d718fc32385cf0046302c6188c1f0ab205ac616445f89ea03849354457a59e377220fccbd08d630e21f4c023077b0d4c61043a3805e009c325863f072f053419e813e86a7008c612846b17ed0c863a586f5027105ce01181730633305c0ae8d7c82e718fc30c86470b9e0d4c0fc864b02e60d143448357063234cc65c8dd5249e0c74505431986a618640fc864b0c7e05cc1a283570d120c8418c8a06864318fc32385cf0d120c846a085e7144234941ed8a888643) (q (ReplayFast.packedGroup 6 0x2ac6043808515552abe0418081031d2aae2c785f0954312dc29d4a9580c61cd4917825f246a003411d4a8f810e12143684a8d811203ac06c4a89803a089a541c0552301289602b822c8f6703e43d94a21884617a403a4467838203e42334a1180c213d437091150271283632b822c940f00fc21784230bd201ca4edc9b120c210ec82d49b1885e10d482e49a181e6267602790f8933706d418e813092cb0134227807c92c71b1403a491b80aa495a48cc91908fa121c8614919a1a611ec86348fb849e1a8a472c29b0d39237e2a0869c9127021415d91b284c30c74130919f047121960d2918087b30f6434e4863853a495a42dc4eb026520b616480f710592166100822c907307cc97c9159047120d60a48f58905b0f4c17943d587aa1a7240dc43d00e61f4636786bb09491e561dc83bb06fe1e523e4c2cb05e50e7e034839e8c43188434e47c38b1a169a3dbc0d709611ece2c081ee8f6301448c0478d81da014c3c647a386ae06c40ba479987761e56180911887530ea406c44f185920734278478d8532495a3afc3e108411d76084813e8eb70be41ad40f581ea44023acc1332226005a3abc1a30eab06943a7c61d0d39069e0d3869c835303bc0d491808e9b00cc20a474b8caa1a723a4c13323b61b9a3a3c4f502711d0e26381208e7b2a9404b473b804e089a39cc35107651cc602991808e5b0f8421142a780924602151c2a70d320a8a395c05301d60a7c394c1a301391c9e16b83ba8e4b014c38ec0ef23011c5e1a883bf07651c4e04b86d524a601c2386c0ef24ad1c2e0d183ef834a1a721f6c3ef07da194a384c07123261a82150c0530541027e029809e85430a8492b470585ee0c32381c0f909611bfe25b83fb09910d0e02881a1013d0cee19d864506851bee91584228df3122c97146f380c623ea03fc48100fd1b0603286c08de3021495046ed810e472a375c08725e105a615f81688dc7019493f46e18906487236fc081255d1b76344911e8db7019c8f446d988f649ea2acc0230ab101d602f807480e3017c038407780be01da039c05f00e501e602f807882eb020c0ba423980c608e2131c08504c505de041817682f7020c0bd442380ca108a04bc081012d10860328420884f0194213442580ca109211fc063047d08ee031823a847b018c11e413980c204e2099c061026504d60308134826f018409b413180c204c2133c08504cd1ace3ad86b28da71d6c37546d18eba4b42357c75d0d5d1b263ae874e8d871d7439c46bf8e561d6235ec72b0e991aee39587428d731d2c3ab46b78eaa1d1a358c75f0d611ad63af8702802f1aec00b46b38d6e005a358c6b3002d1abe35780168d47018c41646a1820601848e7468780d61ec231bc08d224d029604480a4848701ac1214465811e1192125c06b0495091e0358246848b01ac122424980d6092213cc08d04f109c6046827084e702341394275811a09d22ffc08d21d109de046827686e71a241b944df8cb2137a09fc069027d0276044809c8147022405145b58cae16d2272c65909c9138632c84e089bb196426e44e38cb2138a03ec06700f917f632a868686f31a241bc43758d120dd21b8c68906e1179604590e48307022c0c14181811606020c3c08b030d02ee22980ba8b7f013487d45bd81ea482a2b2c06b21bd157e0118c308a67008c61444f38046309223cc0231841117e0118c1e88b7008c60d44578046304220fc02318190fa60118c0a8783008c60343bd80462fda1d1c02318050e860118c168733038c90d431987020a92130c1b100c60c74956409f811203ac04f41fb838215aa0fcc57f220d076638b86fe83371a6c1ee41898e121d6c39241798a9e2722065c72b0e7902ee8d7804281431d7437c40438176361c02180a10176059c325863f23120cfc1cc868f07ba032c6be40bb8142010c011815d1842305c04381bb2356064c0c591cd2312008c6088bff24da2fdc5fd82b500c206d40208179012e1b4c3af86dd08ae02ec612848321e230b20bcc02304f609fc9138c0c81430284163806b0086022c01186890376473407b8189005e0074122862323d20ef20b5c0310831041604581c709e10286021808b0d1206ec0c4802f01421a248eb40a180864624325863f068a008c08283190d12022c0dd818901fa007401291ab01ee47340b38399231205e40e8807d03ba066c050844d02d6032c6a88dd51972372c62d8085036a04c423f80e124050286344808b031203f4012816707324624165861b01b211dc24b80a10196354465c8dcb18b637446dc808508bd066e0cd8cac83a3008c60a417987b605740bc802308b230820cdc31d1a4906162ef834e82d701840318ca2808707640218d7d0336010e13080430c9618fc0b581d102ba051c19f81f9030a36520fcc2d500d6192c31f833f0b9609220e8c16b03f2116a0b5c26106ae07e402192b300461a3c3458689182205ac0e881fb122a2a0c16e899b054a0d560fe835483f7008c95d855883a3010c1aa801f03a105ae011868b186247f40b541d1a56607ec075808900463044035868f0d161a2416a835503fa301c152827d013a266c0e8910b0ab10d5616a832180d61ad20fdc02318223084347868b0d120aa45fb827f083e26720fcc0432566192c31f861922d609840fc814702ba0cfc6ca81fb030b06146c341fb8086) (ReplayFast.packedGroup 6 0x447e288850510391d9601480190ec91346268852c9cab03440148aca99a706bc6694e4380d6019c7218e35049a3952886c21b24bd43be10e85a88ecb16bc20a45638eca324211bc2370ac61a1488f85250852019c014801921de443472d50ef8852019c0148019086610ac877513da136396a88fc5df223d449e00a80071441447e2b184fd0ae61faa886c4330872176c20b9076a1df43cc72c4f3fa1de10cc21c8f3ea1df019c700842b1bfd426e219843920ed40ee0338e83086643322b1d09b0ac608dc03580670032009c7419039219a10cc8b5824f2116401a2b1d03b227a177c2b1823700ce00a400c85db21de10c421e8437082a39c2879c5db082d43a62778f52940f0f8450345638bbe158a81ac06b00ce38f47b4cfc304a640422b1c2371eca0344066806b1ed2158c81a4f6981a2033403580690fca13bc2b18f689ecb01ac0338431087a38f211bd11f069608dc81d878501a202fc2ef84b100d601a40338e3f1eca449c818503b8f0645ac403c5050ef91e163c285d52312141488647858baa177c8794237a23e0d2c40391790bbe08da3b9c24d049e394a11bc06b00ce006401385db045a08dc72090371f8a188c30b803d0f0a404c81d825301c60adc8c68070846f006401385db045a175403382370ee6093c8bf8e7e8ee7019c719900304a2462a11bc7730f1608dc86c86172326188c874919120c1464e0338e850b8239ea8c8c019004e08b407190e91ff61e1497c918da5ee0b8286cc0cd00d23e3c864831d0b8242b439390d8a2ff01ac0338e410032009c311917ea317006401386230bb608b47ed51898f5e08d441f517f9ca609348458e32a2f7188c83350ef8f5617548775179869a447a8b5c5df0ef145663be87ad046a175440c431b86961df43d6824f06360c3288fc0672136398c403909b223d449e21a84ef0fc9447e034909721123de421a84ef2237177c3f2510d90321eb411a877ca13703440668568909b08fc8cf8138900f1a1406880cd00d615a48108807019a03442b486852126185c84485c12135201e34280d1019a14ac2928569005200642ea85db0fde201c426841707fe41fa885c38d225d440620e877ca1fb1a742a08412a1f70a2c17950f980d6019c71c900d04a63efa87bc251049e3f42879c7ab21df08d43f750e98efa10743bc50e580ce396c86fc251209d434e00c80270459422e2ed822ca0bb034405f84b09eb31424283877909561e0a690c6951a413b8e15986f28d831b0411d4ed384f209cc6f4c3011bcb0df41b94ddf87c210b42104aa5858208ea38cc54109b91c061f58aca8daf0d5c13f86d702ea00140088aa48daf1c048ee87190dae1bc400380969bbb14c40bd4aa585622a926ecc1af020604e26eac3f30ca5374615c823e821f043c09f4dcd83160d440b691a91c45372e074807c9b8f098c38d86bf0c0d31061bd8c408f0b087410b8784805b01ac122802d01b1370e0b685369b7b02540c84db98d120dec34e4db789be139425f84149b470ffc6d0c58f0b4536761fe85a29b3718ac33e4d99837e326a6cbc58d0b4536562a5853482d700740b54d8b84320b741444d87871a0f126c1d0811cca10bc8454d7d9c72405c21790189af314942fe467f8a2219fa6bac66d0b2218ca6b8c2831da535b601682429ad3127c1fd90ba9acf14a42fe4d61880213226aec45921b9356e331867c9ab3022400d808d005a08b41554d578112023415482a30bee345a68ec381011202341768d1c9aa70bdc1874d518112022c2a08d4f825206aa6a6c11703553526140827d1dc5351e75f827f1fa5350e2c785a49a8314345ff4d3f88b217aa69dc11d061d34de22c85f09a67085c92f4d2f803600b41134d21941a0aaa68ec5f50551346e0a4819a9a2f006c016822c9a2312dc2a590ea9a13152c29b4d058a1a12dc2654d01859a08141224cf9858e33aa499c94b07fa24ca67ac5fb22c5083612d835a8417082c106865299e30214158929e99d707f41224ce98e1a0e148c04ce580c607cc3574cdb81ee0f6c1794cd9890a0f942e0842699af17042124cd382063242666c08709061b42664c1c506da0602662c0f7198306fc06c4cbd81ee32e60e080d8996f41f421c909099670b141394271858a0a2c0ff8270995f413c83581bf05920f4c1d94cad8b1e169a654c46b08d23a5a652c0f901d63a72552c27f012e2a943b64ca3835e040c0ba4c9f85920bca3a1c0470e8518262f386089937023416780d8992f03fc0818e88992b17d492b41118222457a648c0612385323607f818d191306bc0ba92c70265321602d8c7d8b6608b263dc05b006931b60fa82810ed931a62cf8c658cea194a62fc2b103ea09f41314c578386043409f4c53838a0db416783b2989f17b41c3825906e1312631386a6853b0a74621c0ed24ad31061d2830106e130f611a9014987312d427f84ca986316342d24c2d8a7a1a72614c2cf0775309610e8286984317cc34e4c1f8caa106e1c285f50d39104620880210835306e02d841a982f191c34e4c1580aa0fac2094c1187160d7a606c50d0cf5302e2a58538980f197433d4c03859e0ee25ffc4cb0c5219ea5fdc2e925fd2fde1be869c9587198433d41e383c6074c06c4abb8a3e162242ac4fd0252137a415c8550106021c04285f10c5a14ec4154ab585da18921b0c2f906c1)))) (q (q (ReplayFast.packedGroup 6 0x3cb47a38e791e9239ec28084371ce21e0c1eb8e6905263c44710429380ce01a470b80ff00d638f44cd86ef0dd236dc92282bf017e00648e38def0e5602741498e2d04f639140f986f0a38f01040c681209b6f019c0348e1701fe062c0d18121008237ba1ebc3d700ce033c06681971c420ee403380691c2e03fc05f801906a20df492b8def0082063465181210da61bf20cbc0cd004a065c1b281808f07470c0338c1d08be045c00c869d0f0616bc6db51c38052006429e84129e93019c0b08e5a9e8f3cb403380691c2e16042c38e7d09d639ea79bc64d09c53cb60338e5b00d2385c7968f3182c239ea796c4eb1e4f1414284823710853816311904c91cb033c05f83d511ca0bca27bce0502c213da789c19523013c46066802522be0dfc0c14e059c0a10a427b8e098b0e4172702c4f71c0a055c79b4e059c0a019c27b843302ae37ea702c4f702ae3cd2701c0290032135c2094df79bee396c21d90769bef10d42168e5889ef13dc88f81551c0513de0348df71c0a3c4421a84f702aa3c4a27bc4f71e2213d47a38df71c0a10d479381551c123cc2793c06b02aa3caa788ce0500d63c440aa8f269e2338140348f2d02aa3c42796cf471c0a3d240aa8f2c9e9337dc12884f71c0a38040aa8f48a36f038c12882b30da23244362800500e138166fb8f4709ee01ac0348e05210e3ddc80f905321cb13d4704c2510ef9381627b806b00d210d47b9901921ca3806275877c9bef13dc21480671bee396c73084e9085a396403580671c72396c01480190c2e10548db8e649bff10a482e4df782aa13dc214806900ce38046fb8e0509ea10b46ff806700d637e470080290032185c20a8e09236f17448db51599022144440e834b22b13d361eb869c9e8f470c3118e039c063d347a4843d1e8d3d3621a84331e99380e0338e031c01470e3118155223d46de2e08818a23f447c8db8435237710cc84851b7a10e469621e9084a31736fc21d8da69e7f36ec703c4391b4d289627a881089ef3cfc8c584350866381c51284f702aa424227bce0709ee289479f918b086a46928d9c1f70de546ae11085a1082946962c08155212d468610e8312a33b3d946d7518b9c0e289479f918b233a10f40aa9084a33b0554843519b8572490a8c5c4f71c0e16048c55197849e20e28c6c2db04a240d28c5c155211145ee8bd90d69e7f28947038f3f02aa447e0338e5b1cc210c472f4f3f9c0e13dc2c08f3ea1a70a0c8c24ee3849a3b8a7b2c0290032196432b84169e7f019c0aa8e62944b13dc7038067144a3cfc2be815b1cc53cfe70384f7144a3cfc7b2815b0a3e10ac0338e5908521e0a860d30f083d02ee05d84789ecb381c5128067232d3cfe5128f651c0d289627b8e07144a10bc21c83f7218215f479f50c182b6464a512c4f71c0e10a4512857d02b6147c3c1909b20f53cfe0ad9088944b10a428f878302b641fa3c1c0290032104a27bd0c11e7e13dc8cd883e89ef13dc11b8e070852462c8608e071e7e13dc512806b00ce447c71c8e590856397c31185d11c921e0c12690d31c51447e27b815b1c0d289621480290032289426c85d1082d3d2e1278fe4944b10bc219806b0f06056c8c990170c46463227bcf3f2182381c27b8433086a289488f44f79e7e430411b884300d2019c7a58e1b102213dc33d519b883a204288fc42f086601ac85c902f0c463ca44d84f3f9c0e055c79f4f6580ce056c72d4f3f80ce3cfc7a58e7a9e7f3cfc21480d1017e3d2c85a843923393cfe860823710863cfc7034a2580d6009c51291a30f053d3e315830e9e97430411b8f4b10853cfe79f8f4b8a12204279fc42901a202fc25880290032104c26c8f1d00ce009c73d8a2523363c6a78ec06b20663d948184f1b9ff610f47fc4e07a18210a40358067005200647038f271c023c747a38f3f1e9610542d9919b1e353d2e7038f1d1e8e019c700843d1e923cfc214911e9e3b381c7a585811e393d06674874e9e3b430470380671c0201ac79386231e523cb2703ce07218210a47a7905d1e393ca612887829e3b10bc2198f411e52462478e4f2980d63ca48cdc24f0f053d3e2148e07085e10d42198f4f0b0215fc7a64f4f9e9e3d0c88fc0290032147c2094e039c0a10c47014e0780ce381c0348df71bf643040b08e05086213bc70185811021430621480d1017e019c2b6849f2182447c2588e02a3331ccc9179113246a002c099511f8ada10a406880bf218212c424f823700ce466488f8e7ea333019c24f919782b6397a860d19b2182056c8cb50c1a33210d434090c093ff0afc4ff50c1a33210d4217919b093e08dc03580272356215c8d090c1234a28962d98a24a18342e430b90c0a35701ac01385d1144a46963c991a3a346093c12990370c46404a8d1cfc5200609443118fdaa34310d421480d1017e01ac2e084b1206d466611b911f093e08dc03590c92066188c83082512331467625890c8a337127c21480d1017e466c2588f46a337127c214842f086a41747a0919b233a434c78e519d80d63ca412782372331466e0358f29046e16cc78e824f23331a043c95197893e10a406880bf232e12c479b519782ae127c21480d1017e465c11b911ea32f12c48485193a10a4646217907aa31b094482650f9a1ee43e28c5c4d90a5946262d990d2a2ff195c61051798ec21b428b5c65d0d4d) (q (ReplayFast.packedGroup 6 0x1ba41a681ef0316048418d84c521e640ba299c097094214cc02e8435086615da299c843144a08da250c05d012e10d4340405d812e01ac033805d086213bc2508e3f0a662044288817b102220741a58785100d14ce04b805d0862128427b84ef019a02fc0338025003220340ef8769030637347118c8d230237c2250c4f700ba025c277811700d601a46ff856d0b0a16040f581df0fae1da4250881d0a1e1fec26f86430ca20f141c383450f5a0e3441144a189de03fc08b86790efa04743fd851509ca1d148ed83c90c464624721405d82f6025c27b842900ce158c73f842b08f639d43b184a1238616bc299878101fe019c02e8131220a1bbc04080030dd21cec6f9453380ce309c29980e101ce37cc3a48e528f03019c2b18e7f01a203340db856b207516be03380970ac639fc0bd84f701fe11ec2d7806b1c82033c0668315063a0eec73644a182f6025c2b180671cfe13dc07f847b0b5e128424f83c50fb51d8e03580671c820acc1608e530c323a12250c067019a02fc2d781ef0ec601ac720805d057e0c740da84a122091d8e04080831be6065471245af80d6019c720805d07b60f447298e6d0566039c18e81b5220a0d1c3b14563812e13dc21480d1017e12c406680bf00ce009400c85811d0613d40ef8769030638940c691811be50f9e321865106890c8e299869c82f7019c0bd842909ee01a470880ff07ce447c72f809708f610ac72c8323036e13d42b18e490f061bbc3748c1303a200a400c8413082a131426b85af0b660f6471480450242062c28f91028ac7019c0348e1100d638e415980e70ac50c8e0bd806707ce397c88f84fd00d601a4731857f093e08dc42183230f5e0cec1c38780864708dc421806700d238440358e39064619ea3c1c17b00ce025c1f38e5f223e13dc0348e1101fe01ac71c899b0792398c2bf849f046e210c3c0d14710911d963b280d1017e00642588ce923861a720bdc17b01c6037404b8433085e019c0e884290f02414482687831dc11e06311817b01ba025c219806703a210a405f8019223e464c6c48ef11c06187c34e829b0e5105ee04b843300d605ec3c09193203a4be48c48fe48f0313dc0bd8097085e01ac3c09017073238123c0c4f7007605ec0388623231243e20bdc6c523b61b1c04b843309ee01a40bd83e7223e3dd407f87810afe0f24849478189ee025c21980691eea03fc88f84291eca1ba401d80cd0052009400c8413082a1cec26284d70b5e3bc409091c70316440c3c08faa87cf10a406880bf07ce019c27b81170e5701a40b243c9836e13d4099417b812e10bc0359017086641ec36687230d8a47140678067004e185c3118d83209a170415b825105c2490c13d82732081025e21480d1017e025c0bd872b0792426c1f390848f0336e40c043c98e5605ec04b806b203210a400c80271c12421407283c90d8a4be463e8fe0879305ec04b84f700d23dcc07f84290e56382484280e5079215fc84481b708fa1e041c385831b02019c22f80bf0032476c0508131062a1e3c65783510eca1a740cb837f06fa3e9c04e8ca3031a3bb23c7c06b2032017412882b322f11e060348f7300d6406402e833b20d60afc18e876322090f260bd842900d23dcc3958e09210a01ac80c849f0f020f241c3831d06761eba1e4d04f20d60f4c1e487da8f03025c0bd84290e563824842849f00d63ca480c472b89ee01a40bd8067022e05920bdc0970852034405f806900520064506817b02c21e048308f6b087a417c25884150b0216cc831872b1c011e060b0842902f613dc04b803b00ce117c42d80ff0f021e0c78e83990d8e1ba439dc0bf005200648c0841303161cea3c0ca0d007610a43c08f1d04a20e6436386b523123c6c3c78f01087a3c0a3c7c1f30052006414191aa8f0300a400c84150bb616cc230872b0efa1e4c3c0878f1eb21164862485b81c600ec033845f085201ac0348f631f16094421e8f8900e21b3439187831d4e01a40358f63056600a400c84150b660b841418f568f073d9405f801910ca3d020bdc09709ee05ec0b0878282f718740bd455587fe140485a417b9bfe1614033845f0aaa3d340bd455582c2462a0bdca0d00ce117c21480cf019a01ac034805d02c2276c071918b10b63e2c81980ff07320acc36291db0142266c853905d21ea16040cb90cd1f6a06cc04186a10da204cc18a855507660d440bd485b8852034405f806b00d210ec7c0902b01fe0e6436291db096201a47c0806b2056266c84e806708be43d42c08197216e3ecc0d9885a941b188c0b0842901a200a400c8f1d0f0610542d98acb1e36093c3c7878108b2430c21e90c48f071e0c21e843b21651e0e85a843921911d2630f88e48e771314090472ba31a40d436ac24f1fad1b4e00c8027141a341a149c0190e75025e03384f71cb60a4c04b43d7810a07dc358409780ce3cc403384290052006404b84c5098e104c738409780ce033401280971bde0f5c710819503050f5e03380971bde02fc00c918100ce01a470b80ff035e04cc37786e9012e37bc0c58121008a38b405f82a100ce307422f870a812f019c0348e1701fe025c71081af0e92471a04bc04100ce01a470b80ff00d638f406780cd004a060c8af818b02421b9c36991db0daa266c0998e6901520db404b8e4504f609fc66d8e4c852713dc0338e5b0852) (ReplayFast.packedGroup 6 0x17aa093c08f21c2137426f83eb024e00d25fbc68917ed36de2fd8db69ca7155c29a4e4f8cce155c3554e478a9e2e2a721c3eb1c8539161c0874a9c87149426e4e2f80461fda712c0230fe91f4e01187d29c4719848a240b3805e00c405982789be3034c06a8df09c430b3c0e283b89c370bdc1884e198a0e2d7270bc2591555385627f8ba09c132aac5f54e0595562efa701c16715413806334838d0d5137fe0e780d89be70fdc6d04df18f0e09e26f7c50d0a1e2cfa6f6c387071a3b4c53b4de5867e37760e1810d030537462f8862d099537367a7867c9b6f155c6db4dcb8caa1a243298de50ce60eea6dbc41d21a1360e2a5854f16b12c562838511162935d625b8d9499db155c6764d498aae442a6a3c557172934865ee854b179133b61c69028996f32dc7304ce9804208b2670c4950c49337e01380cf04f1336e17b8d748b8710742e14cd783fe16d2668c3ff2249333e08e8c38998b04746a94caf844a16d264ac11d099d323610282cd04f13226085812c98fb142c28684ff16592c6e0dd81ee954b18c41874a25869e363236bc2b50dad224e0d8889294231a446904a0d9a92351a4d8c3fd1b2d266e0db8a1084c30afc130407f81ca01fa3fdc0f70ff50f5e03183d691cb06cc6ee48a981de3252435c48919ad218e1648cc48e93040c64446f185761bc2376c4850dd91bae24086ea8dc70af437146e180ca1b8236fc0390dbd1cee02d8748838f071c39d4727839a1c9a3d9c0ef19d11e860e087b28f3f03bc431476f8106021c6708cdf010a33449598ccf246633b4323863f10d51d8e3448187006246a406a8acb038a010a36dc1c70ec515de2e485768bff01246e541a980a206a2074c2cd0bfd01763cf805d0102021c2fa85f301d208a476140e98be617d43b7405d8bea1e7c04080850be6017406287a1159600cc01086da80bb01743cf8081010a17d42f9822901d11b6e11780e98ede3ae202ec5f50d321a5c348868b01d21d3c02e40e9803e008413980b381ae2b2a02ec0e900ba021c04286db110220aa02ec5f5016600cc02e8acb01ae09d2059c5f50c6e17cc3cf80a7016602c40408273045e0b44162876f1d8a3b047658ded1d6e3aec21985c104a21b0202ec05d0bea18dc3cf8083010200cc0ff8acb092a22a47628ec11d9637b47648eab1d6e10cc1b685c11d7e20ac35285d70ff122a62f9876e90cb1704360479f8f3e03ac2fa85f324ae014c051876f0106021c0ca8f948f3f21940628acb006600842fa87a1014a17cc117879e90cb17d40519257003e00840298acb01ae09cc3cfc083010a17cc3b781951f251dbe3b7821b042e1e7a074c081010a03a2427c083010a0d823d0c0c3018a09cc3c3c03315950176040808500ba03a63d085f3184a213a02ec081010a36cc02e80e9041e0a1c43240e98c3e02140438fcf01023b642f985f5207e22a407487869153020404280871db2495c02487879c8e094c3b7405d9b6617d431b88a9018609cc00f81ff0c3e17cc04380810f0e01744728ec28f0f17cc041808701d21e1c05248a98bea18dc6d985f31152187c1148081010e3b0c02e85f311cb3b94126876e915318dc2f98083010e028c92b801f0092014c13982c50f0f06547cd8f9511521dbe3c3821d0edd22a64548e2f04a23f62454c24d049e393a440c5910be121ae2e085cf105521962fa85f315621e7a42dc12909c51e862fa87a0909307f4121483986020cf2408c6670d4d203610c8c30900f0b1c1244803805e0074116472981d61ca23fdc3db03dd1f6e0fe82468faf038c36047af8ca20d023c7c0ef01451b0689386c08f0b125c0e685668f0707dc6e8478180ae04b23bec40119591da629e84de8ecf19ac330866717e11b7688c828b0db91d9658d811d11511c4e01c87128ec7044c8af42a781d20a9a3a4c28b0b6607fc1154637840a18da389c0dd0e251b567b482510da91cee24985668d7b1af410b821b11011af6435821d10ed106e29f841a839307241dd45778c8218e4323864d229e13de1638244813b015404e43998106040c0d791b082f705ec40185070ff505ee28685031021025e17b86328053170455240238052008c04b84f702f601a403586bd086a3d9c2178f8323123d6c0f984331f1e188c7b682b304a20e642bb86c48d7b01a4033806b1c363834218842d1c3238543118e0f0d7a160470e84e92312382c126877c8d7b45642748f268b5f1b140384577a38a440411d456388563a022aec4b7099114ce0f98ee28943089c2da431b862a314a090c3cf0775017604080871d9d008e011802982c205ea011c4f702f6025c214806b00ba10d42178433233a00a409090372172470c0f581df00464194071839904a20acc36291c52312400c41c81f3062a436411d40238046033c066806b004a187c472869d19b63c2c1be82970302468c7dc818d0ecd048609080290b02017404b842f086a01ac81790bf0c4643944d8412189ee00a40f585810ada10a404b805d086a10bc8ce802301fe05ec230876506361a04090431b812e10cc27b803b086a01ac81c8f0d21aa45ec04083e507321b146729189200d048606780cd00d606dc24384f5079220743eb86f706961af43d6855d071a0eec18d9026805313dc02e8097085e00ec21a80ff02f610a406680bf00d600a400c84a10a6613d41e486ef103a))) (q (ReplayFast.packedGroup 6 0x2ef45f490bd9aea2f42816cd7520593ca65f98bef1bde45226a3c4531a8e3744794902da2aa2f72794cd751a8d37468aa8bc89a8f2f2c2a6cbf317be12dc2868d60843f087c39e84530a9a37446a38f1b03ca175479488d51ed2233a6a3c45324b6119406b848d092a3dac019802107d61754814822f048a3ca46a34f9b936e26c44fb4d478bbe40b46a38f691f3627ac5a28bcf042e127c2a59004a05b2f545a5897b17ca29bc1fd849f046a40b22a6c21f0caa1cf4229837d17ee496c23280d701aa123424a80310bb62ad42ea854d0a7e1e6412c8aab1102233a2a6c37d08a6496c23280d701aa123424a803107d62ad42ea85df0a9a3ca481fcd471a223da45e74d4797622ccc85e8bba8a9b40fc6a3421f8a9a087c583cdd113db195c997837d17ee14fc92d846501ae035424a8ce100620fcc1f58ab50f320a2c2da421f8a9a4cbc39e821f08a6496c23280d701aa3384019803104e60b6c8618b0703ca27b2583c68913da0dfc29f869d0c7a0dc41c383c3160e3e2c4d549ed93da2212861d0c303ca0dec0c183d306e9430e34084fd0b121a6c29f8798843f1cf410f90d8a077163c10d85a4843f114c92d846501ae0354246849519c200c416d8ab506fa09ec1a89155043e430c81d421f843e2efa86cd25b091a12546708ab505b60f2c7948b08a07f40fc861c2590f322a840b3879506e9351e7948bc08d3f114c34f8d471aea43526a3cf6917891a7e2298f110d3e12dc7b48d470a6941060b3825922311a7e7b48bb28a9b1534229869f2082430c2e890d59ed22f62861d25b08ca123424a83eb0ba2177468890c2a1a317ec33286a6a1872f1459b90bd8bf60fec24f90bca0833c442ee8fb3180d1a7e2a685dd0d3e3ce65ab8bcd17c21d461fd850b0ab91a7e23283eb07e616d410785dd0d3e2d0c28790b08d3f143423283f307d616d410790b08a9b114c79c90c30a9a1d44820858f21a212dc6ba85351542059c7b28e8514ce1a7c04b50d19f0227723a8c4531e521d4425b8d750a6a30362ab8b928ea319746068bb08a9b114c8688f588a93143425b8e8515560af48a484cb0a6a2a8408d85490a9a182c0ba91bf0ea1434692d846501ae00cc1398c411e523e4e5ea8f9314dd43367c589dea1873ce439e8453119a3ca47a4d1552081233692d80d708ca00cc13980d5011e114c7a48f59154223340b3837f0f2a0bc27accbeb1f0227f27a4cbc11e8b3e044ef4f4399c2496a79cc73d1e7209ec1a8845322aa3d0c10f8bd29e8709ec10f8d11177d3ce6229925b08ee3ce45f58f490ef93ce61a88f3917aa2ee425b8d610a062e6a79ccf2d04f614345558e85057a45243058751248a1db40fa90b09e5b2f0425b90eb1b97151c5d148cd9e5a233239ecdcb0e7a374625084648e7b372c6e88f39023a114c92d84650e7a035c01982731882354c7ac8a6c9e73372c78dcf6b24b5372e0c5837d24b6119406b80d5091a125401883f307d62ad43cc8dcb0b6a37b61458ce09b97062c1be84650062496c06b80d5091a125455a87991ba20084096818307d60fcc1f88033218604748668ce105b637b46e58f1b06d243442008f451e861a9479c50d1977a2c145cf8d4914d937b65878ded078543366e8915521872f2c5f49063896e0474830c4010999417e0b383749c07350c10d88f70baa23ca682c11d1a0a354c8d08a6f1782380c7b24d0593be34144f4505d93ba35d44f3504197a635d45df50358602446475c81829ba3062c047925b08ca035c06a848d092a00c40c18dd11ed60dec31283d305e1374623283eb07e600c492d8495091a035406b811d0316114c1be8ab50f320964555903519c20b6c14585b5207617542ef88811ba22e742808b44a07f2aac4408be4a0772aac7048b07177e17bc25b90eb0d4a0f0a81ac4530316496c2468495156a119401880d501ae0df43cc825907d60fcc08e8ce1051616d48aa8aab17fe22042878be50bae2d2a3ccc1830f320dd2636c217129527b67c088d28e7b04744f6421f88023a1455586010efa11cc238821f18da038439e5029860231041d28673069218dc19e5027843623e27ecc01f0d0d3f3e2a786a69f730bdc33686329f6b08d420e90108b8716442fd85c29c3338645b74fb38a06143c5924fab8c6e20e27cdc5d512e93e4e28690e28f8708743e14f5988023d62052c05301493e3e4e38b7d1f1708746a14f89843a1c127c1c4c719593e062008aab08e60a043be4dd587e237524f6c9ed0802133425a89ce9eeb27f47b489f49edb140c2868b92894300cc01084a09ed7035c0628f629ed316442f5c5fb0bd53d9e10e84010b513d961bd8301074a0dca7b1c2f319c13d6e04a82869eb3025423944a187e60fac2504f578b6a17742094f4d80461eaa7a4c21b13090f1e1be837706e2059c1c3818f078e024416d82a89e8f10047a0c11d1e630c3c31884cc9e5b14343404f298b1e3c9e20085a29e3b17ec7424f1b84da09ac1808ed30762372a788c65d18193c2e1f59111159533862468ce09e07086c6184f01868e0f72772c48d15953b8e4408b769d9f12d42654e159c2a2f4a765c11d17fd3b1624f857898d31a241808c689d87153c2b94ec187e22b2a75fd0ad214e10ac850479983061e6275dc2f7097a18ca75cc30107620dc275bc65717ed3aae01187ea9d4f0b5c3124e858b1e) (q (ReplayFast.packedGroup 6 0x125424688e708ca0fac2fa83f30b6a00c46f6837d0bea035406b86590d12237c3cc422f88ca0084019925b091a031409384530942495c11782f113da1cf4595c5d50bbe2cd486e8b9f174a26c459549ed976a2f744f28bd117be17542ef821d172e2f5c59f8557083a3ff239ecbc913f22f9c5f9821d21de152c4f6900485e3049c23284a10066496c06b827307e600c424a80d5043e023c2298bbb06f631046a38d7503060bc468283870e7a45545e5473da1ba2eb439e8db78a961aaa6a3c9e517a23e245324bbb843e35d46a34b3b825213922a4c5f517ed049e10f81270a9214f428e932f0b111526093821f24b6119406280330042176c2ea8db70d2e1a6c2a09181045a12542ef85db08a62cec5dd84530a923e2c33c84531e3a380a5ddcf8b0a923e6a59dce43167638247b48bba9c872e8c5a58bd50a0a391a6dbc21f024e11941f88e4297772eec2978b9c96772cec5c98bcf1b6e2ec2723cbc117462f945a58bd50a8e12f48a04e098a96391a41cc34b107138161c6928a91e3087410d88f0824f087c0938d698a7a4cbc55d412788ca0fac1f8821f1e36496c24a848d1eb2239c1be84650062035406b812708a61e6412c8f29155638147048bd31d92152c6b44f29a4b612542468f5911ce0354232803101ae0df43cc85f507d60fcc7944f59843e3d6423283f107d63c6a7b5c21d15693d6609384650062496c06a8183094200cc06b827307e612542298d4706f631046828f591f163dd27b3ca5d15ea0e345e64f638a96442a7accbeb1ed22f8a7a7c0ed0c493d2610e821b11ed3d1625e8ba69e5b155c2a58b989e5316d414586249e37150442d4f11860240d408591189a0b335c32285cf0d0e18dc169837499af44641b982cf04e5049e10f8f1108ca00cc1f583f100423954682854119ae049a682cb0724b6123424a88e708ca00cc06b827307e600c406a837b03063d9488c86450d0e123424a88e708a63c6c7c58d051a863da410d88f29e37455433e865f17c93c4610f8f111aeb11941f583f10a8235d2788c4650062496c06a80d708a6351c1be879904b217c4313867c91df08744774ee38c622ad2742ce8506e92ea632f866117513b263cc8e8584b217c270bc38706e935d626e8cd789c613f408b8cd69ad318b48754d4788ca00cc92d80d704e600c406a80c50f321a647b14ab586222ad42d349979ab6265a682cf8b22b933864f4821712e5335e7a7867a9787085c4b54b7989fa1a0255ac3f7022e138a506c301075e0dc24f9d0d517c1278e29184de919b016c02b84e2843f11944f9821f094317cc250421f843e23344f989c308ca0fcc1f88b79043a278c5c18bbd0e0a29024f1c8cd043e278a4f9c21f119a11941f983f124b6125424685f5156a2b6c4f18b83177a18945c28a4105b60e341e149e3a2aa2e124ecc2dd07852336466821f0bb6276492d84950baa123447385db08a63e3c7b48b771f1627024ecd25b01ae233406a846507e20fcc5de83bb0baa008401980c5043e114c4ec92571ed608bc4f1861f178627cc7c58a0d16fa0e3456b49d9977a175422985f519c20b6c2ef89d919ae0f0c1c6870516fa086c4a94cd795b231a656b89b1159d2f0e5558ee2977b195434483010ce6194a5aaccd704e52c1e2f9925b08ca123424a8ab5094127ce4df903b11d527b62378ec893c728f47c5898693b329147b48a3e91cf17d455a48cd919a087c2f9845308ca12842e885dd13da235c5c38f6916fd235e8aa8b7517022c8c32f867e919b233410f88d7170e114c74285fb11ce2dfa46bc8cd043e235a466c21f119926be180837891af235c473c5d71a86368410d893291af456c8aa8b80919b2df48aa8b7a8e7b197c3308ba48d3f2f745d590dd1791153610e821b11cd152670b82aa843f087c34c85f524b6119406b803304e6152406a81eb0062077c3cc4549843e17d42f984530a9217542a6869f0e7a100487789f31362177c4d9473da17a2ef234fc5df16a9153610f846524b612542a485d50bea17cc1f5848d08a6153434f85df1f021cf47b48d7513c51cf64ec89b1135d1a7e2ef903e8a9b17d42f985d508a615342ef8f811f3515367968bd48a93087c2f985f508a615242a68f291aea27947b38bd08a93114c10f86990bea17cc92d849508ca00cc06b82730a9203543488f490d3e310439e8f8120b91cf632e873d096e35d47c088798b1e025c4c6473d9e223e044ea469f806609cc1f983f10d3e31a41dd83710c8a1a1e12185ce8a93114c92d80d701aa1194018803304e61a1c1a888cd18821cf47a288790a923d6243ccf8113d11cf67c98bea8d0f062c3cc8d051eb1087e5e18b071786351c10f873d10f23c6c81481e524b6119444188d1092a3384019802107d608742008687045e17547f78ff71f82170446b48799786351c32a821f0e7a2fdc29f88789787351c2ed821f1a8e496c23280c5091a00cc01083eb045a17542ef807d16aa2cd45e184011ad2155c2a58b969ad33fd485d90b71cee086c219893e97872f445a3854b1ad12cd65de8bc313622cd25aacbe917de26c45aa4d479a8e2c1c39e821f1a8e077c43cc8d110f2430e200902d843616a266bc59d19ad3ca65e48f11176937464fd8bf317be087428690b08a9b2f2c2a68be89a8f087c2298d470ba21774794902d1ba1351e10f84531a8e) (ReplayFast.packedGroup 6 0xdfc5df85f10d5a178c0b98ba0823f011408f89e7043a2f743be8a5a823f01141bf811f13fa27e44ee858f0be205cc4e8411f808a296c1bf867f17e62f247c4854b1a1229dc0b3811e8cff19fc52dc045138a3e2c5c149fb843a46847c190b0907b0874858483b81ce0adc8c248398cc219f237fc21d195a131c18943f388b2423a0bcc6690cde2e6a022c09302f20fcc4f080452052298417b89ed12d501160bc809307e6278457c804512d60b7441c83c2808b0fcc0bc809317a220f441d818b06a229845d88b9305ee0c3c25e866f00890fce0bc86ff13ca08745da870514ca2f7c5cb83f313d30e1c72746ff8b1e05e44fd902913d21bfc52789cb1492087433482f708b218cc7c084b316b6150455a46ff8b1e27545c48a55043a199c17b86ff0a82296c31946ff85ee18cc37f8a5b896a2d924fdc17906fe27ec18083f3070e28ec6108a5b1c9e272c10e8cad07fa177c5924a5b8baa2eca51dcbb9173612f422c8a5a93f705e42c78a3b13d227ec4ea89cb1a9226324fdc17913d208744fd87051492293e22c873c93d3293c4f44a5b8a7641045554a4f9f1229a251dcb0115da2b8c50d86671d7527ee7c48a5493533e2451d49a5811e4c4a4c5c21d204d23be1bf8d048dff0bdc2dc84b315691ba610d88ee8b730bdc2dc417983ba05e22ecc2170bb105e604981790dd21bfc4c58e0906fe34145cf910b16624a2a4c5cbe91aba2e8a37fcbc11716382433386ab070e0e341f98a568dd32c145848aef08b23da42ea8b0282f305e41bf86e90dfe152c682910b1316293c180862904b2256c4e7821d0bb1262e1bf928b21ba0e1c0b983f30b1a175453846ff8dfe27ec6ae89d28dff3e2c5d6821d252e1c140b38a79060244644c182590bb30b7414241738cce4a2c94b85d902e51ba61bf8b110dd234144d446e986fe3414573821d25164a5c1c3816716560dca2ecc38702ce0bd41b941798bb21bfc37481791392199c3558387071a0fcc4c546e9934a442c3748b8d1676296a374c67f0dd22d6459d8a38934b153c5c6821d0efa32b45ac83f706211bfe8668bca8bb32bdc57989a521a22bc437f85d915a118a62a5837122320e1c0b386ab0c5214da59dc83925152c465758af71aba2c42356c54b1892152c3568d090bda0e1c5eb4b31870e0fcc5364b1787ee169a515c21d050d05e62a58178934b152c59d48458b1e17b2420c2350b8920be10e830c8dff0ff4656821d13491ba66f983108cff08743be4601880215722ccc0d50961165e2e88b7e8b2b1ba439744bba23230a41b944b9805e00cc26140938bb6024a137c0c50ad1084e1fd912482eb2f8479690ea823f27e41808373070e1aac315830d042e260208dc1ff1965024e2ee8092812f438c6038a68808b1c1402282f7012e165c875863321ce06cc2ca810102e9024e1378bbb06fe19fc08d85990dfe2cdc52e8bc9105e20c44ee8bcd0a160fec24f82f70992133c23a857108e218b425c84bb023e024c2418553061a084c14086b30bda180491a46ff8ea22d5c6888b528b3314348718599180e297a2ccc50d21c615741fd8a351a2228c208dc37f177619fc0c583510dfe299c5a08be1108a21047218bb717ba166417b83fb0cd243ac319845908e6380c0d985970b2a010408d817582ea477400b46ff9b361bfc2878def166211647b485d116791bfe8718a2b0dfe295233fc8d716aa2db458b8b6b0cba19fa5aace5316aa14446328b2296ab438c5208d051489235e5b9915516e909be46b826e93e712dc29b45999c862edc8738bdc84df2eec740830106fe27cc2cc8e4719ae007c019826f082617cc5aa4e4782ce3b2459b83fb224a2e3a2ccc3010d1244641b88167070e3b2459b8e4707f6142c2cc84b309913b266848aa108b22fca4f9cbb717ba11642e889f29d030dfc5b58b731ca72e0c22c85f1170d166632b859898cb301c2888b171a0a2c7a2ccc59918c9366e5a18bb91ca6143c2ae48d791ae45546cd86810a1a3382684c4b71a11235e5dd85d111ad394e1fd8b429b37366c186439d96ea1444591418983120e72723cbcd179233d45e24e43976e12dc5b94e03899a2dca6f6cb4117c22f745cc8bd9083a17ec8674c7d8932036258ace0318fa2c546f64e179a8e0dc2701ce171f66380a70bcb5b16e6142458c4e03968214045cc4ded96c214145904d958a8204a40ed891b035535d61b98375011a351a6b4c08b011a0dd26a6c9dd252e27426a3c307061200d2682c4590be10c462a0831099db151c2b94c4f8a0e14445974c4d80c23132610c5910bf6313c8b14bd784b2417a5ddc54106fe195c3448c20967f1504094852309c92cee2a78ae0966b11647b44b2b85ea0c3257ec16706e527b610b830c9023155c4084839870e0fca2f8c54b181636540b3862d0c5217c435582591c2d1e662a7916a8e7b12f472943f38ce60c041bf83f28623149459d428786220a1c0488d4c8d3f085c382463789fe3b0a1f9c3710c6e20e21f8cc41074a3eaa178c2830625092e1f58464845f087c6b4846507e60fc4019925b092a12340938453045e239c178873d04962cac229869e8497035406b8bb515fa2f742ea8bbd172e2f7c5eb83bb14ca092c676473d824e11941f983f1043e196434491550cfa196c3318653060229e2178c22f05e2087a250d0bb219610bc74042f1a4b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2642ec85f30cae06945fb46139cc2414c128901e8bb31a242f9865706fe17c4022409983be026208fc767023d174e16b8612860b0c144fe456789ea334a1f7cacd071229ea04cc3ef00a602642e885f30e1a495c23cc0ed15690fbe23c88550ba2026423c83ef0be609a42e888790b6a069432386570ace18940d1874e8acf11940d18a6487df03b430c82f305922c5406b80d30ace14b46038ded07de152c5234479813217441ce89f70d0217621f7c751071642ba04cc2690ba217fc2f9865704f60e1443c80990a7e17c432385b508ca0a4414c8a6508f2010c20f84570abe0ed42e982b10bce0c541f4845f03ee1b8c383826281331d542d688790eaa11942ce83850bfe17cc32b809907de0a9204cc099070a0a3c13c82d113911d5658a85f304d216d4107875513ca0c323aac091180e1d5243cc1df162a17cc134859b0b6a083c186887913cb0be43a848798c5619ea42ad15510f11d5642a89e50d022812134c5f30cae09a4344837f11be1d523f3c7e5252e1f9a3aac5d104d21a242f9865706fe1d545884b178b8225f2588cc1506fe17fc58883ef0c4905f61a7832f1da615840be8c7c962330541bf81a514c909a62e8826894b719d41818652935326a452d4b018716280257ecabd0a9e2a9a48fc03b00e52446487891f071224c247ec911261223f24dbc9b71c5243dc7df45d9860a2c4c2ec898495ef2b741c58a9c95e7495c573c0c301820ee2571c38b19e92ad64fd8624860b2fcc12d8acc84d301541348c4315690c0e1818304907b01ac067883c94cb299434e4ab584d22b442f98ab50c492b4602a870c8a2314444fe49f793fa45244fb4ab584d2015492b89fb8186031430949b793f626da134c5b304d10c16182803494ff123c2584353a08a40847bc8fad06a641ca488c38d072a244253cc2d5048929968a8804280c7018c8db4a05940a2d5a134c24b04d1296e54583951445291e2a78b8e93930a9431287b704f109a61c285f304d20a942ff865707df02ec1f7426980aa0e142f9865704d2035c06a89c904f1273e1c586aa84d3337c04c80550112291c2a0812904d2137c28f805501320a3c4e785f3147509a687082691bfd291e1478055139e02641c285f30cae104c0198279059e010c2f88a3b89621892515cac90bf62b12502c49f08e927ee129824d1c71273e1c285f3139e186415249cf8be6195c168814504f2035424a89c98066300c02190fc90f321e457f41ab8356073c8af439d939e27241ce49e58d022d5c1fd8b8693bf39843898ef2867b194419e49d587160e3450249cf96ae2e1c2858be09393143c2868b42937b0e2c1ad49b7a01a43dc724430b86160fb24d6ca7f072a28524d4c38d0716283a3a8ca9d15662af43a88a969327076c03e498d83b637fa477c94112a214044ae487995ea2b743a88ad290ab1a045f046778cee194a300cb6b166e127c300483d80d203341dc833a8dff19844af467f8cfa18a68aa8ba88c030fec28590b88be314fc34e43a9874e0ea2288d157136d138e6d9812682eb054c228411f8cca2e9a04bc2c90775024e77e8ff2808b05d427e80970126047c0228bd309c6194417a830f022e3db45b7854109bd138e04b8093023e0dfc5d88bd50bc62e4a0bac0970126047c0228bd315862e4a08fc097008a024c08f8be702ea141c5cf41758126025c08f8b9f0126011404b811f15862f9a0b9c3872515047e08f809701260dfc7118b8b1a0a2e8a08fc093012e01141bf8beb1a0a2efa04bc17305ea138c04b882f13c9025e0b98651012e150442a811f012e1504271817306020bd432885f121c6263208fc04509c605d44f34097812e047c2718173060214444de898d13aa198c25b88788a231bfc4d44097823e138c0b98301012d138e0b986510c02150442a81730a22138c18082f5061a08744c944e38a2201144fc81730c02150432884e28c0314440b98301023e18042868a411f12270a300c1730602047c28889931f12301c53c45f18b1e3daa288c6290a8218042c7817306020bd432885f11ed6272427e85070a2226b2314c60102e60c047c5862913911806022858f02e60c040ba899513a219bc75d89dc82eb05cc17a882e82e705cc0ba8bb506fe2e5c5ef85e38aae178a0bac17522aa05cc1bf8a3a82eb05cc0228bb7173212f40ba45e3897a393c1c38afd0a6d05ce1bf85e30c0220f4283817311de152c4e7865d0cfd23be0b985e3107a141c5d641738c0223bc0b9467f843a1aac1c38373061a059c318853682e7178c41e85110a0e13f430081730a8219fc4d6c54106fe26b459f81291b2a137c0b384b321cd19fe27e821d062632b408b867e9327438c4c9483d8bc6301c2f1883d1586274a4e4cac321c62622356c839172118062f191550c0118a6283850d137118062f18e23172117c62f88601228a2722300c83d0a0e3e2452344e3843a0c4c18681170c5e2c5c27145e38bc6047c2a0804506fe18042a5862904b21ab40b38d4d0a6e0874259862d1dc51ab61bf8373070e393c35589d10c5628aa300c0450bc6047c3008167008a4a5c5d7467f87ee1392300c54106fe44644fe8259184a02446a745e3808a277410e85e28be319843318a468bc701146a18bc882e7047c02281730a1a374430089fb13bd05ce4e38f8b1709047e08f804501262fac5e98b7b17ce) (ReplayFast.packedGroup 6 0x337e32985cf229e337a670ce31086a3fe23a6c01f0e99337e16983350485334e10d8b74873b125c1ce43c18d1e1a2c15283c097bf2f5c1298bde9967147c2724c7d8a7e060a632c6970d360aa2586c05909b92a1e14180df22390cf6321833c943f2c345438395143d21962448864989f0b4413c42ff8cda08d417f4c498436085c4c747f38bce1fca621cd6d01b12f5e01e8bd6985300f40394c2584920914199914e982f040c0994c15820605da5f4c20506412f7e97b82de97af094c03843a38ec60e8a5e8c4ef0a252f2e1f2848108452eee01c8072976700745d94bb5810a020c7564bb380621052185c03300620c2a5d6c085056209f48c34ba9a0320c74835488d911a21d411a88c8973f081416682428de7003c00a86f2972f15dc67c85b4971b0fac1db43198bea0c625c4c2d504912dd633e86270b492db62fa8db88faf0acc3eb4b65837e46b20e5c05f03952d6e0db84eb0e192d562438dde958711ec2778dde907f023416680d8904712041f28420879b0f3434e4747836e1d1a3fbc0ef091a46040108aca8817407c18e9070846f093c41f40d181a208dc20584fd1585102e0688237104613f4603423781a213f45aa40d18fee45543f587f701a203342b48b5516b6153c11b8e250aea13fc404806900ce0064013849b08a2102c4288793045a086c7fe84ef1eb92d563fb8b5516b72074011911a96ab3b0c3f547f780461fdc5aa88231c461faa5aac5df10cd2d0e32883728e13037401c8708967f045c6a946fb891207cc37d4b25863a3e42579c49b11cd278e2a0812913c52a262778fc4948f406427a902092c701ac034864f0c820d02421ce390b82396a41fc03d19ca258a3f5c83f1086008c2ef87ea85ff0bfc1c48324907f291c8ad883e948f008c2eb87ea93ef3cdc2da417b82f6202427f88428907151424149df8ce60d2c6b346f985861be24c9c0612209216e03091988df7170437d80288ecf10e401f80728daf01c4003823a85e30bc41e5465d80b2104a2d5c0f924c1130e28f876887df0b24753439d859632f21a9c54b225d0c8e5d78b570a022e1a138c0df0dad08363278641067d047e32e811e82fb13048af409993ee083404c838504e20c8c544822302fa3544112854106a50c8e106838502fa02642a084090be6195c2d982ad0d3a268423280ba84e305f42a08b2484d3184413c417d8ba208341c280990be605f415482ad03fe09a40ef827084d3083404c85f3070a05f41568225055234041ce827b0316195c2f8852d162a1d9c2b0870720ce40e47868af313263a0a0bec20d070a02640be826907de077c2df820d070a17cc19143ef8be6195c5fb8a8884d314fc1ce876702fa0264311852d162a1584134885a82fb16cc1068385013217cc32b817d17ee2cfa0bec17d0be6083404c83850b561d44523421f87de2c4a0bec20d043e17cc04c8385055609b429f8d0122420e74712827b03ba062c32b85ab134214b458a89df098605f259ed015049e395a191c6570a5a2c54191439d83be0e7251dd25b00850e7604c820d070a0e7459e8b3f044617cc32b852d162a09c415485bf064509c61388a3a967f2a242f982ab011a195c2d58751250a1a7259ec39d164b08342f98eb695e709443894abf8b3a1d4210fcdb3043d277e7308fe713be093c80f439d8a7e45541ce868094770aa413c80c301ae0b4451d4a898be60aac15685b505d2167413c44c3869e0c04346838507da0cbc0cc837282fb130c0be4a4785560ab4174827882fb083404c85f3070a0ab417782ab04d607741a78301164a14fc34686570ca6188c30c817c8a23153c2b8420d8ba2077c0228a89041a144455f8c4f148d083602281dd04192a262e886570be62a242f88af303ba2a2432b85f30be208368aa820c83db115c0f683bc8be31a241bf85f0962310745d74a8995120114579c68113fa2afe4c28d331599291e5238abe9513174402281dd180e08365798a89041a2b2448e8ab3042e1164588420d8716276417c820c967709f43ad4a89951626ac544925e966309643ad4b2b8a8a15c2592c08b011a4462588cb111ed2497c5624b11930229ec5644af3933e26ac4fa8ae313f1083648e898107160832544c217125d29ee1c589d88ea317cc3a84a65a07a35c47e545d98be618921e0c457008617641e04a4799c2497a20fc0d7083d16660608598940b412c77482831fb927de71791551c49279606991a6883f031417941eda2ee07b413f841e939307fc13b49198186035c51d4879805e2a2242dcf0d217e11bc86b4855971e11645d547e788ca166c1f585b48ecf3ce45c347558ba60b5c92e4751803e00cc7ab470d81fe04ca324c2ed0559120e24189188c030b3c13c45d9a2ca4302143c5e704c5026604c85ff034a0e0c2f986570d3a074458383d1008509a67968601176d026613482870132150432b85f30d120dfc2f885d90136022432492b90446216c32890e12232008c0b387e71d550a1e0ef809904d2068c14386498a8217cc32b8c170b690a1e1348099050e088c2e880530a82022433f8e2506a7438442d4287832a195c134809900a617cc2e881a315e6083c2a0867f06a60c1456689fd05f20a1a1a9c67f00a6089c0fe92b90316158432481610e0e052c1a946498a821374324869c8e0f3cb45c7854f176d1b8e16e89668133)) (q (ReplayFast.packedGroup 6 0x11945e1846d1b5a352c30d8db50bce0af401c808100be01cc36f86c503161c4436186c90da21e8413186091b6200542ad86ec9787188c6e443d7980e045461f803907ae037417680730d9e1aec13d86df0316195c32c82ef08d611bc6858d0307d61064683805908f631cc252818d0ada2c6c665477b88fa15bc40d43d78cae196416d8429178610e43bd41158c32045209ec0510259045661782991a0e10cc600828f19e60bbc1748c9d027a342c1f286570cb2104408a8a830bae06540d08245199631cc677803b020201cc1eb86c6827b015432b86590279327614c828f19e6346415e8c2f1a0e10cc23d849b1802021404482e91a0600fc2348d0b1caa32742498cbc993b345464e8cff10c62d941178498993b017c0dc9182985f0a64603c2db1785300614c82db01ca2f0a3bdc4111a051ad62148e810ef636b21cbc6570cb2098602d841884430164096413d87d6106209ac3b708d23162091c46d1b91045632b8659003e0e5a05bc11502aa02da08ac0b7026a0bb41778657100633ec01e8115004a00ac5fd84770246055c0f78d8d027715b4254881b1b11045606a80b70212042c66a8657100633ec09a8025005600bc1748863021b32ac31a863d067e35ec1218d23049e07cc13040b7822a04ec0a580fd0cae200c09a813b004a00ac5fd813d144a00c400e8659016e343c6398c9d0076043421480731a0e1b148ed83c91a2a124c20c8d0b08d2340a086c4770cae195432c84171a0610e435a8766816f03f432b813502760ba4012802b17f604f4512810d0062007401786591802088420b80b68d6b1b3c35d93030a5902de23b86570caa0b6c30c85e10d6a02dc3628c290ece1dee2198da6816f195432b85e108ee476c364877b0b6e18e431a8687062a04c405b860b180e30bc2198e06985f195c32a8b49172b086c4a0477b8b6e36d45038dc48d6b16dc5ca4221826a00f423b80fd0062007401786570cb20ba416d827b085201cc36286c723b6471420c86190bae09141108cc7196a32842e08b94844308846968d2b079211a469e84931a61088635a803d00be196412781f3044230bc6d3840107f21dec3584c2f879200a46da8de708d2124c6e94c01826a00f407e813b05d200940158bfb027a2894018801d005e32ec60086c523b630bc6dd83c91bb6124c2eb8dc9048a021c1f28ce51a6930be23b86570caa196420b8dad0bc216dc5038dba980304d4018801d0cae19646148429082e36b45e9c42f1b75289607281611b1104f632a8659094e12a4296413b821a04d40368657100603f41768d13007a04ec18a813d02ca32fc31d813122261b2c512807301ca188c6eb4a25826a00c400e86570cb210a420b86231b5e10e46eb463b862a02dc05481b5232e367c1958d3882771954512410d826a009401582ef05d20bb40868bd301b2045631e863b027606ec08a4bd38caa196425384a91629043627e865710060094015869304f62f4c2b68589197a124c23b810d02922fd46398c8f007a206a5fac03b114e206c6dd84ef1975206e072881a821b13f40368657100603f40178165027a04341218cd51b1233ec6c08d851a46020c072843d07ca08da5e9c6550cb22c542148657100618f431d8bd3022a052467d86fb18fd2f4e58d818b032a1b7c6198c3f0df7278445341358cae200c00e802f05de0ba409a807d085218642eb844f134209140ae81470df5278632b865513c235442818bd3043625c24f0c6570caa196427f850713c11bee32b8cfb1afe364c6c68cab1b02348c1f084ef0b821bec10d8b9c826b04d43118c22826b196432b816b1d6e0bb417782e91832126c756813d005e18d431e8619185e11fc09a85d7048a0d040b08450826b3ab409e8bfd062a03f432b86550bc216dc60e83e108461ccc889846f0d4204d41e48bf5180213bc6158195163615fc6134eb7803a00c432b86590852105c60c842b18393ab632a834f1825056e0ad8c129d57340467c82aa9d4f10446d64a11806600845084e818cae19642084609857a182242dcc9110b6394e009842096030e345804e49948a2a7c1c48ade95d72aa4529838915d5391e2a689289c870d2c19d4e0381e637fe027807c902b007c0198416900b04746e647ff8ffe140c28688148fff1ffc283880489f3153c27c4df388b22aaa6f7c2bb132537b610782a29ba30dec1ba445d8dc21174472474b8bea1d2a657c5f7081e32ba17ec2ab01da460208cc2fd02320c3a6b8c6571ae135b60a5833e994f10cc6df4b95994e32d465880e5140d229e6b686570caa229c5d0895d04362dd632b86551742350c5d548a796ea229c286915b0bae2e526dcc0e300e535ae07280e31ad5342697b82e496eb229c5ba4ca79976188c6534bc39a1e188c67b4b758caa196458a49e196f6086c4a848a783be34244f0850f023a456c45385d7117927860ef8d090cae19645ba48f191e22f0c4f04d9b843621ea6cad1c912a935c614c82288c5f18bc1864d6d8cae195432c8b6116eb2d745ba86570cb2251410d8b5c9acf46d43a24d518cae19645b7821b1291353e02d8397045917a62f488229a9b0acc11d4d1181ca1d9a684c6550cb22d8408e88be96e7232c08e8b7290eb047443a4d058822306211ec4ef09d637020c4c2bf063a062411e48418cda210246fc659070a237a67ac21d16e9) (q (ReplayFast.packedGroup 6 0x3a3a62ac4ef02c23a7a628c2c719f2092458d8e8a8d7f186474845698b6e1afc74e82cd1d1e0b1c74882d51d4601841578cf10d72182c06b80d30d4a3a842c085688d7f0b347478085058e3a4416a8ea300c20abc06b80d301ce11fc37286bf0c161a9411fc56b1d4100460da8061063a213491a926b24ee004411f484d801600344264c4585a61bec7464c3f855e0b1c1648e8d1d2a07dc18e8c3b847e467c6ec4c37854609f412988e897bf0ac413e82e08edb0f3c3934717856209f45ef87170ed9284627a8a10985f06dc7438147036706cc6f54c0786da3232600ce9323c23a2a5fac6231d212fa618a83370d423a1a5e9c433086a3a742be8e9e950b13a454242bb810a0aec91a4bc388f63a625b2c2b305723a449128e8e9637093c74983311d192b1e1f68c7a958306d438fce9306623a1a369c2af05620acc15b8e8f1d1a2fa475144198566039c24b84951d423a6c043847b00ca1d4c369922f246a06dc38f41b38ea6019474880e704a600f403a86c5238a2b0474682b303e61ad411c8ea3062a125c24a8ea11d3633340db81b308323a1a560c7531d22039c129803d00ea1b3439186c5236a15442db8a251d46125c24a8ea11d36208c27a84e91d0e2a160a58e9e944b3a4412980e7056e3404170827d1d1d287e0788ca51bd61d4c129803d1415284609f8e868da7208c38f84ef0da5282e07280748ea710cc21886d31bd51c7e0a38e868c131bec74681fd01ce1d4c91786b9091201942a885b71a0233ac74782d319e23a540da8e87048e0cc474945518aa21b62171c5e70562021462f827d0e36491435f871f256e18241c882e293533f6403e433d857a371a0a6c2c505e6194414589a9191a3a34745864d0c863b0406a849509263a8c74c85cf1d4217041dc8e950d4a0bbc4bf833d068a093c0a68dea935308bc2498ec091f72e7c3fdc32b1d251e8e646836d0d423a223d0c08523651d4612682511d1637ac3a4c6fb0b7a3a7237dc6b50de337ac376c15d1d251b4e74f81631d251ad607382c104a20f7e21988648393124c047806b035a039c23d83df084648bc3a084a50ada071c74481b1035e3a5474382d3066e03640f381c887bf0f7c1db463b82923a4a30dcd011d1d15461f283e108e5106662b8e8887af17041f08489084d0e7e1cf8e75086642e21cfc42b085e39fa177ca1f158e0e2453a426394de2c241c48ac0843f087c50e83951509087e1c6838b1411082650f838d0716282a0ecc9a9043d073e6878d0308de30fa09dcadd023a229208ac1151f920ad47e6411585620aec7e9410d806608243a88418802b005405b810d02aa05840a48bf9184e2ff445384ef1839043600a8c13016f057405b815f1b1902de0a98c7f114e051c65584ef1b0100561768655021a0d3c18a8115051e022400a80b70c6a18f417782e904f605540b08149027615b40eb81df039e060c1bb8b65068a4bb423b84a917ea32fc31d8d9f1bae03fc0728d55010a37ba0e7cc7918d6073c0c18c6e839f07d418a86a10dde1bd4922825f0de2076209dc10d0caa0bb40a4816102aa0d3c18a8115051e0054177827b0276324c63c8c6b13c207d40e7818b032a31bc35087490dea0d5c12f81d999060cac47d8c74839f1fec58d81ad037e31bc09b8c830dde4914378413b821a1954176814902c20d3c18a8115051e005401e805f05de09ec37d8d55197e02140fa80ff0c7604c437792450d6204ec3fd8b1b037e339c3788d9e82770f7c32b8659013610646d783e11b7d048e6538dd6821b196405b811504960a3c00a82e905da09ec6a281f518fe04340c58195039e335408087951af61bc40ec87a2821b04540448015007a0bbc17482ed021a052c1cf81bd1b1a11dc09d81ee821b196405b811504960a3c6a2801500da0bbc17482ed02ca048c2c381ef163606fc66a810d003e4602091cc7f195601b40b281f5010a017c13d8d89144a048c0f78b1b035a07040df8cd51b1e35ec23e82bb24e21bc2091c57f04c61b1409142639b1e03fc8ed83c91b01092e0d0813c8247195c32c8c290ece10a42088d7e822b005401e80b705da045409180e500e61b148ed824b189605840aa8c3318c2229c4f081df0caa0d3c18a8149072e30dc3508c3a8497048c237846b04c6045413d86df016e0f5c0aa812308d611bc643824b19150f5e0c5818d02c205241cb8ce71932229c2778cdc84c735fc1258d848247045405b865904f60f5c2a8812d00420164131862308ca048a2a8c18b0dbe098a1ebc3d70c46323a1ebc115016e09ec3118c5d0dbe062c0c68ce3072f06ec0c141158cae19642148623022a04d66dd842f1d4d045621984390852195c32c84111b4d005600a849b022a10e435a4115802a04541eb828b14220e5c32b865904c2039402f8c5108d21d9c62c86c50d9e1aec2ad91b5188a0214633813508fe0af46318c55094a1b441f085510841156e24a8aca872f005408a83d7051628441cb846b08de11946d54015822a0f5c1458a110cae1964130865707ae345c08a82e90ab600543768c5d0c36319c245848918c61b4c23346ed8ab6005417683d7022a0a2c508827b0dbe062c23281230c361e843768dd30916373a376c48508da36d2091c1231b59156e3118bd30d69005608a826301ba045400a82638c46317200ac11507ae0a2c50882ed04f6) (ReplayFast.packedGroup 6 0x31c1698c5d014e3a3406382d30c763a1c0db8e9909ea00a474480b501fa08c4935808506af301c7474231805e0d5a063c0a71d1a00bc74a80c70462081c74882c706af0d8c11fc5b7048908c674a8e9901fa18ec74380c7036e13d405a926b047e3a8c3528824818f029c7468c751d22081c18a863b1d0e06dc01782470ad2090a053c3571d223a640638ea30b82117431d8e87036e13d40148e89016a003c1188085014e21347478011062a3a5474983cf06da0eca22ece990c763a1c07e82c505923a3c74a831d18f21d1a118c3571d221bf411840c786ae3a4431d8e87036e3a6427a80b501fa0b2c0638c91047f00c411f435786ae1bc2090c5c10ea204821abc2070c763a1c0db8e9909ea02d40188251024217047518231047f021c2ad8e9a846318ec74380b5036e3a6427a80fd1921048654a86f3084d00a674c863b1d0e02d404180291d22081c0908ea1090e159a090c02b00523a440908025001e081c1ab823101b100a60148ea3047e3a3431d8e87035e020c74c80b501fa0094015800f0596031c1ab80d901f63a7423d8e930ace264c7508315063a1db474a435780523a8c31d8e87035e020c74c8061016a11dc24a849709221b9474d8ea11d3a1cdc1f284f50ea61082090c20700523a8c11f8e8d0c763a1c74c803101ae0b5c74a831d06420d5a014c23f1d1a18ec74381af01063a6405a85c1091200a40908e91040e14cc2d58deb063a1e8474a41218052035c74c823f1d1a170431d8e87001e0b141648e8f1d2a07dc61f831d187613bc2d58ea11d3e04dc89f8e9c80533a6411f8e8d0b8218ec74380fd004a00ac00784f70052036c09b820706c6036474e8e91063a123c2468e951d263a8474d83cf0e721172014ce99091208fc746863b1d0e06bc0418061016a4a7c12f81211d221d4429980290b5e37aa090c63b1d0e08fc74685ab1d260c7474a84f7001e04822d5c8e51d3113de74c8489047e3a342e0863b1d0e06bc04180b501fa0c544c983639d3218ec74380fd004a00ac00780db026e036474e848f091a3a844cd8e9a847f00bc11f8363040e13dc7484363847e0d8c017874906ad0d8e74c80250056003c244847b1d463a7416a85aa847f00bc11f82d30ff6090a11fc3631d2a172c11f8e991d46239624483578c763a1c04181af01fa02d44c9423f9d323a8c244863b1d0e06bc0418061016a03f4018802f001e0c5463a8e91040e090c5cf92b701ae3a3c8df835715963a6c472823e8f430b241678e911d1e081c12887a089e318ec74380250056003c27880fb1d2a4bb418e8e8c99070db47474c7b80ea001c11c4c79a33e1e0a63ac2c7005e31725b2d26b0e930c5412346fd826e318a299c2070b8214cc3a48e8a8df31d4c4328dea8dbb124c74d4363826e3a7437686f91bd50c8624082bf95963a6a063c0250056003c06d813701b2124474e40b5816a0abc0178243016a0afc75182c3018d0afe05a82af005e0c8205ac2af004a00ac017800f1d1a0acc15c8e911d1e02d45fd8272816b3a3415c8e8f055e00bc13c82c11d46125474d8e9907ca125c750802516ca3a7415c8e8f05663a4415f8e95016a02c407e8031003a00ac1a88d4706da0d8c74488e50dfa11a474b86dd1d1607cc359803d134237aa5b2c2c11d46003c2488b6498e718ec7434c518bce3a3a61dc2c109ea170461d4bd799d62f5a30dc1b500c204dc6288c6f0d8a494c8da91db0262004c74c847b0db20aec2db861a98df04dc633c07308663a62628c1b50012001401e81311d161bdc67c87370b6e1b6474c4bf588fe0b0c91a44639d2a06d40a48e86863f00fc1f08489085a16dc21187370d9e188c6dc8e9082d310cc244831f037206dc74a8e8708c616dc0b44463886612242318169826e052c74f84e90ade05a2231c5c11d1a0cdc403431f886604dc2448065057a021423186d10dca444c362873717ea0c7c2e08e8d19f2201c7458315007a01d46288e8709ea394c3a3431f810a0af42448065026e1b9439b86d10d8a10cc18f4bf580ca04dc37287370da21b1421985b7063f0c7c36c498d885648c247dcd01048a3a3c0f88287857a0a1a436cd011d191ed6042827d2309109612f8782801f003c74c413781ca1bc2007c00f026d06b6215875e82d31ed4212400f835a3a7423d800f1d1a1bb40dd81c1037e37ac7448ea11d2a039427a8168835b1bc40d681bf1d2906b609b800f1d1a06b41288bf4835b003c74681ad13fe1be60718bf48417082c13c46bf8d8a01e2103c0e30de1003e0de800e818f1fec74a400f9d0e06fc74a81c11d4206ec74480d3001e09141218c6f0b6e0c5475186a10dea1ae437c400f837e3a540dd8e89001e035406980cd018e081c1028e8f06f20d5c4c6819110d9003e37681ad01a637ac0078ceb1a02092474586bf1d1e0c541298b1b1d46021415e8e911d0e188c74e8bc301ca06ec64b8992801f003c09bc1bd1d0d003e2e58ea31d3212246f58137001e0704750413781a6090c0fe8e8b1d2604dc2ea834e826f37ac749825307b63a42007ce9909ea3a8c2db81ad062a04dc37b873718ce109c037800f0026264c16182bd11f63a52637c0d306411afe74582530d7d319e27a842498c7188c74e4bd797ae3a2a630cb9f010a3a3a62ec315048516be36880070b5d316607281ca98af03dc74848fb91f6)))) (q (q (ReplayFast.packedGroup 6 0x3a8c67591e110920cc41948333056e16dc2e48e951d0e194c0da9235245e108c3708429086a10bc7508e9f1d2e2f4c34284d080ff00b474e806b001e01fc750848f107e03647478617018d01fe0168e9d00521bb46f5807f086a185c74f8ea303020adc1f28481010e081c3768deb00be00440079235245e029c370825f084d029e15b82070dda37ac02f8a8f0d8a16dc5eb407f8902021c0168e9d0052081c3768deb0c2e3a8c15b807f06b2072c2db803d19d63a2a03fc6ed1bd606e474a80a70d7d00b601486ed1bd6003c74c847b005a16dc2e58ea3056e032c00482531d163a4c30491e110920cc43058e951d0e1a940da8ea100fe3a6c24989a48013081c3768deb03e200dc004803f007a1b6474b8e8b0e6a16cc0fe872304ca08aa065c6ed1bd61b148da8550805b3a6401482db0dda37ac0078ceb1d1600f412981f10d9a1c8c5128245040a00b2014c0291d21031e75185e70f2100a631180291d321bb46f5800f1d3a053474d80c71d1e02349768e8d0c323a8c65482c106c61cec1278e8a818f3a640658e9d02d2031c746813718e5031e0b482591d32032c3768deb1d3a053474d923f0e5e3434014800f00d60b1c62180c725da3104751808b057a179c3758e8900fe05c43e64169829a3a6c74c86ed1bd63a742198029001e05a474682c7005a031c97685d70fe63a8a0b4c0cb0dda37ac91f872f248a07dc15c807f0c323a4c7518463050e0b24969413788f61bb46f5813700be3a4c1e78e9508c60c7415d92770f050536014800f011e4bb47468e9d1d321bb46f586191d460b041b1824f1d160534176829305d5053630c8ea31d3a1bb46f582c106c6093c745814d1d1e05a4750847b026e032c5c68a071d2d053616290fa80533a6406586ed1bd630d46198477051a1a5c34d82cb067a18643118ea31d3a0c8474685771d560cdc2e685d70ba20db474d84931d4205a4747814d0052194a1b6c6ed1bd610cc09b800f247e48bc3a084a508d215b474b84110a8207ba190c27b08ee1bb46f582c106c6093c745828b1d1e05a40fb832086c71bb46f5813707bd0cf617682ca866f2e7c8e082aa8597107c1ed8e92851b3a6461a8c33051a107c30f82ca851b187c13d80cb08ee1bb46f58c35186618643118ea31d3a1a7414682971d1e3a2c0fa816906430cf475085e70db90b2e1ea8e9283e310cc5054181836e052c743416f887a15bc3e88a0a8197186475180cb1d1a170474c40cb98c616dc6808e8f001e186475182bd010a0b1c0168e990dda37ac67c8e8b007a09140f8847700be004409b843302d23a84249861f1d360f942f382cb083e09ec75588fb06fa0e1438a871b248a060435980cb256e3a240b786ea85971bb46f58cf91d1600f4163824503e2201c680805f186a30cc62082ed05962c6c7438e930732309436d8e88859724fc47a85dd23a90afe8a7824484bf1c7c50841b388f610ac39641059d323a340828e8b03661bec75141058566019409b8477018a004400786fb1d46125424b8e9b1d42021c1f28753020a4a7c368923504be1b149178421142213a418a8e9f18f625946f54105836e3a1c3768a851bd6041441141b385b610640d9420585b63a8c24b8ea100ca04dc23b81fd040a3a2c74782b1185e1ed2133c13705a60b3416a8e951d1e3a8c0da808517e904e6749831506620cac743861b1d2903f62448e9f056e081c21a80fd1d1e02140898e8d0ea22192089ce9f086a47843ed8e9506623a1c27781b510b503f615b820701fa34043a88e8c81fb10d4432886c818f0b542e5802c816b058474940a7816a3a3c0538e98816b476c5cf8315066e1e8c74340a785a60e1c1f286c90d8646d438884850dd6179c0538c5f1d1633ac2db860d1c9e109a053c4850bce1b2474880a70b6e181a053c5e705a6476c3888011001e201c12281f104ce0d448af8be91d1100a61948e92802300c474c801108ee0c82008c0250056003c0538ea101fa0044751849701b2329401480fd014e3a840638e990dda1d4c6f580b5020b1cdc3678078816b3a643a980111d46029c7508363092e00c441182be8053004475181131d1a029c750802500561bb41ce8deb04a23a42008c2cb01fa029c750802500523a2409c8e91020a3a741b1863b1d0e044c74680c7016a3a642e080111d2a00ac3768cbd07a61d4c6f58493083e21ac1278e9b0e6a3a2c35c828b18a2181a165c0fd014e3a8401280291d1204e474881051d3a3a640898e8d018e02d437686f882733a640898e8d014e3a8407e802500561bb42338deb0d6a3a7207ec36302263a3474c863b1d0e02d407e836d1d4617040088e9505920b3c7488e8f0ea231148cd8e9d0e1e1cdc66c83d71d36118474b40fd81ae0d8c0898e8d014e3a8474c863b1d0e03f40548137040e3a7474884f105960b1409c8ea31d1e1bd42e0842486db0d8c0898e8d0c763a1c05a80fd05ae0b4474a8e8f036a0c743e243639d3218ec7438c551d25044e0898363058e3a44103863b1d0e0b4c74a81b50ad10d8e089863b1d0e035c0538ea11d320d8c27781f91d3d0d8e08982c71d22081c31d8e8705a63a540da82cd1d1e021405a80fd005e2d92089c0291d12044c018801d004a00ac0178c351866090c12285c914b508c62499106818f0094015800f01b604dc06c848f1d39029e01780a71d1a) (q (ReplayFast.packedGroup 6 0x18e5bc80630a4a2eba031c06316f214f403a85251aba2f3203ac52517c1018e5bc852517e500de4ea8a16805b125438040298e0e2f82008c21b0625003e04784931971003634c83dc8017190c328833e80130bb41ee4007873e10e473d400585ae3302001c003001203dc3698e90800700240018bc31949000e00180071d1a00143fd80090dda37ac8b88e8b04a6315a002c005006e1b3439186c5236a18ec74381af1d12000c0038e8d005a3a44005833506723a640068e8b06ae002406d8bde801b002465280c3017e02f40088c35186607f403f8e97047e06ca005c009000a00dc36287110c763a1c0d78e890006001c746802d1d22036c06186ed1bd60044007800d1d1e002c600400d99920784629400b83ea1c5a002c003000e3a34005863b1d0e002406d86ed1bd6017c8f28005007a264c74583150019002e04280831d1e301c74440078016002406d802d1d22001c1df8d09001600da003c02d1d22002c001863b1d0e002406186ed1bd6003c0148007035e06dc7448ea1194a00dc36291c51d321ad47518727062a0ee43518c82806f002465280db0dda37ac03c87531d31001e0168e91001618ec743800901b61bb46f5805f0da248d48f280630d8a49dc00380790476107474c40298c763a1c00480db0dda37ac0428083015e3a3c744831b2329002e00486ed1bd6094462b40038c763a1c00480db0dda37ac02f8e95036a000c74880fb1d3a00a4746831d232e002c745402980063a440148e950dda37ac8e08e8b007a002431d8e8701f63a740da80db00be2e7c74782bb24a631ba001c0290dda37ac001825304a2022c74581fd1d19000e00480db0dda37ac31d8e871d2a06d400189ff1d19000e01486ed1bd6000c01e8e8b001b07f400480c30485000e31d8e871d2a06d43768deb00be002406d91e500523a5431d8e870012030c0428003001a3a3c01b8e8b03fe022c03a86c5238a029c4248e8c814f0c7411c408b8012030c3768deb04a2090c74640758012036c37680711bd500de014863b1d0e3a543768deb04a600dc746831d0ee900de63080299d2a00dc7468029010e3a6c0428e8f0012031461a8c331a023a4c2e4867506523b0432940298c763a1c0da800901b6030c3768deb00be1b4491a86c5245e029c03a808b1d223a5c01482531d1633ac74c85b70365029e6528008811718ec74381b50dda37ac02f800901b61b4436280bf017a004461a8c3300ea3a447498329066601fc7458a1f1d3101fe0fe8ac680eb1bb409c8dea806f0c5431d8e871d2a06d400480db0dda37ac02f89ff232e09447458e9101f63a74005c00b0da2264c362800518cd002e00480fb1d3a18ec74380db0dda37ac042800b1d1e04c439d91131d2e1b2c3b3402d81ee00260048e98805300fc21c8a0a8013002405c863b006d00263768deb005200247468251056600b474e8075040e1b0421a80b51d3d01d62e08074806f00b474e803700eb185c75140378dda37ac01480091d1a3a1c0168e9d05660944103800f10ca1224090843509ea3a7c9118ea0805b00a40048e8d05661bb46f58251040e003c35a8105086611ec751802d1d1e023416880d900d23a1c03a8761006d01d60da80751d2900b60048e8d0dda37ac0148251056611ec10384330d8216dc35a8ea3020a00b42e98e9480eb0b5c008800f186a30cc0d78e890116036430a81970d3a06640c1403780be00da016c0091d1a021423d86ed1bd610cc01482b304a2081c02f802d006f1b4435f402d836a31ca004c029040e1bb46f5805f005a0abc16a82cd05a63a8c7478e95010a01fc74e847f1d3210cc03a8e8b03fa182400485b70c16181c35285e71d423a6c64281c9131a3a5a004c6ed1bd600a4103802d055e0b5475182cd1d1e01fc74e8e99086601d474582db001211fc0428e9302261a142ec85e0801300b416a8ea3005201fc74e82cd1d1e02141698e95055e032410386ed1bd610a403a8e8b018e3a64214847f040e1bb46f580090b6e1f6c05381fd00d61bb46f58011006e00fc01a8e97080e08b2004c0cb0011031e0148e99026e3a5c3768deb00523a4c103802d05aa3a8c1668e8f085201d4745807f1d3a11fc06b805f07c2114406387db06623a1c133922f084213d40fc8ea0818f1bb46f5805f0b6e1b640a8922f04ce3a1a03fc02d059a3a3c16a8ea30052081c3768deb00fe10a403a8e8b1d26112c2208e991d3e3a5c18f80fc80eb00f412980750d9a1c8c5ef407f9d3201fc06384611d35031e01682cd1d1e0b54751807f09120b4c74a8029040e1bb46f5805f018e0b8c74541378dda37ac1298e8b018f07f4642407f8dda37ac74b842f00fe00b41668e8f00520b6c06387db186e3a2a063c6ed1bd63a5c217803f00fe00b416a8ea309120b34747808505a63a541578029018e094c7458e9302c203f2063c2070dda37ac053cac1039501fe01682d51d4612241668e8f010a0b4c74a82af0052081c3768deb0b6e09040538e9b08c23a5c01f83e1085e01fc51040a79d463a3c04282db0dda37ac2f383e500fe24fc2178e97190a3a2c151827d11e901fe2db8489040e1bb46f5805f04a63a2c7498c851d2e10bc18f84231d3e48bc0a89235036a3a1a016c06b0052081c3768deb00be003c61a8c33005a3a748ef8e9b010e3a6403f848107ca094c30b8e8b1d26) (ReplayFast.packedGroup 6 0x2ec0f64653894e12b406c43b1928a141c4a443af875e0ec406c464b854a0fbc1544649961a137a31dc1cd01b1183618083a51bca3d921d6c3ad01b10d4e1ca83528713183419acd5b06690b061608b22866b455451a408f866a284c19a808f14f90cd619a8389160228d2317c93d20762d3230fc4bd0739186e5a48b53172a350a306c60d1691185692f8a968c1b2a5c88689408c1706cc0224319863219f2304c4cd09bd181e06190fe8bcf147c0f745d98bb2179c23584691dd5179e83c846f1ddd1766778908d08da41ea2e9c93b1b4224fa2e6c5470ae90c2e185841486830874474430386060d022e4c64d0b9d117607d89348033006422e412580320492002c019000907e600c81f8801f006400745c78032477a2e2c0191c2d0ea600c83a88607006418145af803235d22d5c0191b3115c600c8c768ab70064431450d80322fea27bc0191519078e00c81e281b3006406c4035803200d2266c01921c1128e08e84cc88c708741ea441989fe13221cfc78f1e9e028a1cec58d1f710c663308b2685c7047420c80028583140c597424b964210045a4418585820e7a068d087203e170484c401980320342067d0071d06093c81c40cd849a3022035ce3f1c6209347284067894646c2013c41b24ad00660f58018804b093c7af40238bee237a00cc0190046149c0684019804e009400c834b00ce1e4c8ad878a80cf019c03588171e06019c013881880cf033400c802500ce1fac035834b1e06388c428406780d6008c01280190696019c255845107ee03348ad839d10a10336013802500320d2c41c885680d717740114069870a0a92013c5d70047008c3bc806904361fb42e8802500320d2c0134069804a00641a58023004e17443f68d430fe1009e0118e2522b61fba00cc0cf004603343fa87ab0046006401387e52116009434280230ef201ac03485db0baa1fb43f7821b046a3f0c5448f5282f7118c7bf40a9815201ca067c1850049033618c80258ab601ac03480cf004a143433e4025804a16bc2d588090a4620742d5855b10ce03342b887b8804b16bc01280d1022e149c27b4025898a16bc2d585c7004a35043f580690b8900962ad85ab0b5e171c262842900d2019c012881d02ca0b8c125818b03be05ec7308ef305e21b7a2e3c4fd17fe20742938c390fd515c60358069019f44d419d40cd8ab6033c0668315071a0eec2b8440b88163dda2e2c1df05c516be2d7806900d60cec1c383c50ab516be2d780230f5601a40338b3f02c916be01185ab1c4a1eac331916c8ae301a42b88f6f09de41c22d5c06b00d216ac0fb8963177a20f22b4c5691fc116ae2ad80cf019a177c1dd85ab0baa16bc1c68e2e8b5f008c03587ef187a1de22b8c06b00d215c22d5c5df1e9915de33885fc8ae32ea47bd455b8fa6156c2eb87de8ad317047f5455ba2b6156a2b3c53d0b11156e3e985df0fc115461298e408a67118c7be450d8cc2198c3d644f780ce1caa105c2cf041513c683e8ef308de4242268c6930b11125613e8ebc84bb013412e807d018633ac0fe9306890b02040438eb088ff020c626446786fa0dc2231c46309ea13ac8534463a15213bc857425d8bba097222ec12509c1109e281850d12a910960df81ee84bb013412e4423895605d220cc781044216d2203c34b0ce635e21f7c05304590f7e2f2865287af12bc31243d5823a0c4a1e7c4eb04710f0621987d6873f0374432439d8b1a086c2d34399981a2f521b6c37b06e10d8e10b891c86bb087492f42b1810a0ac491a4359810a020476b435789d213ac7bd433d870a22fc46288dd0a5e155c47043378cca36da048c0911bd90cd65808a98866703c405543319fce414c126901e86530fbc1dc432185ae0ee218fc2451a020b1c151431b8062008409642e38032009403382e2863319e41a7400b80160b4c0fb42eb913a047454f42e3825a059216ad12104410b361c4835c81fb193c07e42cb87fe3252131c899023a2a6a10fc21f04c5082e322863d0c96194410542bb872a4a2a095c70717990496092812b0069001607c80048243199409042b98cce3f3a138c689078106c60d88270835b11ec0d64291852244ca149c0f3135107b68de81ec851b03745dd428985da0c62143c4e916a9090e2fa824280eb064c03a426781022ed20e1c1c3231d03be0778a8284cb11fc41d425f8be63d5a121c3810c910906114822d03fe319211fc0eb150508ee0758f12847306bc60b422b80c206d494f420780aa0fac20a420581be434a0fcc1c5193507de32187ae83e306e43528cfc800f001c1cf8435086210b47394007800e07c421d84371cf107c6859843d1ce1001e00390b483c344f484241c985a60922045c55d011614d2063c0c7055906ce2fa88de832f19bc20e81818b1a08d42e341718a9615c20b4c9df027d043e087875d09bd0546338914a800b1244002414d8cb230b2003c007219100261c080088273411c77a827f20ad04de1268a86824316442fd85c48227025414441058b0e1c0a07ec33f06820b4c15f40fb8436032a06dd011085a403a065c62f0b4903261c5928a818f08a411685f5257d02fe2e58b888173024413f8a64816b24cc05a83fb127502d62008932815b03ac05140a78e5e1b1c21080ad00e5023e1c4839515a9022e234857080ff042c0c1407980a21c7203ac10b072d))) (q (ReplayFast.packedGroup 6 0x30c3db44cd899a138242dc7731fad215e80c848720411e3e601896f05511b6e4978985123a25f45718980860b1a9c1824273916609cc36d878f1dad2146569884990922b72423c8ef108d2136457859d136921261098ae8908f25044a8877912b9167616e81128ac70b543d044a189ee0ab221cc4a10ac610cc21c90b6844717dc2ce82230b6920a63268caf09991b3636686d88bcb153c868451193ca107c2b5407f8bca01fc261410d8be62e5c0868244860b2fcc182882917e10c0e282849f0a21053e026814f060520fe41f8244907b20f446a483f89720afa41ec11d16f920ee22c8f069073237408e8b828f732dfc08e88d88c1b1ee433a860c904304744a8481d938a047444248198cca199c4ac48179baa1192405c301074a35b2404c21d0b49201628591228fdf10043f746c989521b24312416d82da2a5a3a9c75317e11ffe6908bf28f431e840b247fb83ce0bba3f6c7ed1b7d1fd60198ce884df08a4137451b9bba0592211c51b08451fc601881828dff20e48aa86ff0fa62e8a369c53d0da51bfe66991550dfd1fbe1fe8b1c87830a9c5418450858709441e041f1858607c2177c2ed05dd11fe0d7847e878311ec1e047ed885e36ba388c6b5068909be13791550e221fbc4b947118fa6334c3f68bd484df07948aa826f0dff1bfc33e426f84de1c443f8915519a621f43f9cf4712a51fc613791550fa625ec0f287d311aa1fc4388c6590a7a2db438847f1900a2df23f7ce2312bd1fb67118ba28fd7309c6b782531a251c461c085f505da0a24121814d191a0a9c38884568fc30e943e2426f84de455467a8cd311f109be0ee87d30fc2455413789f112f6085c05683471d791f863f587d322aa1f823f5d1550fd633d44cb47eba2aa1f4c3f2ca6f0d3e27c23f0c8f919ea25ea3efd1690faf056427247d38ba219fa3e8c0d722611f3636a87731c5903f6326864701f91ee66208f651a021ee23e2c34700111ee66ee833a873f45a41cf45238a4600623dacfe71cc2094c82947af806e023c20e82088f5b1a6c15647ab9fba4054126904a8f4705940de813e8f4303c46ff4793888a14b21cfc9a1156a37fa051c0a313f60e7a3c8cd01136d1e3e04a89c48f172cf47ee47838c2e001a3bcc3fb22451b8e37189dc8eeb21ec04a88f68ee71b5471e824d1c991db655e8a9d09fe2a9a3b3c9c513a213fc4f347619c2a2dea3aec09513a10ec61d8897112ba13fc4a8475396222d5a139cb6116fe1074590424b8e5a092a069c0d304e61d461b881c522311d267c28e1d085e3e323a3c1bd021d1c863a487470e411d2684e8e67086a42823a3c43b085a39a239dcf3b1e7a10cc6fe47399d7e1ce484f843121391ce6216843721491cd65158acc8db72e0c36d8a9c87eb190c32083f4806f2bac01b839513aa2a02397c3fd14790bf617e82a48e5b0ff41fd8b7a8e5739244d6838b071a280a393cbf117b2153c5d347219cda10bc853471fa52a2f0238ec7ff1016211c27f88208e0f12dc830412b8ac2425c014c707005204ac2a38bae882f00c420b471b8e3624e2388d26907d11bee37d87108e37153c4a1470f8e1e38e238bd16f19f20f72313cdf70c4d1c5671e842d1c751c4684391bb1cc11c3e80c84332039158e73b85631cf915462a887731c6609447ed4551a02615447e247099c66400c2198ffa8daf10440f04071856601c235cc6b912990b961728e3f086238f2172c435087a40c216fc2df1c8101c6071825105ca4bdc03842dfa05e10bc819411b81c60acc16f872124a649dc36b40398516046a001c03b0072000a37ec4fd087610d44ed82531fdd117e279845b0856117a330cba1177e155c5f541e183c219848c88e5e8df71bec72f84311cb51bee21a91a48c4f189c83e46f98cce170a36dc25b1389198684d842b1cb118ae06b925c8c4f3984217908689930ffc2d1862d0991140e2c68f26884714f421184e4836b094c0da416f807211f40b7408d811a19f42e886da811b356c313808d03be1a0433e86610c56140c69d8a36811b189c28f853d1b9a045c04646279ab619f434086db0bae28a21fcc883023a270a046c4e507ee189a033c3f900cd0226046808905551bd62c885fb10811bce2fa8d588de31a6c34c89f68ddb177458a46eb81ca01ca347c5ff13420ab2331c21b0e09182e4038b890c4912164038249171224620bfc5dd013100ae015817e81631a2430540af816202ba086c1fd02190da6041848484170da410541aba47600743b1868f0d1a1a24024804b035504de1598136836b017c8f2416f81ca05ba05cc2db017102be057884c821b007c0864189836a06222e2cd690b89172632185c88a1f17d40a6420581020812160c2c10a12143c5b146278cfa189c33086630b46292a370c25906ed1b0625e85571b85140e4448503111519e6704867885df0e042fa86c1051105fe1be8031003a17142d7826b02fe0362104c20905dd1b767b68e188db7197c36d41f1891607c227cc4b509f11b6e330866314991b6636082a48da719642a446cd81d60aa2213c11d00050ec621383b08d9314f424b8aba8d8f3c347418f910e123eea190c1c506411b0e2cc91428d831cc415446bf8a8e2f6a35cd12512b11ad61638c248d67031406a81ee8d470e2c727467987322ec2337c875129109be46a809513e10306060826e83db) (q (ReplayFast.packedGroup 6 0xdcc0b390e717d905be0b78bf084d7497c10783c30eb60b6c12c8068829b06f40478b0b029a2b141c58bf0837b023c1e28b0a82df023c9518b0a829b17d4344837d029a2dfc5e284b717e22fb48758557174d023e04785f505da07ac5ec816f0c4a2fc42fc82b9174d05be0f58bd912fa126c5f6903b17c617745a78ba70a0a15e2069c26b055100ae01580d9030609ac6e8408f93ea023c539869f12f9023e0ee816f13ea034c56282f9011d05be0698ac502d30be41a387fb001209641c3835a81a70d1c1d281dd0c19023e4f6897c805b40dc83282511cfd000e37f80030b1214fc2b3802d041e023c19981690bb6034c3b28d43163e047445641698f0616cc208408f8ace000c04785a1049600b410785890a7e05bc0b4877d107106c644a811d148505be0b490610c5a169a0b4ccad1705023e2b380030b1214fc04781690ba205bc06987b9036204741fd88ae836320e459a8b8681a7034c016416f96d60fec59b4169805a162429f856702d22dac462811d01a505a62b3802d0b1214fc2fc80d303d604ec0b4811d096e20e422c90e707960f142f781b108e505a629f8839170e2cd42cb40d3841e0c4a047c24b02d100b600185890a7e159c016808f0496034c0b4c8d3177e2dec25b84a281a7159c2c4853f000600b404780d3049610440b4821b1fbe3fc47f98431087a0574716416992a221ec831896681a72d244a088af1642086c1ea408f80060b5422e80030c3213442c4868d05aa034c2ea86970ace023c1c382d7037a05a40128149136d05a605a893b128624f42c685a2811f000c30c858905aa034c2b3853f0d3605bc0478168837b182c339883e82d317544ef8b8902d20096012855082d302d42e9408f837a37740b4801d006216bc0f589df011d05be001861905aa034c2ea817b037a05a4017801d14f2162429f81e9029246044db816e81a7162429f869b0d2e03c4153807d055a07ac0ae814713be007c00e85fd0c8a117406983b5011e05ee0bd853285ab162400186190ace104429f869b0d2e001c07882a700fa0ab40f5815d13be007c00e85fd0c8a034c1da8739006e087c668872a805b176c2b38abf0ba229e400185890a7e1a6c34b85f90c3200b419a823f05aa220c15682e512a221ec3ba842685cb1c242a88773042e0b94218881d049a3cba19ac5f90ace162434b869b0a7e000c30c802d1e86001c153816b82ba1762016c8af16422cdc08e802d0b6a2d4c2c58d3e805b22bc11f8dbd055a26d2001c3c10712162419a802d0a7e08fc1d086ff0d361a5c2b3856d0c321774156816b0bbe112411080bb1c6a40047fe90050006120440d43c18b1214fc19a823f03d60e8434d86970ace186437f85dd055a05ac2ef822101763b1c78f8fdb0eea04ec16e881c8713162419a802d0a7e08fc1d086ff0d361a5c2b383c108ae1bfc2b685dd02d6177c22482210176120c71683891ff1115e2c4853f066a08fc1d0869b0d2e115a1e0c4290ada13a428c8745236a216c41183c108af186415643c18bba177c05d88351fc50cd60f485890a7e0e8437f869b0d2e15b42ee85df08a20f040ae8619055a02ec7f08fe91fbe3f9c2748334874318642c4853f0d361a5c2b385dd0fea08a413086cd03fe08b402684508713000c40d4335885a0a1c39986b70a310bbe247863a80d317d403442719fd6415c1418ef482db0e941a3860c81773d244bc821713dd00ce01080330d120e8c0b68335008602ec1da91750c0209c43fa91670bb602641774335804200c40198f0b265e117a0b6c33500420e8c344803302da0e242ea824707d20e8451688ff146228d451785fb0abe186422b824d18610e8601083a30066091c1f483a10c5e2d121d0c6890b7e08d449f89430bf60e546d28755074116fe5008913046a2a4a1d1c68900fa03148b98a3a82db1a242ed8b37013222bc0b68647074616fc03e88898ba227ea405c6730692202c89b464f8c9e002222ec45d164e222459485db22b62cb2444cb2f22aa175459647098e12338421e84311c59220e078899c8cfb17442ee865f8cfa455432f487596ae2b4c1c58a968cbf197c5a847118a3e159a327c1e7069d0836320864f0e2208320b7ce5720e63ba4837816f20e121b644d88e118e22292435c92f123a0e2c4c248679fca397c80e9085212a093c58b45bf8bba17cc2df85b522d2268431245bf8b7a16fc31247bb969e2d5c2fd8b5283e701940438481246904de0f98137049a35322a6c54d1c8e085c4d3471f98da26fa13ac04504e91bc672e8e630a62387a33cc71f0cf22e8a0c2d0151cae41ac774818520e90a7e0ef8045139104965288a73146610744868381069e0e1434c85e1053e04947f086f12032218c077860a8de3093c1268e5b1342413a092ca5114e610741c0834f121a0a7c34c87bb044616d483b859b07f6290c09286f0853f0a5c14f87db0b66413c776901920ee09442378e5b0b7a42121b5c3b500850c8e3a68c8485830b04191411186d6044242dd1db236a13d42438e5307911c7e33c871e804b009442d8867049a1dcc2778e0c90cf38b42778e0a90b71b54129825121d10d5e819824d1ff5009642d84ef1eaa0094707417b86ae05ea432c8fd1221206637e885b085a392a2d1c8190d56168c4b0855712ad218e5cf88070545105e00e841681a7034c0c18cd68f6f) (ReplayFast.packedGroup 6 0x34943ab80ee8003009c79180ff0046406c80c83e500ca021c075846b08d23b3480b8055047e246c11d818b034a3e640d780a101ca039c71c900d02be0a3c14c901f20163efc277800103ea1d62050c1af004e3c8c07f90190046406c05086ef23fe46fc0f98177055e14c481081c109ee125c81182b7057a4034147900a814306bc24d80271e4603fc011901b2032120403280870e1a0f242779021203e07040af8e390e1e00ec039829101421b12082c44b203d038631186170279008e0708105203a406407083c101c205d40119017026638e468886c523b60f24810857f046105d60138f2301fe0f02099c15f01c104261e484f50dee1cdc3af40238046069c766402381c2111402a80eb2302246c1f58d250826008c10340e182ea3b34099804901d646046d99021203e40642748133004e3c8c0d08f990202062c084901708c240740708192826736cc81081751d9a407c2298d231a4a38e409981d301c640748069019086a08e40d281a30c4108e627480271e4603bc37f9017098e0f3414341e5828e38e20d0c1a11b6640820d0c1751d9a06540ba8ecd08a6068480e82a703a738e40728132834305d476681950fed05d60d0845302ea4084020d0f1008106860d09017034f118402041a1a032407c0a38f6109de009c791842d034211bc0d380411bbe122419a41a7898e1ccc35b85750a2506865ad9115050d05d671c80dd0267407c80d80271e4638e401d81330ef64072099c48d1c721c0480f80271e4600ec80b843b00e61b148da8287203104b62f48072825312c429e841081c310c480c4041a03a0dcc094901d01c2009c791804108d6406c1f583b7203a406423d901f086240842b7881b094a38e439f885b028e3d82094d01d06e604a407584471bfd04a680e8e3908de405c387828d0d8a11ac80d901902522e34810412990b60f02082c48d08960412085c0eb14fe291a084c2870b2a1d0a013d01902ea407409481411ec2009c2c08856804f04cc80f8027202e10b4094856d09de1d7c39986b70dfe1462013c175203a4064099901f22d238e421a813302ea40748b48e39004e03bc766901900b2407c14686c50d96476c35b81a1098a04b4084810b1ec23e642778238834304cc80f81290ada2f441c44175a03204cc80f8431025215b40a98e3902ea3b3414686cb0d6e1bfc1ec85188327112422e417581d6009c3d8413382ea064c80e8133202e13640999017004e03ac541865d07423b320c9c587025105d6293812882670d6c013cd251a4604a40998ecd01d60144013413382a604cc80b818b0252064c0e981e51f320e240d781750b02161c810901f079e1bbc8df8c150a62118480d41759c72037402f8081203a05d420280a082eb38e4362870f051902860d791db01421b443508ca3055e0e4c18a83510766405209ed023056e4032099c1290266407c2378587203904ce1c483d5025204f43998133203104f6889823903263e62099cac3050e40742c09020825304a40c5813302ea10a409e8ecd089a188c71c900d04fe1b7a09ec129034e04ca094c133025204f418d8ee4827b0b547668129034204f409982d51d9a069e02888a90352348c69281a6827b042409e42d588420b5480b41a1a03604cc0ba842901d63d84225844d203e406471c84ef03420a541e341a18842405c23681a11d9910860ba8441026740740a08f610266101623d90188267055c80f813307ab13bc80c413387aa405c02c8129203204cc0d78f9903263222099c157203e40740ba84290002004c36281530dd638e2009d1b523b61084009813287ab0f5403a8f9887ab0f548108157203e40740a08f61079e444c3658d1102a638e21adc0eb06b50f1e3d88ecc82eb055c0ba9017078e44241ead01d08d208c480d43c7a042407c0ba901702a6050471c8f61087613ac22e417581d6016480c83c7203e0f5481084e902e90f561e3901f2032442480e843107a90f1e094852d0543176c208417588ba10d41504129a03204a480f83c7203a10c40ba83d587b211720bac3d502520f1c0ba43d5885204a480f83c7203a131407584d5080a112471c901907aa3b344f187b087ab0f541ecc4ef07110f5614686cb0d6e0a7c289901b0ade0edc810412989b2405c1e3901d01d604a41adc7b106b50f1e1e39017265e406c07581290f6211b476643c788820f1a1e6cd670a2d0f1e075901909b2407c26d80591a4634942cc87b714fe171c810901b09d21d3c3d98ecd053e0a8603e8e38853f10d414a429d886a13bc14ac5e9051909fe13d827f0506402c14f8fbe85230efc71c80e50106348c6928295079a0f6480a900d11260ad48058c59136e16cc148429580aa03ac1508fbf12360a7414a900d136e2eb480543c182963d821d0c46b07d6406a1b9c46f202d03ae07c901d01d63b341b980f9203a03142378701202d0e260a08f6086e711ac80d435b88de3b3219ac61720450b56236901a83db07b402141bd8d1237c48b0416fa26a37a2047cbf1011e0b5458581bd11b205bc562814d17b217d419a8be3078a361c1c38a731bd20c040b383c717da063c12c8aab108a11ac3528574866b053419a85dd169d0cd65ec849f17b21c9c2ba414d829a0b52172c53d19650b564be89f5011e4aac58541bd97e206f45e28f45011e2c2c0b78ac506fe0e1c1c68a730602))))) (q (q (q (ReplayFast.packedGroup 6 0x26c04f85db1579027e54885091545026e5488ab707fa40b448b4091a29a14941a687a10c861382044c75d117d01fe048818e80e7271440e8f308063176c0bf400183d617cc2e88001006216142c1857b0006189401c853f0d361a342d685db00e60d3c0eb80890cfe01fa044c5f30cae0ca4193832f07be446203fc5db006200042ee85b30b0a160c2f9857b000618940eb80390666083c044407383d617cc00085b3006216142c1857b0006189401c853f013e177419985db041e075c039807f01130224003861481131a6c1b88375061231f203fc329045e1762039c0010bba0ccc018853f0b0a160c2f9857b000618940f581d701ee00e434d808d00e60ca464f8f110602146c1bb4073811a176c00085b30bba0ccc018853f0a7a16142c185f30af6000c31285d1172e00e434d833b1bba0dd403f8cb722aa0b02018c1eb0062161c00085dd066616cc2e885db041e0224039862702aa139433f814d108e21240d092ab13fa27e42e189d0811300c404d932f0111026e00081df0e49022632b80010bba0ccc0f6841b006217442ee86570a9200042c383330b66176c0eb91a900fe189c0aa84e502ee18a48aa82c10cf501fe2e885dd0bb60004107813c806300042ee83330b6617442ed820f0be6195c018862500fe152403b813c80ff17cc01886250002177419985b30bb6083c03980778f0605840f0407382fe177433e8174806300042ee83330b6616b42e885db0be603dc5cb878d00e645fc14b89e5105a01dc2c4817f0bce05840a5833b011a07840184077800216cc2ee83330f1a01cc8bf82970a2101ce22d84f308de0ef2000c5db03d6075c0f481df0be601fc04d80010c4a01dc2c485670d1a1a6c37f8073011214343f3849880e717cc3f385dd0c4a1744056807301d60e7c0b540eba2560b1c41680ad0be61f9c16d85d10cae03ac0a48155069e0f9c506886d108e08341398031023a1c2439d8217025903ae0758ddd06ea064c36d40eb8ac6176203bc1eb00fe00042f985dd0c4a075c2e8815f0b0605840a5851f0fa6053403b912b108e0b1c01380eb002501de2e881d122fe17cc31286570a920ba414d8329021a0cec04681850299000604d807f03d6075c0f481330006149c0af81610296147c2e885f30cae1f4c55f814d0346152453c832900ee0744000833b22fe08d409241a38f922afc3e985d114f226dc423409b83ae0c5c3e985d1029a07ac03f85f30c4a15ec0eb82db0a8a195c2b5841f0a92026c0d190d10a5e2f320d1c591175e21542f541a18cca19ac5d741938df621d43c541218b3616d203fc6570be6077c0d1876321ea07a40eb81eb095216042c287d30ba205340c9858709564cbc8d4807f0a920d9c1b286230c2e0b6442888470466068409092ab13f1068e3e985d102ef16042c384a909564cbc0bb81a1979a2fcc22c8baf0ea6431c84190c509d605247c3417783d2075c0f58581029a064c157817716a62c3c5e481a11756155c20e90c721123edc22a815d029239f47c6898100de11fa0d0d2a7221505de0f5814d02ee17ec2c88665166a1aa42f6838707163d9c12c89af1565064e06c886110662cd44344185900e076443380270f1641ac219818482ef2c3c57a8a4f15d105d60ba8940806326d44578095164217cc01882e282eb2134569413d8cbe1852018c01d006221e412f41338b0615ec001412d933e27f41c589aa8213023c4ae841d1281041635c893c81d7093c2b440e19892238c10e890681bf262c4bd821713e1037605d8cfa81530ce415f40a7846a004a050c05b082a1484130409b97e62c3c6388ac880ef261449792a3123901ce20f89e50ae1014e08e88c68093026c15440419cca094482b402790863992011c02700462dba013c0270bbe235a013c8d7163217544d88b708047176c46b40138002051c71c8013203210d4020901e8027009c791803b00e601240098023203640641f28065010e348c69282951046029c7668737032a1b3c7cc8077123e040407186b1201a08443858fbf00a61e7a039c0730002051c3874073a03a000403980e503c901ce011901b0026406441187370d9e00040138f23123e0792024c01300024064011901b004e3c8c024901d028e38e4387803b01ca04b2024c0130002008c80d9019004e3c8c0a38e390296407c14f84351d9a208c0778733202e1adc26386ff0a2d004e80c8041203e13a4810801321e24072009c0130046406c234901708d608fc766404182960002009c0010296406480f84e92042004c0208ecc8027009c80c901f09d2408427384ed002638e421a8f230076008c80d83e500ca021c0ca8f99020243c480e80e500e61b148da86af1796164c17d86328027051c000c0271e463d8407f80232036406424080eb00024074050901708da3b340098e391afa0424810810b009213bc0824049808e1d7c399873722261b3c054870c8027009c79180ff0046406c2408049054e08ec0af818b1f32407c0d7842d09de1d0c00986e681433d84000901d203203ac0508ecd01ba38e4221810b204206dc07080df13424032085c58114fd038606e8e3902be407c27780271e4603fc011901b0902021c07040dd8046406c06e829d203d037606e80271e4603fc011901b0902021c075843f0b0e29fc0859021036e03860708c9081433d84000901d1a46) (q (ReplayFast.packedGroup 6 0x20c04283610f9d02ce059805d81aa017413a827701ae1e1a0e1cfbd1f3a17047db405d84ce1dbc32a805d0e15070604180850fba212c0decc11013504461a58f9e81ab03540de811106d2020404380851db207040e18ef915ce07e20e1c087022202040de81c31e1207042b082711e0d070e0de8081010e04440e0836906423be40e18ea90ac23c1c13184f51dfd03560e081bd02220da40438081010a3b6406b80d505cd04462b081c1037a09cc0888267010202141908ed5010a020413381c31d4a3b741ac84f504c504460de82670102021462381c10caa09fc1da81110ce6205a13fc081037a021476f85611dba07041388ed484e707048be8273180602cc2b081c1037a020c0408eb31d6a09c47574273838237c2138c6a504c6212c2a3883683831a2460f81c1037a06641b442638fb220941c587c0837b06f43b786550bea1c2a130c84f0f7d06f60cf81bd183d097e7688f0f0b823c12059cdf10166457a0dec08701020214344876f04be311c0de8c5a84bf474c3b742418f7e1e9c88587ce8427084c120825b8a5200320dec0b30379090610982411562217a120c00110a5084e1208213049b20c404180870a7612f440f4213849a003429288010a561fa4109880e849b00342928083010e2a8486e87fc8483209c40984bd0106021c29d41378b8204da11dc3ab075908e6344836a846717143f88374846317d417686cc845f4afc1564211919a08b2106cc7f19021a72103c4e5009e18220f9c1fd07dd074e7688df504a23b9a0e2cb9f100e0a920d5c241055904e62d881c481ef086c0f9400d869a0032069c2ad009a0902053c3e903560e8a048c207014d00362ed81390aee44dc0f580d303a6024407b800c812325ec4ab820d12d500362ed82290bbe034c0ba81eb027244dc04888f101c2085c0068505139902462ed85df01a607ac09c8091226e386c0ba8a4b14c210742828ffa81a744dc2bb80910272177c4d88151207628c411a91a101a626ca106c5e512ed074e5258a6f14c21794536419b87021d2a0c2c38107ba0a2c1b6417785be1c5421d8435205504e62ed80910aee44dc09c91a114d61a7c4ba413983d617f432d8577027225b44bf88f312b2153c0c28008827315dc89b813914d6086c6a18a708273024409c821b1c3504e60f58577179e2e745f2854f0272158484b4139973a2f3c28285df02e904ce0998624817f354c53a4091833602442bb80bf0bb6253407d8b768123024405f8577023a177c0ee82131155045e46d811d1701027e04f88c8812302fc08b8577027202445af41398aee02fc08e81dd117902fe0bb85fd0c8a15dc89b81d30272066c5b18945046a004c1038383017d066e08b80908273045c04881390316074c0bb85fd0c8a15dc89b819b12a608d4009856503921f6c1238807040e0db400f838105d61ca44e38a6504b62e120cdc1390316074c0bb85fd0c8a15dc89b80bf002608d40cd85fb129d066e0e981eb0572008a05fc0bf0aca07243ed8247100e081c1b6801f07021ca40cd85fb20ea09c41ca89988337098c1fc8395140904e60e985fd022e190c2bb9137041a077410880bf0aca07241238807040e007c0cd83810e52137c43f88b10bf604e2108c1dd03a605dc08b8013046a0244438420d83ba074c0bb85fd022e190c2bb9137116a21f426f82350d36004c103c1c9100e0f72006c5fd0c7e15dc89b8235002607243ed8249048e201c061801f001a066c1ee87b5133a03d4722872909e1074e0f5811d03a6177c22e82070a16077445c420782ee081c0ee85db1175081e2bb9137040e07744394207846a086c00987db1fcd074e2ef8177096a074c2ed839d02e9074e08e8177096a176c0e981dd073a231a0e9c3fb100905de08b81770123176c2fe86430bbe13845d991370122051c3d141778bb644dc0bb8a3d0bbe289c2bb89b1147d05de2ed85df226e05dc22e890303a6292a0bbc5db0bbe15dc89b8177121228bc53581d38436074a0bbc2130a0605da0fac901207629020f9c217139907b67a58e5e83cb093471541d387fa16a20e2c5f5045107066d9822e836b163440441af869207420d3c3c324be0b6c1078b31054901261c2804883471f6c43140fd8c8203f2085c0f9021504460e2811080cf1274033403d807a06d20d0c4490d1d064e0b187de81fb18e407e411b84a2046a0c2c3870d5505460c9845d0e3606140a888ff0ce624e42b984fd2275064e0c289df11fe05460a88921128624dc6a4845c82a306140a8852908ba24e40a884fd0e3615ca0a8c1eb030a054449e834d0bb605d42c6845d128644dc47f86690e361aac2d2838700120d020c2c94122aa250a0bfcb5716a6293c59b4177946a05d42ed9155146505d65a5831916922d1c5998b350baa2d120b5c2ed04860a242ff8790827b298c5ed838d15f503ae3e985db0ba2299c4b8808f0cda0bdc11a80eb070e0c92075c5dd0bb617443e98a67011e25c411a80d301d62d041768d1d0c9e07740b0815502ba232c09e811d00460534111882909c105362d98a83048504f67958df91e4210ec1298f250b663c5a092c8290ced0436662802281ef08d406940eb8fb6159414440d38012072400940ad86fa0ba4069409f823a008a04dc09b013e177c55e409f8136175c8ad8ab88137026c55e809f0d01026e2ed809a813f) (ReplayFast.packedGroup 6 0x376c0a18c8f114e13a46dd414382863622079c185087a061c079874124a63444614891f033a05540a48c6a833b195c32c8d7f1a9e33ea0c3ccc30292363a0c2cbfd026b052460940f38ade11f432b8659094a10a421e84371a0903b60aa8c12819b03b40668c0504a233ba066c253019903b600a8c0f19ee093c68f409d802a195c34a869103fa0272072c0f90b5503760dc848702a20a1a04ec64b0451005630c80e50cae19542f086390c6a173c0728657002a188c163809d01e60a4c179826f068e037204ec657013a03940a68659184630742158d04813b188c07286570caa196400a8229013a104405d81ce813b0274072814d0cae196409a409d81da03940a686550cb210cc21e8f3f1b7e02740ef852c829f1bfc12541478dba1d82072c0e5033a0b24163814f0c6a18f498e40e587b6051c0728c12828f051c2278153195636046c684ef010903960ee83d307b610a434986570c7a1a5432c869101ca33ec6b88229100606143c08c4b04f6061c10686df031a3352072c1eb07a60f6c21486930c6a18f434a86550cb21a440d48d8d0f26112c0ab814b1afe36046c4820d19560cfc1f0847b01ca03fc0fc8a07002616dc40341a98cae195432c83b113c2086c36e8ba0833b0054895417584360ec20b1c655011a00a20a8c737038d037632b8655045203720a7c0150caa0d3c32b822919f602ee37f80ba812316dc048414d829a176c0ba80fb02a1053637f80770c3504960db84f50389041e2ed8b5c81d7039c0e040c5a1d62f9a04cc503011d021e5328087092a3b82040c163029d01de2ee85db0fa6000403b8be116ae2ebc2828ec480ef00042ed87d30bba1744047807717322d0437c8bdc80ef176c3e985dd0ba201dc18187bb057101de3e985db0339010e68e8043010201dc11d87c480ef17dc176807711121892040c5f705da01dc31280430fc200c41c080c50db2313c00f9181045d01de02185dd0fc200c41768381000217dc08382230f6e01dc06282790db101de2ee80010e05010e2ee85db01d6010c03b88e701d608940838223006200041c08d1d0bee195c34e8081001205840aa80988103020401885f70cae0e0434e807711ce03ac2d68107044617442ed80011a3a082c092854281d701dc4738107093600c42ed85d1000203ac1c085f70cae090c2da864d0c8e1a740d485430dfe138404784fd00c605c452e89670dea2f22083c0310b6603bc121407780ee16cc1218617006217442fb8479029901de2ee822b0bee0bb404082d100620e0468e80010cae088c03b816302b217fc1218107044a1a7404cc4cd0a8501de04c861700ed08ae04c85d10c2e00c42ee89fb029a07840bfc3330bfe090a04cc5dd0bb60004075845d1c4605fa040c2ed070217dc14482a90ba200c4398872508f1010e17685f7160e026402180812379045e4ac8ba5022e40ec5ce41178bb6045c5ce87d3011d045e115808e817f045c05f424182ce1b8211cc21d019506f649181bd15ae093456c85dd047209020dec21b1a862b6a037c24100de177c567406f80022b5c491824d04ae277c56c8a15046a086c336827b0b1a1f540598adf00de09548968841056e0e6c30181bc84af000456b89a3049a2b644068922849b1754120c6ff15b908e62ed8c68846f0c3c31884ca82431024090422b99a62562033c50b0991017602e8066807b017401e41f180ba07c2109c05d0455072e02e81ca83f3017411b41cd80ba099200bc05d002d071e02e86e4838b017493541c180ba46120dec05d240102160428d8c817b02f46ff419d92ba2ebc5d5819d175621547b485d1011d067e3ed81c4833b40ec5d041978a4a0032088c54b0aae2922074c5ff01a503565df80fb12cd02e61e58af4815f1ab45e680af0bbe2ce2057c0b9179a02bc34040b98baa2f1c2ed89b1178102ce11a821b04ad02be0578bcd0a122e42057c969015e297c0598bc1172217540cb8bc681672e442828001177102be4ef8bb90a0a2e42043ca6501720a047e84085914e31fa041cbcf12d608d4530402b9ad200aa040c7310e4a174423c4039874a31041bd80391e01017637f8aaf00ba09342ea8087010a20ac440876a80bb093410981df01aa011413080af00ba02041a58083010e02147d490431c4241b41c581f8810302bc02e80d5010e02043cb80b30696065477740b38106021c04283691f464ae43bb82171f2902be02e8083010e020411c83b5015e02cc3e787a7071a3ebc77c819d033e021c042917f0f8e2aac3e540b3815e020c05980af0106021460840af81061efc3f187710f51017602e8545015e213c12040af80ba151406a8261038204440418085037a044406a80af01d2017424981c714f603243bf41c78eee07344ec411181aa02bc074805d09261f3c08881c7039b0e1c88b8e42838f020c042835e82231f3c3f1808301670b343de40af83f2020c04280af06c21efa057c05d038e020c04280af01660ed43d3838d1f4102ce0418085022102be2a28083010a273c1c586650cd2199c7d083b5039a0ee41698f9f1f2e0cb40578f5080bb07e404280b300ba213c3df8263076a1e9c1c6904884c70d2c82241c18f361e5c3d289cf0cce1e7202ec05d0baa20aa02ec0b300ba020404281c104c620940ca835909d2107476d852b0ff1098e04180850a9e1f0460887d883f3))) (q (ReplayFast.packedGroup 6 0x5434e40918626354c070402b8702079c0ea83a9005501fe638827d137901d606a85db01ce01d4577807501ce249c03f807501ce0242046c1e1029901fe06a85db01aa0234405807f155a03ec48a407f816e497c4b080d5011a01fc04e820f042e02bc4eb40b781aa01fc046809d24be083c37480af848606940cd409d801a057c0d7408d80ea023457880b7029a03544ef834b15da2b8405785610a9e027205bc5df01a902362ea80d480eb02bc6c380d500ea033403a80b701a901d606a85db01ba2ec40578e0900ea442c057407580ea023406a40ed8716069a03ac07513be035203ac0ed01e6045406a80750a0a101c3bc8b66822b0354086c5df029903ce2ed80d481db03542ed8bb081ab1bfc06a40e783ba01fa06ac07701a903760ef807e810b0fdc1fe8423029901fe057807f00021bfc06e8bbf13be02346c3808481bb01fc04286ff01f6259c4ef89051b0e02ba042c6ff00fe021457a89df143200045778663124d02e61ff814c813300542a4407f813201fc2ed80b901ba295c0578679221503762ed8bb1080e2d9c03a8637015d02e603f80b9019b19cc203834b0bbe17f40a684fd01f613244a340b980fe02640578d87016f24142ea8f0314b10266042889f15da02640de811d18722b8204cc08500fe176c5778407124e02463318a1880ff021403f86ff15e901fe03f86ff176d01fe03b86ff010a2efc5e480b905b6024455986e3118a02141e283870b1e01fc12c85ed155602bc7b386a502de15d40b3846b031d024637f80af01922e3a03fc37d08ce0dd417a816700fe0c32042c0850dfe0262042c0cd032e177c0a68091001a13f41a480dd015e15842ea808516b2360c5b4809d883a4222042c00d09fa065c2ef814d010a033404e80dc810b024440580b701ce4a6408e808481cf176c55640dd9182008c2ed82cb176103364ef80908133026404880cd02d22aca066c0990fc2024204cc09102da2acc4ee8d3312cd024637f80990122035204cc6ff0122010c4ee8a5d0d3e259a048c00d0a52176c04c8091016e2e2c66788c2816f065c2ed8b668123065c1a680b7147217545b481b513760e040488946816f02642ef814d001a13f404ec3ff192a201445b4099832e23040868a54811b176c52b40858bb6230a03ac5db1715017e20880b520b1005605b8014807f10dc0a6401580be01d401f80150d22189424b81fa80eb12ac2b0803e80bf017c0a68085087601d2042c14d0cae195432c8e8118321bfc396405f810a309c01f86590caa30740a68e81183210ac02f8c22810b053432b86550cb201d4340872c80eb053432b8659082201d401f86550132017e2be852c807f195c32c80cd007e053402f841100eb1fb421d84351b4d017e0b08074807f0234225808d0956033400a86570caa1964073803f028e02142eb8441076206a4076805f1ac6357c6b28d77080213a43528b6280bf017c0718251013a34b46958d27056a037204ec0151a02027408a8d0319fe037468340ed802a35cc68a82511a7a340404e40858c2e023201fc08d0c2e37846df848701ce367c0dc80151ade0ad406680e30852017c0468de30bae07c404285c1007e34e40e58d01013a050a073c08d094e12ac256842900ea033402f801501ce185c2eb80ed1bc235bc6df8de30916038c15b80f3197e13d40db81510ebd03ce196816281db196432b8655028e1c740d484010046497c07685070eda0ebc1d4834e81db195432c811722b62d82073c08d00ea033404284ab002a195432c8441076206a46b182511a0647846954085888236ba03ac075029636346c78141010a13a46c040759b1e32ac066808d0caa196407380ed09fa2c540b284290686312c14686c523b60f3c03a8cd481db023406680e70caa19646c6844b0a59039e32b8659095610440a68d7f085e3602066cc2b026a2ff40668c2709d6229c0768bf8819b30ac09a8bfd036e02340668429087e307460c84f5090e1d7c39991130e1a056c5fc40cd8caa19642c3852c811b02340798015019a10a40738d6b024632ec6618cbf08fa111465a8cb11a221b1436791b50d7606b425285470a9e02ba091c14b01e605246c640e7811a03cc07340cd811a03cc06680e797fa052c61340cd829a048c0a58cbb086632d204ccda71b5a10cc60c408d811a083c04c86ff16e9026600a86910c4a195c046822904f60d5432a86590132376c6158d731b8234f412882c30dfe16ec0ce8f2712a1026603081b709ea00546dd8d65183a34b4073847d056609440e0408d81e6005434886250cae1a5432a8185011a03342e58d01054a02ec68a84f51a0d023609786550cb202340ce86ff013225420cec6570caa1bfc4bc408d802a1a4431285f90cae195432c860f0bae18442e5814d011a1e244bc894b12f61e64765896b03c621da046c6550cb202344a88da31301023631a863d0cb202341a283872272254c6d18982830b005434886250cae19640c285d70b9605340668957128a368c4ad41858caa06140c3c6ff12b9061600a86550cae178403080f30d221a540668d01054a050c2228185180a343c68a8cf719e6341c6818d6b036e11f4158922f0359061632b80f6828700543f540f389fa03cc32c86930b1219541d88657028e08f4453801081cf005407340f3802a050c07980e79ad6039c60741439976) (q (ReplayFast.packedGroup 6 0x352002c1bf0056010c07c81ef013a01dc1c285f5000a035616780ad00d20124057c19510b100160df804301f200ac0f78077070a355c002865305de03641dd8477062a03b40a6814f0822413483b908120fe189c72c82b70296055c0718f711e6603fc092409d805602740e881bf008603e40f783850bea1e3c0d280d4813b06fc015804301f207bc60185bd00d1010e0158043006606fc031c5f5065100ce34480328087010c07884ab0952039405582a300d20a9a021c001018a074409a8043095612a4257858701ca053431383f715060a8c1078cad0389010e2fa802b037e074419480338bea0df404c80af026500ae00c804303b2053c0628da1038900660ec81dd003207ac3f085610052010c1c082ed077e17d413d802b013a03a41a382311cc641542f085b702363234009402b868e364200cc1eb00ea07641c082ed008617d401580190c4a0b5c3c285e10c1e018c079809d250600cc8de8acb02c1018e3c2838101d20534014843909ae048a00cc0f905da010c0ec83810bea0774015816301e603a40e681c509c60e9c344849b00ea347425886d909221784136806302460064321864d0d0d048e26d8bb307a21e8a00cc01907ea048a031c4fd00c5058e3159173096105862ff855880c705c4031402b801207640b0815503ce00ac0ee80430ff62e7c2f0816304862a0c8c084e1003e190c32682690b9d058e0ff826911ce1edc8dc402b83aa00240ee81d9029a0e0468e82ed008617d41a880f30ff609b40748b9f0bc2079c0158d1b02c216dc30788e714fe00a40b187f5100605940c18b430031058e17683bf04862a0c0bb81630e4206243a441d9838a077417683810bea076447384ad0db209642eb8043018a211404785fb047507660f385f505da17e402180c50702077436c8259108907360e2802900ea14bc148402180ee071406283bf0052163c0108d9d029900860e28077018a03b41be86f30b1e01d40e690eb003e008420684b30a4507360e2837d00ea00a40e6824d028e34dc88583c504b20a541c38eb90465073603a852f038903b60ee81cd016203b41288273051a0a3c15d815081db0e142fa81d9049a03b414941d983ba07640f0826b049d07866c3822b019209520e6c1dd038a01dc062858f0bea07840e6423ba076099a0f8c21b04cd078603a80290a5d07361c281c5049a051c0768293060201d4014829f1a6e090429c41c583c2071406241cb871609aa0e2c1c50502072c13e81f1254608ec36981c5050209d40e5827b03e209dc13c82af078a0ae42ba83cb072203ec0e641cb838a0a0412e92ab039509f603a827f05a2071414081f104fa0974141804504760e2c92f8b3b078509f613e81f10536071414089f302ce0ab41c3838b1bd208ea156c1c5078a0a0213ec1f104f207141408f6304f90a0e0e2828105060ab40c842d185a2097400082d584720312168c1c5050207c41688d8704f90b46168823b06020df40f885e304e90b460e28281254607c2166c6ff1b350b2e37f8b72818b1bfc06242c98dfe0d8a161c6ff0ecd0b0637f8afc857f1bfc41042bd8dfe0c12044c6ff011101ce37f8072825b1bfc09642b58dfe2072084c6ff021106c637f81b0811f1bfc04742b18dfe21aa095c6ff02550abe37f87fe855b1bfc41c40298dfe00a2154c6ff0e690a9637f833c83b31bfc0ec413b8dfe04ea14fc6ff10a90a7637f8af685371bfc69042998dfe3cb214bc6ff0a290a5637f8a5085271bfc55342918dfe2e62147c6ff15150a3637f8afe85171bfc43d42898dfe232a143c6ff11090a0e37f88dc85031bfc587427f8dfe2e0a13ec6ff14ed09e637f8bdc84ef1bfc42e42758dfe2eaa139c6ff144509c637f8a4284df1bfc4b842678dfe2612132c6ff1389098e37f89e684c31bfc4d5425d8dfe27e212bc6ff13f9095637f8a6684a31bfc589424f8dfe2b32126c6ff175d092e37f8be0847b1bfc5c3423b8dfe2b22117c6ff133d08ae37f8a0e844b1bfc54e42238dfe2652106c6ff1149080e37f889a83fb1bfc48e41fb8dfe23820fcc6ff13a107c637f8bf283cb1bfc49741e38dfe22fa0e7c6ff1129071e37f8950838b1bfc03a81eb17ba07140e38ac917e60d4c53b8347001227a45d541c78dfe073c37f81c7038a2fcc33480750a961a9c2fc8af30ae9071e37f8a770fc2071637f89f903c2031410e81c70389078637f80010bba2f740a686ff17e60c0c5d541c78dfe071c0e7c1eb17b9072e37f8980838f1bfc4fc856d008a23740e38c4104b2260410b8f5a838f1bfc53b89810dfe1a7c4fc41c5a4be2b220e0c6ff00021004062408184ba02020dcc8bb023a2d720dbc025174506be38f811d0d7906b60df855b0941031603a8ba1097a1984062419185e206420d4c3030299067605b822c8337127c0a6408b896e022a0c7c3fb029906161fd872e82df41fc83c85311f4905b61fe814c82d33fbc1418efa82cb11046d44007800e11440a6416382ee15443e688190dfa10b40f2415b8d2e1eb2091c4bf0b3e048a0a8c15115ca03ec492410d87fa04320a8c5db028f1bfc5744015802a0c2a054c0150151050e00a91288283005415f4135802a106a097c0150d69048e00a8cde822b005438540f3802a2db2073c0150be1037600a8bf681ab00543a740cd802a0fb205bc015040502be00a90f4813b) (ReplayFast.packedGroup 6 0x13fc161807f049505c6126807f03f100860b38021028601ce0ba82248043003c0218167026e01cc0bb8f4103f60084144400f82ce003c0b8800502eb093c0c1809a82e3010c00285f505f205c41c2830d034e0ac403b811a82e3003c0b88042801f001411e829d001d059e0218167047a0614132800502e9061600080c5026e43ba0b3c001018a059c886826700864a8c0b3c001018a04dc0c28001028603140e2858f02ce169a0c2c1371e8216a4101821d000a01ca021c185051e01dc062804324bd06160de8137000a054425a818500021064146418584c243bc0624137826e06140de4137826e050c0c28225047a0e2c0c8818904c906460e5823c831327640e34185880201dc06241838c6e0a4a0b4c031017504de0b481830312061409d813703c618dc0fd41898382060a0c2c28904c60b2c23182370dda03120c1c16904ca05de95581c682d300140b4823d02eb4a8c1124169800a05a40b8814d18720a4a0b8d2990bea05c20b4c0050bea05a494c8171824a04741c582a5034d05a60a6809b000203141898167843607f209dc2570c6e07e209bc11d032104ce6a98294824f42247d38531210503b608b85570d7d00ce0938f32804318dc0f1400580ea001401083010066119a010c13302ce0714076802102762a94873402180ee03140e2858f06fa1a24287813700420542099c1c5000a01dc062837d026504ee0d8813b1b0e04920b2cc21011d058e132869f038d0496092823c82c341a406d906a812b02540e7402f805e0c1c10081ff0ea2060a0abc54d11e2037c7b180e0829f024c72d414d840604741124147a1d607120a1c1df008b03b40224137897a116429a85b90a8e0952076c689026a01d40768077018a0dfc0e28005026711642c78e8481db059c07681c508b2302c39e829081db01d40e280ed047a12dc07f90ea812b0254111412b9c223ddc0658f72824f37ec06d8f34824b04740fd4123857e0a2a08fc265042e071a08dc21b018903fe14c824b0a8e093207ac6d501961542079c42b029903a6218814c81b710bc0a640d588660532065c435029902ce21d814c815310b40a64093887a053203dc41d029901be282814c80db142c0a6406780ce072202ec40300b9019e16980a8807b038c01e405f8002093c2e882c10552047c15e4037a2d2113407a804b02be003401b82e506221b0a01bd16901aa00dc2ea8623089a16f407a801f02be003412385ff029a176c036805f00ce01bc03d815d066101ee0a685db0a02036c0de406f801a107403d83570a0206f416e806e80f710747da8c491fad01be4c380b3137d019e0a68067083a01bc28088eb016a01ea037c0b52169019e4ba88f3129a0ffc280809280bf035401b85d50bb6017c06585db00ce140c4ab40678bb623ac4808f891295017e2ed80d5006e175430b862322d211342de815f00ce003402f806f01fe036e4e08b7704320b743f78fd480bf176c06a80370baa188c8b4844d0b7a03d400f815f001a091c2ff814d01b603a40918235023603cc02f4123830a31247f940e987f640ba06dc5db01aa00dc2ea8623089a16f407a801f02be003412380e9023627340a69169149608d406d82dd0a9a0fec7e0411b94d627ac5f28b03071a2762074c5d5089a05341ff8d97022d019e07a801f048e11340a680e900ce045c07f850b172620344e540ff96ba20344dc4067889a05344a2895700ce2552074c44d0bfe05342de916901d223b44a2895701e70ffc04940e98b7a045c07b8ffb201217047e240e7822e23b40da895681b305444af838d1205017e4c8866313d500de06a85db0baa185c311844d01ea16f42ff817f003e006c025815b063e02640af820722d200dc1da805e806f053401b87af0e56155410f405f8bfe017c0ae87aa80bf02d402f90a31fda409484e81371ded0356339834b02be17f200bd113002d034e06280bb1861032e47989091f1225d2057c1c5018a02ec6a140ad85f20bdc115409d84de095434f826280f705a482d40638bae17442ea80c5038a36840b680c48087086c0f2403380ee03140e282591be5003e1e281bc800b001400791af05b60e1c019802b07860944146928b028d00ce1be85f50002039c28780c500ea032c166821b038e0afc383400f800a06fc015896e800b003c01583b5000a0cac019800f00ee00ac2fa80630b0e055425580c50c2e17840e285c90ed2010a031c1bf065100ce019802b001e06fc30383b88067003c0df802b00c600140ae800f005617d403a8385037e1f443c790f124b606542ac8114801f00cc007802980ee03140e280ed00f600a404e407b818a010e0a78da0801f0df46ab8033005617d4007400580ee010c062802b037e00141dc8c030c0e01a41078d4303890016021802b0bea0df46ab8005001f181c35981ad041e071403b8d43018900161be85f5000a0b3c0568069009201dc0574005808600140ed807700f60714076800f01a601d401483f281a703142a2809d0dae053204ec5d7011e434411d400f801e049a03dc1bf008600ac1be8077018a057c076809d00f6175c04780d3018e06543ca88591a02004c06881750ad1031e2fa80c681a701dc1be86890bea050c08a80d2813b053c2088b1520f9001602181bf005603e40f783851aae0274002815f01aa194c09580ed1629035603b83850bea)))) (q (q (ReplayFast.packedGroup 6 0x8e00085db17aa008c8618972801b00c44a98001001a00c452285db0cc62df2018c009037a361c000800d0bb600c451e400d80020034019895313be177c0d480228067000401989df004500ce006801700de15cc00085db0a9e03ec5be400d801a00ca01dc0e90f9900ce0838000806300240de8d8703e9003607d8944801300041a68001006600c412d800d09fa00ec00480511d9e008a004c03b0002176c00080330bbe07740278063006600c44a68953129600240da88ea809f000400684fd009d00ee00080330062177c0ee800d09fa21cc4a28c95017201dc4ab40338002176c000803b0bbe018c0ee800d09fa00c4019805700a601641fb84171fc2088478c805500f6233c64a8b7680b3000401985df001a057c02540538002096c01888f101ee1c7c61c8031035d00ce00080310bbe07741148803183605fc3c0803300aa014c004883c807700042ef806303ba00c41df805900b608a44018c1b070205fc17687811e66396438b904d007601c4009405b8002086c2ef8059006210447ef4059821a000202bc06302d5014e0f5803100a6008a02ac031037101460f581dd006219ba027d123199e02e443b4037806e0002025cfe11fbe036c71440478cca199c08b40458172133a021c411016a41ea004c173001100c60cb8000802b00540b740299c22396c01384ef022d006e72b9071019641aa00cc2a10001005637880db024d003e00085df00021a6c34b84070036176c00a85fd0c86003c00c841509b62ecc3fa81a10f45005600080750a7a158420385d50d2e12142ed80310036150434d868d001a1a0c022800f0032005420a8323019a068417e820b06de08fc0a480c705b600a4021806f02f640e40678b250d8d011600085410a7a0034269815d0d86001a018c0010a7a101c03a8001001a17542ed8031008a00bc530839922162f52022c0ed17b6442c531403182a22be450d861f15f5006e00d8001006201d429e8561001a101c2ea85db045200a40ab803980023ff480380cb01d238d401b90048053152c0144031800201d429e8561080e1a5c2ea85db090a020c11488f107323f1a00dc0010b42003420380750a7a055c0b685a8803313742708719001e006c00c40219aa6241a00ec90912fe361c495401b80ee01e434d86970c4606aa00cc4e102a6001a00bc5df0001003e00085df0c92005c270804b001d005e00085d50002016c324805502b6013c00d801d0a7a150403a840f09b60b6c00b85fd0d2e1a6c15582c50d1a003409786190ac2101c0a486b3035a0e5c00c80210072152c01880438796054201cc561007229246ca870480730004006817b0aae04f40e1825f031a3c52010c02117b629a45cd861f17a900862b08029004200c60378f151f76063478640218042045a014c0ed0a8e00860178ba28033000400683cb02a2221c450861f1145005e00086730d061e8a007c05900ae0144003862302b50016437821b1141000603a8005000203fc00782910aea17740cd400f897a001400080ff028d001602280750052155c25e86670032001401081430062003c0628e4f0d4614d429b838d072204b4164831309f6040400b4029800a00840a180c503f20d741494021808a001406280210176010a010c075018a01140108557006212f429b8667001e13ec08190db00720e441c6801780c208748d085a9061a011c1f182fb002e04c2010c031000a03140fc80891b16061a002c03900320014022803100ea00840144045818a03ec1334039878a00c600c81e5003200c40028045051d00c6062801904720982014c24d07160a4a007c039001e00a401840458236497a01cc1df001d00c606282390032003c0a18261045e07e412b80c903be098a007c00f00320014018820d04a20a3c00c81510d8201d2018c031018a4a8c0f8925e8063003c00c8005049e0a4c03a8021949e0712007c0310032031401c82d504c20e3c1c88019050e098403281190086085400783cb04360194010847508e21204102402180ca11ec075400f801e0214010826300ba15d2021c00f03f216a403a80850e7a098c23485cc807307ec12b80390032094408982dd04cd00c600c8031078a094201cc257043a0312018c0310032010c01c8150808727640c380399c9e01d2018c019078a0982015ce6120fa036c84340198056003c00c80ae80571744015402f82da365a015c02b00ea003c02185dd0002158407f85f3005e0484018808f08ca028c01c8045068e022403d9088805f010c03a820f005e497c02f40459076071201cc1c50ac203fc039883a805f010c01880a5038a00042b080ff0bba023c01c802f0fb6089c026804500e63c140e9810880e7022404a84bd19b501162b080ff0c32097c2978088805f0dec0174043811e003c00c80d28043098c2a781f8801f010c03980450042003c1a380ad005605a41864073801e00840398347001e00ac03f81331872058c138407f8086003c015809c80e7003c0158021056a0d1c0d8869f024500860218021001e00ac0398217023e04ec131407380e6003c0158021062601fc15a81250d3e27b41bd81b105ea0fc40e2867502c901ce021804524be01ca03fd25f0299010e0f5800e8043003c0f5818704ce09bc1d88ec2801f010c0b38021001e04dc17c925f02e208f403f826482e3497c17c81712246) (q (ReplayFast.packedGroup 6 0x461228d01009203aa005c001001633ac0fb40018002052c001400180c6000c02e801f0022007403b8015009e00040098021003602d47ef88f101c2034c70280e6803702c404780ff0035008603b80590005004e03b81d104f617d40d98411016a39640e8818b0e2604547754001802a0074008801f00ee008400981d10316000c11487f504f606cc00080b51cb23dc4012878d0e263baa012ce59209a0acc07182e10e4602343db85991dca021400d907720f2120410940158022007c03b81d10006009411487f501be00040468075000601dc0008ee50216066400a402580ee000c02c801d003e01dc01089b70c460232010c249048e1edc3a6808c803f057c00140118006014c03b801d004a009c6a98021001a00445378011003e18dc5254021800613f400680450041009e0128063003a000c27e80270052003408e887310ee02e489140298026000c27e8029001a00ac08e888d1116225c03d866709f100ae08e8890805308d408b809f017e153c88580a4804f00740758248804b0174001401f9aa6298200ec0510005006e0b08e568007005c00e8003003500763118026800700d400180270c46018c020801f005601ec03b8037045200a4208874d0166091c012801c8057000c013862300de190c031804100ee00dc114802915a2019c48188ed1f12255a00fc003004e188c037864300c60104843802b003e01dc01b822900ce016c7f0401fa11200fc00f40358b02009e03180770086005c06a803b00de190c001803500d2011c020801f01a6009c05a841120fa03a483b403b803600ec06840478086005c00180d5006a01a4020801f008e01dc07080d301ee0e3401f86aa806b02ac697916710f20134003803480d33f9c0748fe0807f155c03a4027801e159c26e854507ee442c47189090f86241a001c041002e018c01380370086000c084803b9c06021a001c0770076000c00d403b81560134003822c800700dc2fa86250006125c2ff81450545009e01380d5008600a403b86230bea185c037801b07ae190c254812908221d3404c8211011e26dc01d4027804e01040818b9f00ee005c03185f503e617fc305806901de00a2013c041004e068a015c5ff005201ac0784029815200aa00fc0170052042400f4029803e00a431180428053007c01f80e901aa380c83b401f803e009e057806e803f01dc00f804f17ca40ec5f7401f809e009c01480c3009e01dc00b806f0176091c3ed874d003e01f405487b4805300a41248041817601ba014c04f004f004c11a8027009e01dc00b806f0176294c537807b04360ccc7f04027804e005c30b80d50085009e02780130082009c2e090de8037006c0688037008600a4043c0e9007e41da014c8830037034403b806300de035432180bb0086185c30e80a9090a1edc00c85990e9a2ecc0098085001e1924876813f045a006c03a812b005226dc18e80cb009e0444844406780aa07444db8d0100ce068c043801b13120e344e940d180c6005c08480d10c2e010c84380d501e6220c83e4109802e188c02180d51c0641f4079908681a3005c08680d5008600ac30e806f0176042424287b700321664068800f021e02142058908821b005c03b8037008618942fa81391fce066c47841098c261f6c3da40d581aa053c84340d581d2035473040f195a2010a059c00f0e8d02a60548e5b016641da054c0a901963962049c10901e2024c0748e68821339ac85280cb215903c673680d5214d029604e811d014901ae04980e91cb5001e03b80f901e21d3400340238a8e155c011403b81fe006a016c02d00761542016c02d0f9a032c0354107831e0272081c063100d00260048424803b002400e400580120012080c00902ad036600480d8814300243e840018142000204bc009012d03fe004886481d7002430340df983e000206ec009043d036e004820881a700242a640cf801244aa066c009083d032600484ba818f2ef400040c5a21e0002060c34b000102ee3398000815f19c400040ad80122c12052c0091145028e0048928813b00240de409580122282047c009076902260048af8810b00241dd4083801224b203fc009160501e60048a1c80e7002449540718d0a0002037c5fd0001019600489a680c30024584405f8a3a000202ec52b00010166029841080af002427f815080ab00240a840438002177c00085db0002010c02b85251836057c04640438002176c0008fe500ae14a402188f100aa016402dc957043a23b202cc05709fa2cac849854f009d015600080091fca010c02c8e5f00ae14a447881ed01ee094c0099051058e0bcc060805501bd01660af805680873f9402b805920a2010c0af8e5e8087094c02140598002015c2ea82e902be000402b8525008607b40098245102a0232021c00100ae14940214057a10a42440658e5f0152220c83d40558a9e424a029c5250001013e03a80318002177c000805312a614944af803312e6151c2b0803111f201bc84b834b121e0bdc417804e8063002400085f500a6254c4af803312e624c401883c501ba101c432405392be00cc4b984b509fe01dc6b0897a806701dc4bd81df006501462948000809f176c4bd403390fa1fcc0008407121e257c03a861f0baa25fa018c075001e13f467640238002008c5cd85db17aa101c2ea897314d22f6c0bc807b0301) (ReplayFast.packedGroup 5 0x3403b8877023a002c048400f801201dc00789f100ca001c005898e801f00240018077042e002c009869f001d004e0058217001201dc3828078801f167444740038016000c027800900ee1f92001c0090cca007c00780770016000c354400f80ee004c007801f0012002c624898f24be0b74504916306fe0e1c18682f506e20964142401180ee0042009c0770012003c008c00b00f1003e00f80091c0201dc34f806480130004281800c800f007c700400381460e344834001802a003c00080090036001c05e84e48003005c0008003016200540078077013208a4031800b00ea15840808039004603b400a8063001603ac12480cf0022004c30b8019003e008407a804e8027002c01680d90125000e0ef801500c60004007809900ee002c059801303d2075c26182e5000619443a680c9048e1a6401586c90ad61c4430b82290052009400c80e11b0e034a015c00b012e03342b88378805300cc07d81b70065001e029800f0036081c27280071bfd00060058000803338dc7ff80cb201100060148063000215b40478053003201d400b803700aa045c19b8a5315520bfc0184029805201dc06e402980c6036c78180fe8003005c000806301b601dc01780dc8003023c00080170056131429e805f016600a42c080348053017c0144035802601d4272876908c200ec01e8019006900f685590af0a623ec201dc1bb02f900d614b874523b600d406590a91ef62d6c79d40359cde384c5ad8dfc8057015404d92a31735000600b802b006a0054007808f000201d401bc561004639bc85780cb215100d6047805f0b0202cc0bd402b811e014c00b80298032024a012c063004a00a400f8d8700fd00a6012801f0052361c03940298cc6009600f8025004f018c5354025803e018c07d8908803f01dc2fd801f0016242c07d8a6c8043389c2e08e2c803f361c00f86630bf6020a00fc5fb1b0e01dc05640018326000200ec0c50001006e0ac800080330574000401580e20002009c155000100460df808480170304000400580020014060821b111e0e3403188cf22a617ec46840098002014c00784490fad000e029800f09be13041cb4001800601440318077001603e4001805d001612c40008003003e002c31181d10012014c05d80d7002226dc12284b902810046001805d003e0024029800b0032012c24784770c46185c05a804f020a396483f904d20ee4204302803d00f6154c4aa400b8006017400f805300320232004c0770006014c02e80010176306c3fa8d17010202340a5800100061fd405d8d170102188c09c81d1045203f407c800b018e02dc0ce80110676028407280490011))) (q (ReplayFast.packedGroup 3 0x3e001800d000e0014004807700f208d42db800f00ba0e142fa807503be01840cf80890ac2152c81c400f80020e1404e85f500ea067c05381350112041c036855c801b01dc000800d000a02740048cc50129003600280090021001603b800b001a001c004800f0026077c44780050e09004e007800d0012077c46a400f801600240078665003e380403a8a610a961a9a007c00917aa00040048b7d001e13fc5d1400f800200245be80751b96022a006c001001a04740048077001e002c6a98a6e801f007c03b80091c02002c525881100e9001e004804f00ee001c0058906800f01dc00380a2800700040048003001e) (q (ReplayFast.packedGroup 2 0x1a007c00b004a001405c902d0016000c70089088003000451f400d80022dda004c0011299001e0018026800b0014001806301f601ca002c00300c601fa001c00b00ee000c0068385000a001c00485b700f208d400786890d16007406e819f1a51003e0008009000600140068077013a003c09a80570111) (ReplayFast.packedGroup 1 0x5c03b806300060014006800b0012198c00040058006002c0028be514ea198c027400580160014012800f1c02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38998 : (runProg 6 (evenMask 217) (s38998,get4 s38998 0) p38998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h54 h61 h64 h76 h80 h84 h90 h99 h102 h107 h109 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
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
  have u148 := (R Z3509 u208 208)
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
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4559 u109 109),Z7554,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5419,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1729 38),Z5966,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2840,(R Z6741 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4931,(R Z7747 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5512 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z6132 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6875,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5092 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5637 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6368,Z2244,Z2244⟩,⟨Z3447,(R Z7017 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z646,(R (R Z5188 u84 84) u117 117),Z646,Z646⟩,⟨(R u126 Z1541 126),(R Z5782 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2489 80),(R (R Z6542 u28 28) u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨(R (R Z4158 u84 84) u109 109),(R Z7265 u99 99),(R (R Z4158 u84 84) u109 109),(R (R Z4158 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4616 u107 107),(R Z7594 u28 28),(R u65 Z23 65)⟩,⟨Z887,(R Z5439 u117 117),Z887,Z887⟩,⟨Z1787,Z6008,Z1787,Z1787⟩,⟨(R u120 Z2920 120),(R Z6772 u99 99),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4985,Z7772,(R Z296 u102 102)⟩,⟨Z1121,(R (R Z5551 u107 107) u109 109),Z1121,Z1121⟩,⟨(R u38 Z2043 38),Z6182,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3229,Z6898,Z3229,Z3229⟩⟩,⟨⟨(R Z462 u12 12),(R Z5115 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1360,Z5670,Z1360,Z1360⟩,⟨Z2282,Z6408,Z2282,Z2282⟩,⟨Z3547,Z7096,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z689 80),(R Z5234 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1578,(R Z5805 u107 107),Z1578,Z1578⟩,⟨Z2560,Z6588,Z2560,Z2560⟩,⟨(R Z4239 u117 117),Z7334,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4665,(R Z7644 u28 28),(R u1 Z40 1)⟩,⟨Z956,(R Z5469 u117 117),Z956,Z956⟩,⟨(R u116 Z1856 116),Z6048,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2955 121),Z6814,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5029 u109 109),Z7814,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5576 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,(R Z6952 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5136 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1391,Z5691,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3691,Z7147,Z3691,Z3691⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5272,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R Z5827 u109 109) u127 127),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨Z2632,(R Z6642 u99 99),Z2632,Z2632⟩,⟨(R Z4387 u107 107),Z7493,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4716 u117 117),(R Z7714 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5488,Z1044,Z1044⟩,⟨(R (R Z1919 u102 102) u109 109),Z6086,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3021 57),(R Z6844 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5056 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R (R Z5617 u107 107) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2186,Z6272,Z2186,Z2186⟩,⟨Z3386,(R Z6982 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z5166 u84 84) u109 109),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5759 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6500,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨(R Z3903 u84 84),(R Z7217 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u80 Z798 80),Z5292,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1663 1),(R Z5852 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6690,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z4462,(R (R Z7524 u28 28) u99 99),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4582,Z7563,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5425,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5978,Z1746,Z1746⟩,⟨(R Z2849 u56 56),Z6747,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4956,(R (R Z7751 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5517 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z6144 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5097 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5642 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R Z6376 u99 99),Z2250,Z2250⟩,⟨Z3501,Z7026,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u109 109),(R Z5213 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1554,(R (R Z5789 u107 107) u109 109),Z1554,Z1554⟩,⟨(R Z2501 u128 128),(R Z6550 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z4168 u84 84),(R Z7273 u99 99),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4630 u109 109),Z7602,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5445 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨(R u57 Z2940 57),(R Z6796 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4996,(R Z7779 u99 99),(R u7 Z304 7)⟩,⟨Z1126,(R (R Z5558 u107 107) u127 127),Z1126,Z1126⟩,⟨(R u120 Z2064 120),Z6192,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6911,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5121 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1369,(R Z5675 u107 107),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z6416,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3611,Z7102,Z3611,Z3611⟩⟩,⟨⟨Z696,(R Z5243 u117 117),Z696,Z696⟩,⟨Z1582,(R (R Z5810 u107 107) u127 127),Z1582,Z1582⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6604 u99 99),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4319,(R Z7356 u28 28),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4670 u127 127),Z7657,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R Z5474 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 Z1860 116),Z6060,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2959 121),(R Z6829 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z325 71),Z5037,(R Z7823 u99 99),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5582 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6232,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z6956,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5150 u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1427,Z5696,Z1427,Z1427⟩,⟨Z2403,Z6460,Z2403,Z2403⟩,⟨Z3754,(R Z7154 u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5277 u107 107) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z5833 u109 109) u117 117),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u116 Z2643 116),Z6654,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z4405 u117 117),Z7501,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4732 u127 127),(R Z7733 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,(R Z5493 u127 127),Z1050,Z1050⟩,⟨(R u38 Z1925 38),Z6100,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3031 57),(R Z6849 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5061 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R Z5623 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2194,Z6280,Z2194,Z2194⟩,⟨Z3413,(R Z6992 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z603,(R (R (R Z5171 u84 84) u109 109) u127 127),Z603,Z603⟩,⟨Z1484,(R Z5763 u109 109),Z1484,Z1484⟩,⟨(R (R Z2452 u107 107) u127 127),Z6512,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4086 u107 107),Z7224,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5297 u127 127),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u1 Z1678 1),(R (R Z5859 u117 117) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2738,Z6708,Z2738,Z2738⟩,⟨(R Z4483 u109 109),(R Z7528 u28 28),(R Z4483 u109 109),(R Z4483 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4594 u107 107),(R Z7581 u99 99),(R u1 Z15 1)⟩,⟨(R u26 Z866 26),(R Z5430 u127 127),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1759 u102 102),Z5988,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2858 120),(R Z6754 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,Z4961,(R Z7759 u28 28),Z247⟩,⟨Z1108,Z5525,Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6152,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),Z6890,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5102 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z5649 u117 117) u127 127),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2259,Z6384,Z2259,Z2259⟩,⟨Z3517,(R Z7046 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5217,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1563,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1563,Z1563⟩,⟨(R u57 Z2518 57),(R Z6560 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7287,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4643 u109 109),(R Z7613 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5450 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z6028,Z1823,Z1823⟩,⟨(R u57 Z2947 57),Z6801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5017 u117 117),Z7795,(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),Z6202,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5126 u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,(R Z5680 u109 109),Z1375,Z1375⟩,⟨Z2310,Z6426,Z2310,Z2310⟩,⟨Z3645,Z7124,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),Z5252,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5817 u109 109),Z1591,Z1591⟩,⟨(R u116 Z2599 116),Z6618,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨(R Z4353 u117 117),Z7366,(R Z4353 u117 117),(R Z4353 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R Z7692 u28 28),(R u65 Z66 65)⟩,⟨Z976,(R Z5479 u107 107),Z976,Z976⟩,⟨(R Z1866 u99 99),Z6070,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u121 Z2963 121),Z6834,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5043 u117 117),(R Z7831 u99 99),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5590 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z6248,Z2164,Z2164⟩,⟨Z3372,Z6968,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z582 76),(R Z5155 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1447,(R Z5701 u127 127),Z1447,Z1447⟩,⟨Z2408,Z6472,Z2408,Z2408⟩,⟨Z3820,Z7176,Z3820,Z3820⟩⟩,⟨⟨(R u80 Z787 80),(R Z5283 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1638 80),(R Z5839 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6664,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨(R Z4420 u127 127),(R Z7512 u28 28),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4911 u84 84),(R Z7737 u28 28),(R Z162 u12 12)⟩,⟨Z1070,(R Z5499 u117 117),Z1070,Z1070⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),Z6108,(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z6856 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5066 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u120 Z1228 120),(R Z5627 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2200,Z6352,Z2200,Z2200⟩,⟨Z3425,(R Z6996 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z5176 u84 84),Z615,Z615⟩,⟨Z1495,Z5769,Z1495,Z1495⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6520,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨(R Z4124 u84 84),(R Z7249 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩,⟨⟨Z811,(R Z5302 u127 127),Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5868 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6726,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4498 u117 117),Z7541,(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4602 u107 107),(R (R Z7590 u28 28) u99 99),(R u65 Z19 65)⟩,⟨Z877,(R Z5435 u109 109),Z877,Z877⟩,⟨(R Z1763 u102 102),Z5998,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6759,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z287,(R Z4975 u117 117),(R Z7765 u28 28),Z287⟩,⟨Z1114,(R Z5531 u127 127),Z1114,Z1114⟩,⟨(R Z2024 u99 99),Z6170,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3208 126),(R Z6894 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z446 26),(R Z5110 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1353,Z5665,Z1353,Z1353⟩,⟨(R Z2267 u12 12),Z6398,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3524,(R Z7085 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z682 80),Z5225,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1569,(R Z5800 u107 107),Z1569,Z1569⟩,⟨(R u121 Z2535 121),(R Z6576 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4200,(R Z7322 u28 28),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4648 u109 109) u127 127),Z7627,(R u1 Z36 1)⟩,⟨Z938,(R Z5465 u109 109),Z938,Z938⟩,⟨Z1831,Z6036,Z1831,Z1831⟩,⟨(R u121 Z2951 121),(R Z6808 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5022 u107 107),Z7808,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5567,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z6212,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,Z6947,Z3322,Z3322⟩⟩,⟨⟨Z519,(R Z5131 u84 84),Z519,Z519⟩,⟨Z1385,(R (R Z5686 u109 109) u127 127),Z1385,Z1385⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6434,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3661,Z7137,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z725 7),(R Z5268 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),(R (R Z5822 u109 109) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2626,(R Z6632 u99 99),Z2626,Z2626⟩,⟨Z4362,Z7388,Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4706 u127 127),Z7697,(R u65 Z70 65)⟩,⟨Z1023,(R Z5483 u109 109),Z1023,Z1023⟩,⟨(R u38 Z1879 38),Z6078,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z5049,Z7845,(R u71 Z333 71)⟩,⟨Z1177,Z5612,Z1177,Z1177⟩,⟨Z2177,Z6260,Z2177,Z2177⟩,⟨Z3378,Z6976,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5160 u84 84) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1464,(R (R Z5753 u107 107) u109 109),Z1464,Z1464⟩,⟨Z2415,Z6484,Z2415,Z2415⟩,⟨Z3825,Z7209,Z3825,Z3825⟩⟩,⟨⟨(R u80 Z794 80),(R Z5287 u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1646 80),Z5845,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2700 116),Z6676,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R Z4435 u107 107),Z7516,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4917 u84 84) u117 117),(R Z7742 u28 28),(R Z166 u12 12)⟩,⟨(R Z1075 u117 117),(R (R Z5505 u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1981 7),Z6122,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z6864 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5072 u84 84) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5632,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2210 u171 171),Z6360,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3441,Z7003,Z3441,Z3441⟩⟩,⟨⟨Z623,(R Z5181 u84 84),Z623,Z623⟩,⟨Z1499,(R Z5775 u117 117),Z1499,Z1499⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6532,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z4142 u84 84),(R Z7254 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5308 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1718 38),Z5958,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2825,Z6735,Z2825,Z2825⟩,⟨(R Z4511 u127 127),(R Z7547 u99 99),(R Z4511 u127 127),(R Z4511 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,Z7557,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5421,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1731 38),Z5968,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2842,Z6743,Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4933 u117 117),(R (R Z7748 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5513 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6134,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),Z6878,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5093 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5638,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6370,Z2245,Z2245⟩,⟨Z3489,(R Z7018 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u126 Z1542 126),(R Z5784 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2493 80),(R (R Z6544 u28 28) u99 99),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨(R Z4162 u84 84),Z7268,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4618 u107 107) u127 127),(R Z7596 u28 28),(R u65 Z24 65)⟩,⟨Z897,Z5441,Z897,Z897⟩,⟨Z1788,Z6010,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6774,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4986,Z7775,(R Z297 u102 102)⟩,⟨Z1123,(R Z5552 u107 107),Z1123,Z1123⟩,⟨(R u38 Z2045 38),Z6184,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3230,Z6900,Z3230,Z3230⟩⟩,⟨⟨(R u76 Z467 76),(R Z5117 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1361,(R Z5671 u127 127),Z1361,Z1361⟩,⟨(R u76 Z2283 76),(R Z6410 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3550,(R Z7097 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z692 80),Z5237,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1579,(R (R Z5806 u107 107) u127 127),Z1579,Z1579⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6592,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4240 u117 117),Z7337,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4666,(R Z7646 u28 28),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5471,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1857,Z6052,Z1857,Z1857⟩,⟨(R u121 Z2956 121),Z6815,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5030 u109 109),(R Z7818 u99 99),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5577 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6222,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3328,Z6953,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5137 u84 84) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1392,(R Z5692 u127 127),Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u109 109),Z6452,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3696,Z7149,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),(R Z5273 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5828 u109 109) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6644 u99 99),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R Z4390 u109 109),(R Z7494 u99 99),(R Z4390 u109 109),(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4718 u117 117) u127 127),(R Z7715 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5489,Z1046,Z1046⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6090,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5058 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u56 56),(R Z5618 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2187,Z6274,Z2187,Z2187⟩,⟨Z3388,Z6983,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5167 u84 84) u109 109),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1475,(R (R Z5760 u107 107) u127 127),Z1475,Z1475⟩,⟨(R (R Z2449 u107 107) u109 109),Z6502,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3915,(R Z7220 u99 99),Z3915,Z3915⟩⟩,⟨⟨(R u80 Z799 80),Z5293,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1666 1),Z5855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,Z6698,Z2731,Z2731⟩,⟨(R Z4467 u127 127),(R Z7525 u28 28),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5426,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨(R Z2850 u56 56),Z6750,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4957 u107 107),(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5519,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6146,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z6887,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5098 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),Z5645,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2253,Z6378,Z2253,Z2253⟩,⟨Z3503,Z7027,Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z5214 u109 109),Z652,Z652⟩,⟨Z1557,(R (R Z5790 u107 107) u109 109),Z1557,Z1557⟩,⟨Z2507,(R Z6552 u28 28),Z2507,Z2507⟩,⟨(R Z4170 u84 84),(R Z7274 u99 99),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4631 u109 109),(R Z7605 u99 99),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),Z5447,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,Z6018,Z1819,Z1819⟩,⟨(R u57 Z2941 57),Z6798,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4997,Z7783,(R u7 Z305 7)⟩,⟨Z1127,(R Z5559 u109 109),Z1127,Z1127⟩,⟨(R u120 Z2073 120),(R Z6194 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6918,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5122 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,(R (R Z5676 u107 107) u117 117),Z1372,Z1372⟩,⟨(R u76 Z2288 76),Z6418,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3613,Z7103,Z3613,Z3613⟩⟩,⟨⟨Z703,Z5245,Z703,Z703⟩,⟨Z1584,(R (R Z5812 u107 107) u117 117),Z1584,Z1584⟩,⟨(R u116 Z2589 116),Z6606,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4322,(R Z7357 u28 28),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4671 u127 127),(R Z7688 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R Z5475 u107 107),Z969,Z969⟩,⟨(R u116 Z1861 116),(R Z6062 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2960 121),Z6831,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),Z5040,(R Z7824 u99 99),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6238,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z6958,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5151 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u76 Z1430 76),(R Z5697 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2404,Z6462,Z2404,Z2404⟩,⟨Z3756,(R Z7155 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R Z5278 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),Z6656,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4407 u117 117),(R Z7502 u28 28),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4904 u84 84),(R (R Z7734 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5494,Z1051,Z1051⟩,⟨(R u38 Z1928 38),Z6102,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3032 57),Z6851,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5063 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1217 120),(R (R Z5624 u107 107) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2196,Z6284,Z2196,Z2196⟩,⟨Z3415,(R Z6993 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z606,(R Z5172 u84 84),Z606,Z606⟩,⟨Z1485,(R Z5766 u109 109),Z1485,Z1485⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6514,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨(R Z4107 u117 117),(R Z7241 u99 99),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5298,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5862 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6713,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4486,(R Z7530 u28 28),Z4486,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4595 u107 107),Z7584,(R u1 Z16 1)⟩,⟨(R u26 Z869 26),Z5431,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1760 u102 102),(R Z5990 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6755,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4962 u117 117),(R Z7760 u28 28),(R u38 Z263 38)⟩,⟨Z1110,Z5527,Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6154,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R Z6891 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5103 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z5652 u127 127),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2264 u12 12),Z6386,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3519,Z7049,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z679 80),(R Z5218 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1564,(R Z5796 u107 107),Z1564,Z1564⟩,⟨(R u57 Z2522 57),(R Z6566 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨(R Z4182 u84 84),Z7308,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4644 u109 109),(R Z7614 u99 99),(R u65 Z33 65)⟩,⟨Z917,Z5452,Z917,Z917⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6802,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z310 7),Z5019,(R Z7798 u99 99),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z5564 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6204,Z2083,Z2083⟩,⟨Z3319,Z6929,Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),(R Z5128 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1376,(R Z5681 u109 109),Z1376,Z1376⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3647,(R Z7129 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),(R Z5254 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,(R Z5818 u109 109),Z1600,Z1600⟩,⟨(R u116 Z2602 116),Z6620,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4354 u117 117),(R Z7370 u99 99),(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R Z7693 u28 28),(R u65 Z67 65)⟩,⟨Z982,(R (R Z5480 u107 107) u127 127),Z982,Z982⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R u121 Z2964 121),Z6835,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z330 71),Z5045,Z7834,(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5596,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,Z6252,Z2167,Z2167⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5156 u84 84) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1458,(R Z5703 u117 117),Z1458,Z1458⟩,⟨Z2411,Z6476,Z2411,Z2411⟩,⟨Z3821,Z7202,Z3821,Z3821⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5284 u107 107) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1640 80),Z5841,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2695 116),Z6670,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z4422,Z7513,Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4912 u84 84) u107 107),(R Z7738 u28 28),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),Z5501,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z6114,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z6858,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5068 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R (R Z5628 u109 109) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2206,Z6354,Z2206,Z2206⟩,⟨Z3427,(R Z6997 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z618,(R (R Z5177 u84 84) u127 127),Z618,Z618⟩,⟨Z1496,Z5772,Z1496,Z1496⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6522,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z4130 u84 84),(R (R Z7250 u28 28) u99 99),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5303 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6727,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4500 u117 117),Z7542,(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4603 u107 107),(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨(R u26 Z879 26),Z5436,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1764 u102 102),Z6000,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2914 120),Z6760,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z290,Z4977,(R Z7767 u28 28),Z290⟩,⟨Z1116,(R Z5547 u117 117),Z1116,Z1116⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6895,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5111 u84 84) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1355,Z5666,Z1355,Z1355⟩,⟨Z2279,Z6400,Z2279,Z2279⟩,⟨Z3525,(R Z7088 u99 99),Z3525,Z3525⟩⟩,⟨⟨Z683,(R Z5227 u109 109),Z683,Z683⟩,⟨Z1572,(R (R Z5801 u107 107) u127 127),Z1572,Z1572⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4203,Z7326,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4649,Z7629,(R u1 Z37 1)⟩,⟨Z940,Z5466,Z940,Z940⟩,⟨Z1833,Z6038,Z1833,Z1833⟩,⟨(R u121 Z2952 121),Z6810,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5023 u107 107),Z7809,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5568 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2093 57),Z6214,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z6948,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z520 76),(R Z5132 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1388,Z5687,Z1388,Z1388⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6436,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3663,(R Z7138 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5269 u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1604 u127 127),(R Z5823 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2629,(R Z6634 u99 99),Z2629,Z2629⟩,⟨Z4364,Z7392,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4707 u127 127),(R Z7705 u99 99),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5484 u109 109) u117 117),Z1032,Z1032⟩,⟨Z1885,Z6080,Z1885,Z1885⟩,⟨Z3018,(R (R Z6841 u28 28) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z5050 u127 127),Z334,Z334⟩,⟨Z1182,(R Z5613 u117 117),Z1182,Z1182⟩,⟨Z2180,Z6264,Z2180,Z2180⟩,⟨Z3382,Z6978,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5754 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2417,Z6492,Z2417,Z2417⟩,⟨Z3854,Z7211,Z3854,Z3854⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5288 u109 109) u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5846 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6678,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z4442,Z7518,Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4919 u84 84),(R Z7743 u28 28),(R u76 Z182 76)⟩,⟨Z1076,(R Z5508 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z6124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6865 u99 99),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5088 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5633,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2215 u171 171),(R Z6362 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3443,(R Z7009 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z5182 u84 84) u127 127),Z625,Z625⟩,⟨(R u126 Z1530 126),Z5777,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u80 Z2484 80),(R Z6534 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨(R Z4151 u84 84),(R Z7258 u99 99),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5309 u117 117) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1723 38),Z5960,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2836,(R Z6738 u28 28),Z2836,Z2836⟩,⟨(R Z4554 u107 107),(R Z7548 u99 99),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4564,Z7558,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5422 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z5974,Z1740,Z1740⟩,⟨Z2843,Z6744,Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4935,(R (R Z7749 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6136,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3117 116),Z6880,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5094 u84 84) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1277 121),(R Z5639 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z6372,Z2247,Z2247⟩,⟨Z3498,(R Z7019 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5192 u84 84) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u126 Z1546 126),(R (R Z5785 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2495 80),(R Z6546 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨(R Z4166 u84 84),Z7269,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4619 u107 107) u127 127),Z7597,(R u65 Z25 65)⟩,⟨Z909,(R Z5442 u127 127),Z909,Z909⟩,⟨Z1790,Z6012,Z1790,Z1790⟩,⟨(R (R u120 Z2928 120) u128 128),Z6775,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4989,(R Z7777 u99 99),(R Z298 u102 102)⟩,⟨Z1124,(R (R Z5555 u107 107) u117 117),Z1124,Z1124⟩,⟨(R Z2055 u56 56),Z6188,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3231,Z6905,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5118 u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5673 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u76 Z2284 76),(R Z6412 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3609,Z7099,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z693 80),(R Z5239 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1580,(R (R Z5807 u107 107) u117 117),Z1580,Z1580⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6600,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4251 u127 127),(R Z7354 u28 28),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4667,(R Z7649 u28 28),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z5472 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1858 116),Z6054,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2957 121),(R Z6822 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5034 u109 109),(R Z7819 u99 99),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5579,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨Z3351,Z6954,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5148 u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,Z5693,Z1393,Z1393⟩,⟨Z2401,(R Z6454 u28 28),Z2401,Z2401⟩,⟨Z3725,Z7151,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),Z5275,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5830 u109 109),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6650 u99 99),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨(R Z4392 u109 109),Z7497,(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4720 u117 117) u127 127),Z7723,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,(R Z5490 u117 117),Z1047,Z1047⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6092,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R Z6847 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5059 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u56 56),(R Z5619 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2188,Z6276,Z2188,Z2188⟩,⟨Z3390,Z6986,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1476,(R Z5761 u109 109),Z1476,Z1476⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6506 u99 99),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨(R Z3939 u107 107),Z7222,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u80 Z800 80),(R Z5294 u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1672 1),(R Z5856 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2732,Z6700,Z2732,Z2732⟩,⟨(R Z4478 u107 107),(R Z7526 u28 28),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4590 u107 107) u109 109),(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5427 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,Z5984,Z1753,Z1753⟩,⟨Z2851,Z6751,Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4959,(R Z7754 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R Z5520 u127 127),Z1104,Z1104⟩,⟨(R u71 Z2007 71),Z6148,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3198 126),Z6888,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5100 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z5646 u127 127),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,Z6380,Z2254,Z2254⟩,⟨Z3505,Z7031,Z3505,Z3505⟩⟩,⟨⟨Z657,Z5215,Z657,Z657⟩,⟨Z1560,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R Z6554 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4171 u84 84),(R Z7275 u99 99),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4636 u109 109) u117 117),Z7607,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5448,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1820,Z6020,Z1820,Z1820⟩,⟨(R u57 Z2945 57),(R Z6799 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4998 u117 117),Z7787,(R u7 Z306 7)⟩,⟨Z1128,(R Z5560 u109 109),Z1128,Z1128⟩,⟨(R u120 Z2075 120),(R Z6196 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6920,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5123 u84 84) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1373,(R Z5678 u107 107),Z1373,Z1373⟩,⟨(R Z2289 u107 107),(R Z6422 u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3642,(R Z7121 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z705,(R Z5249 u107 107),Z705,Z705⟩,⟨Z1585,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2590 116),Z6610,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨(R Z4334 u107 107),(R Z7359 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4674,(R Z7689 u28 28),(R u65 Z64 65)⟩,⟨Z971,(R Z5476 u107 107),Z971,Z971⟩,⟨(R u116 Z1863 116),(R Z6064 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2961 121),(R Z6832 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5041 u127 127),(R Z7827 u99 99),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5586 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6240,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R Z6961 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z580 76),(R Z5152 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),(R Z5698 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2405,Z6464,Z2405,Z2405⟩,⟨Z3757,Z7163,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z751 71),(R Z5279 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1635 80),(R (R Z5837 u109 109) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2648 116),Z6660,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z4408 u117 117),Z7503,(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R Z4907 u84 84),(R Z7735 u28 28),Z141⟩,⟨Z1054,(R Z5495 u117 117),Z1054,Z1054⟩,⟨(R u38 Z1931 38),Z6104,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3033 57),Z6852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5064 u84 84) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),(R Z5625 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2197,Z6292,Z2197,Z2197⟩,⟨Z3422,(R (R Z6994 u28 28) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z609,(R Z5173 u84 84),Z609,Z609⟩,⟨Z1487,(R (R Z5767 u109 109) u127 127),Z1487,Z1487⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,⟨(R Z4121 u84 84),Z7244,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨(R u80 Z804 80),(R Z5299 u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1694 65),(R Z5864 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6717,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4490,Z7531,Z4490,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4596 u107 107),(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨(R u26 Z873 26),Z5433,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1761 u102 102),(R Z5992 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6756,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4964,(R Z7762 u28 28),(R u38 Z267 38)⟩,⟨Z1112,(R Z5528 u117 117),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6160,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z6892,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R (R Z5107 u84 84) u109 109),Z436,Z436⟩,⟨Z1341,(R Z5663 u107 107),Z1341,Z1341⟩,⟨(R Z2265 u12 12),Z6390,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3521,Z7050,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z680 80),Z5220,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1566,(R Z5797 u107 107),Z1566,Z1566⟩,⟨(R u57 Z2524 57),(R Z6568 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4197,Z7314,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4646 u109 109) u127 127),(R Z7615 u99 99),(R u65 Z34 65)⟩,⟨Z926,(R Z5453 u127 127),Z926,Z926⟩,⟨Z1827,Z6032,Z1827,Z1827⟩,⟨(R u121 Z2949 121),Z6803,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z5020 u127 127),(R Z7799 u99 99),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z5565 u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z6206 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z6931,Z3320,Z3320⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5129 u84 84) u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1378,(R (R Z5683 u109 109) u117 117),Z1378,Z1378⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6430,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R (R Z7130 u28 28) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),Z5256,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),(R (R Z5819 u109 109) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2611,Z6626,Z2611,Z2611⟩,⟨(R Z4355 u117 117),(R Z7379 u99 99),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4695 u117 117),(R Z7694 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z5481 u109 109),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u38 Z1873 38),(R Z6074 u99 99),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6836,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5046 u127 127),Z7837,(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5597 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z6254 u28 28),Z2171,Z2171⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5158 u84 84) u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1459,(R (R Z5704 u117 117) u127 127),Z1459,Z1459⟩,⟨Z2412,Z6478,Z2412,Z2412⟩,⟨Z3823,Z7204,Z3823,Z3823⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5285 u109 109),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1643,(R Z5842 u127 127),Z1643,Z1643⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6672,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z4429,Z7514,Z4429,Z4429⟩⟩⟩,⟨⟨⟨Z164,(R Z4914 u84 84),(R Z7740 u28 28),Z164⟩,⟨(R Z1073 u117 117),(R Z5502 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z6118,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),Z6859,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5069 u84 84) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5630 u109 109),Z1235,Z1235⟩,⟨Z2207,Z6356,Z2207,Z2207⟩,⟨Z3428,(R Z7000 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z620,(R Z5178 u84 84),Z620,Z620⟩,⟨Z1497,(R Z5773 u127 127),Z1497,Z1497⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6524,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z4131 u84 84),(R Z7252 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),Z5305,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u99 99),Z5954,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6728,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4506,Z7543,Z4506,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4614 u107 107),(R Z7592 u28 28),(R u65 Z21 65)⟩,⟨(R u26 Z882 26),Z5437,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1773,(R Z6002 u99 99),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6761,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z294,(R Z4978 u127 127),(R Z7769 u99 99),Z294⟩,⟨Z1118,Z5549,Z1118,Z1118⟩,⟨(R u38 Z2032 38),Z6178,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6896,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u26 Z459 26),(R Z5113 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1358,Z5667,Z1358,Z1358⟩,⟨Z2280,Z6404,Z2280,Z2280⟩,⟨Z3545,Z7090,Z3545,Z3545⟩⟩,⟨⟨Z686,(R Z5231 u117 117),Z686,Z686⟩,⟨Z1574,(R Z5802 u107 107),Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4219 u107 107),Z7329,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4651,(R Z7633 u28 28),(R u1 Z38 1)⟩,⟨Z942,Z5467,Z942,Z942⟩,⟨Z1836,Z6040,Z1836,Z1836⟩,⟨(R u121 Z2953 121),(R Z6811 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5024 u107 107),Z7811,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5570,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6216,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R Z6949 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z522 76),(R Z5133 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1389,Z5688,Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6438,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3670,Z7140,Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5270,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1605 u127 127),(R (R Z5824 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2630,(R Z6636 u99 99),Z2630,Z2630⟩,⟨(R Z4367 u127 127),Z7396,(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨Z88,(R Z4713 u117 117),Z7708,Z88⟩,⟨Z1038,(R Z5486 u109 109),Z1038,Z1038⟩,⟨Z1888,Z6082,Z1888,Z1888⟩,⟨(R u57 Z3019 57),(R Z6842 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5052 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,Z5615,Z1193,Z1193⟩,⟨Z2183,(R Z6266 u99 99),Z2183,Z2183⟩,⟨Z3384,Z6979,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5163 u84 84) u107 107),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5755 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2426,(R Z6496 u28 28),Z2426,Z2426⟩,⟨Z3866,Z7212,Z3866,Z3866⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5290 u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1654 u128 128),(R Z5848 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6680,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z4443,(R Z7522 u28 28),Z4443,Z4443⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4920 u84 84) u127 127),(R Z7744 u28 28),(R Z190 u84 84)⟩,⟨Z1077,Z5509,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6128,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6866 u99 99),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z387,(R Z5089 u84 84),Z387,Z387⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5634 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2242,(R Z6364 u28 28),Z2242,Z2242⟩,⟨Z3445,Z7012,Z3445,Z3445⟩⟩,⟨⟨Z628,(R Z5185 u84 84),Z628,Z628⟩,⟨(R u126 Z1535 126),(R Z5778 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2485,(R Z6536 u28 28),Z2485,Z2485⟩,⟨(R (R Z4154 u84 84) u107 107),Z7261,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5312 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1724 38),Z5962,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2837,Z6739,Z2837,Z2837⟩,⟨(R Z4555 u107 107),(R Z7549 u99 99),(R Z4555 u107 107),(R Z4555 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4570,Z7561,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5423 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z5976,Z1741,Z1741⟩,⟨(R Z2848 u56 56),Z6745,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4953,(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5516,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6138,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),Z6884,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5096 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z6374 u99 99),Z2248,Z2248⟩,⟨Z3500,Z7024,Z3500,Z3500⟩⟩,⟨⟨(R Z650 u109 109),Z5212,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1553,(R Z5788 u127 127),Z1553,Z1553⟩,⟨(R u80 Z2498 80),(R Z6548 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨(R Z4167 u84 84),(R Z7272 u99 99),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4623 u109 109),Z7601,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5444,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1791,Z6014,Z1791,Z1791⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4993 u107 107),(R Z7778 u99 99),(R u7 Z302 7)⟩,⟨Z1125,(R Z5557 u107 107),Z1125,Z1125⟩,⟨(R u120 Z2062 120),Z6190,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6910 u99 99),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z473,(R (R Z5119 u84 84) u109 109),Z473,Z473⟩,⟨Z1368,(R Z5674 u107 107),Z1368,Z1368⟩,⟨(R u76 Z2286 76),Z6414,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3610,(R Z7100 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z695,Z5241,Z695,Z695⟩,⟨Z1581,(R Z5809 u107 107),Z1581,Z1581⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6602 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4315,(R (R Z7355 u28 28) u99 99),Z4315,Z4315⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4668,(R Z7651 u28 28),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5473 u107 107) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,Z6056,Z1859,Z1859⟩,⟨(R u121 Z2958 121),Z6823,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z324 71),Z5036,(R Z7820 u99 99),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5580 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z6230,Z2151,Z2151⟩,⟨Z3352,Z6955,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5149 u84 84) u109 109),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u76 Z1426 76),(R Z5694 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2402,(R Z6456 u28 28),Z2402,Z2402⟩,⟨Z3729,(R Z7153 u99 99),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z746 71),(R Z5276 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R Z5831 u109 109) u127 127),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z6652 u99 99),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,⟨Z4399,Z7498,Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4730 u127 127),Z7727,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z5492,Z1049,Z1049⟩,⟨(R (R Z1923 u109 109) u117 117),Z6098,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3030 57),Z6848,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5060 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1208 u56 56),(R (R Z5621 u107 107) u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2191,Z6278,Z2191,Z2191⟩,⟨Z3412,Z6989,Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R Z5170 u84 84) u109 109),Z599,Z599⟩,⟨Z1481,(R Z5762 u109 109),Z1481,Z1481⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6508 u99 99),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨(R Z4050 u84 84),Z7223,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5296,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u1 Z1677 1),(R Z5858 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2735,Z6706,Z2735,Z2735⟩,⟨(R Z4482 u109 109),(R Z7527 u28 28),(R Z4482 u109 109),(R Z4482 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4591 u107 107) u109 109),Z7580,(R u1 Z14 1)⟩,⟨Z864,Z5429,Z864,Z864⟩,⟨Z1758,Z5986,Z1758,Z1758⟩,⟨(R u120 Z2857 120),Z6753,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4960,(R Z7756 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5524 u109 109),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z6150,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),Z6889,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5101 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z5648 u117 117),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,Z6382,Z2256,Z2256⟩,⟨Z3506,Z7035,Z3506,Z3506⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5216,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1562,(R (R Z5794 u107 107) u109 109),Z1562,Z1562⟩,⟨(R u57 Z2512 57),(R Z6558 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4174 u84 84) u117 117),Z7283,(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4641 u109 109),Z7608,(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z5449,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z6026,Z1822,Z1822⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z5000,Z7791,(R u7 Z308 7)⟩,⟨Z1129,(R Z5561 u109 109),Z1129,Z1129⟩,⟨(R u120 Z2076 120),Z6200,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z5125 u84 84),Z493,Z493⟩,⟨Z1374,(R (R Z5679 u107 107) u127 127),Z1374,Z1374⟩,⟨Z2308,(R Z6424 u99 99),Z2308,Z2308⟩,⟨Z3644,Z7123,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R Z5250 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R (R Z5816 u107 107) u127 127),Z1590,Z1590⟩,⟨(R u116 Z2598 116),Z6614,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4342,Z7364,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4679 u117 117),(R (R Z7690 u28 28) u99 99),(R u65 Z65 65)⟩,⟨Z973,(R (R Z5477 u107 107) u117 117),Z973,Z973⟩,⟨(R u116 Z1864 116),Z6068,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2962 121),Z6833,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),Z5042,(R Z7829 u99 99),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5588,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3359,Z6965,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5153 u84 84) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5700,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2407,(R Z6468 u99 99),Z2407,Z2407⟩,⟨Z3818,Z7167,Z3818,Z3818⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5281 u107 107) u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1637,Z5838,Z1637,Z1637⟩,⟨(R Z2665 u99 99),Z6662,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4419 u127 127),Z7506,(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨Z160,(R Z4908 u84 84),(R Z7736 u28 28),Z160⟩,⟨Z1060,(R Z5498 u127 127),Z1060,Z1060⟩,⟨(R u38 Z1937 38),Z6106,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3034 57),Z6853,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5065 u84 84) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R Z5626 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨Z3424,(R Z6995 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z612,(R (R Z5174 u84 84) u117 117),Z612,Z612⟩,⟨Z1490,Z5768,Z1490,Z1490⟩,⟨Z2459,Z6518,Z2459,Z2459⟩,⟨(R Z4123 u84 84),(R Z7248 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u80 Z808 80),Z5301,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1695 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6724 u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4494,(R Z7539 u99 99),Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4598 u107 107),(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨(R u26 Z875 26),(R Z5434 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1762,Z5996,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6757 u99 99),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z268,(R Z4965 u127 127),(R Z7763 u28 28),Z268⟩,⟨Z1113,Z5530,Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6168,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z6893,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R Z5108 u84 84),Z440,Z440⟩,⟨Z1352,(R Z5664 u109 109),Z1352,Z1352⟩,⟨(R Z2266 u12 12),Z6392,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3522,Z7082,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z681 80),(R Z5221 u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1568,(R (R Z5798 u107 107) u117 117),Z1568,Z1568⟩,⟨(R u57 Z2525 57),Z6572,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4199,Z7320,Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4647 u109 109) u127 127),Z7623,Z35⟩,⟨Z935,(R Z5464 u107 107),Z935,Z935⟩,⟨Z1829,Z6034,Z1829,Z1829⟩,⟨(R u121 Z2950 121),Z6805,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5021 u107 107) u109 109),(R Z7800 u99 99),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5566,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z6208 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6946,Z3321,Z3321⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5130 u84 84) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,(R Z5685 u109 109),Z1384,Z1384⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6432,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R Z7132 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z5257 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1602 u127 127),(R Z5821 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2613,Z6628,Z2613,Z2613⟩,⟨(R Z4356 u117 117),(R Z7380 u99 99),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4702,(R Z7696 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R Z5482 u109 109),(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨(R u38 Z1876 38),(R Z6076 u99 99),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5047 u117 117),Z7843,(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5611,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,(R Z6256 u28 28),Z2173,Z2173⟩,⟨Z3376,(R Z6975 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5159 u84 84) u107 107),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1461,(R Z5707 u127 127),Z1461,Z1461⟩,⟨Z2413,Z6480,Z2413,Z2413⟩,⟨Z3824,(R Z7208 u99 99),Z3824,Z3824⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5286 u109 109),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u80 Z1644 80),(R Z5843 u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6674,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨(R Z4434 u107 107),(R Z7515 u99 99),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4915 u84 84),(R (R Z7741 u28 28) u99 99),(R Z165 u12 12)⟩,⟨(R Z1074 u117 117),(R Z5504 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R (R Z3069 u107 107) u127 127),Z6860,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5631 u109 109) u127 127),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2209,Z6358,Z2209,Z2209⟩,⟨Z3430,Z7001,Z3430,Z3430⟩⟩,⟨⟨Z621,(R (R Z5179 u84 84) u117 117),Z621,Z621⟩,⟨Z1498,Z5774,Z1498,Z1498⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),Z6530,(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩,⟨(R Z4135 u84 84),(R Z7253 u28 28),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5306 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z6731,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4510 u127 127),Z7545,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4615 u107 107),(R Z7593 u28 28),(R u65 Z22 65)⟩,⟨(R u26 Z884 26),Z5438,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1779,(R Z6004 u99 99),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6769 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4983 u109 109),Z7771,(R Z295 u102 102)⟩,⟨Z1119,(R Z5550 u127 127),Z1119,Z1119⟩,⟨(R u38 Z2041 38),Z6180,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3228,Z6897,Z3228,Z3228⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5114 u84 84) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1359,(R Z5668 u117 117),Z1359,Z1359⟩,⟨(R u76 Z2281 76),Z6406,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3546,Z7091,Z3546,Z3546⟩⟩,⟨⟨Z687,Z5233,Z687,Z687⟩,⟨Z1577,(R (R Z5803 u107 107) u117 117),Z1577,Z1577⟩,⟨(R u121 Z2547 121),Z6586,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4231,(R Z7333 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4654,Z7637,(R u1 Z39 1)⟩,⟨Z943,Z5468,Z943,Z943⟩,⟨Z1855,Z6046,Z1855,Z1855⟩,⟨(R u121 Z2954 121),Z6813,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5027 u107 107),Z7812,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5571 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z6950,Z3325,Z3325⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5134 u84 84) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1390,(R Z5689 u117 117),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6440,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3689,(R Z7145 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5271,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1606,(R Z5826 u109 109),Z1606,Z1606⟩,⟨Z2631,(R Z6638 u99 99),Z2631,Z2631⟩,⟨Z4371,(R Z7491 u28 28),Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4715 u117 117),(R Z7713 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R (R Z5487 u109 109) u127 127),Z1041,Z1041⟩,⟨Z1897,Z6084,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z6843 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5053 u117 117) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5616 u127 127),Z1203,Z1203⟩,⟨Z2185,(R Z6268 u99 99),Z2185,Z2185⟩,⟨Z3385,Z6981,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5756 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2427,Z6498,Z2427,Z2427⟩,⟨Z3868,Z7216,Z3868,Z3868⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5291 u109 109) u127 127),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1659,(R (R Z5849 u117 117) u127 127),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6688,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z4450,(R Z7523 u28 28),Z4450,Z4450⟩⟩⟩,⟨⟨⟨Z194,Z4927,(R Z7745 u28 28),Z194⟩,⟨Z1079,Z5511,Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z6130 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6874,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5090 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5636,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨Z3446,(R Z7016 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z637,(R (R Z5186 u84 84) u127 127),Z637,Z637⟩,⟨(R u126 Z1536 126),Z5781,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u80 Z2487 80),(R Z6538 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨(R (R Z4155 u84 84) u107 107),Z7262,(R (R Z4155 u84 84) u107 107),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨(R u65 Z843 65),Z5418,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5964,Z1726,Z1726⟩,⟨Z2839,Z6740,Z2839,Z2839⟩,⟨(R Z4556 u107 107),(R Z7551 u99 99),(R Z4556 u107 107),(R Z4556 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38998 ok38998)
