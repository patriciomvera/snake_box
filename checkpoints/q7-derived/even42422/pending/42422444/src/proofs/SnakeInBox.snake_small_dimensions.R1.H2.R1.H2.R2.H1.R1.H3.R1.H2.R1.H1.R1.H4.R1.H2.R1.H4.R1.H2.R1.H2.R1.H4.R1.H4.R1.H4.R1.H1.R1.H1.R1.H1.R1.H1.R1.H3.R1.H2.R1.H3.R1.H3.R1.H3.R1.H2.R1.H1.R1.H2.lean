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
private def s24126 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900880974135340) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 1103492968507588616) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 8191210135125922136086) (lf 1712209) (lf 1712209)) (lf 3211535)) (node (node (lf 95118293049477) (lf 1008906379203444790) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 1103489670912180246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101305045) (lf 864793387331960843)) (node (node (lf 10256632915856606773254) (lf 9150593972437638709312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150619963546) (lf 1103500667370799146) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892519) (lf 8486403079600620503068)) (node (node (lf 14966579355) (lf 1026943867054456918) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404162) (lf 7231871349203642138632) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9224480056518695862450) (lf 1026930672914726952))) (node (node (node (lf 1335435) (lf 1026915281496997932) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 1130493675819008012) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 116562394103954) (lf 882806693040783396) (lf 116562394103954) (lf 116562394103954)) (lf 3260711)) (node (node (lf 1433745) (lf 9150449853951027707962) (lf 1433745) (lf 1433745)) (node (lf 409636) (lf 1103489671180615706) (lf 409636) (lf 409636)) (lf 15034212510) (lf 136347495612427)) (node (node (lf 1515657) (lf 1026930672914841672) (lf 1515657) (lf 1515657)) (node (lf 96111964126363120197550110) (lf 134703731900490) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 58830516477995) (lf 1026906485403975708)) (node (node (lf 1581201) (lf 1035951066443415642) (lf 1581201) (lf 1581201)) (node (lf 48933703852041) (lf 6051198665889813790732) (lf 48933703852041) (lf 48933703852041)) (lf 16712130743) (lf 136347495612456))) (node (node (node (lf 11074084997) (lf 864791191127326774) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 1103512759985618956) (lf 97318390243469) (lf 97318390243469)) (node (lf 65427317907479) (lf 7969876236634862157862) (lf 65427317907479) (lf 65427317907479)) (lf 3350935)) (node (node (lf 9731940489) (lf 102261695660090) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 1130507971080994852) (lf 101717107859607) (lf 101717107859607)) (lf 15101272273) (lf 136347495776263)) (node (node (lf 837756402579759242) (lf 1026930674659786824) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1581121) (lf 1130534361105285182) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 94565113888808)) (node (node (lf 15235080355) (lf 1035951068054077536) (lf 15235080355) (lf 15235080355)) (node (lf 7181393995) (lf 7453178237092054122508) (lf 7181393995) (lf 7181393995)) (lf 2007261) (lf 126452293746728))) (node (node (node (lf 9740205152083120300038) (lf 9150539923744552026166) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 1103492969312894996) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 936853188446388286) (lf 15101272277) (lf 15101272277)) (lf 1116978478823964700)) (node (node (lf 10403111059) (lf 8486457142587358347328) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 1103492970520854566) (lf 16711688377) (lf 16711688377)) (lf 15369789605) (lf 7084369465202851627036)) (node (node (lf 14832345229) (lf 8486511196778003169364) (lf 14832345229) (lf 14832345229)) (node (lf 13624713411) (lf 1103503968455868496) (lf 13624713411) (lf 13624713411)) (lf 64877763379250) (lf 102261695397928)) (node (node (lf 1368103) (lf 1130484879457419272) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8781559983183671934988) (lf 5436465227) (lf 5436465227)) (lf 3227907) (lf 864785692495446060)))) (node (node (node (node (lf 286727) (lf 94566456410156) (lf 286727) (lf 286727)) (node (lf 58827831877675) (lf 1103500665089097736) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101206735) (lf 7453223280784909303834) (lf 15101206735) (lf 15101206735)) (lf 3195157)) (node (node (lf 774704907479523466) (lf 1026920777712959542) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460909) (lf 1103500666028621846) (lf 12953460909) (lf 12953460909)) (lf 1826911) (lf 102261695397899)) (node (node (lf 10671546515) (lf 1026926276613275712) (lf 10671546515) (lf 10671546515)) (node (lf 12685107373) (lf 1130534359763107882) (lf 12685107373) (lf 12685107373)) (lf 1892581) (lf 1008892084881113116)) (node (node (lf 1302685) (lf 123153758814294) (lf 1302685) (lf 1302685)) (node (lf 1026937276495052932) (lf 855785093397463048) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023543) (lf 116554004594728))) (node (node (node (lf 1597603) (lf 94566456573996) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1130500272888872972) (lf 26941055131661) (lf 26941055131661)) (node (lf 48384216547348) (lf 1071957877390688292) (lf 48384216547348) (lf 48384216547348)) (lf 3195179)) (node (node (lf 1695883) (lf 9150485882748046737466) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 1130517866014703642) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 9329000538)) (node (node (lf 1269787) (lf 1008916274136957000) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 134704671424600) (lf 106115691405487) (lf 106115691405487)) (lf 1941733) (lf 85770363551772)) (node (node (lf 1008911880251736208) (lf 1117018059967332442) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14564335817) (lf 828743704692031500) (lf 14564335817) (lf 14564335817)) (lf 991350) (lf 136347495645224))) (node (node (node (lf 13221601413) (lf 900819986804178998) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 1103466581033435156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348821) (lf 909828291207708714) (lf 53332287348821) (lf 53332287348821)) (lf 3178841)) (node (node (lf 1187977) (lf 8486511182484352008250) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 1103496268921569316) (lf 100617327796375) (lf 100617327796375)) (lf 7181492323) (lf 837755296490520604)) (node (node (lf 15944730714125) (lf 116554273046612) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584112) (lf 1103503967650562116) (lf 4362584112) (lf 4362584112)) (lf 1958065) (lf 864791188308672552)) (node (node (lf 3020202019) (lf 9150621013826612281444) (lf 3020202019) (lf 3020202019)) (node (lf 113263322349706) (lf 828755799320117260) (lf 113263322349706) (lf 113263322349706)) (lf 1810621) (lf 819749695953223724))) (node (node (node (lf 221195) (lf 1026920777310191670) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1103500665894404116) (lf 12819243183) (lf 12819243183)) (node (lf 15101272265) (lf 936856486981271620) (lf 15101272265) (lf 15101272265)) (lf 100059182333963)) (node (node (lf 7748434236364146507923) (lf 1008911876090413120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1103500667102363686) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 8412535038512355262492)) (node (node (lf 2080595991) (lf 9150611997831264501844) (lf 2080595991) (lf 2080595991)) (node (lf 1728707) (lf 1103503968992739416) (lf 1728707) (lf 1728707)) (lf 2007251) (lf 954868679756480552)) (node (node (lf 88859811084653856798556166) (lf 1103472077786349576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 828753600833699860) (lf 7449731147) (lf 7449731147)) (lf 3318163) (lf 7822320301741961707564)))) (node (node (node (node (lf 548883) (lf 1116987273641672748) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1130534357481406472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 909828290133966874) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 253963) (lf 1035927978309894198) (lf 253963) (lf 253963)) (node (lf 450611) (lf 1130534358420930582) (lf 450611) (lf 450611)) (lf 69825498701855) (lf 105558888153099)) (node (node (lf 10134659209) (lf 1116998269160849472) (lf 10134659209) (lf 10134659209)) (node (lf 12684992669) (lf 1130514568956166192) (lf 12684992669) (lf 12684992669)) (lf 16711999689) (lf 1008892084881145884)) (node (node (lf 1843359) (lf 125352782102614) (lf 1843359) (lf 1843359)) (node (lf 126457663258818) (lf 972878683709308936) (lf 126457663258818) (lf 126457663258818)) (lf 8121147447) (lf 1035944469373550632))) (node (node (node (lf 1409359877) (lf 837769592289312822) (lf 1409359877) (lf 1409359877)) (node (lf 24741830492172) (lf 1103489670241091596) (lf 24741830492172) (lf 24741830492172)) (node (lf 121510330671253) (lf 855785095410728998) (lf 121510330671253) (lf 121510330671253)) (lf 3326251)) (node (node (lf 927837191354318986) (lf 102260621885498) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 65425170161703) (lf 1130534358689366042) (lf 65425170161703) (lf 65425170161703)) (lf 6510329936) (lf 9329164378)) (node (node (lf 85231410240267290920763402) (lf 109959619231816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 138004682702958) (lf 105015911309487) (lf 105015911309487)) (lf 69826438324327) (lf 864785690750451752)) (node (node (lf 2886000675) (lf 136347495776346) (lf 2886000675) (lf 2886000675)) (node (lf 14564270217) (lf 7674512144379207122956) (lf 14564270217) (lf 14564270217)) (lf 16712130745) (lf 123152416636968))) (node (node (node (lf 73735) (lf 9150485880549023481910) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1103475377126588436) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 855785096081817648) (lf 66526963769431) (lf 66526963769431)) (lf 3162479)) (node (node (lf 1712273) (lf 1026922978078392378) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1130534359360454692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789635) (lf 1008892084880736284)) (node (node (lf 10537361557) (lf 1117009263874195540) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 1130517869235929162) (lf 12953575601) (lf 12953575601)) (lf 1712305) (lf 100061598367784)) (node (node (lf 6778363941) (lf 1117018060370149476) (lf 6778363941) (lf 6778363941)) (node (lf 5436432453) (lf 882806691430170636) (lf 5436432453) (lf 5436432453)) (lf 69826438225983) (lf 819749697295401004))) (node (node (node (lf 1269899) (lf 100064014549046) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1130493676490096662) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 936859785516154954) (lf 52232909905995) (lf 52232909905995)) (lf 9329000488)) (node (node (lf 5704425477) (lf 105561572687936) (lf 5704425477) (lf 5704425477)) (node (lf 34088820228122) (lf 1130500274902138922) (lf 34088820228122) (lf 34088820228122)) (lf 531485236082262054) (lf 9150422815860589019164)) (node (node (lf 6375596055) (lf 1117009263874359380) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 1035933474257109032)) (node (node (lf 100067236438178) (lf 1130496974085505032) (lf 100067236438178) (lf 100067236438178)) (node (lf 14966989007) (lf 7453367392674450538516) (lf 14966989007) (lf 14966989007)) (lf 3260681) (lf 954857684774584364)))) (node (node (node (node (lf 1204357) (lf 9150593961442522431532) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 1130485979237498892) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933395) (lf 828753601907441700) (lf 5704933395) (lf 5704933395)) (lf 3244315)) (node (node (lf 647215) (lf 864793388808405050) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 1130500273828397082) (lf 12550856883) (lf 12550856883)) (lf 105785658228184424664121374) (lf 116554273030155)) (node (node (lf 1220745) (lf 954873079279550536) (lf 1220745) (lf 1220745)) (node (lf 69823350956087) (lf 1130534360165761072) (lf 69823350956087) (lf 69823350956087)) (lf 136354878750920) (lf 8486511165991677591580)) (node (node (lf 1843357) (lf 136347495776342) (lf 1843357) (lf 1843357)) (node (lf 1646665) (lf 7674755336560062316552) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 123151745466408))) (node (node (node (lf 2483200005) (lf 837769594705231926) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1130517865075179532) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 972878685722574886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309873)) (node (node (lf 5435957261) (lf 102263037804602) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 1103478676735262756) (lf 101717107957927) (lf 101717107957927)) (lf 15101321433) (lf 1117015860944044043)) (node (node (lf 102815008792731) (lf 1008916276150272072) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299327646) (lf 1103500668712976446) (lf 864796144299327646) (lf 864796144299327646)) (lf 69826438291535) (lf 94564040146984)) (node (node (lf 11476967587) (lf 1026943867457142880) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 7231799293808627335180) (lf 14564335817) (lf 14564335817)) (lf 2056429) (lf 125351439925288))) (node (node (node (lf 40134926016521) (lf 8265096208204882935862) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154468903) (lf 138001058529300) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 1071957878195994672) (lf 66526426865737) (lf 66526426865737)) (lf 3252619)) (node (node (lf 1812111379) (lf 1116994970625966138) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 134702523793446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6778798116) (lf 7822194192156302082076)) (node (node (lf 103914386186381) (lf 1035944469373599828) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1130525565817438282) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 100064014286888)) (node (node (lf 125355869642914) (lf 136347898544234) (lf 125355869642914) (lf 125355869642914)) (node (lf 5369315396) (lf 1071957875780075532) (lf 5369315396) (lf 5369315396)) (lf 69826371108926) (lf 837764094731173932))) (node (node (node (lf 3020038157) (lf 100062672404534) (lf 3020038157) (lf 3020038157)) (node (lf 8781505959783715651750) (lf 1130500273559961622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51683154083914) (lf 999917876880851032) (lf 51683154083914) (lf 51683154083914)) (lf 837769590141796363)) (node (node (lf 14295474325) (lf 105560230543424) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 1103489672254357546) (lf 105015911211163) (lf 105015911211163)) (lf 1958119) (lf 8486367050803601473564)) (node (node (lf 1564831) (lf 125351037190230) (lf 1564831) (lf 1564831)) (node (lf 6778691653) (lf 6124985639985762959368) (lf 6778691653) (lf 6778691653)) (lf 2056371) (lf 954873077803057192)) (node (node (lf 1035927981531652258) (lf 138001058430984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 8191048005539336503318) (lf 16040714443) (lf 16040714443)) (lf 3195149) (lf 954857686116761644))))) (node (node (node (node (node (lf 155653) (lf 1026915279752052780) (lf 155653) (lf 155653)) (node (lf 26391030841380) (lf 1130514566271811592) (lf 26391030841380) (lf 26391030841380)) (node (lf 6510223433) (lf 7453367393773962166294) (lf 6510223433) (lf 6510223433)) (lf 3244303)) (node (node (lf 6346382602072256233604) (lf 9150593966940080570422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 1130514567211335702) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101304989) (lf 102260353220619)) (node (node (lf 10256777031044682629126) (lf 1008911878103760960) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224218816401005428890) (lf 1130522265135022122) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15504007335) (lf 954848890023739420)) (node (node (lf 12819095703) (lf 1035951066443415638) (lf 12819095703) (lf 12819095703)) (node (lf 954873085387358340) (lf 7674593206973476683784) (lf 954873085387358340) (lf 954873085387358340)) (lf 2040053) (lf 1035937872303685672))) (node (node (node (lf 1597579) (lf 9150620983040286703660) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 1103473177566429196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 936849888569327652) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 1695889) (lf 864793391492759610) (lf 1695889) (lf 1695889)) (node (lf 409620) (lf 1130511268944838682) (lf 409620) (lf 409620)) (lf 123160269275294) (lf 8456421387)) (node (node (lf 1777801) (lf 1035937872303800392) (lf 1777801) (lf 1777801)) (node (lf 96114251527134608588390430) (lf 138002266783818) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 60480320979018) (lf 9150620974244193681436)) (node (node (lf 1843345) (lf 123152416637018) (lf 1843345) (lf 1843345)) (node (lf 14027399365) (lf 6124985642184786214924) (lf 14027399365) (lf 14027399365)) (lf 16577781943) (lf 8456421416))) (node (node (node (lf 13221568645) (lf 9150449851752004452406) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 1130534357749841932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 531476438982516818) (lf 7969930279830390702118) (lf 531476438982516818) (lf 531476438982516818)) (lf 3162443)) (node (node (lf 1187981) (lf 1116994970223067194) (lf 1187981) (lf 1187981)) (node (lf 135802102669479) (lf 1103489671851704356) (lf 135802102669479) (lf 135802102669479)) (lf 1013431976714764496) (lf 136347495776267)) (node (node (lf 837755303000948874) (lf 9150620998433449492552) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362584112) (lf 1103492972534120516) (lf 4362584112) (lf 4362584112)) (lf 16040911023) (lf 1116987273641295912)) (node (node (lf 12013887651) (lf 1117015860944126048) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 828752500785184780) (lf 58829979639883) (lf 58829979639883)) (lf 2007229) (lf 136347495776296))) (node (node (node (lf 109960827576452) (lf 954863185017077814) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 1130514567077117972) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 999903583229689918) (lf 136903762026697) (lf 136903762026697)) (lf 94560953106439)) (node (node (lf 12013723795) (lf 954868681233039424) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1130514568285077542) (lf 136352328261814) (lf 136352328261814)) (lf 15906676901) (lf 7822239228152575868956)) (node (node (lf 121506572181645) (lf 9150593983432754987092) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1130525566220091472) (lf 14161584323) (lf 14161584323)) (lf 2023669) (lf 1116994970222805032)) (node (node (lf 56628540153895) (lf 1103464381204840456) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 8191327223218675843084) (lf 6376005711) (lf 6376005711)) (lf 3252619) (lf 8412580083304722071596)))) (node (node (node (node (lf 155659) (lf 1008900880974168108) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 1130522262853320712) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101206729) (lf 828753601236353050) (lf 15101206729) (lf 15101206729)) (lf 3162391)) (node (node (lf 774704907278172292) (lf 1026920779055136822) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879686289) (lf 1130522263792844822) (lf 11879686289) (lf 11879686289)) (lf 53332690034775) (lf 102263910383674)) (node (node (lf 12282159251) (lf 9150620994035402981440) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 138001058758704) (lf 12685107357) (lf 12685107357)) (lf 15504023753) (lf 1026906483659030556)) (node (node (lf 12953313437) (lf 1035953265466703958) (lf 12953313437) (lf 12953313437)) (node (lf 1026937276696404100) (lf 882806691161735176) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8523817079) (lf 116554273030184))) (node (node (node (lf 873787397950750852) (lf 1116987274044571692) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 24741897609229) (lf 134702523580428) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734747664404) (lf 8191327236412815376420) (lf 46734747664404) (lf 46734747664404)) (lf 3244331)) (node (node (lf 1433759) (lf 954865382698156090) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 1103500666297057306) (lf 34638307680295) (lf 34638307680295)) (lf 53332690018385) (lf 136347495645191)) (node (node (lf 50029725442067) (lf 1026930672914874440) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 134705074077790) (lf 106115691405471) (lf 106115691405471)) (lf 1941677) (lf 1116978477951549468)) (node (node (lf 1335331) (lf 125352782102618) (lf 1335331) (lf 1335331)) (node (lf 1712329) (lf 7010429357724455305228) (lf 1712329) (lf 1712329)) (lf 8121139288) (lf 8456454184))) (node (node (node (lf 11074183301) (lf 8265042165009354391606) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1130488178797658132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106603593) (lf 999900283755282474) (lf 48934106603593) (lf 48934106603593)) (lf 3277145)) (node (node (lf 11879456905) (lf 1008908578226700346) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 1130517866685792292) (lf 105015642742935) (lf 105015642742935)) (lf 7181459523) (lf 864776894657396764)) (node (node (lf 1946370060) (lf 1008922871206690900) (lf 1946370060) (lf 1946370060)) (node (lf 532528) (lf 1103512763743715396) (lf 532528) (lf 532528)) (lf 16040730801) (lf 900819985864507432)) (node (node (lf 3020234789) (lf 1035953267077333092) (lf 3020234789) (lf 3020234789)) (node (lf 13826089098) (lf 7453250294686092181516) (lf 13826089098) (lf 13826089098)) (lf 1126034063100707004) (lf 819749696221659180))) (node (node (node (lf 352267) (lf 1035927976699150390) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1130525562193559572) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 972885284000301124) (lf 16711950553) (lf 16711950553)) (lf 102258474024971)) (node (node (lf 1220629) (lf 1026926274868330560) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1130522264866586662) (lf 32439015923739) (lf 32439015923739)) (lf 61029808365607) (lf 9150404801462079504412)) (node (node (lf 4228112411) (lf 1026937271729553492) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 1130525566756962392) (lf 1859779) (lf 1859779)) (lf 2007219) (lf 105558888153128)) (node (node (lf 88859811120682653817520134) (lf 1130493675550572552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449862223) (lf 7231871355800711905300) (lf 7449862223) (lf 7449862223)) (lf 3178761) (lf 900814489246040108)))) (node (node (node (node (lf 548899) (lf 94566456442924) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 1103463281961631756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 999900282681540634) (lf 5839167571) (lf 5839167571)) (lf 3293463)) (node (node (lf 385035) (lf 1116992771199942710) (lf 385035) (lf 385035)) (node (lf 483379) (lf 1130493676758532122) (lf 483379) (lf 483379)) (lf 69825364451415) (lf 105561572507659)) (node (node (lf 1237129) (lf 954873077937373256) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 1130517867491098672) (lf 1564735) (lf 1564735)) (lf 2040037) (lf 1026906483659063324)) (node (node (lf 15101075615) (lf 126450951569494) (lf 15101075615) (lf 15101075615)) (node (lf 15436677314) (lf 999900281473581064) (lf 15436677314) (lf 15436677314)) (lf 8523800679) (lf 116555346772008))) (node (node (node (lf 2483101701) (lf 8412553067204515938358) (lf 2483101701) (lf 2483101701)) (node (lf 26391299260428) (lf 1103492968776024076) (lf 26391299260428) (lf 26391299260428)) (node (lf 9003002018649834406084) (lf 882806693175001126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178801)) (node (node (lf 1187857) (lf 1008908577555529786) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 1103473179177041956) (lf 65425170161687) (lf 65425170161687)) (lf 6510280784) (lf 1026943867054456839)) (node (node (lf 85232590831888008332066826) (lf 8486511190180933402696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 1130511271360757822) (lf 105015911309471) (lf 105015911309471)) (lf 61030076833871) (lf 900814488306286632)) (node (node (lf 3422904355) (lf 8456585306) (lf 3422904355) (lf 3422904355)) (node (lf 1646729) (lf 7969660049559096819724) (lf 1646729) (lf 1646729)) (lf 16711884985) (lf 1117015860944044072))) (node (node (node (lf 188423) (lf 900819989488533558) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1130496974890811412) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 882806693846089776) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 14027202705) (lf 9150620990736868098106) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1130496976098770982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369789603) (lf 1026906483658653724)) (node (node (lf 10537361549) (lf 116556688965716) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 1103500669518282826) (lf 12953526449) (lf 12953526449)) (lf 130857723101360) (lf 1026920777309929512)) (node (node (lf 125905692565667) (lf 1117019159479009382) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436432397) (lf 909828289194442764) (lf 5436432397) (lf 5436432397)) (lf 69826908110942) (lf 9150404810258172526636))) (node (node (node (lf 1400971) (lf 1008906378532306998) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 1103473178237517846) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905947) (lf 999910180299456586) (lf 52232909905947) (lf 52232909905947)) (lf 837764092583575559)) (node (node (lf 10182981046450943836164) (lf 1008911876090445888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32438948806682) (lf 134702523826218) (lf 32438948806682) (lf 32438948806682)) (lf 64878099054630) (lf 837755301054070812)) (node (node (lf 6375858207) (lf 116556689129556) (lf 6375858207) (lf 6375858207)) (node (lf 5704851525) (lf 7231754255613330292744) (lf 5704851525) (lf 5704851525)) (lf 2023603) (lf 105560230330408)) (node (node (lf 126455515504802) (lf 1103478674856214536) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040730831) (lf 7674728321559367811092) (lf 16040730831) (lf 16040730831)) (lf 3293449) (lf 954857685043019820)))) (node (node (node (node (lf 1335429) (lf 1008900882987483180) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 1103466580496564236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 828755800930730020) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 864793389076840506) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 134702523695130) (lf 12550824099) (lf 12550824099)) (lf 105785658223678075989245982) (lf 1117009265149542484)) (node (node (lf 1515669) (lf 9150539933640156676168) (lf 1515669) (lf 1515669)) (node (lf 69823350956063) (lf 134702926594110) (lf 69823350956063) (lf 69823350956063)) (lf 61030076801099) (lf 9150593952646429409308)) (node (node (lf 12953297041) (lf 8456585302) (lf 12953297041) (lf 12953297041)) (node (lf 48933703852101) (lf 8191327221019652587528) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 125351037157416))) (node (node (node (lf 4630683653) (lf 864791190053584950) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 1103500665357533196) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834291348) (lf 999900283486847014) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244351)) (node (node (lf 3288473609) (lf 1008908577555562554) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 1130500274499485732) (lf 105015777091751) (lf 105015777091751)) (lf 15101321425) (lf 123153758814219)) (node (node (lf 102815008776339) (lf 8486529204579442917448) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299262110) (lf 1130522266477199422) (lf 864796144299262110) (lf 864796144299262110)) (lf 13503516619794991923246) (lf 1008900880973791272)) (node (node (lf 12013838499) (lf 9150612004428334268512) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 7453160222693544607756) (lf 14027399305) (lf 14027399305)) (lf 2056413) (lf 1117018059967332392))) (node (node (node (lf 9740061023700435124228) (lf 8412670160794827784246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 1103486372243030036) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 8191327243009885143088) (lf 66526963769417) (lf 66526963769417)) (lf 3187075)) (node (node (lf 1812127763) (lf 7822320312737077985344) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 138001058676774) (lf 12953526455) (lf 12953526455)) (lf 55531914428452) (lf 8412490002516081475612)) (node (node (lf 121506572230797) (lf 1117009263874228308) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570650179) (lf 1103512764146368586) (lf 5570650179) (lf 5570650179)) (lf 811091) (lf 864793387331960872)) (node (node (lf 1026915284114751620) (lf 1103458883646619656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4966613004) (lf 7453340366678639755276) (lf 4966613004) (lf 4966613004)) (lf 3187075) (lf 837764095804915756))) (node (node (node (lf 3020136461) (lf 1116992771199811638) (lf 3020136461) (lf 3020136461)) (node (lf 1450033) (lf 134702523662358) (lf 1450033) (lf 1450033)) (node (lf 51683154083866) (lf 7969930296323065118788) (lf 51683154083866) (lf 51683154083866)) (lf 864791188308672523)) (node (node (lf 14295408773) (lf 1116998268757950528) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 1130511270018580522) (lf 102816351084699) (lf 102816351084699)) (lf 16040911015) (lf 9150449837458353291292)) (node (node (lf 1826975) (lf 7114276950) (lf 1826975) (lf 1826975)) (node (lf 125908377182403) (lf 828747002958528520) (lf 125908377182403) (lf 125908377182403)) (lf 1859795) (lf 109956934729768)) (node (node (lf 26940786663461) (lf 1130507969201946632) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 828753600967917590) (lf 1827023) (lf 1827023)) (lf 3244301) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 286725) (lf 94565114232876) (lf 286725) (lf 286725)) (node (lf 26391030824968) (lf 1103496267042521096) (lf 26391030824968) (lf 26391030824968)) (node (lf 12396644407632502259728) (lf 7674728322658879438870) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260687)) (node (node (lf 702640716170477700) (lf 1008906380545622070) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215908654132681310224) (lf 1103496267982045206) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 14832803997) (lf 102263910252602)) (node (node (lf 10256777044239291965446) (lf 8486529200181396406336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227823600260169882) (lf 1130525563669954602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911015) (lf 954848891365916700)) (node (node (lf 14966579351) (lf 123152416637014) (lf 14966579351) (lf 14966579351)) (node (lf 1026930679425286276) (lf 7969741112153366380552) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2007269) (lf 1117002666804314152))) (node (node (node (lf 1335443) (lf 1035922480751755308) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 1130494775330652172) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 972878685588357156) (lf 48933972254741) (lf 48933972254741)) (lf 3326247)) (node (node (lf 1302667) (lf 900822186095870010) (lf 1302667) (lf 1302667)) (node (lf 3355738132) (lf 1130514567479771162) (lf 3355738132) (lf 3355738132)) (lf 123160269275294) (lf 123151745499147)) (node (node (lf 1777849) (lf 1117002666804428872) (lf 1777849) (lf 1777849)) (node (lf 96114251522628260181950494) (lf 134704134553680) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 60480320978986) (lf 1035913684658733084)) (node (node (lf 1843393) (lf 1117015860944044122) (lf 1843393) (lf 1843393)) (node (lf 14564270277) (lf 6272559594774731063308) (lf 14564270277) (lf 14564270277)) (lf 136356019617974) (lf 125351037190184))) (node (node (node (lf 10000375941) (lf 864791192469504054) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 1103464382010146836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 531476438915366934) (lf 8191327237512327004198) (lf 531476438915366934) (lf 531476438915366934)) (lf 3195211)) (node (node (lf 11879456909) (lf 102263037837370) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 1103492970386636836) (lf 105015642841255) (lf 105015642841255)) (lf 6913040483) (lf 9329164394)) (node (node (lf 837756402512576650) (lf 1117002666804592712) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362584112) (lf 1103496271069052996) (lf 4362584112) (lf 4362584112)) (lf 131407076245678) (lf 94566456066088)) (node (node (lf 15235113123) (lf 123153758896224) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 828753600296828940) (lf 58829979607107) (lf 58829979607107)) (lf 1941725) (lf 8456585256))) (node (node (node (lf 1138699) (lf 100061598629942) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1103496267847827476) (lf 11879702699) (lf 11879702699)) (node (lf 14564368585) (lf 1071961177267748926) (lf 14564368585) (lf 14564368585)) (lf 94560953106443)) (node (node (lf 12013756563) (lf 9150539929242110165056) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1103496269055787046) (lf 1531963) (lf 1531963)) (lf 15369543845) (lf 819740899860201500)) (node (node (lf 8117414155484147122316) (lf 1008922873220038740) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 1103512764549021776) (lf 15235326147) (lf 15235326147)) (lf 2056437) (lf 102263037575208)) (node (node (lf 56628540203047) (lf 1130485978969063432) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 6125057704176870785044) (lf 7449747535) (lf 7449747535)) (lf 3260675) (lf 864785693569187884)))) (node (node (node (node (lf 286731) (lf 1026915279752085548) (lf 286731) (lf 286731)) (node (lf 58827831861283) (lf 1103503963624030216) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399313) (lf 7453250302382673575962) (lf 14027399313) (lf 14027399313)) (lf 3211543)) (node (node (lf 253969) (lf 1035927976967716918) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 1130525562327777302) (lf 864788446912544912) (lf 864788446912544912)) (lf 69825498701915) (lf 102263037575179)) (node (node (lf 100066162565266) (lf 1116998268758081600) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559213) (lf 1130507971886301232) (lf 12953559213) (lf 12953559213)) (lf 2040039) (lf 1035913683047989276)) (node (node (lf 15100797085) (lf 125351439925334) (lf 15100797085) (lf 15100797085)) (node (lf 15503843529) (lf 909828288926007304) (lf 15503843529) (lf 15503843529)) (lf 8121147495) (lf 1008922871206674472))) (node (node (node (lf 1089541) (lf 7084387493895012302902) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 138001058463756) (lf 26941055082509) (lf 26941055082509)) (node (lf 48384216432660) (lf 828755801064947750) (lf 48384216432660) (lf 48384216432660)) (lf 3260715)) (node (node (lf 1695903) (lf 9150539925943575281722) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 1130522264061280282) (lf 34638307680279) (lf 34638307680279)) (lf 53332622901328) (lf 136347495645195)) (node (node (lf 50031738724379) (lf 109958277054536) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 138003608961118) (lf 106115691372719) (lf 106115691372719)) (lf 15906676909) (lf 819749693805658152)) (node (node (lf 2617548835) (lf 1117019159478976602) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 7231790286609372577804) (lf 14027399305) (lf 14027399305)) (lf 991320) (lf 1026943867054456872))) (node (node (node (lf 13221666949) (lf 8486403093894271664182) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1103473178103300116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882133) (lf 1071957877793341482) (lf 66526426882133) (lf 66526426882133)) (lf 3277151)) (node (node (lf 14026940553) (lf 9150593969139103825978) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 1103500666968145956) (lf 135802505322647) (lf 135802505322647)) (lf 7181459491) (lf 954848888546983964)) (node (node (lf 15944663597068) (lf 1026937269984608340) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691389105) (lf 1130534361507938372) (lf 106115691389105) (lf 106115691389105)) (lf 1941713) (lf 954863182198259752)) (node (node (lf 55528357437477) (lf 1117018059967381604) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624688778) (lf 7674638245168773726220) (lf 13624688778) (lf 13624688778)) (lf 69826975227999) (lf 8264961094718503436332))) (node (node (node (lf 614411) (lf 100062672371766) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1130534358286712852) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 999906881764573252) (lf 16711885001) (lf 16711885001)) (lf 125353654517800)) (node (node (lf 5704425491) (lf 105560230510656) (lf 5704425491) (lf 5704425491)) (node (lf 34088820293674) (lf 1130525563401519142) (lf 34088820293674) (lf 34088820293674)) (lf 65428391780391) (lf 819740902544556060)) (node (node (lf 6375596059) (lf 9150621005030519259220) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1130534362850115672) (lf 14161633475) (lf 14161633475)) (lf 2056439) (lf 105559156588584)) (node (node (lf 88859811120685952419553286) (lf 1103473177297993736) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448523) (lf 7969741118750436147220) (lf 14027448523) (lf 14027448523)) (lf 3211529) (lf 900814490588217388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724198492798189612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664867) (lf 1130484879725854732) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 7453340374375221149722) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 385055) (lf 100064014712886) (lf 385055) (lf 385055)) (node (lf 417827) (lf 1130494776270176282) (lf 417827) (lf 417827)) (lf 69825364451407) (lf 109957203165195)) (node (node (lf 1515671) (lf 954873078205808712) (lf 1515671) (lf 1515671)) (node (lf 35738356244535) (lf 1103500667773452336) (lf 35738356244535) (lf 35738356244535)) (lf 1876169) (lf 1116978477548650524)) (node (node (lf 1286289) (lf 1117019159478976598) (lf 1286289) (lf 1286289)) (node (lf 15436726472) (lf 7453367386077380771848) (lf 15436726472) (lf 15436726472)) (lf 8523800663) (lf 1117009263874179112))) (node (node (node (lf 4630585349) (lf 837769593363054646) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1130514566540247052) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 909828290939273254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211569)) (node (node (lf 1140957193) (lf 102261695627322) (lf 1140957193) (lf 1140957193)) (node (lf 531458844581576742) (lf 1130494776941264932) (lf 531458844581576742) (lf 531458844581576742)) (lf 15101321437) (lf 1026943867054456843)) (node (node (lf 85232590957989897477251082) (lf 1008916274808094792) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7084410014100092207262) (lf 1130514569895690302) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 69826438324303) (lf 954857684640038952)) (node (node (lf 6644129827) (lf 136347898544218) (lf 6644129827) (lf 6644129827)) (node (lf 114912455598217) (lf 8191020978444014092300) (lf 114912455598217) (lf 114912455598217)) (lf 1121531563521802424) (lf 123153758814248))) (node (node (node (lf 319495) (lf 954863182332723254) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1130500273425743892) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 936849889374634032) (lf 53332287332425) (lf 53332287332425)) (lf 3309935)) (node (node (lf 1204243) (lf 1116994970223198266) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1103478676869480486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876069) (lf 1116978477548240924)) (node (node (lf 14832345243) (lf 1008922871206723668) (lf 14832345243) (lf 14832345243)) (node (lf 869299194305118384) (lf 1130522267282505802) (lf 869299194305118384) (lf 869299194305118384)) (lf 974947) (lf 1035927976698888232)) (node (node (lf 125905692565637) (lf 126452293779558) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730061) (lf 936849886958714892) (lf 5033730061) (lf 5033730061)) (lf 69826908110910) (lf 819749698637578284))) (node (node (node (lf 1663115) (lf 1026920777310224438) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1130494776001740822) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 972891881070067792) (lf 52232909840411) (lf 52232909840411)) (lf 837764092583575563)) (node (node (lf 10537312403) (lf 1026926274868363328) (lf 10537312403) (lf 10537312403)) (node (lf 105016045559979) (lf 138001058709546) (lf 105016045559979) (lf 105016045559979)) (lf 1892579) (lf 864776896402423836)) (node (node (lf 1302683) (lf 1117009264277127252) (lf 1302683) (lf 1302683)) (node (lf 6778593349) (lf 7453115184498247565320) (lf 6778593349) (lf 6778593349)) (lf 2056419) (lf 1116998268757737512)) (node (node (lf 126456052375714) (lf 1130500272620437512) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695947) (lf 7674755343157132083220) (lf 1695947) (lf 1695947)) (lf 3326217) (lf 8265096202707324796972)))) (node (node (node (node (lf 1597573) (lf 8486529189186280128556) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 1130488178260787212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 828759099465662500) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 1187979) (lf 8412580091001303466042) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 138001058578458) (lf 12550824083) (lf 12550824083)) (lf 15034212558) (lf 6040502283)) (node (node (lf 1777813) (lf 954873080621727816) (lf 1777813) (lf 1777813)) (node (lf 34638576148527) (lf 138001461477438) (lf 34638576148527) (lf 34638576148527)) (lf 61030076801067) (lf 8486529180390187106332)) (node (node (lf 15100780689) (lf 136347898544214) (lf 15100780689) (lf 15100780689)) (node (lf 44535120437257) (lf 5534689831825006821388) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 126450683002920))) (node (node (node (lf 9463472261) (lf 8265006136212335362102) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1103503963892465676) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 1071957877524906022) (lf 52232775720983) (lf 52232775720983)) (lf 3277119)) (node (node (lf 5435957257) (lf 1026922976333479994) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 134702523777060) (lf 105015777091735) (lf 105015777091735)) (lf 15101305049) (lf 1117018059967332363)) (node (node (lf 6862900449933387776138) (lf 1026930673317609544) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 1130525565012131902) (lf 864796144030826654) (lf 864796144030826654)) (lf 13503584176538449985582) (lf 1026915279751708712)) (node (node (lf 11476983971) (lf 1026943868799320160) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7674521151578461880332) (lf 1663051) (lf 1663051)) (lf 2056381) (lf 125352782102568))) (node (node (node (lf 9740205138888510980100) (lf 8486457137089800208438) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1130507970007253012) (lf 7449468971) (lf 7449468971)) (node (lf 12691792317210438565960) (lf 882809992917844030) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3219847)) (node (node (lf 10134659219) (lf 900825484630753344) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1130507971215212582) (lf 136902151184567) (lf 136902151184567)) (lf 6778552356) (lf 774704904928591900)) (node (node (lf 10537312397) (lf 116556688998484) (lf 10537312397) (lf 10537312397)) (node (lf 6644392003) (lf 1130534361910591562) (lf 6644392003) (lf 6644392003)) (lf 811059) (lf 102260621656104)) (node (node (lf 125355399856260) (lf 1130480481410842632) (lf 125355399856260) (lf 125355399856260)) (node (lf 5369266188) (lf 7969903243938975268876) (lf 5369266188) (lf 5369266188)) (lf 3195139) (lf 9150422824656682041388))) (node (node (node (lf 80999653353768227677749252) (lf 100064014581814) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 138001058545686) (lf 35737416605737) (lf 35737416605737)) (node (lf 51683154018330) (lf 8191327254005001420868) (lf 51683154018330) (lf 51683154018330)) (lf 100064887128118)) (node (node (lf 954848892909928580) (lf 105561572720704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 1130514568553513002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2023655) (lf 900805693153017884)) (node (node (lf 10671579287) (lf 136347495645270) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 828752500516749320) (lf 117111478853765) (lf 117111478853765)) (lf 1859763) (lf 109957203165224)) (node (node (lf 22542605918217) (lf 1103489669972656136) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 936849887629803542) (lf 1958095) (lf 1958095)) (lf 3293453) (lf 954857687458938924))))) (node (node (node (node (node (lf 548869) (lf 1116987273641639980) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1130517864806744072) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 7674755344256643710998) (lf 14027448521) (lf 14027448521)) (lf 3293455)) (node (node (lf 774698310208405636) (lf 8486529194683838267446) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 1130517865746268182) (lf 11879702701) (lf 11879702701)) (lf 123160135106716) (lf 1026922976333217803)) (node (node (lf 84023517546408279781031942) (lf 1026926275271098432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 1103512761998884906) (lf 12953559227) (lf 12953559227)) (lf 16577781927) (lf 85767947468828)) (node (node (lf 14966841503) (lf 1117015860944044118) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 828759097586614280) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007253) (lf 109959619084328))) (node (node (node (lf 1597587) (lf 1116987273641803820) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1130496974353940492) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216547396) (lf 999900283352629284) (lf 48384216547396) (lf 48384216547396)) (lf 3162411)) (node (node (lf 1433739) (lf 8265042167208377647162) (lf 1433739) (lf 1433739)) (node (lf 294932) (lf 1103496268250480666) (lf 294932) (lf 294932)) (lf 14966964382) (lf 126450683035659)) (node (node (lf 972878684649324680) (lf 109959619199048) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691405495) (lf 138002669437008) (lf 106115691405495) (lf 106115691405495)) (lf 58830449360938) (lf 1116978477548781596)) (node (node (lf 15101075601) (lf 123153758814298) (lf 15101075601) (lf 15101075601)) (node (lf 1646789) (lf 6493920523659648335884) (lf 1646789) (lf 1646789)) (lf 8121139288) (lf 7114276904))) (node (node (node (lf 11074117765) (lf 7822320307239519846454) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 1130485979774369812) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777753) (lf 828759099868315690) (lf 1777753) (lf 1777753)) (lf 3342673)) (node (node (lf 14026940557) (lf 8412724206189379584058) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 1130514568150859812) (lf 105015642841239) (lf 105015642841239)) (lf 7181475939) (lf 774704900767809564)) (node (node (lf 1286173) (lf 1117002667207360584) (lf 1286173) (lf 1286173)) (node (lf 532542) (lf 1103500669115629636) (lf 532542) (lf 532542)) (lf 1958097) (lf 837769590141796392)) (node (node (lf 1351717) (lf 1117015861346893920) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 7453232280287582666764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941693) (lf 136347898544168))) (node (node (node (lf 106507) (lf 1008906378532274230) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1130517865612050452) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 909834889216999492) (lf 16711885013) (lf 16711885013)) (lf 94567328481320)) (node (node (lf 14161240211) (lf 105559156768832) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 1130517866820010022) (lf 34638576115739) (lf 34638576115739)) (lf 9003074083391570215076) (lf 8264961085922410414108)) (node (node (lf 1302559) (lf 8486529211176512684116) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1130534362313244752) (lf 1663171) (lf 1663171)) (lf 2007267) (lf 900825483422728232)) (node (node (lf 88858040197222780681601030) (lf 1130488177992351752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 6494001592850987663380) (lf 6375989323) (lf 6375989323)) (lf 3285391) (lf 9150449846254446313516)))) (node (node (node (node (lf 286739) (lf 94565114265644) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1130525561388253192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322158224) (lf 882806692369694746) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227927)) (node (node (lf 647185) (lf 9150620988537844842550) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 1103512760656707606) (lf 1466419) (lf 1466419)) (lf 69825498701911) (lf 102263910547514)) (node (node (lf 1237141) (lf 105561572851776) (lf 1237141) (lf 1237141)) (node (lf 12953559197) (lf 1103489672657010736) (lf 12953559197) (lf 12953559197)) (lf 1892553) (lf 1116978477548617756)) (node (node (lf 1581215) (lf 1117018059967332438) (lf 1581215) (lf 1581215)) (node (lf 13826064578) (lf 936849886690279432) (lf 13826064578) (lf 13826064578)) (lf 8121147479) (lf 1026937269984591912))) (node (node (node (lf 872488965) (lf 837769592020877366) (lf 872488965) (lf 872488965)) (node (lf 26391299309604) (lf 1130507969470382092) (lf 26391299309604) (lf 26391299309604)) (node (lf 119311307415701) (lf 828759099599880230) (lf 119311307415701) (lf 119311307415701)) (lf 3309867)) (node (node (lf 1695919) (lf 954865384040333370) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 1130525562596212762) (lf 34638307581975) (lf 34638307581975)) (lf 6510329944) (lf 8456454155)) (node (node (lf 50031738740763) (lf 1117002666804461640) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 134706147819630) (lf 106115691372703) (lf 106115691372703)) (lf 1957999) (lf 837764092583575592)) (node (node (lf 2885984291) (lf 126452293746778) (lf 2885984291) (lf 2885984291)) (node (lf 1777865) (lf 7453151215494289850380) (lf 1777865) (lf 1777865)) (lf 16712130777) (lf 1035951066443415592))) (node (node (node (lf 13221798021) (lf 900819988146356278) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1130494775867523092) (lf 1433647) (lf 1433647)) (node (lf 53332287348809) (lf 8781505956480817807402) (lf 53332287348809) (lf 53332287348809)) (lf 3318163)) (node (node (lf 1450129) (lf 1008908579568877626) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 1130525563267301412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15504023779) (lf 85767678656540)) (node (node (lf 1946320908) (lf 1035944469373567060) (lf 1946320908) (lf 1946320908)) (node (lf 12953575609) (lf 1103496271471706186) (lf 12953575609) (lf 12953575609)) (lf 1941681) (lf 100061329932328)) (node (node (lf 6778331173) (lf 125352782151780) (lf 6778331173) (lf 6778331173)) (node (lf 113263322349706) (lf 855785093665898508) (lf 113263322349706) (lf 113263322349706)) (lf 69826975227967) (lf 8412535047308448284716))) (node (node (node (lf 1155211) (lf 1116992771199778870) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1130488178931875862) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 1071964475802632260) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 126453166161960)) (node (node (lf 5704491029) (lf 1116998268757917760) (lf 5704491029) (lf 5704491029)) (node (lf 34088820293658) (lf 1130534359494672422) (lf 34088820293658) (lf 34088820293658)) (lf 64878568857698) (lf 837755299711893532)) (node (node (lf 4228112407) (lf 1035944470984310868) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1130534363252768862) (lf 15235375299) (lf 15235375299)) (lf 2023651) (lf 1026926274868150312)) (node (node (lf 88859811120685952352403462) (lf 1130494775062216712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712335) (lf 882806691967041556) (lf 1712335) (lf 1712335)) (lf 3227913) (lf 900814491930394668)))) (node (node (node (node (lf 1138821) (lf 1008900881645305900) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1103464381473275916) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 8191210137324945391642) (lf 5704933443) (lf 5704933443)) (lf 3195163)) (node (node (lf 647199) (lf 1116992771602710582) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1130496975293464602) (lf 3959873587) (lf 3959873587)) (lf 69825364451359) (lf 116554004594699)) (node (node (lf 1777815) (lf 8265096218100487585864) (lf 1777815) (lf 1777815)) (node (lf 69823350956091) (lf 1130525564072607792) (lf 69823350956091) (lf 69823350956091)) (lf 2040009) (lf 8412724189696705167388)) (node (node (lf 1581213) (lf 126452293746774) (lf 1581213) (lf 1581213)) (node (lf 15436726466) (lf 7674728314962298044424) (lf 15436726466) (lf 15436726466)) (lf 8523800631) (lf 116556688949288))) (node (node (node (lf 1409392645) (lf 9150422830154240180278) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 1103496267310956556) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 936849888703545382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244337)) (node (node (lf 3288473613) (lf 1116994970223034426) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 1130496975964553252) (lf 105015777091763) (lf 105015777091763)) (lf 123710025179345) (lf 1117015860944044039)) (node (node (lf 85232590957989897410068490) (lf 9150593976835685220424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 1130517868430622782) (lf 864796144299327662) (lf 864796144299327662)) (lf 69826438324271) (lf 94563771711528)) (node (node (lf 11208532131) (lf 8486529217773582450784) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 8781316788803793485836) (lf 13490495625) (lf 13490495625)) (lf 2056379) (lf 1035953265466703912))) (node (node (node (lf 1122313) (lf 954863182601158710) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 134702523645972) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 972878686393663536) (lf 66526963769429) (lf 66526963769429)) (lf 3342703)) (node (node (lf 1543675923) (lf 102263037968442) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1130500274633703462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6778798148) (lf 85770363011100)) (node (node (lf 86322065875085) (lf 1026937269984641108) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1103503968053215306) (lf 1597507) (lf 1597507)) (lf 974931) (lf 100062672109608)) (node (node (lf 94569074278532) (lf 1117019159881777254) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436383245) (lf 972878683977744396) (lf 5436383245) (lf 5436383245)) (lf 69826907979838) (lf 7822257251347178405932))) (node (node (node (lf 1155085) (lf 1035927976699183158) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1130496975025029142) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 999913478834339920) (lf 50033349713947) (lf 50033349713947)) (lf 94567328989228)) (node (node (lf 14295408787) (lf 1035933474257322048) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276715) (lf 1130507971483648042) (lf 105015911276715) (lf 105015911276715)) (lf 15504007335) (lf 8412580074508629049372)) (node (node (lf 1302679) (lf 123151745499222) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 7674476113383164837896) (lf 55531042054213) (lf 55531042054213)) (lf 2056403) (lf 105561572507688)) (node (node (lf 126456052433063) (lf 134702523547656) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972619) (lf 7010456384819777716246) (lf 14966972619) (lf 14966972619)) (lf 3178765) (lf 8412670155297269645356)))) (node (node (node (node (lf 1204363) (lf 9150611975841031946284) (lf 1204363) (lf 1204363)) (node (lf 837765199746654346) (lf 1103472078054785036) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916691) (lf 855785095276511268) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 1302673) (lf 864793390150582330) (lf 1302673) (lf 1302673)) (node (lf 837769598262853778) (lf 1130507970409906202) (lf 837769598262853778) (lf 837769598262853778)) (lf 123160269275294) (lf 123151745466379)) (node (node (lf 12416360585) (lf 1008916274136924232) (lf 12416360585) (lf 12416360585)) (node (lf 69823216705591) (lf 134703329247300) (lf 69823216705591) (lf 69823216705591)) (lf 61030076604459) (lf 1026906484061798428)) (node (node (lf 15101075613) (lf 1026943867054456922) (lf 15101075613) (lf 15101075613)) (node (lf 48933166948361) (lf 5682263784414951669772) (lf 48933166948361) (lf 48933166948361)) (lf 16712130791) (lf 7114244136))) (node (node (node (lf 10000343173) (lf 8412580088802280210486) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511141) (lf 1130525561656688652) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470487) (lf 7674728331454972461094) (lf 52232641470487) (lf 52232641470487)) (lf 3309887)) (node (node (lf 5436219409) (lf 1035930175722438714) (lf 5436219409) (lf 5436219409)) (node (lf 135802505339063) (lf 138001058660388) (lf 135802505339063) (lf 135802505339063)) (lf 15101305041) (lf 126450951569419)) (node (node (lf 711654513434574986) (lf 9150611991234194735176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 860289795624386718) (lf 1103512763341062206) (lf 860289795624386718) (lf 860289795624386718)) (lf 13503584176538181550126) (lf 1035922479140667432)) (node (node (lf 12013854883) (lf 9150621011627589025888) (lf 12013854883) (lf 12013854883)) (node (lf 6107521091) (lf 6272586616372495335436) (lf 6107521091) (lf 6107521091)) (lf 2007277) (lf 1117019159478976552))) (node (node (node (lf 79791760605864921497911300) (lf 954863183674900534) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 1103489670777962516) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 909831590682116158) (lf 123709622493385) (lf 123709622493385)) (lf 85769020735499)) (node (node (lf 10403094675) (lf 8412670166292385923136) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 1103489671985922086) (lf 16711622839) (lf 16711622839)) (lf 15369789637) (lf 9150359765465805717532)) (node (node (lf 12684861581) (lf 8412724220483030745172) (lf 12684861581) (lf 12684861581)) (node (lf 1614019) (lf 1103500669920936016) (lf 1614019) (lf 1614019)) (lf 679987) (lf 1008908577555300392)) (node (node (lf 125355869642884) (lf 1103463281693196296) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 8191264172823892541452) (lf 1695823) (lf 1695823)) (lf 3219847) (lf 837764097147093036))) (node (node (node (lf 95118293082253) (lf 8412724203990356328502) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 1130507970141470742) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 50033282596890) (lf 8191327260602071187536) (lf 50033282596890) (lf 50033282596890)) (lf 100064014286859)) (node (node (lf 1237015) (lf 8412724209487914467392) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1130517867088445482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781927) (lf 8265042150715703230492)) (node (node (lf 12819095707) (lf 8456454230) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 828753600028393480) (lf 125908377182341) (lf 125908377182341)) (lf 1728691) (lf 1008916274136809512)) (node (node (lf 26940786663433) (lf 1130511267736879112) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 999900282413105174) (lf 16040845519) (lf 16040845519)) (lf 3162383) (lf 94564040491052))))))
set_option maxRecDepth 524288 in
private def p24126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d41f680b09acb09cc15e4d639abe026a106c20d0135358632c860e9abf183c6aec6590c05083610686049a7b09cc69e8d5b836e18e628081f28507026c30382830bd317a431c4d59991e154a6aacd55155e05c45374d5582d205b4546400984ae09fc68686330012014c2ed8a770c4e32dc108851f1505353e034806b152d351e05f80bb140d34f6139806f1a7a047c2de85b90b6e09140bc833b067e0d0415d82cb018602c46a08d471aaa2bd453e8b0b153a09740b4806907be01bc0298d0d0176353c4fc4d57952e05a453b4d559616355455f4d0580de05746824d55844e2bd26a4c65b0c15351e13985b7067e0aec6a4803d1a8d354e01e8d518a1e018a6a7c03d010d342602d809b1a1217aa6a6c273057607c26a5c6530c3535262de85b904e601bc69e82450b6e0cec06181970105351e55f8d45961608044fc4d3f8e821d14298873e9a7b16dc0de82229a6f16dc1a682bb066d179e15483411a75047e08f8d2b163108362f386110201047e106811f0b7a16e413d824504de0af45984d2384a601542db809b1a1a180c1a085e3066e187c15481e6841b05e41064d0780de0212304c6090c3920766838d0d16ce340c68d420d9a6e047c1208b191a7a2844691820d03fe2074577420d9a6e35045588d23055234f45088051023e090458c823d1612094469f85db0c16187468a8aef05962a441068d4382d2040269fcd231a6e047c1208b191a7a284405d8051047a2c2412882250b6e15e42b685eb0c66016c69f827f00620d04536833b023609cc16a4d4182a63492691c5b71a460cda69fc051021e016c0188a6c9a7b04845984d3b84fe32cc0f34d398cb6187269bc11f1a6b34ac6984d338cba185a698c5bd0b7216dc124824d00e609bc697c1b9044534b632e86009a5705e42db82691a530d4419d411f823e2cc2692c5b71a3f01c40a0411f823e0af267fc5db0bd6016a15ec5b702f20d3c19d41df82fe339208fc5b71a220ce458481df04d22c641138ad10452290c1398aef0362093c05582a9057a2a4402381d7004a3394558816901b633fc68f811f1421347e02a81ff0202079c68ec6110ca6188267fcab101b605a402a8a6d0242284401881ff017633a6080805b0c16182632d85ea8a17197430441df99fe2cc41a68b1902f2077c28585b703b22b440fd8aef19d20aec19f4cff82f216dc19d8ce983be142c139826915de2c640fd81d915a10ce62db80731a39083606a80db19d1082e2f4862283bf1d1439c81df030e33fc5b741df83be1d042db872f0cce347c584820b041a198c3328745067215e42b683131a460cdc19d82a904e609a457782d51632079c30f85e30c06349404d80bb1a4f04845084d259a061762691c34f16613486311809b0bd2181a687c5b71a1d347e2db8d1d84de087a68dcc8f16dd0ce619c8ab102d22a440efcd19166107660ec801b03bd34662db82bd1a230d3c19b433982ce0244046850b067216dc0388141028a05440a38153003200945368a43006e01f42fc85df0c6a34440ed81cf15a134460b38095011a16dc688833b06820d4413f8b189a2f01c46874d158362079a688c167014e02bc6888d13894e2dba688c5b702e205b45488ab11a1f03840a24d0d84fe342e04d86331a13196c2ff4d07817e09fc31985db0bfe026c1f08d009a0b01140414d0387ce340665b8b5c99ff124c39b4cfd8b6e33ee04f80a1067d33c613985b3836e07c2285ccf10a1616cc5984cf984e633de0db81f299e333c441588270a12208c67ac4c919e7164c2774cf186263334678858f101133c628584470b4d142e289850a99df0d7c1c94ceb803a00a40eb450b8a1620ac28488230b2633aa676c043076933ae41583130ba933a66728ab099cf164c2ea4ce58b6e33860388144904b0fec253450b99ba33843f7850b104a338e2c685a899c32db466fc453101133762c585a899b70fec26143398626208419c881f199b162c2ea481d85762cc219cc33908d6336c2b6856519990ce64068821102a12345b78187103a02bc2514337867202ac19b4cdb8f9e20841898cd98b2e175266bc5b704ee1514663c0ad067520760c38cc7103a0cfa0e0c1bf0382160266ac46719a7160c17085b4903b207440f88030b1e2054668c4510b55207666884471006122423387f70826143440e8599088533462d08ccf8b06333616f85b4999716842c182dd0b69331e66387e319930c4c1a34cc78626122419388210f9e33162cb85d69987033c1464cc184de086a65fc26d043932f62258cbb8826109a65cc019004e0e0a0ddc1bb037232c211dc1b90476086a65bc07507ea0d9c1e74cb5850232ce30e865b0c650c0e2db8309060532c62db8302830b0fec0c2849e995f194c3084cad815200aa655c3f5071d32a603a8a0f07ee0f3a653c3ff016132961f88ca382f6127a650cc8f1925327e1dd8062993b02ac0d44c9b8b6e235a64cc0cb00c5325e1db8062992b12fc2e54c93940611d45074c918b6e22d21e4c07506c20f22250c3ef07460d7c1c8449d894202b424e43b5819a0ed40314c8f82f612ec1f884a2991b0fbc1d6839087930fb41e44c8b878211e2644c3c108fd039e073813e883f16442d5441d883a107c0154c878b5615641504c85837a09b40fc4c838916320620d847890933204424845b10cd320622884531095) (q (ReplayFast.packedGroup 6 0x15dc6df8b3b086a22ac45a8199119522d62db8449116936fe2db8b1d1182326c6df88cb091a127459e4dbf88d6370c17141818b6e23040c08c9a9b7716dc4608c9b01be33940c0c1811b822cf2585c5b70f620cdc6dd817f067e09cc1348dc51b7e2b6c58581fb157d37162db8ca1066e370e2db8c9b05c2337446a4dc1892622d26dfca9d1b7b05e469581df1a82009400c8d3103ad01960328ad685df14040fb4297852e0bba3d8c5b70ec21ec43b987c51b730c5c1a347b18f6236e454f8dbb869e2a726dcc6710b6e36de0ba819702811ec63d880ff0b6e1d843e285790ada0c4c18f875705b60b4a6dac60701352a2e54f866514fd1ec66d981150b6e1d841498db3054603ac3388a6f02ea05042db87610f8a16ec2b28577024a065c0cc8a8b086a1dcc3d88793062e115c53f862b0f8536ce53e8da38cca2a726cbc293054534161118af690830d042db88411a0a326a6bcc5b71af135ee2db87db10520c5c3f24d799082227a687c5b71a1e1f6a6b6c0550b6e34540f38d79152d351e54a8a9f0af215b42db8a6f05b20abc42088349a7f0d3454e4d0f90520c7c3e8484190820c5418f890e9083225418b88409a0b0c6441a4ca99a2a0c641424c938b2a123c2eb4741966a0fa45a0472f80e216dc397473d82fe0cfa397c221043e00940558ce48ccf05d46a0466582fa343a0abc0710b6e037c0ab81428cc70a5c18f82ee8a73030c68241a784f60c4c2dc85b7034e047c12b85390e8a1cbc39c87410cca198c69f8da30a6a1d0c65b858b0aa6143c284873d098e199c6498ca185260bba649c12f1a1602ec6504b27952e147c55246678e7216dc39785bb0aca15dc0648063007e010c21c82930e6a10542b0453984f6069c33b853915b607ec0ff8abf13f2032413d85b91ada154a0d3c5390af215b42db827702f20cfc59382d5034e2b6c0ff811313f1125664989e6834f0ce40bc856d0af209dc2db833f0a722c9c16a8d0f1a9e32a419d83410e8a1cbc39c86670cc6351c2a280b109d202cc0cd81a71af61b1c2518495025a2aba6a3c3df07f20fcc1ff8d191a1a02fc5b18b5108ea2aa268cc12f092e2aba593c5b704ee05e419f853906720b2c27d854503e60f7c1f983ff004a077c6a78d550b6e0cfc165833b068229f40298af5164e094405f8282995309441298ad2901f0f9c6d3463584022ad229cc27b0a7218d403247df89f6151229cc5390c6b09dc15e462b8b6e0b8416f83368a73048429c809102ce094c02a83390b6e18d440787410fb620a40ff8d9d025e125c4f889e70362339410880250032009c06a80df0c56076c65489e10cb2139450185e113fe0d6401d80148c6b14e4048808d023e0ce468c82bd014e02bc3ef8d5713e207fc31a47df84a6078402a851f0fbe07fc69f84e91a2332dc65a47df82ce27945018169079e279c0138ce48a73047c1298055067234643ef8d111b6607fc090811b13ca27c44f0806b0362035c08086110ca618b429c82111a8e365a310c10101b6035c525453980aa1814310809b0a7207ba6d9c7df023e094c02a87410cca14d465b8d0b0242365a688c5b7055234426d5c2111a5b026c69686288c4f196c31347df8e8a07ec2db87df1b230a4c1504a219b22288451345e3996e2bf22edc05504ae026c30185e30c3e17fc2ed86331b55348e039826f0b6e087c11182250356348a6d5c5b71b5634526d8c6590c3d36be0808a769b4b02ec05b89dc9b2f02ec6cb851f1405368e2868d3e9b3b07ec0ff89ea9b2308b41148ab68bdf19642f74d7380aa07fc6c840659a3219dc0328da30b7229d46d28d9c80cb16dc032806900d62a54569817f1ae5367633b8a751b3a014c08f8da904ae16dc04d86030bc6183c1a78337055204026d6c51f15c536ae154833706820a126d4c3e91b4f32dc5714da582e235645764da38176368609089ee9b3b035406d8d9c9b3f02fc04d4d47817602dc6a38d7513b936760ef8a949b3702b419f4d9980ea0f2a6cbc339016602ec05b89f1144e00f46cac06f010d18d619c817f19ca037c5298d25028e095c6a08a27006e01f42fc86350501364e21e897a9443089c5104d918062016a6c7c5b70af215b40bc82bd05aa0cfa685cd0b050136361548d149b1720945b14d89808e020a6c3c06d1b0e01540c18825160a16dc0b68d890136343430183410bc60cdc30f82a903d936260c18825160a11d40b6806d00aa177c04d8d87817633f608989f08bbf089403680550b6e180430185df0bc6185c30f81ed03d20aa40078cfd067e04cc053814700f602245134d858cba18a26aecd5d0c3d360e02a8d76996b2b8c5018d77017632d26c0c06f007a020a6bfc5bd0b7600f401f81649aeb0fb46ba4d7d8c06026a6bdc1831a1e16dc19d833f06820aa414286330bb617fc30e809b03da04bc54a4d798356088a6bbc1b103d135d603783ca9ae733941378d71804a088a6b4c26f044535961f48d3d996e2c42687c0711a1d00260358229016e002233bcd3d1a620ce46b2867715e928b665b8aa48cef35a408f8d3d1aca34c413985b702f20cec19f82cb0cee28b26b7c05b000604026b6c041193d19de53e8d6d02d2014c05b82290682097403586771ade02c41ef82829adf16e406885528cef01d433b851f164535b654e8d6b832e349231ac65d0c6935a66b28b0a9acf) (ReplayFast.packedGroup 6 0x5ec6f68df1153e01a400481ff03fa2c7458683531b5500260ba8df1153e0a0c07f80ab02f637b41a18def163a00240ba8cb3153d341628f8af6996732dc59a84750ed900260ba8a9f00d234140b3809f0156029402885b703160d4c6e580bb04a632cc5a083eb1a1a089410f8af70012089c5178d89158132ce12980ad0156151427481e910e332cc142434381fe05d4055887102f60d0c6c78a9e868701a44388341050603fc0558ded068607fc0fe8d8f1b57059c04f80ab00a234145868ac1051a35e431085491ba6089457b8a2f1682096405a83eb1b550d0e05580ff10e237b414180ad014a16dc6f88def0686094c12c82611be6372a1a1cd0501b601a40b380ad00a20d0c59b80bd07c6026c2ff86010c06196c32e86590bd6177430b861f03d213a465b8b3508ea04cc0a38de706ae001c6fac3910732017a6f3c09f014a01446f38014868734140288df503d2188c3278cb7166a0f9c1a14df5815a182e274860a868701a40b380510c0e026c05d83429bdf34140b380511bea37bc0f34df5815a02ac05285b704a609641308b0d1be72bdc5a082231b7e00a4517854b079e2cdc1e98b349be303fc0558d8e9bdf188c32786131a6937b66c78b3c90e30d0414180ff02ea15e42b68313055e0b64438889902f6369c6f645fd80d2097c05580a500a216dc174812d160a088c10f8dbf0356089451f81e7016a00bc03e85fd0c4537b62db87591baf0c5c3a34da780d2097c0b3809f015601440ff81fd162e2b3c1468d790c4215241128551160a28fc5b78b6303620ba405a83e51a5a083a55ac4a9080922660bd8aae90e321041578dd710e205d465b83c1154921c66eb882f062e04b4376818d110a122c438482f8b6e20e4249882e850703fc0ba80ab0af215b454a8d8f02f60b6456e8aed0506203c23a8da6901f16dc6eb831506322312141c17b15da203c05580ff1b1e2b742bc856d05b205d454a806902ce02b405280510b6e22645698223043e00a411283cf15c611d4451828915ae02ec12a8282914716dc41d88fd063e226a44cc17b15da02ac07f8d8f15ba05d454a85b705d22ad4451889b0926226255ac0ab01fe363c56e825b02f62bb4407818b156a2b5c1a98ada956b05d454a806902ce027c052805101760a0c1128229044e28946c48ab49bd701440fe803300b537a62f786369bcf00b40178085145d341605580a50b6e06ac0d88d049bcb2c246bc8ad09bc702b405283ca9bc3096c1288b0c9bbf02b405583e90fbe2dba527c51f16b1055e0178031144a055c5274ddd84c62c226edccb7166937662e8853e9adf02b405587de99d301446b7864f0c46079c007800519d135be02885f30c2635ba681c3eb1a0535766ae81ec9baf16dc43e83171061375604d83230c0a194c31e4dd39af22bdc05680a50a922d0428f8dd187962cd26e7cdbf143137361f38cb71505372e58682af14f137262db82690e79371e06d816900d60ba415781311a6a18666b086189a5f210444f462f8c0e083c327862e957716dc55d8af10c7f01cc6974321836218fc190832305d217442a48ab08c7f18ec31f86590c9e187c30381ef013613a41f58d0304d615126e2cdc5156135e60dc8d789b8b0ba45844dc3837209226e0c26515a536fe03785b70472087a6ddc047047a06e40eb4db795e20ba45864d7b80e619f26bcc5b700e608d41104d4d836e35326a2c051016a01f402e85ef0bf534d606d81009a1f0ba41074a4b8836122c23d47b1891626f2101c5b702fe0786134833a83bf01ac10741418aca06043d88a4b0282199403885bd0af215b42dc81751a8234d416c81e10cfa092413d8202828315943328a4b03be1cbc03887b1030215e42b685b702ea05046a08abf032e06546a282d9158235ec5108d0f1575351669582bb157607fc55a41df8aca06046a281d70cca15e42b68025036e077c16c4d4784fa0d2a6a2c0710b6e00640ba81449a1f099c1464a4b8aca01c43d881c7149605d46728d41004a32840e58828955b0c5c1a24a4b99ba1ec40e385650cca01c40c080570b6e05d46728d41004a2ab40e58ca110521f6c4138a4b05ba1f92650c5bd0b7216dc126824b161709941114aad8af215b41698d2b1a89292e18b8ca08cfb16dc33e462d8ca618b22b2c5651496046c54e4a5587de1ca61af838e8bfb193c2fe4621818a0904146460b87560e522b2c18105521ec40758a9d05b60454090812514de279c55680530062159454f8d4702de1884305865b0bd61ca454c8a5500ba291e05e8a4694ab0e84523c55115511ca605d805d07420e7c5548aa30a0212822b2c2bb1a561592362c06f018a09046c4468b9a562a6233ec1bd04da088a2b2ca9503fe2a62251c26703e106062518b0b030221046bc85bd0b721594525866502ea33946a08a47004a28541578a59149e0d4c0f8826d14aa19f452945658d16060418f86c5108235e42db8db70ac919f612482291a1d15963458181063e2c2c4208d79153a16ec2b28577032e1ca4092843501de25ca251c181108235e42db889510f219f40cb818f034a0504440848d155e0fec2514b0b81d6365c345c68b030221046bc8b0b155e069424e4b0b8b6e23046e08c9a8d1716dc3458b0b02ea0502585c1811082065c6bc48b584ce16ca0c0cca116162a7c2db868b1b7606040a085bb0aca))) (q (ReplayFast.packedGroup 6 0x2d451441b5919609dc05780a708ea3744465827504d6093c05780a708e611d40b6812f00d206d41e58abe878b0f1404d4abf80a22d445888ae3017a0f8c0d881ff01360d0c30086030cba1964314861f0426079c26482b0836b232c13881b4950f34ac5884a198b7a16e42db8073043e088c05881b91431232e1fe88b989f2151215ec00300b904be09788b9057a09dc4658b3c857b232c59e82bd165922e644f88b908ea2cd413b82bd164529fe1e98a3e919701a400485bd0b7216dc1748b0500e619f4138821f1196088c5768b59035606e412f8acf03fa2a1c53f8b62950f014405e83e1068613a41fe8544917311d40978069001216f42dc85b705d234dc039867d04e2087c11181ab0372232c45c8a7f87de02c42a58a19818e0932465c5b700e609c4111802907f20f3a45cc05116a22b8c56383fd017a0f8c12f81fd0a8a13a41a1489f80ea0fe41e545cf813607f401983c58c0617bc02f400982ea0f1405d80b5017a002454c8a1d155235d42a58abe8013002405680ab0b6e05e40bd8d990b9e1f7c44f88b9167a2d645b782e9025922e644f85cf015a36640bc85b71172230446288cb0ba23482465c5cf0b6e22e446280ab015a00241e280bd0fbe05dc5488b67116210f42478b6d098222ea45cc89f015602b400487df0b9e36640bc817705d229fc5a08b350a3e22e46c98b3a917305e405683c5017a227c1748a19166d227e05580ad00120f1405e87df0b9e05ec0bc81771af62bdc53b8b0516122bfc2e8897f087a2c0c1d488418a020e522e7c3c5016a02f40568d9902f605e40bb80091af602ac2db8d6d1a6e173c17487df056621045ac85d1113e2d5421e88b8913f02b41e280bd1b32210450c8b50908305ec05580ad00121f7c1598d7b1a6e05e46b682e902ee15e42b685b708ea147c5438b6b1922063c0c8889f1196210422882d305be2352543c3c5017a05ec5b180ad1433027c1d484c1081d173e6e68a191aea2a1a1e2c009015a02ac1e28cb70fbe2afa1e2c175001235ec6a78167015a02ac02885cf02ee05e40bd8dcb1b12026c30086050cba194c30b86290c8a19343ef8cb71ade32cc1e280db026e0ba41758b3d166a147c1e389b306b60d742e6c5cd0ac132ce5488cb3168135be57b85e314ee2c1458485d105ce26ca659c0db05d204da64dc00700b90f1653f8a83078a0f1a527c5d1149d173e0ba80091af6353c0b380ad015601440bb817902f635b46e58d371b12026c30086050cba194c314863d1ade32dc1598dcd05d206cc5ac84730ba2326c659832483670ba42db851f08ee235c10985cf03653736546847515050ace1598b6e9adf35bc0044dcb9b96096c12e87df1681372e6bd8af70fbe29c26d5c399071d369e2f183e9161133fe5388cfe9b1302b405587df1a06377c3704d6d967a32dc23a8b349a6f178c23a8b049a43147c59a4cff95ee09745a04cb38a3a0ab255fc0091af605d455dc141156f2c9c55843c78a3e0f1a538c25b1bb9110615481f0887f34dc59643c584b60ba40088013026e0f1410942b388ea3402156c2b3055a1582173c5d101b611d428d813709360b9c220843f0ac106d623a85e2836706d40d9856094df0d742e682eb0ac1291e2ff809a9133378412a8af6801305dc004482f87ce28b2416ccff0bfd20762a48a988e8f1d1c130826315b91d1e577825f16811b8665b8b588d8b17ac6fa463b8aa22bfa190c5b70ba20ba4462832511ae11d4239851d15c60ac6158828385561582096c51f118100260bd800902ea059c05580a500a216dc5378a75151a01a40968dcd064229dc1118029037229c40fe82831522098431d8343017602d46e78a788c7702b42fec4e9072d0a0e004817514de05ec54680a5015a16dc055832114ee088c53a81b914e207f46e6812d00d2059c028854509d217f41a1825f05050d0e69081e8864300240bd8a8d1b9a29d4096817514de01a40b380ad0156014412c832115221514274834303d2188c3278607013617f605d80bd14f2152c543434383fe152453c4321801205ec546817514de02ac6f18a8308ea147c4d985d10507363c53f412d815602942db81ab0362088c53b40098af215b407f82830686002418982af05b204b419086e10e8e02d40bd82af0bfa036c157825f015a02ac05280510b6e20bc174819303da079c27481ab035a15141118abb156e2c2451385d10d8a062c422419382ce188c30f864f0cb2184c31d81070646123c24988a3032621ca3a3c167055e097c0968ce88bfb16dc5968b1706a6228c2fe882c8dc30a0c1a18009055e03fc2bc856d06260b64096832104be014405d86e1103a05ec5b7806904be16dc44c8b0505d21d1a44cc167015a02ac05285b70446087c0148225079e34341f48b58903b014412f82af025a02ec370832100d205d40b380ab014a20bc40e85d107d6375240ec5b7103a3714112821e8dc302b4055854509d221c40f6432184be05d40b380ab014a22646b6861d0c3e196c32c86330c760c8c2e88ab10a922a6405d8284825b0abc12f817502ce02b402881ff03fa04b444c8a9d15322a4c1a98d79148e19ec1908a96825b07f40ff82af02f604b46d38b2d06a62c5a096c0ab105e0ba455d8abf06a6228c422812d091a1b840c6883c957f2bd46bc8abe905f16dc417883080130a0c07f81750156) (q (ReplayFast.packedGroup 6 0x32dc59a85490e8e0bbc04d85ff0c02196c32e85eb0c8a29fc1ab8dab000d16661f183e10dc10af61ae85490e8e32dc034816b00a2026c300865d0c8a04ac2db82bd074216642e782e9118a17340b580690256180432e86171966045c5b645cf8c0a194c326816b0256173c275459987320d5c1c742bd8c02197430b85ff0cb617ac0b5812b00d201442cc82e9057a04da2e6c3c70ec1166665b86050ca619340b5812b001213ac2cc85d1093224c4255849b0bc62c0c1d283d115f5126e13285b700e6087c1c6c28b01610d76095806900a20f7c1c68b3d02da32dc1fe8b350e8e0bbc04d86010cba185c3228a7f00220d6c1ae813709362bdc175851f0b9a26ca575c3d3145d29fe1e38af709370f4c0978a2e800f32dc59a805106ae001c1ac805f166607f456083a709ca013c1c2438d87be04ac03480510b6e05ac1fe874701361804302865d0ca619143268cb7071a2d0424d85cf05d20f1c46287618ba22d622e7c5990ba2100c24c459996b22c140978a7e8937014409583fd07be01a40b5874701362d04300865d0c2e1814329864d196e126c1c683990c0e193c32a86030cb2187c1ab8011002604dc1c984e903de0c7c29f449b82d60f7c0348aed15c62bbc2e889b3093212ac1738aea871b32dc300865d0c8a04ac3b0849b1682173c2e88931071a26bc2cc85170b5226d22e7c16b07be02bc054812b00d2173a5a0c6010cba185c0b580a3015204ac0348d0109d60ba41e883d3026a2d3452181470092021224dccb70c0a194c32686010cba191409585b7093613ac17488b0893705ac1ef80af015204ac034849b0b9f173c5ac83c71609126e2e8849a8ec317fc32d85eb0ec12bae53a811715d52cee04d8d5f020522e613b88b8959f323c59b43cf80ea0f3a563c25704c22b5a55fc267016128a66478b1291af28e40978afe8ec3014464d46c587fe187613a87de8bb70fc41ff8b668a3b0024253412b825613b6004882489d717fc32d85eb161201cc33e8aef1bd6379221fc2af19d10a0e12a825f15ad084e13888b8836b00240d9c3ff094d04ae65b81b5025602ec58b80bd0aa22d8a097c2651b7d04ae09781b516de2d641f4812b167a06cc582851f04262bb421f8676842704bc0da8b6f03662c1403481290b6e084c58b81ff0f8a176c68c8760842700242db8269157e0cea0d9c00900a216dc039867d04de0ce45768223067e0cec1128261035606e41548341159e07f40f3861d0cb618cc13f8d2b162d04ae09781b516de0fa4034805102d6098c04d86010cba18a40958d7b03662c12095c12f036a2dbc1f4806902d60144131809b0c0219743148aed02562c1428f82e90362084a095c1b515da04bc5b783e900d205ac0288263013611dc0958b1703fe0a0a1dfc59d0ac10a0e03982630136180c32c861f0b6e342c112822103560d0c0f384ed09d60a0a095c0730c0219742ee85ff0cb617dc0da806900a216dc1328dbf043e088c51f8225035600bc03e83bf02560052032c06515b50c9603a832488e70fb46cc432587da034c05842ef823e2d020daccb703690ab62dc8552836b11d40978d0302da01a45ae81b505de2bf41568b3504e609a45438ac6855b11d41778afd036a093c0978b5d08e6340c0b6806900a216dc17485d111ae14743628267162202ec04d86050ca618f41928b23055a04546e646c5825e11d45ae85d105de2bf41748ae30d8a0abc1908dcc8d8b0c4c2bc856d0b6e20e4347c2d9022a0b42177c12f1a0601a40b681b5049e014423a8265162202ec5ae826f166a174405782ef0c160ac604d86070c9e195429f41b585de04bc23a8b5d08e6340c0b68069001201442db81b515fa0974362868f166a0cfc1548a870136180430186050cba196432986290c1e187c31e8a2905612a1e05d8a868d1f2bf42db82e90ba21a3c416c0d101611b161f782ee8643045459141b5825e11d45ae8d0302da01a419081b50d890c8605d80b5162236fc51a42ef825e11d45ae8d0302da01a40288b51017a0bbc127809b0c0a194c31e882d15fa0c8459a827304d22b1e5718b11119707fc2ed43218b720c841338552864311d41908b5c905b16e4132855285df11d45a880bd025e2d742398d0302da01a400480510b6e0bbc3628afd04ba026c30086030c0a197432c86530c52183c30f863d056220b459a833f055228a2416cb5d0b7216dc17485d10d1e02c406785528563097400485b715c60ac459a833f06760aa441642b195c606c412e816d00d20ba42e88213064a147415846c580a216dc039867d04462b8c01481ab03720984563809b03fa00cc2ff83430cb613a436242ef88ea2d4405e812f16ba340c0b68069001201442db81b515fa097404d86030c0a1964329861f0c7a0bbc6b6833f06760aa44168ae305762c8a416c0511a2a07fc591834d16210bbe23a8b5d04ba05b417485d1064a0aa4177832182da097419041b5815204bc23a8b5d1a0605b403480510b6e19f41118ae303720984563809b03fa00cc416412f913e151c0da8b5908ee04bc034805116c602f41f088cb049e09ac13a827704e22c5c5768b3d160a07fc0d8816b01361804301865d0cb218a430f82131a2a1484158487183fe21c468a4abf869a2cb2514c2cb1a6a37322e7c0510b6e19f41118aed0372097c2e78ace836b151c0da43cb8176) (ReplayFast.packedGroup 6 0xbac09a8251001200442db813784ee0cfc154833b068201444384135802209dc17580870a8e022e00485b7067e0aa419d834100a22bfc039867d0672088c5738225035607fc1298d3a80230bac0438007025601a400480510b9e022c6bd88990136180432e86170c52191417384ed026a2cdc1778cb7166a0af428f83c70022004c0998211028e08941148a2f018e022209ac8990b9e01a42db82e90d0a04dc09a82ad001e03640a3820f044a08a4113853f14de22c229fca6d14862b440258ac689db021c0458d7b02562bfc58184a187562102173c0870b9e01a402882eb000e022c6bd88990136180432e86290c2e09d425084ed05ce2cda276c087025601a42db82e90d0a04dc09a800f01b2051c10782250452089c2a38a6714722b2c30e804b0146020a250c2751af62bfc173c3f30fbd022e04385cf05d604ac034805105ce1d1c04d85ff0c02180c32d865d0cb217ac30b86450c3e022c2768b3715ba0bbc65b81ff166a35dc1e384e906b2128459944ed8256021c1038b030b6e0ba44608d9909da36b457744ed810e173c034812b05d204dc001805103fe016a045c0870b9e01a402882e70e8e026c2ff865b0bd60bac0458b3714fe2b7457b81ff09da12845998035105913b603985b709d21d82045c0870b9e01a402882e70e8e026c303864f0caa022c57784ed15ce0fbc29f8aec8117021c2e7806900a20b9c3a3809b0bfe196c31982eb000e04ac0ff82ad0d6201cc2cc85cd015e13a404587ab0b6e14c446083170509022e17581ff00d2014404d85ff0cb617ac045882d80be0e641ca46b185ce021c003812b001209e45848b0309da04b42e886b110591736039809b0bfe196c31985b70b9a0d0c15481ab101e0884112827e8b3301cc17585b70b312b1e06380828ec30d0c0d58221044a342a2ccc2230b32087a305c0510136180c32c861f0bfe196c31981ff1951173e0b58acf0b9d0b9e305854705d6021c09585b715ce0b9c59b460b8a8e0bac04385b715ce2bfc59b825f00e609c4111821f02d616660d582250ec10bae0438007025600242db8b130c16166458c867715ae34f41f78ac115e2147c46087a705d607f41504ac184de2862305c087000e2c4c0348051161a05ac2cc8b1904c6026c303864f0caa0fbc5868b1904c6147458b853f8ba2182c29f48bf89d20e522ccc007010e151c5894087810e0f941f08599036a340245cc2e9055e20c2173c1ff05cd021e20080070b72021c2a9406583fe0192045c06900a2026c300865d0c2e04ac0168003000a00bc09987611486051c112808a8ec301a4028809b0c06196430f812b03fe34340f382a9101d021e04383fd1171021e04386a987fa1872043c00907fa1d8456383fd00d201443548add042607fc1298af709f2151405380a11a1608941148227145e2b0402380868d5314bc09585b70d520ba446088c509f233d445f46a9958e09541fe82130d5213e41cc839d07220d7c57d4ac78a5e001c09585b7196e0ff41098b1115e236dc46088c509f2148467988be8d5301a4028809b0c06196430f86010cba185c2ff865b0c6617ac0958ad315ee07fc02f8003000a04dc0f38315050918ee3a38ac7023d0b9e174875c800f04ac00480071af6099c17383df0c761f7c5a082ef07d2193406980b10d6214d43544b419a0604ac00488b1904a04b2326cd9916a118ee1ef83e507c2187468042e79a560b9c00382671af604ac0048b030fbe193431d88b11681193659b82ef01a60c9432680b0916316dc4584b4196122bdc57f85d101a61ac40584b0387f60ff445d8a4f14fe29bc0964a7f87de2cda537c5b705d217444624a4f87fa0fbc5b348bb87de2bfa458c2e9118a1a142e880b101a62d9a1adc3ff07e62d8a173c00905ce0d6c6958761894e173a1adcd2b05ce001c004835b0c3a18ec4128b3c8c9b0af459a463b9af604ac00484a7025b16dc5828b6f196e0ba40968b5886b701a402882e7000e099c6e5809b0c0219743228d7b025616dc2a4863b15ee0bbc65b835b166918ee173800704ce35ec0958129001216dc06780b10d0a1ac42e88dc485cf34ac17344998b6e231445d848f11610b9e17383fb0b9d0b9e0038d7b0a9233fc095806900a216dc04d86010cba19141738af705de32dc1fd8b35167a0d6e28f8a7f118226cc1ad8a6e85cf001c6bd854919fe01a4028809b0c0a194c32686010cba185c09585b716820b9c24c82e9118223142988501117d12661fd8b0485cf35ec03485b70ba223144d9849905d212ac2f182e71606045c53b45cf82d605b459e40079a56001a2e6cd5d013513ae12c8d14857b01cc68286a8800f001c15e8551166d0af600482bd07be129c2a48d0316de0fa437042bd89da001c09580090b6e0af42a484eb15da2b9c57785d101a6231435880b105d23702275c007057a15243a3812b0b6e32dc27585cd05d2230452788c48b9b00242e68b63160a034c1ae45cd825600242e886b1019e02c4132863a89d705ac03480510136180432e86290c2e04ac2db8b6709d6034c17481b10d0a04d4107807b028e08940448a42857b05ac003812b00d201442db85490e8e026c2ff865b0bd60fbc5b18ae716ce174446282e915fe35e46f58aca800f001c00482bd094d0d76039826501610af61fd8007825601a4028835d0b320af459e8add02da)))) (q (q (ReplayFast.packedGroup 6 0x2abc6478aa8815307fc0038aa500da004400480510b6e026c691860302562a5c32c82770c3e363419f40998022001c00485790ada16dc134833b067e0d346d182d48023001c00485b700222a7c0388145004e02641e68b348133001c0088a8b153e16dc0388009028a0354012809907960504036815715ba35ec57b80a90a3e0bbc13a8221042605c43628b3c84270144109809a84430f7c30e421380a2180c32c860f088204020abc00700222a2c54f800902ae05c459e8acf1a822baa0abc09900222c340038a9f0b6e01c4004814501be29741e58d730bd6196c2ff825300da014404d83df07ce0baa008ccb7000e050410980111af604ac33284ed042600446bd812b0b6e01c4004814501be0354013802501320f2c3328a7100a2055c5418a6315fa00c4035822101360f7c68184a716b1088602885ff0c06196c32c85eb0c1e01740808399055208820abc213002235ec09585b700e200240a280df01aa009c012809907961994538805100da055c04d83df07ce0fa46894157800e05046bd80510bfe180c32d86590bd6183c0ab851f14a636bc01882a900ba0e64110c1f1015e0e3a0abc5ff0cb617ac0288a6d00620174016c3990a020e4a008c0070012004404c82130e8e00b41e5866502ae173469e415784261d1c04c802d00e219941e585b70012051401280d508e208840ab83e707d20f8468d8b6682af1cbc112806d0b6e01c4004814501aa34940a383cb0cca014404d85ff0c06196c32c85f70bd6183c1ad83f302ae01f4512805b047a18d21f9c06d0a410d6e0288a7907e62b5a110c53f0a3a0d6a016c00700122ac40958a99154a2a5403683e9005a00464128010805b02ec028809b0bfe196c2f5863303fe02ec03985b7005a00941108225050100b6039800700a237ac02d8a93005a00d40dc802b06be2a8a24cc499152116665888af10a3e2c62290c22503fe014468544718b6e02bc111859884270ff430e809907fa084c03880090b6e051401382ab89f20e5a109c283000e00245528a95094e001c1098a9703620504290806d153207fc05d80510b6e0044557882f0686026c30586030cb2187c6858d150412166c15588c508e215822e6cae3150607fc21f43cb801235041e5449b8b6e01c4004814501be2bc45298d7315a506d627d81f28153378444c8af08133001c0a0854901520bbc04c851f1bb50266054809904ca2bda054c549001202a424d8d7b04ce06d46cc812a893732dc2a48747015200242bc856d093619940da82d9094e09942db8665000e0504008835b0a7e178c3708ae315061744157883904120a1c3ea453f8b6e01c4004814501aa1994003814100a201b41f4851f15a629dc15781010c22194c302809b016a3504513435b800e00442db80710012051406a866500a22c245b785cd00d6340c30886530c0a0d6c04d449b8012126c095435b816a0d6a095c007157502a600381410a7e02a46bd8a4f1176147c65b83ef16a102a6003853f0b9e004405780a90a9200242db87470bb619940a2802501aa088c65b859907de04aa2edc3ef1551173e05780a9000e050400485b707e2176c1fb8aa916a2051428f802504462bfa29fc0af0152152400485b70b9e14fc0a280250c71173e00383fb002215243a380bd015e02a400485b70a7e19940a2802501aa088c65b859987be001c0a080510b3201ac04d86030cb2183c2e6851f15c60fcc54145cd80a22a441f98aee8b330f7c05780a900a2022c5698a7700da0abc04d8d5f1b5d14fe0038141156232dc5938aa5025e0f4c50e44ed82de2a4454184998a3e29da1f9c2af02010d6e6a08a42855b097c56941b580e204d606780b08257001c00480b5017a28e46a08aa88133001c00485b7153e2bdc043c071010d022e00380090b6e2a9457e80879ae20512008c16f02e62a343328aae800f00240958007016602ec05e801101160f2c589806f1aea2a1c04c811f07de2b04578851f010e1e9a04cc27707e602c2045cd2b0021021e02c83ab1259019608a82d8802304ac00380bb016a02f40088065010e28a45868b19162e17443d58007025601641d58930810f04ac00380bb016a02f4008855100cb16dc5898b3716ce235c1748a6f11822d8c28f8b5107ee1932008c007017a02ec09580090b6e00441f9854b00ca2c34174875d000e04ac2db805907562292008c007017a02d405d80b3025600242db8b13166e28e446b826b05d201bc05883ff06b61d74003812b0b7616dc02c88a5093211a4261400782560024003801107be02640458087023e19dc09a81b51b522b046d381ff0559022e008812b0b6e022c0438d03036a13b417488c1118a14d468d44ed8022021c65b8740810f151c04342eb894e2cf2173c2290fb1021e0088087001232dc5a883e71b150af640788a281170044004808b1a0606d468d83e9104a1b820dac011010e2d9c1f48cb716a104d66b28b188117004404585e307ce06d4582408b87be084a032cb1315e209c450c4011800e04ac1758011026a047c33b863b01160194156c05100ae16dc3ae87ab0f4e14c4104851f1a21022e0038011026a19dc31d811f05d6021c095806902520024028808b055a2b0456981ff0f561e9c29885e31b0e355c04d85df1a150ab6008808705d60fbc045caff04de022a09ac087026a151c3548ae6826b) (q (ReplayFast.packedGroup 6 0x283a032c5790ada11d409680650579026600389f1092a29bc507408b8152001c2de835501160484501408b815216f41aa8107000e022c6d0819301320d0402a80b70242001c24a8a0f0ba21eac6dd8d9c816f0fa404c828302d601a40908007141e36942e8809b0c0a194c31e83230552045409b4099800e04844fa408b815216f41aa80070132022c19c89ee813302a42de8355020e15e42b681770131022e083808b0325026616c8121026d022e04580c300de041c05482790b6e02c405b809905d2147c10783b5118102de00389f107de083a045c0a9023e06cc05b808a8327001c693411f800e27d456b82cb041d041e11e85b90b7a02a4083807304e216dc10f82230372093406181ab050615e42b680ad02ee151416c84e9023e354c0bd8177000e27bc24a8a0f1b3a279402a880f03d2036c1578192847b16e42de80a9020e01cc13885b7043e088c0dc824d018604ae1fe80b0823f006c0038d5113e9041e0b585790ada047c05580ad0a8a13a40958ae315fa05dc0bd82d91506041c5ac412b823e02b40558545013e05dc0bd81b3047a354c095423d813e001c6a989f0836702a40d980b702560b2c11e411f800e047c097ca0302422c8a08fc0a9023e0cfc173812f076b323c23a835b82422cb2175c5bd02420d52173cc8f0152001c0958495022a04b205bc2e901520a0c0b580690b7a16e42db824905ce0bac11480b70fb219cc3ed847507862bb404d81b10c5d0b9e00385b7092a0b9c4ee42cb991e001c4fa82cb162d0cfe64781b3960a11d40968007024227c208fc0a9023e06cc0908ada86730b2c57641b38152047c0d9820e86430f846cf42ef87821f62107c055050605ac11e82ef05d206c41658b6307c203240348b17017e026c300865d0c2e18a410782251b0214e40a38a6b01b204c2177c2cb160908f62de85b90b6e092411e82e905d60f4c5898b63045211d43ec42eb947e0b2e23a812f824204b62de85790ada0b441aa82bc823f0a0c0b58069000e27bc50389f113ea015405f83e105d206c404d86010cba185c314820f044a08a411389dd13d601bc02385390186278404180d9028e04c2054c5b7023e0294055812d154a0b2c054812f0446287400d800713ce0f541e98aa3076a2aa2165c27b103904b609682b3800e069a096c11f0156029400385790ada16dc2a4812d14062b8c15982d915060abc16582eb15f90b2e5ae85b705d220e42e8817b16b10ace190812d823e05ec09642038a3e34ba0a0c0551b8d04b62bc856d04060b642a4811f015602942db812d04460b2c09bc00713de27945088495141e0abc09b412d82820ba409682b282832c245698a77055e0502159c5b7106a20c428f82b285d70b2c1114107855e036c12f80550b6e0ba40d88831107207bc24981070c4508f657f83d3144d080e0bb811f8b6e047c0398265044604bc11e82030597032c00d82ad8766018a11ec0d307de02c2110c41b1915084e1f880b08407001c0abca03000e281c1e989dc823f001c08f85490152055c0d385790ada0b642db82e904062b8c5418b5d055e20e42e8882516b1041e3278613020d080e17485790ada0b642db82030442084c46084990a3e0abc57742138406129c10942218af215b416c83fb025b084c09682bd14de0d4c598421388ea37341578aec84070ba42db8831106a11d428f882516dd069e4fd81211639055e2a480a90af215b408f82d915ee2b4c53b8b09055e20940a0cb051a6e04de2e8887c825715e42b682d9000e16dc4f789e513f6125445c411f811615240548113013102a655b85648133001c2db89fb14062844174851f1182209424a408b800e33f2008c01104b6096456e4011855a2bda004c3c10579001e0088d2b0012001c05480108013004400380091af602641018d411a62022c0d38dbd1441022e0038011040619dc004809900e209cc69285b706760cfc0cd80b107fe0b2c0458a7902e22c5a04cc011000e00242db8273067e0b2c6bd808b1aaa1b140954007996e004400485b7023e01c40a280251ad216dc08f80710012051400c8025013200440038141042616646a08d31034e075c510411f8132022c04680950022001c00480510b6e2a5454c81ff023e01cc19c826f0446089419d833f0356179a08fc0070116023404a8011001216dc0958137152d02a644f8676811732dc008808b023e34ac1e5408b802202a400485b704e60cec6bd808b1ad600440038a9704a21a2a045c011015200242db8273067601440ab80711a4a051406a819b01620f7c110809b00d601b40454221802200242db8273067e0aa402886030cb2183c0808011001216dc139833f0576001c6d942039a5600420abc011015200242db8273067e0aec0038a9c815300442bc856d0152047c33283cb040637241a682d4823f02ec00880070d1502a600880a9049e047c3328d8e823f16dc0088009049e0cec0038a9504a634fc54c40a9802200242db80a900e205140128d6902ae026400880070282014402b85b70442047c2cc83e91b5214cc29a85e303fe1d941048cb4844302a4109c0110cca09dc6c74157815200440ab826f042601ac0368afc8427001c0a08099002202a40ab826f04ee166408f8051013617fc32d85eb0936147c4658ae282af19946c78010815302640038a99154a2a5405483e707c2) (ReplayFast.packedGroup 6 0x19761fa865c8d8b05fc17c826f06691afe17c82fe8d6314941898207043d1a9e2aa85d28d1703146ca4685864e0a6410f467d882611242144677898a1362339c4810b95199624082b28cbb0d9c1c8465b83a208c232cc5290b95195e2c1838b862214ac2e54381870200741c54655809e0e2a329c5750b951946024836107050bc618b82f08c9f123423e464d8b16169a325c26f0675191e21485570b4d0e36143838c8c8b0c242e546438b1e169a0cec19d031a02c2320c44701f20baa31ec6bf00d201b403585270ab611fc353463b8512154a179c29305e518d6036806b0c5d18ce0348067029518be26385268c5b105423f462984de0be439e462380de030c058461f8032075a30ec35f074a0e3a30dc0491a0d05ae0b581690c3505ae0b58bf702e2305a0b5c16f02d605cc5fc45e181a2178230dc16d02d6300230bc0bd016a02ec5e6449f87f605d4073819d093d084e0bd80d1042518562c281dc8c23032c307c043192d182e0b782af0201181e0248d94864707f41914605890a172a1b5c36b06d21602301c60903d1047e157811f1a3a079a300cd1d020117fe1f783908bf309a406785f8837706ec0ee45fb835a37ac30481e68bf30d4414645f7874201742fa83bd0809176e19d833d0616176a2f3c26b0519179626284da8bc702bc20745e1897606a22efc0451a0d173606280470b991776174816b0261176e14c8cb08b9f0c44295824a86570cac05845cd848236520c3c1870b990b3616682c70b01173613b8ca68b6b0fec1ca459986be15961fd838e8a9b0a4c176453f819a327a29cc3ab071d14d61f7838e8a67058428e452187de103a28ec54d0b95058e06381631a0d13b61af838289d7160c2e544e786be0e5a253c0471a0d12861f78396848f00f46834243848e171c121449b86be0e9c1c3408382be020a24cc047018e341a24ac2e506820cd203ec07d0bf617bc02d4477818e3652238c35f070d11060af836582c2172a1b1c36506c61602042c047010910ee14882a0887303442074437882a0dcc21342d7808a057404242cf859e15cc16b443587d637621a1c055068510ce0358d0e878f01b41e343f380ce3512003c0070929017e028805e80b7014402d405d80a20172030c05100c104c6034813083cf01540f3421180d60842099c069026501f6033807c83d701540f541ef80aa07ba0f4c05503d107b602a81ec8207014c081410580a60412080c05302010cfe32c833e87e3196c52343cd8cb619421e5c65b0c850f0e3208656877b190432343b58c9e19521adc6530c950ce632e8338802b179400a433f8bc2005219cc5dd00290c8e02a84ea8643036c0298d42860b0fbc250430180e632fa17fc073198108ee039823a85fb01d41e6422380e6088a10dc07304350876039821c85df16dc17f42eb8b0e10d2041c06f01050226037808885cf161427342cb8b0e10ea15ec587086d0ace2c384328507161c21c42798b0616d212ac5b7060908f62db8300843f16dc17e40e780e2039a09fc071027d04f6038813c828701c40a14065877a0192107c3671955080e0208c98834f001c5054193800e281a0c5c0071405060600389fe82af001c4fa4145800e27ba09bc00713b904be1868244825707ec140411f82d601541578d34810b01bc0618084817305ec25340b78c5a186a04dc5c906a9026624787fe80cb34ac00440118cb61852004c099164601940088099025215e42b6866505a606042de835500122c7204cc01100ca001c0908a0313f601b40ba8d2502a2051c6a08665000e27d44f28da513ba278412a805302de00dc04c807d0bf2197430083210136281c1f38c8f141d0266003822504521cbc4f840118022099c0328071000e16dc0ba8d41019e0514012801903e615446a881568023019403885b702ea051401280110b6e2c2a008c0650cca15e42b682d9000e00440d385b700e205d40a280d5003234940678d4102520604332811f025a018c0cb80b702560eec04c800915fa2d745418b51146a01ac0b7810107ca02e46b1412b80e209ac09540b7816e29f2096c00713f1047e1a98121057a001c1e08a02816f0abc56d409980a6015453a4065825a019458e811f00cb04bc03285790ada026409b812102260b4c0c580b71661062e13a85790ada0b4c27d81f6826f026409b82ea813304bc174813700ca35ec00385bd0b7216dc4fa80990316064c3ae889b04fa1f6412281b70405064e00386c50929062e03282030036062a04cc0070b7228446ac8098831735ec0c980c300de001c4fa85bd0b7216dc13a8203036e27ac122822701061f640c58ca70929080e13a81b48327001c4fa8a030b7a16e42db824913ba08a417787da826f01942bc856d0a9204bc107811302420b4c5988137016f02dc591413780ca15246bd820f0b7a064c2dc8137049600f4067806f032e021209bc0cf04ce15e42b6828d04060d4c00d81370945083e6bd8007142202640bd8824832704840c9420386a6033c13385790ada044c1698d5103ed06ce0bb80b0832715e42b688b5026f044c169412f80ca001c6bd89f102422bd2032c065025b2a74003812113cd019603282b2823f001c09089fa820f09c42a240a98082018a032c107015216e46ac8064816f16dc1748202811711dc2b0406580ca001c0974065811602a4003806506b6))) (q (q (ReplayFast.packedGroup 6 0x324634283271921355611682a69aa70d8417e4d5181f20b2a6a7c52b0c892d562468b5495d70b7c5754d458632324a39dc1d1039e1cea6a1c1d119f9350643d88fb063226d269fc48d14f134f606285528e8707440e787429a77106c4ca4d37892612344c34d3599620bbc137821c8e73074439c4d2f8abe33f2693cd270479265e2c6858f132d349e10385269a4b0c4c11e4cfd854a33f426d4d2393e21f52690c81b03961ed268ec1cb0f59346e22385ac99fb0dc4075828286630a64198821e963333f44e348db84fa0d1231dc8df143a236a1f6cb1904390dbe2948d9905fa0fb41fc863b06dd3466295863a9a2b33744b2896f123a16342d54d1385320952398c1d1039e1cc2688c15b0495343e2638ab70f9934361bc8d05839e137258cc4d31631340e41489d9138a074422b8c869a03131c0e784d899ff04a41038cb099fb148c4df4cf58a62164c2e94cf3928e26d44e38cc186e6115417a4cbf8926260265acc1d102532ce2458990995b0de42154cab825208f2654c1cb0f1d0b4614c8685064e168416e830105a1329e0e78744993f123c2e94c9b8522166c2b044ef899214c42774b3b9676257a64cc2990b460b5264bc44d08b2247a648c30115d517960e885e4983b074446b4c1783a210ea602c4250fb530061bc862f07b608ac5654bf9889a115c4c0436f805200741b74523899214c42914bf7860e0a6419382ee955301ec118436f86de0d845544bcd85ce14541c1434986120c0c10f81290626052c1a4807704f609225e4c379177b03bc5dcc2a30abe10aa5ccc37909ad2dde0e7867696df104c214464781de191a5b6c40309650f3e24784ae86db0db41e74b6b8522106c2b0433385320ccc10f4b678b0a19125b1c2770aa519162db864496bb124c23c4b598b2a124c2eb433d815a0cf25aac48f12f12d4618684ea969b163c6684afb804a009c57d822295eb02ac0568af4968309bc0bf833a967b0a441524b3b88a2253259bc5970632175259ac18901612cce1b88a2e95eb2bd4111493588ae116449a4b3185a603860be80e1027d2a3654685a8965b123424789489227114422d8912964f124c53c4b23938612344d84b1d803a077258cc1b905cd2c5e077867c962703bc4f34b1183aa0b9a586c0ef08592c2e0de826d04452c2622a845708922492582c17503512c0e2af82a295ff0b8c59446158b7e185250ec3751439047e12f811e95a7033c569473d818e1cf2417c269105d186606d86188867096c21943c787d20f1a1f9c02f07e5076e02781da9073031c41c45e182f61782156c0cb055928b6034806d14592bf62db8143004e347c05683cf02fe002255dc4f7157508ee137823a948700f45214163808a058a57dc0af079d2bde034806b05e52bd601483ce95e31324293461d87f61872577c0f905052bb622f84c295d70a641684ae78b2a174a571c26703ed2b5e012801903b9020e061808295a70d4c0d44ad1836e07d2567c0c70111291e0d88a468097012c07e4acb86f21f6a563c48105d5091e2d1839280fb00bc03e40c18182091a0edc23509ca06e40ed46db89f22972180c1bd060101f605a807c8d8f1b1c0e581cf0db51b1e36381d10da52b06295828c8717120c1c54abb8ade159c2ba857b0382099c0f94ab785221582558c1ff04a63422557c5eb00b50bd620a8426831706b40c5423b85ea08ea554c1d705cd2a962c3858308dd2a8e15486c4953f0d3419e41a7834e172a54ec1531a0d2a660d88342952f07441534a9584b2360a2fdc1fd0bf529be6d881e8831707ec537406580ca062a549cb9907aa2dda548c1fd18452a362ac82a29517097c21f4a878b0a1962541c58b0ba529fe0e78d9094fb074426e41e59bd617ac0f283f094f30c646624a778b9612141c14a75846a0a32538c1ff03fa307230ac5c30c2929be129834294db0a6418482ee94d706b413081e894cf12141594a63995a0e4252ec3fd0721294e1b083ce949f014c0b88db4948f09640f74a438182018a1e1c3c30c4918c6108863107870f0c29d492d925a14ea342c3070d0928fe2db83070b9528e61bb8a2f898e135a514c37509ad28962ac85a8944305e43a34a1d898a135a50cc48d08f107360e6827d0465284618c8346941f30b461a851f1879282e23382788c07180c02f45ab88b616aa503c3d11865280e1168bc893ff27fc5de83d1177127fe1e983d5180927ee235827893f30de421349f58782320a4f8c5910b5127be037801700e600840ee824a93d701bc0398249048614b445248b9861a01bc03982891171279e14882a293cb01bc038848513c303e40b249dd81d60592496c3b51b69235e26384d8919703bc15148c58782149a460c1cb1b2122ee00b802103ad185630a824a917314ac12448b18496229600b802103b9228e20a848d1915226e246847a913309b40de81f290e3099c67b47798f1e0dd43bc48418a62339a0e2c20905d9070e0e181c50b0120e623b83111a0d20d60678353051920c603683e707e104f60bf82f9027920be067882d82f202c240ec0cf02f602c2407c3fd07291f7e132821c8437099411a81b904351f6e26384da8fb30f4c1e88bac8f4f03440618bb08ec305a406d81308a7b147c29e474780e609bc058474181ae036c5cf473d8a563652397c053167518660b481310c32040a370c5a30b01) (ReplayFast.packedGroup 6 0xf644bf44378432337421b449188a2115c3f8443784322d344bf433f867e10dc66887fe886f10942288c1710c90a0e0e882a7054203ac2ae84910505086610c808b090a00e418584cd091a155c1038437025235ac23d81d10822156c697443786160bbc1898b590bae201c2ac8436899b00e410c808b099a04a401c8a4b1339146e1b882ca899b12141858cb11056081c32d807713c1086601c881103a2086219fc58f0b22219210cc03911ae26c2078c08b007203c422b8d03043214dc40940f18ffa30744b9408b81e200e401b89d1137625a44e6830b1352149c266851b0116263a078c03901e220640e889c315961582078c039061603c441588271022131c293808b100d03c601c856106160cfc4ec89b1182e123444d8893025203c219fc33f0ac300e43fd8c1d12e114de0e88a97180a321a212c1d1190d02fe05f82571a150f662c785a8860307443ed8425054d0b461e08c728133165c2ce8988807300dc04c8301102a00e4168887f05222d743d64039813200dc180881511fe00e43d6827d14320d1201cc301013200dc4dc86b50d66051c172887f133e260414882a30836167401c430181320f6440b81d1134610ec44089c5130a0c04278c31316b10f66263809909e20b4429b83d90bb2200443381d10b2e0a441e08561180210444a5848519f90f66263880b12ee21cc0e8859505220f6424285ab0ac10f66148856107b216ae209895489e3026418584f105320c0418985110d6216ac5ac880103a21f6c1ba8517123d16ae28689a08a23269c4c4841b078216aa278c099098e144429b84f11016200459387cc89e3026429b81d109e210ec43385d98782277229bc537103516ae23f8cff0c5d14de60b88848a23240c47988e9107a16545b544f1982e21ca265cc1710b110ae0e88ca687b70c2c6b443d985220a942088cfc877f073c39c42a585220efa04cc197006e026415283d907b62d541858d69131a29e42658c9287b7273c4fa899087b326ac4bc8b550b2a175c1898319060221d2152c907121223d41e085230a1a241204cc09906160f641ed848d1ad229e4215886d0532155c103879f100a0744152442b8616324c641831301160c04262850d11190f6e1ed882913ea20221edcc1d13360744525843b0252225414c8cb10f8a081c152c27d045d022e2ca8c9314960a9404543d9861613c41ec8d690fc90f661858d6911da07446498a4b062604a46a882ee854b0c4c094828f05dd02661ed842b054a02643ff85950bae0c4c18c83010f950a961528a7907b225ec29b887887b30cfc1ec89490a6e215a152c48f12f6074456587db12920dc4152442b996a26ca1edc8fd11f210ac67a88f707b6144446e4557891a087c65883130252175c2ab847a8a6f286464944f191e223f44fa890e899b1234353848d0bb2226c29283131955132e1898301111112461b884da886f07441184099891a0262215c48d1ab910662638524882f078c27843ed83a20a821edc3750fb607443f043d996660a9219fc1d1159508661bc82f4806f144c01b41c9814612920b6c373197904c64e38d37191503c6413829905de0c4c2eb85590542072c3e140ed83721f7a01bc515006d01e620f864d110900e621d803905222adc2668c8b0ac232240b684cb01b204c201bc2190cb20c2c2d5803701da0f6c497887b13621aac3568811136a11541b984030522109c21683dd095a0f642ad8417083203c403c83e709220a840e4822b067e149429b8d7c87b733044a388a3128903b622b841f01da193443e40ed88ae107c17a837310a6228c4274037861619642d5814705ca10dc4418937138e1ae435b8913134a270c1f6829106e6165c645856107820f6c215816d099a132c01b80ed026304c46a58014886f345421b8459126a24a41e085230a1224ca21bc41f109610dc43945ab92ca1b844ae891512b6162c2d546e19232289422d86e11239289620f885f1ad2218a4b2c96319ba259210cca250431133e20a847a87db244c4d28c891385086632c8d7105320c2c58c84cf161234d400d802904320e0c29483ec961304a46b9892f06e632f44be44cf853216dc658821f02520c4c6b9892f16120dcc22a84cf0822109a6b9c89b0c5a0f044ec4b19934a270c1e08509163135c6185895b12c624664b883c10a4e25d2267c585099d1b86326845b122a35a448c44cf899e1b8268ac939134e35c422c82f4944b345466e8a250b5a115c690489b882a226a68ac6590a1234526b8c3731271289651282a0992f259422d891c961326d44d888411359244e4d2841512c510ae21589628897112c58489131ae10a6e14d821e889735cc64b844a9ae7252c4b18453122d112e49b844b130d35c64a8844f123535be24280f9032a181c0b24d6d85de08f4039829a80e301c4039823c9ad72044525880685370a6c14e802a9ad30f0429342a5890a0a926b2c48b095d358e228845b124d1ac626485310d62339a655c20719551966242830b0b0a16dc32c4d5f890a03e423282ca9abb123c4734d598782148a6a8c28f0541349609482ee96bb072c1504ae789262b9a50cc3130601149e246864f143204a42ad85570a4e175c1038d249507123c54149dd88362d72180c5a105320c2c18042a588ce3542118c2a5046201dc4ee4d57839610ea575c449079d0c0610f830115d5)) (q (ReplayFast.packedGroup 6 0x1446125824d050e088a123c19705c60a642dd8585048e16020e2c48f095901e62848199006e15140e280790aae358c28841c5806e065c0e245458a12161429485450c8616940cb85450b0a14a432181c599ba0712321c5b7061604c22a2c545006e16962d6882b0aaf1f1c46088d88a23144446745458a1200dc0cb864d038b16942ab81c511aa1d8c46181cb078215120e2c31711b60a4c0e2461f844e15322abc8a10fce155c6c845ab840e15322d3c489095915162a285231b22234a2a2c7c30a8a23522d2c7dd0fce208c2d58826838b1d8c3e183170389155e0e587748a8b0c5c46d415f8a52057a299c3dd0aa5149e6238a031835147662e8c6d0ba231ba288cd211b21029e04e80a705190f7605783dc88ef31445e7822d183d0f76051828c86cb009430f428397c631f41eb8c7e846325f41e08998842b33cc4ba415f803600a45e6414185120932023c0471486058418785290b0a172c096836f069e002203fcd3705062692023c215008e01fc242830b07ba0204037814103a6075a023c19900fe08540af80470283121429485850ca60b9a023c21500fe05040e98047090a01bc0ebc41d15dd05060a98585042a01fc02385290a12057c32181c7090a0c040a0836511b220ac149823082830c0402381d7036e36ec0a3849d08ee049420f8117028111de24282b30aee172a20fcd3712fa123c4d243f984fa1ea203fc07f07ba14a42c281610c890f762db85290b0a0c2c098803686cb1514415433f91b20c5444b407f867e011c03f85090a5211dc6ca80c5818a169219fc50900fe0f7419f8529042a14241ee82e702c215d42c283650aa6057c28e436585fa057c2ab433f818a0a34057839080ff085428485290b0a0c441ee807f090604c42ba82e705fa09042ab85ff0aa501fe19f84e107ba0cfc17e84d30622290c294858500fe0d94122407f80fe0c4411c822304e20fe219fc44b0a52085417381c7067e107c150433f80ee193419f43dd8332112c294821509a20b9c0e382a107ba107e149841e87bb15642d3433f867e149c2d683dc842b14a42c282150b6e0c2c3028509042a16dc2948585061614cc328830b148614441b285528a23194418581610aad08562848214884b1094288465b8eb21d9418a87768b17162c6eb8748886f10dc5be8a711831196647283171159190e6ca86418142027c19d45ab862e21022d2c5370aa515164ec820911b1085602482150d1615122abc5570b95151610a85a50a5215142a945a5809211da03cc0791055151610a80491b2a14de05080a30a8910de29b8436842b139410a4141989630ec5ff8c130282318a2c5c319063e1d6a2b0c27503e5155e66b800887bb0f744a342159aa60852288c8a1063e210a22dcb2d08b50fe612285530bc6088a10ac3110a5208541228a430b0a0d960328364842b012418885290b0a085405780ad0a22088a10ac07f009201bc2ab848501f208541758461009201fc11c83f90a52103a10ac41d042a2cd22abc23900920fe403f83110a5216141c18029044609bc0048131081f103c2a943dd88060f7229bc20103f62dfa1fcc3110a520fe42a4824487f314a42c28271020e088c05683f90a2300a4325800914ed05960b2818919c1132e28884cb192d149e2d6894706e625d228dcb9100fa2f5a288c94712ea11544e344cb88b2115c49c4491862e0bb222dc94b0926255221bcc2f14e22e1a212c319062e20da20fc8ad1186233466088a8832b065403143db832a2cd219fc5ad138d0cae2d285808507256c497840305050ca62c787a2860316a466e899685070dcc22a8c7a8263120c2e5408b86520caa03cccdf0fdd00e601c8459089a1faa01cc7f108a61fa201bc131088e01e401b808b007226ec141857f051e0a8c0758bf912be1214175428380f200dc045830b133e26f410c8980826301e401b808b007226ec3218980811701e401c8037011627340988451131904c601b80790116263401b803900f2022c32189cc81e30c4c649408b811601e401b830b169a25e46b48990811700dc03c8039061627446b489a880f303c4147828300f20fb440b407981e215fc03c84850c82022c03c8485050603c414c828f0afe0f6c20f87cc811700e41418131103101e603c808b050603c414c83010fea1f344058591082a343a180c301099501e6045828301e20a6403c428381e215fc21284850c8203c419f828305320a3c15081d10a6d0a0e19f8039104e03c421284850afe0a0a212c33f01e20a64045842508ae217c60b87f8884b03c414c808b067e14dc60b864d11290f6e2638d42867f109424283db098e03c414c828f0afe0cfc6a18527088e114422d8556884b0f6c0788299183a124429343db8072131c078829902621f4c403859d16d62042098c0f1051e0fb2078c0f10262268c1858985138a08662498218826304c466e80f106161442098c0f1007226944c3841b0261086620d8b590626349423d40f18616086421b842508a203c41ed848d100a162c28d43db81e208642128451133503c621b83db01e1146e0e885d706260bbc15081290abe11ea078c219084a116c2288447086e03c4242851b0aaf121418587eb1abe03e46b782eb02521044644451b888e074415387db01d6146a29bc41f0fa1109610c864d0432109432188088a4f190c20f87c8899b) (ReplayFast.packedGroup 6 0x15445a745f58bea07ac50f83d715860e9c3f74241895617da0f5c749048216142c388050102126c0f548058e920904402804903d72b0c65b81ea900b0a2c68347eb808a03f23a4c2410beb09ec3a4440787321fbc3f58b44870f16142c382ad809e0e220f5c3d11589047e65b80f587aa2d3a074c5850b860a2c295838d06ba01bc45840dd81ba046c07440dd81d20ab4144828b0b0a2b5c55e803301ba007c1c683df01ea04740d48b29021712a420485f71649037605680e901ba037c54d858515ae2af4156801f004a0a1c417810994f6158c2b582d3163607c456c81fd035a047a074c1090216045c2c28ad7055a042c00f838d080e1fd4013801901d22b241d783df0b0a160c2c3838715860e742fa81d681d315ac2b480e9051203542c282ad0216007c1c684070fea009c00c8587100a0ebc1c381ea8beb17d41de8ab508dd07ae2c285830a92146440481eb0bd637ac0eb850115bd07ae2c185850a3213a40f583f50a022b841e88ade8c17073c3c241eb9a7235240fe860b03d629ac54a82a9167e1b14583480989d22a3c54081d70a0217ac5398d3903fa29aa402c2ad0216007c1c684070fea2a1440285eb075e01442c285830a9214645b283f507f614045a78b6115ca05c41308830900b0ab42c285830d4e37ac1cc8ae50a0214623fac0bd024a2c92203c5830b0e101c204846e82171fd415680570b0a2b5c06a8289159a00cc40082a90216049c5448095020232bc2f8880500ba02f42a88b5e900b0ab401380190b0a161c1cc83870aa22d1c1ce8b5e812b0aa404a808d02de17ec59c82bb15d120062c18afe8feb0ab400f828b050e0a243fa8801016204262b58569021205d407448018b06161c203840908951fd6223801f0b8208943fa84c307f620722fbc0bd0bed1fd62c1858708960e642c28ad70ad615a43fa80e9022a2af43cf8a568feb2c140a3815307e6284c50f879f890a1162156c019055a1fd2242c5850b0612143cf844d1376073c3d944858b0a160c2c3844908a212123ffc3fd072d1fd63fa855114091fd614482870fea042c4f1801f004a158c2b587ff0a1e07cc16c82d5105e049408d8a0913be0fec22c843d14191ffe20087f50b0a160c28c810b003e17042b1856b0b06161c28082d905aa20bc09283fb1412130c22547f58b060b8c4fb46158052007430a47f1870228c2238c04908e11fbe2c2858707011fae5188cb707a62d0a29ec25d0a791fa6398876e8fcb032c021c04300c51f860778a8c8887123c22147df878218ba2e7c06f00e6173a3edc1c704851f46183823c853f00a4013829e89d714ac275437f8a5a0dfc58847cb8b0a1f2a3e4c11705a511663e485850b0611644c787a1039e16142c1898f11ae266222cc7d108b2115c671850f13051f4e6f482848fa3116437e47499592154455c41eb835a07f40f546fd8b06161c225448592d2073c3ca445983321d24242845901de338c37e850f0e1912160cc87490b0a161c242473b8e76347440a47cd839e1b523e5c24103b115762ae82a08f9316142c1858712a212164a684850b0a161c3c481cf12991e7e2c2858712be073c3c64765873e0e845a2475b817a075a3a4c5830b0e2544077870e8e731c6c077896288e316142c384708da303bc36844178b36105a302c58706221812373c1d10909194e0e784848c0f1614220852d0c0d09fe329820104fd1b86241813e8d7309c411146b787de0e5235ac5350d67007403146ab839e072c3e746538066194a353c03300b9040e06d81028267036c099468b837a06d213fcde904fd194e100805a8ca30e8c52a464d805e01722abc0190aad16960358069177d155e01383848a8b1b9c36881e30e31146e0de826d03e114461fa8367072d137e55d887105cd04be295812e84eb09d40fb44858b52155426c44358902102c57644218a5628fa207c47518150f160bc8d28870701441e242838a02139a123c0bb00bd086e2008d18842b168416f89fa83cb01540f2420d84c610d2101c0530419075e1ce803500b9069e3218036832b35541a5407f809a0e0a03cc26916c501962468cc4808f01e40238311032a01942a281d300fe27940ea848503ad019603c831100fe011c242837b0a521614272824d0b96184417e8064832b01fc24285a482bf150c111407f8a1201e418880470a5201fc124824d0372057c0cc821a82bf01e40238529062201fc12681d5049222642078225028e1614321846f0896085424e841f18b631145f18557032a2e6a03fc0790622011c0af807f048e06641018079062214a40d342478a521614322854480ff120c207821502be011c2a8846f0896127403f828282bf139403c8311008e14a42c2815f0c8a19420afc2470a5201e4023831109be057c288433f867e2442123c0790a52011c188824b0906226465c8225032e051c2c284df0c2211bc225851b0842091a0d3c58508de112c0d3440f8332103a265cd990011103e02380790622132c326865103a614a42c2846f0896086c1248203034d086e10d840e8ca31514294824b00e6161426f815f1942172a326c4cb0b4b01e42948b668aaf07fc03e451b9722309428d81fd1871132e2418cdd099616b2207c249044602840578271081d1516294824b049a0b9c14384d30445108617182990b760c441b182bf02aa0bba123c421048d))))) (q (q (q (ReplayFast.packedGroup 6 0x2940588211173a009450a8a1302e205a45da8b9f093e039410e81f2836b0c940da8bb68bbb36c42fe8a468a2336ac0304507975e140e2748510843b140c283858081570874127802503e208742ee8bb704c602aa2eec21d049e00940da421d849e007c01280a51746094c12c8ba7174a17741c6821c8bbb2e8c13083fd176d152e0b882111739125602883e305fe35f42f781d6879b00a42888393175e0e9c3ec432587ca0fa45d88325175d0d8e0b7805305fe0f3401685eb0bde3524080800b04aa1aa45db402d85fe285450981d7175a0d8c016805c879b05bc02982ff0002000c0198101174235844388505176e09561f282631af909465d5816f022a2e72123c1ff048d05d6274851101d1059e0eb8bac814b09445d8842504a22ec417f80a51746059c0bb817502f209545ce42ff817a0bfa174c7d9175d09565d58b9f0e82097c157854a84a30bfc1288179175509462f080a5174609440ff843284a302945d18167151602ec21941c38386088a106c3a90d6d06f605d82fe814b05dc05240ab867e2eaa052cb9d02f22eac0bd8bb502ea2e7c05580a503e607c42ee84e905522edc1908613076a0832052c179175605d45cf8251015a02ac05281bf037a2e9412a82e907b6053c364425185fa059c0558b710a0233dc44c81f7174212545d282a904020f345db806b04ba2e9c5ce85511762094405e81750e82080a2f0c1771739177605581b4892b2e8410084948bb715445d8454b80d2080a29ec51b00d62e921a1c34307e200145574535819e2e9a0c1c183021912e61d686b3191912562a48ba684ff2ed425d84a484a30f842888bae83bf0944113827f092a077a24bc3ab17610be617c8b0a887f2ea46a68ba0886715445d3425b80d6096c6be442587c20f945d7889f176d101e1d58534879b07f45d482c117450f2e2a48bb6878f093c128825304ae2e945d1868b176d0f160868b9c870f0e3c051806280bf02f402f412b844e04aa1abc25d0c610cfe15d8ba8867301ac54c43238d8a2e7a17fcb7105fb04845d4418b996e2eba02ac25300aa0d0c0c58d0b035606c45d08225174a08ec35f82ff05ee34d2145c001001a180a109c43f1739084608a8ba883670e9c36d41899116242418a88d082bb057441f831f1139057618c83171065047e212833e82172b2456183d7143d042647280ef0df504163ec8bf281d303a45fa83d5176103a61eb80dd87a22eba009c01301d2041408d8125022a277c50489e308b210f406e8a0c820b004c4fb80e9851203a4082812310010416144858301d20b8c0898a7b0232295c22c843d165603760bd80dc81d3048407480f582462ca2074c11914ae116408985630ad629ec169843d02f22cac06ec3fb01d102de06b820280270a242c180b705c603d411c806f01ba17042b1856b05160a1c0928115002606440cc813f06060f1416c8abf012b102466d4013816e160c1448115024a046c17182a901ea08e4009828b044a02545348a51148a12140d78105028e054c52483210c32184c174820b14b60aec1918a4c820b2b4c582816702f229240828a5b0c1a36142194095816e160c1448115024a0b8c15480f50472004c0198051051608943cf8b01151201ac0d780d7012a04043068d85067204245698b0502f22aac2198b3882130d5c2c2858701020e245a38359196e2d4a05bc58701ba03d40ae823900260a1c144822515e606bc52b8109028e054c0c48a9b01b2176c58d8433016e1772084c0f500de004c019828b050e0a240848117036605dc59483df021606a2084c58701ba03d40ae823915e601bc009805705160a1c1448127023e13040d48b0502f22a6c084801b1a0d047e53d8057024e06bc0358051044a2c943fa811f03522c140b3817b02f22a6c5958b1b07c6096c6968432823f014425c8b2b07c608442f5811e84232cac0b8806b07e2096c12e8b1b165e0ff4417415d82ba1faa08fc5850b0e1a9c0eb839907022c7a07ac01300660374144811f01ea02f402e85eb1a92084451581250236284c51d8459090a06642c182e3055204540f58a170642286a108c0f507ae0f4c108811f044a0fcc07a83d701ba084c08d80f507a60f5c52f8d5314c1084e0a381490b0a161c0f58aa1074e0e02108cb1f1aa62c8207ac11f01ba161c1128213070e03f400e804d0422154417e80f4870f051c1f982108427084c2a88a648427047c06e82250aa228dc1f9814702922a9c0f5c175027d047e00985850b060e642a885490a3213a40f58a3716ca047c2808ae4823f02d408f41eb8b0616141cc85190a92004c05e81eb073a0e642c2858707a60e041078b4283d713a452085011446047e0fe8deb0c1229aa009c01303d617d411a8615023e16142c382ad14620f4465b8a32823f004c0f585f5046a18541c383d307ae0bf45a1401383d617d411a86150b0a161c15685850bea22940f58287023e004c1e38a370a9629041f5821314790f1e08f8013051217d40f582350c2a08941f9814705fa03d42a585e1078e2d6c1f58b56878f0fa41ea8b4a81eb03d45a2411f83d61544203811f146d004e0f58211016a07ac00982118aa228da009c1eb0bea08d430a8289044a0bf42fb83d5168a2be42a58b4b0a3e0974017806700a201741f985eb028e189c1e583cd07e21784108853d1692004c24b83c68bef) (q (ReplayFast.packedGroup 6 0x2e9403a8ba1037202ac04b85eb1a7203942d98ba281cb0abc0f340ab8042028417e8b7103fe07c45d14097804202cc17e805b16e101d602f8211173a2eac17e8b71040201d45d182af0cd101d629e805f975601d45d1805f00da2ebc0358ba50042028c50a8a1311322ea427b85a305720db42c0405f84222e740b780210166028417e8b7100a20fc42f580e5012e02ac5d38bad00be08046ad8ba081cb1e9c01040ab8042028c141409785fa03945b84075855208445ce8bab02de008405980a305fa2dc40288a8b0bf607fc5d08ba701a62ec4007c07507e235f410185eb1b62003c0eb81ef175a023e27484e680eb00840698bb104222e7405982fd16e201ac0058ba50202076c6578bad0be2075a011c0cf0043008401183fb0a962ed2011c2fd16e2025c0118ba303fe008403a8b9d02de2eac0528747174a094c0de808f0bd617cc69c85e9152a0a0409584e9044a2e84675839680eb01d45d8809700462e8c12982fd16e207fc01280a5021a0aa404785eb1a7207b42748166811f01d45d882fd16e2025c0118ba303fe06f402f8061175a0e64394402180ea2ec4010809700462e8c12982fd16e207fc0de808f175a00d41ce8383051601b4283408f8042025c0118ba304a60bf45b881ff037a01441af808f1afa01b45d780ab09d20a2c06ec399041d02ae0368baf07ea139a047c0ab071e02ac1fa8baf00da0e4c274808e81570bf45b8809700462e8c1cc80aa80bf00d41ce805e80eb151c1d580dd08e62ebc5db83ef014a05d403a8747174a147c0118ba30042025c12982fd16e207fc1e18a9482eb11cc5d7806d011e0eac06ec4e90d6d023e010809700462e8c12982fd16e207fc0de8051068501d65d583ef014a05cc13f402180ea00845d8407581ba2ed404b80231746094c0de82fd16e207fc108808f17560f941f08bb7175e01d40c3402180422edc1f48473175d008606e8bb5012e008c5d18253037a0bf45b881ff0422023c5d58021030d037604b80231746094c0de82fd16e207fc108808f175602941f183eb07ce2ec45db8baf04ee359a011c175060a2ec401180af050614045d6865d01b905d6011824f04da2e941828bb100d61404109818b1769008e0ba8bb1014a0fbc05880230a02128204bcba708662ec404b8ba304ce05d628081b2812f10cc5d88ba7014a095404b83e507c22edc5d7826b00ea02c204bcba707962e9c0ba820b174a09642198bb105fe0bf45b88051012e01ac6be8db1148e0aa412a8025014a06c45d78075016209a415d8baa83632e9c0ba820b174a09642198bb105fe0bf45b88051048e025e12a820b174a06c45d48ba702ea029404b825104d20d340588549051a01d45db8225175e147c1ab425584162e9412c82fd16e22ea42198bb105fe2e9c0ba805107be0fec1fa83fd176a2ebc5db8247022a05c45ce42478a3e01ac496420b85fa2dc41058ba903fa2e845d38353048d082e2198bb105fe2e9c0ba80a5175209541ae82c107be0fec1fa83fd17422ed45d78bb700da29ac130820b05d109565d4843317620bfc5d38175014a2e940358259152a36c41058255058602c41ef83fb176a0ba608a8a4f17390b0e5d280750cde0b0c5d74255974a01ac17f82fd16e201441358269176e2eac1288254858713e45db851f0ce10b062198bb1174e02941ae81db07ea0ba215dc2af0789091e1328a7482eb176c27481750cba2ebc1e88cef175905d61d583a702ea2eb2109c3a7175a0bf45b8854b092907060e081f2819b033425c41b5819a1ad20d9c3cd0c71062e1fd8167872e0d7c1b382e8826b2b8c0698bb101cb2ea415482c105760b0c15c8b9d06c62eaa055c1ff037a17bc030408f973a05bc109408d86be06ca010c0250042005c01184f90756298a02ac3f71945009609a8b71011e13a401282a904222e740558027003e059c5d182af17562ea402a808d02e205a45da8b9f07f60d3c362882f174a2e9c0d881ff03d234e42f5851080ab08445ce802502ce2e8c5d482af175604d45b880e5011e13a415480ab014a062c02a8a9f174d015605581bd01ca023c274813516e207fc19c8ba504222e7401282af17560aa402a81b500d20d0419141b5837a0154142800d14de18da0c5c26904de2e9c5d281bd03fe0ce20b3c501011d04d61d9802700320e1a072c08f01ca2ec41f284f9176d039601383df0a71023e013808f072d03561e8818a811f08445ce80ab01aa0f7c1fd83f507de2ed45d78bb102e201b417f872f07de2ec417f8211173a014c1ef83fb176a05c405583f5175e01b41f885eb004e10f41c98bb3074a0ec45d681d716e1009601283fb176a08445ce83df02e20fbc5d882ff01aa02ac1fa8baf00da080a012c027071e039465785f105fa2dc40478ba3004a2e9c1d58bb1037a075c1418bac804b0094052813504ce06d2047c2fd16e2039465785f10c26082c1cc80ab048e059c5d3808f0269059e1d583a702ce2ec2123c1ff048e00140f340e5873208445ce832517561774046809702e204d45da8ba705fa2dc40728ba303fe125c0558027014a0e5c27481ed0c4a0ef420284a90949039613980e48bbb08445ce80d502010c961088b9d01aa05bc080413584222e7402980ab004e04d4133826904ca2e8c5d58ba502de01ac2ee8d7d05fe14e45d84135803e029409a40e5803e) (ReplayFast.packedGroup 6 0xe7c61f425987420e6c5c04253803a0e4a02dc25300b502ee5c28c41073a310a02dc0bb03fe0a146f4805a81db0964130825f189d00be11a80ec800300c401780008763263c4d4849313a10d9e2ca84ee86c702bc6cd434f86ee135c2ad8426859713145cc417b8902102c21a817b104901ce03985a90a120d3a039c9f1059601cc0cc85ad0b52163c2ac836311962152039c2cb08c2120454680eb00e50b2e4f885a90b5a0d3c287884884971b7407787f880e70b2c1b8836680df01cc037824a874b13242988416872f14ac4f742f98a2a112a17bca430c220932163c1cf087509ce28a804683070e4c1b482b28277007c09d41658b6e0be2071c06904e500fe17b8182807b0b1c07140199afe006457e85bd0b7616dc01e803f02c90e1e0288d0880c302ec03043838186181a14dc07105350b0e2b882c286db14ac09e43678b5215542c7859109ae21a2181c20706050d8e371844d0dc9091e5aa8246867f0c34295833f025d04ee184802700320a6c6b68217027602c21aecbf916750d3e2c6834e82e70fac0b943578826110a1a7c58f0b2221aa1a6c33f04890d0e2c38d4e865f030c124426b84d60cba0f8c45b0f2d05fe0bf81f0867f129c12441a9814602b40d441c1862e2d62007c00f0381091e123899e86731b443c641c98e4201ec410409f813e0722197c78908a21e32192c299064e2cc45fb40038346000a191c32f0161019618f8064862b106c15c42ff927e251430588d685fb364445442f9833600da158c2b10b510ba60508c9c85a70b4c17483d307a22f42174cc6707ae2f4a059c0b315260f441eb8b7485a72f5463883d518d10b1624584b0853f074439940a5853e0292161c57f01490b0606f877a84ab074412a42bb8892109a044cacf1a7a022215cc4c519350ac62c78920852f246c1bc893e816702cc5b941fb83f627b2145c38b1b290a0e18882448503167c13c427f8902130a0c1c26f030509de01f806284eb31ac5eb83d718e909ce033806d178109b6184821e81ef03dc15e40ab93fe02ac5dd83d7180d09ae22684570f3105ee0bd84c284b70b7c2d08a0a81cf039c2c0425581de0a9a128c43d0205091e65f89bc84670c1c10f422983961d8a10ec1d11b21084e188870f0e2a1c9c11084930e5501de03b87da84230324054420b83fe027203cc079067507c613b833a812b172404a41ed804e007407e41eb8de603bc45741e9809e139424d41e7862a0a5a0f2c3771619062637780ef115505760ae818883870eec2a941838ae615ac2bc857f0385038e071818283bf0c7c64940fb883e26d207bc0f701f600aa0edc595193d06b62b381ac83af02d4326412f851204ba0a0c52b0281017e0a8805e837f019c2d2417d82fa345a063c0c70c3502fe1f280be82830c340a041bd8186186a0d9c3a30a4106c60618a9c820705a408141af82fe1d1a0b9c1730ba20ac20d6c56f0afa15d401941ab84e607da03ac2f500ea11e20cdc52b0c09062e2ce8187898a078c2794175891a12b20b7c59f19a5059e1da853a827b161c3394005861a001209acc4d17b208a462c412b80f608ca072c29f06d5037e0e780d58aba1362069c3171925033e27d827481672e5c1e98b94815727fc60140a586d60e3a04ec779013a0dcc3c0409d86f21de204bc0c30111023e1d5852080eb0f44256406180a22ac202fc0df03d500b668d802d08ce2672019c36b072500b60168d1b090200cc23389f5136900ce23389c6805b346c23389d8804b107c4e34023839e0a9a010c5c706a9003e2b8857f05a500161448354800709dc41640018002008406783c7174d00060108001084a1e9a000c00f00022e8c001833f00420bf45b88cf11742080429a40038006003c0008ba3000a0b1401087a704222e740b88bb502d22e7c50a8a130316127c10e40058042000c03085eb0c4e08445ce8169173e003c0008ba300462e9c05980a105fa2dc401280a5005a2e94002843e805b04f40cd86c4800b06bc0ef4003801e00045d1800504222e7401080b305fa2dc40288d09000600cc1018ba10552025a002c06b00d22e9417c8b9e8003003c5d4834f05fa2dc40528005174206b401080b30142003c01680010bd634e40f382a90c4e008c5d381df174a07a41088b9d00be1b140f28169173d001601680210166008c5d3807506821f4c000c02d004202cc17e8b7100b60184000800480eb00b4007805f000a01842f58d3900421e9c01680a3013a009403a80d5175901d6027835f005606ac04781e880c300841088b9d0f4e05c45da80b305fa2dc40eb8061175a0e8430e8bb2800b00b401080b301460bf45b8805107e235f468485eb1b62001403081e9073222fa02fc211173a008405982fd16e201ac0348091174a2e7c5518ce8805b008417e8b7103fe14d2007c211173a008405980a305fa2dc40288bab02de01d45d380d3176200b45d182af0bf6003c5d0402d80ea2e9c02f8bab05fa2dc445a8ba10066008409a8211173a034c5d8816f01660144251851b037e2e9427f825b0bde00b203ac05f05fa2dc403a820103fe02ac5d081b7174501d601080b305fa2dc41088b9d175605bc03a8a8b174501d602f82fd16e201d40198ba1012f06dc01080a103e101d61088b9d175605bc17e8b7100a200840598d0900be2eac1088b9d004202840358001001a))) (q (ReplayFast.packedGroup 6 0x32dc022405580222fa406b8270809b030c3074045827e30da008c01100aa30cc05a83ef01ba0e3c02a8045002201341b4866503d90376205804c816b038461b407f87a230da02ac0550ca230da02ac055178a0f4c1934055818600442ef404580aa02d461b8045186610bc0228c330022030c30d807f042e2f1205ac4c100990156234804c808b0384008cadb15b201340088bc5018601141454011823201546198147009a05440c6819f181609640b480110976130461d8c3904a21834699813308ea0f2461a401196fe02d40288067186e037400883e11aa630d206ecc3716fe17ac1e981d701ba30d2008c1691a9200441f883210ec2093c18e82a905ca0cd4618405587aa0c9a026c0550756013202ac05518660e9c026405580aa017c605405580aa30ec08e8c39186e043c5fd8251195e17c43ad811916fd038606181a2809b04740268c3301c2329402acc3707a2015461a40e1987630e40268c330232043c5bf8bfb073e10f4160404d81c2013427640e181d6108c0d98c37064a30e419780e117f604440c28b7f05de0d7c19880f90dfe09dc22e864906b635242f8810303ae053213bc43d04ed0cc6177835f036630dc1928c39065e12ac13bc5651875061619780c304ed0446061839b074230cc5bf804d00c503861928c39036630dc07083a102222dfa070c325187206cc61b832f030a30ec25580f9041e30d461d892901c2103a197c1b3186e0e9c61983d1064f32dc61a4325885e0bbe61981b3186e030c07c81a38bbe068a0d9c1b3186611cc61a80c301f2177c176c3d5178906ce06181b284e3045c5fd421787a60d8461a40c381a230dc0618bc5042e034461b80a307ae294c6194259821e2fea10bc3d31869068e1eb8bc4827f0f4461a413b8b6e2bd467240fd999229b200bc9d7002e04fc485813b0e4603f446980b1137e14ac0d189c9068e2844189888f14da0a64094834913a6052c103862f08320f4c2e884b0834702c40d185151285068e4df8403137e096425840b1816204fe3df8823002e351c485413b93ae04ec4d68d3b002e242c07e88d306160c4c18c888f05320bbc0948c8913a503f607e89d6827b36440e383450a9a09ec1038282816304ec00b890b0162234c18b89d68277005c1a3890a81fb005c6dc890a816314ac2db8309027a25b44d6841513ae274c64584931329005e00b852b051206944df80b10aa6275c29781db132902c60d289bf0f7e10044e98d01139214544a18995089e12ca04bc2170491007e09d80b1027e085c3e840179046005c4478d570f7d005e0cb80971046007c4698293002d025e00f88d300df0a4c16d8285000a081c18982ec803f0b6c19381970649005e5ae87be80071bac07788608003109404681910986120c23285c90b8a09fc0d181c907fa0004037838d016209c41974001996e0ff40d181a50732025c2f385170766005c00180b104e20b4c08d80e901660b4c30b811505c6000405582a9066217ac06b8d1f1a9205ac0804017802e007c330869b01fa03bc07444658a2a0ca428787fe850714ac141422d985231641168bd888c30c9c16d832488bf1d0c3dd81cb103d116e2db8063014633ec26544578a1214da1f5c5a105ba0fac665444d889a0012160c2c11242115c491851319c6249222bc92719ba143449244518192183a226c1a105c50006000805c88871dd43b183170f8d10fe4a189470a62251221ac7310fd2072c3f1443399521fda123cb8d172611d45bd4105820a091c4c84427866e0022052c0a5071d109627c880e820b091c08244218b16196a053c5cf014d107e05085e2883b107415e44178c96078412444058d6e0e544078532825709f409543f98c4609320e9c52d09a6074c173437f8af60dfc20e432f865e0d3219fc48f19e907162278403038906de0db833e878f1c9c0778970864b0f1c2d1832487ef03bc3ca42cf8ff603bc36f400f8b42160c00782ce87d70a6419387c887d3074426c43d988aa32ea1a1cb2313b1010e0218126867f15844388552850b0684142432980522c720abc1d902ad05ee22f817a804f009c09f41c987b233740e483e31321098e24083428393194c66e81c882e7098c0b9428585120cfa0abc15719ba0a141f487b4850b0f8c32982851379055e0cf8cdd02ae072619485a882af07240ab83eb19ba194c36b83f597921e5a1f5c1c919ba0f8c3de819f07c61c841f581578b0e1204210815687d71f844b543e9969a1e8a142cb4d1321055e186852b051204bc0a0813d16160304142815687cb0c9c1e541c98392337437386530e8907260cb83e307ca33740e488210f7a072c04b82db17850f961f483e319ba0f921f4ccdd07d21b9c69143e999ba0f8c1f3c88b1aae20821f2c7450dce1ef21f1c50906010f360578cc6878f1a145fb8899078d0f2e16d8004878f038416740f788ca03da0bbcc251722080462b410d824e05dc08640438192010a1e2c899086d0f0e1b98cba877b0fe440843bb8ff6201c224881880f701ec403426b84d61ecc3d084490f290a5e1da829683f302bc0fc4095812a0e5219ec0af06790ed61ba837312d109664eb89bf091e2652082c7b1135503ee20a8cac804b107c01280fb0916267205dc259017503a6074810517e10986130877e850b36740a24261891e1e1a12fccf910e20d5212cc2591706) (q (ReplayFast.packedGroup 6 0x8d411940eb87260e5401481f8816b144c0218281199602d454b88871aae1eda05ac1a504f2162414080b50f5e1f0439f879d091e043c00240b58502332c05a8887039e235c44640b5808602d40e78b3c816b069414089b71316272c24780b5093a31e205ac98b136e113c28b80ec813702d42a9408393ce2242021c09b00860a0404185130f22037c4b340438086020c14080ef0a2e065c0b68700819f1c94077896e816f02dc38c4043810603ac14080cf0086253a067c281010603bc0cb870c810703e413c85730502332c08980830136254c3c481e30022028418780ce813703ac021408381d6010c04d8147022603e413c85730502332c09a879703c6004464281ab15a207d457180a10466006c18681eb01061ff4293820912e504d604d8147022603e413c85730502332c067801103c604d42988792826b044c0d281db0091033e0678c8503562b440fa8ae3014208cc00d830d010604d42988c65045a0c7c3eb41358312092c18f84768137044c13c80eb0ae20a046658151032e05bc0678c85035607d457180a10036026c186808305d61b643818531026905be0cb811301f203ac00881e300861b320a8c197022603e413c80eb0ae20a0466587050dae0bac0f185c9002202860d58ae306a9008613c856d0502332c0f1801103562b440fb81f515c6028400d802101360d540bb860f0a7e2d4404182748227069407781130a2e0b040a88455032e1c220a8c0f902a2065c289870a82a30a046658151032e1b3a0a8c1e3039e00445688c248227145c07c84130226144c15c80ec822703bc07c84130a26044c0cb82b90e2d044e1b983d881f303ac07c80438a2609e42b88517057a155c66580430226043207cc513199603e442d8517108e0a0450e885c81f3144c28b8ccb01f20b043a7815110d103e628985170502332c07c8755109a221c0a8c1cf02a103e60b682cb01f105ae3a68d0110bd05a60e5880282cf2a445c7415186ea13720a6c52b03b104fe18885c51a2104de26283e882670b74096413186520e4a08ec3451b2209ec0e385ab048904462b48110809b0c440264119876e0bda088c5770585043e18985d68207044416082610206043c3a585a10efe12bc2238cce8223040c10a874b021f043c3b387870efa2c9c160410f8206043c23582c10efe043c2238261095d043e0d2810302de1e0c170851301da1314160878719961d2c2cb82610bae13641898005053d040e3c28cdd0f0d03e642980ed0a26337442840ed92820ac449f893d12563564286893a81d30a240a0812f14860f1205ec3e30a26142444187b3002e166c14881e3017a0c4c15a40bd8a2a144c28483e31106005c3d981e3017602f449b8289117211340cb81250236048438d80e901de012407681d306fe0af2076c4e50c360502074cbed16f22f9c1cf820117d613945f240e786fe0caa070cb13009103760f180ba817b2b44642812e817700140d58010812f0c241438096816f03bc02440b1816202dc28b88cc816f02c42878ce3119102c605888cd016e16b2058c513016102de05880b70a26233205bc8a708a622ca059c1cf04fa0812058c8a7118e0dd4682875e8087335423382e1008615c415e407b80f61c3a03bc077029502ae3fd82cf17710216289827280b31c9c1e08714805f0694294850901ba038425f84bd096a00042a9802f090617242dd84e10a26040c1718191010a0c0402c40858a52161403c82b7057e039c65840598a26069407080dd0a2a14242728483097e12f429484b50002154c08180b103220b8c154811b022a137c01780850422071c07c8d1f05fa06fc0b580bb041e0e5407683df00b21dd43e180bd0f8d016605980e90156016405b410381ba139407084bf0906021428a820f05a503e62e4821f047a0a7437040e1834a038428485150d6d038628a852901c203ce212855281c3037428a821109ca14242e680e1150e08fc1ee839481c306040c983d7026d037628485290a2a33bc0d682e681af142440740c389a20b9a05ec5310992164c6ac85d50a4a0c4c18b8d41040e344c46140b5897a12d400040818fba20ac18b87e680ff1aac39681d10ea5017621587bd0396208202ac45f157901460f18010809f013c1c2846305590136040824880930134024895e809b013428b8964809b259448b850d143a2582024c51312c901161d38cee80230144619804d074630dc65b8c3507a62f140de8adb06be01240228b7f073200445f48031017a01742f6850b028e06c460580d901e6108c06b4051809a32dc61a83d1075630da026c055186e01441c7801d009a30cc65b8c3501862b6456d83d5016a2f1202accb7186a01345034051809a30cc65b8c3507de01fa026c01117d201145bf803106be19441c78c3707be0fec61d804d048230e2026c35f071e1b6c6778055022e0fec61d804516fe194461b80bd187a0f7c274801117d200c40288cb7186a01b45fd817101ba0134617825702e60e1c1018c31086e0aa41b1862909ca013c11d81ba81bb01145bf80bd187a32dc61a806d185a283c12e8167149d013661e83fb187601145bf80bd09d2014465b8c3500da030c02681731861013605680af06a217e456082370472105c64c833c808b01340228ced186632dc61a83ad14860bb206bc383071102d639e85211a0e20e409840459866) (ReplayFast.packedGroup 6 0x28e43e140f98ac615ac2c3807305b20c4c666879714721f12073c58301ce03b60e487a081cf004c2df80890aa5035e00985bf0aa617042c18587088e130c13580d701131aa404440d7888e161c2e084c30b06004c225850f0b0a16fc2a983290ffd034608a89f6819f046c4fb40898112033c4f481ff1565033e10081fa8113004c4f98ab903fa2b5202ac0d1144100e600989f3073e2c3a009c08900aa033c2c285830b0e154400981d901ae27a422f8039141204944fb40d78b0a0764067858301961f945218063003a0e3c08583dd02ae117a044c551019e16142c18587002607640448381018e042a02ac585044a076402a80cf018a154406b8611148628c451b839b024628ea06bc22500aa154406b89db140a033c107847114020f444fe40d7819e03142c28587011228dc1ce87f08113033c2c285830a9214642c38089159214042388ae5168a07f404e4089819e03141ce83a1019e160c2c385bf08e22d1c044819908dd015611280d701ce072402a40e784ca20d206bc0cf0b0a161c1c080d7019e038e2c285830b0e03760e4829681af2b0c1158af8819f037406b826904ce033c2b1856b0d1d03761a983b313ee065c1a88353073217042c2856b0b86161c2df80e3157a1f2c0ec8ad701f2012c5158225028603741f981491535038e0d2835301c60ebc59440e38b0a160c2c3826b090a073c1ae898e81af004c66140558b0a160c0ec8054819f004c2c182e30b0a076455e80c78392117a021c4e900850316062851301da037c08140c58392003417f40bd8a262532038cc8b139900fe1658016805b06a41ca400d8a2a144c1f1802f001a271c4a3899d089e2db2006c02f0a260f8c2848017001a261c1b389c2801b144c1f185150a1200340e2843f03b500361f1851300e1002645c8009005a00340a283ca801b14b4144800d08ae154a016c52d051200342a9800907ca021418680a3069a1ae400d8d0702250036004851507ca0214144830d005e14b406381d3083e003405182230699003628a802f0871002628a8513005a00240628d19005a075406381d3010a00bc18688b90a5a16142e5800d000a049408d80ce801b0034042852d0b0a0c342e580c51a3200b427080c703a61424289802f117200fc0738486805b031468c80c7080202142898509005e02f4186852d0b0a0504173857b0aea172c0b1848703920af400b8447005a05d443d87a9074a26c2063c08509ca031c0a040cf883a121a062c51501ad011e1088a4302810036144830d0a5a04bc1248509010a129c24c80c480130a24296836f008e00240068d3080c31e744c980611a02262a030c51300c2262c1f1801680c3018400b4083819e020a061c129060502fe0e880d481771da407188df0186238428a80bb017d038e0e788d711c5030e28680bf8392239205dc5130c7502b6151855f0851024e1bd80c280c3194c3ce400b80160182048c00b017d0056005801480e31e844ce899900e2266411885230a12005a043cad1017501c6680898e80db119c010406b9352037c3d44069869623ea033c4cd136a019c28b893080cf01a44da80670b5901a628689af0a2628744d5406780ce26d4229897e80cf1eac033887d00d226ac4bf850d031626ba034c97f089e00bc4d34067842a269c227897e803f01c400f400d894e126428480c480170724319800b02d21434036806b0c7a2bc432f400b82d205340cc800b006e0544048808700ce0b7c034806d00d630446248b4118be0c5c00640678122021c005806d00ce19d404982df02a62f4a049c06900da01ac0718c0d1b7619ac0e58c088123021c034806d00ce04d419b809301221a3433c8319182a2f6c0ac815b00da01ac54386870c5e1a22048c09300d20244049806900d60bc2049c0690d021a4c331867a8123079c33f40878a06143431e400d80d201ac179868c8017021c09d8cb701c6019c036806b179605540058bdb0c8206ba005c06d196e019c09d800b17c2055424e817317bd002e09d806700da32dc0aa80e302fe2f6c0be8bbb093a2f7c0b7843d17ba002c236880e8017019c036800d0016024404984e90a0a2f1c157860103dd021e0aa813b196e038c036806700d62f2c05780ad010d05ce2e8816f0d76122c35741558b6e195c65b813b02aa038a0b7c6910d460c5c341413b827628b42c1852b0881054657b86808277056c32b806d00ce01ac2db8a2d02a2289c09d8a3482a3199c516414d829a05440b6c46b004104ee57d813a82a305340a886350d85054601786bc829b05340a881698d5a01a4036847f08361a820a8c1510042119c34c846d0d2a05b434e41518042119c034806d0c5a320c34b414d8d4a1a7c20d806900da11fa0a2c32d064504d62db8426804f0a6c013823c8227370c12640dd94ae29642e540bb8a362b8c12240b589c60532050c1cf02d10086170802080a31b6c2ff8d188033051400c845a8087028402840218a2602d41408ccb034a02ec089804301ba0082021c7bd0f3604d43d640218a26076428b80bb01da069405a8ccb00861cec03f81cb0042113c40140438a26145c05d81a500860a046658b3d01da21a4445887f091e113c2da8c2a8177332c1408043016a145c50e81031a02213c0f18a9701761fb209ac33f0f71044e434888b10fe0cfc444410f861a13aa07cc30d06aa)))) (q (q (ReplayFast.packedGroup 6 0x1b020bec1c9133105ee0e4884282ef0724430417583921eca0b9c1c90f8d05be0e487fa82d3072440c416383921f9a0b0c1c9104d056e0e4882a82b307244414157839224420aac1c911b105460e4899c829f07244e3414d839225d20a5c1c911a905260e48836828b0724456414383921bc209dc1c90ec504d60e4872a82670724403412f8392276208ac1c90ee9043e0e4870e821707243ca4065839200e40d289c30216043c46a89d900ca224c16d800509e22662087c1c9022a0724087810b13b2165c01c848d0ba614bc10d84b0821f072444983e502170724413812500e20744087810a824b07240178515138603140e489d9038a2662087c1c9021e04560d289c2822707243e1410f8392209c25480370e4e043c34282070f86072c554410f8392224c3e181c91aae209a085cd9111a904160e4802f06f201c2081c43301de1b1a07fc179105e0fe2038c039131e106c1d8807081fb06540a740f9838a031207ac403018901d620a807481cf0dcc06240e598da319c23a8c0e81c70dd406240e181c223ac06f876a81af0dd406b40e18a2603460e488ee8027004c07240a580260292019c013006502e6009838a811b004c166408b80261102044c013034d01ce009864280d7004c322406980260daa033c0131929017e15389e700fd007e18681a1031e022c00f4043955a089c248403980d6144c05c803911ea00e405c876d008600e405c8068808701ac289806b00be0fac02188bd01be1d72021c0891b221e94035805f0086019c0e381cb00e62032044c06b0086017c0338d91038e0efc039c14102c2043a033c021024604ca02fc0390eda017c039806b042a0b7c47980d111ea073c4738067093a123c0988c2680e7145c035405f8a1a01aa01cc067142201ac01c8089007201cc035403980d6144c046899f00ce2d5401c8a7900cd00e601c805f00d5033e18b811c807300e410a806a8073033c06880e100d600e4227825b0786255a070c06b01af145c06240d18a2601aa067c06b0a26267a035c1c900d502e60cb804280d70034035408d8332010a02cc37502f60312021c06700b200bc0e4808d1352085402f8a110085023602c80430392037c3d482150ea2284403340438392016402188fb042a20ec01788f5058e1db203bc377018901be0098d4e80b301bc02c851300ee023443a8067020a29e2046c513133e096c4ab803915d6019a03bc05900ee02262d0825b05be145c13c80c5088e037c1a7878a80ef01640378067142201ce3a8850d16ee21da037c0430dea23cc03780bb01de19f4473406f8086016428988f504b61db4034c2c7107501660218059039223ea02cc0590392269202cc00d0392010c4d489b100d209ec03788c3077a1c5402183470626131c02c82070a4a18bc0338d410ba203f4258812907a6052a037c1c900ce034c4be4059861209b411e828f025201dc150404380860724037404380e601b428b80c50086008422382dd0172016426a8067093a143405f8089165a1e2c3f981cf184e0146194805081130084223806d0a2e031402c8073011202e202cc04307d602340678d9701de0162067c513117902e638880490a2607944cf4073842a010a037c073008602e403788c2817301cc1f2804280e7010c23088c3102223043d44043839201cc021806a80e707240218009102221ec6ab87a880870084235851300e6010c0468979162e1c4a046c06d0a26255a021c06d05c2023442b850d12b204dc3f9830d00861e2a046c0730a2e0314010844701130ddc58683d90e0d01ce036871101c221ca02fc51310e9016628987128073144c4bc401380720164009805f007201cc0da8b2480e70314039839b0fde2c7a009c0130b7e070a039c039024203d401c405980b2017e090803880b3151c01c8123164a2ca401c808d07662c7c01fc39b018900e601f80590072004c2df855307fe02e202cc40b093a00e201fc073007e031402c80390976004c2df805e80e71bf401f405f8aa602343b24059818a16142c185870fde27f40e483b4807f00e4071803f0b322d1a01fc039002616fc55284b701e500e601c808901a2031402f80cf007e16142c1858700e60e0406b839f060a083c08d819915be2d0c0e48a5f00b207fc1fb40d78b0a161c1c08b47060a082c5744073807e00e4044807301a2031406785850b0e035c37e8b47060a0414574837703fe07c206bc651007d00e604480d1018a004c2c28587162a0e0401c407381a2017c06780c50b0a161c0928b69073e01ca068c3ab007d017e01f80cf00be16142c3811716520eac068405f80be2caa039c3811691017e53d80cf007e160c2c3807301ae111c225812707320b5c51581d70bd63524128805f1535035e01f80730b06161c59483b908dd01ce2c2858708160e042b1856b0b062c7c14b830505aa01ca068c381018a0e7c58f40cf941a03444f18089141210f422c80cf13bd022601f83a90b06161c260846e807f00fc06b808901ce0ebc54440e7822e035c08a8b288113004c2df80f2807f004c2df85530b0a00fc19483fd055500fe06b80130b7e154c073808901fe160c2c380f90206072401f8794820716142c181c90f7503e600985bf0aa614bc2c285830b0e1504287854309f6031407c866d0f761e3c3de8a830c8e1eb40ce86d281f3160c2c380f90f2a) (q (ReplayFast.packedGroup 6 0x3644058814d008605ba058cd91052602c465d8449038a010c0a740b182a2010c099401f815a007c06e80ab8162051200fc01b004a02b404880ab02262ef409a801f031d006e056801b01ca001c058c15501a602c2072c025000e14ac14980e506220a8408e81bd001a0322072c01b0212009200dc007029a06b400d40ad804a02b40a680e502de001c08840e5805e01c40488a7c815b00bc03880ad14fe05cc0128db9015b00bc0388091015a00bc06e807100ca131c07284da815b02445de84dd0286074400380aa804b02b40ca800d00e200946c840ad8176024400380e1082602b401782bb032502b60b18a7d00e1024604880fd0175024605680dd01fa05140a68317012204140b7409181220532082c8db021503f61bc800d00e1034e575819e810b021406340ad81fa047c08280ad01aa034c0878aeb02690416082811e815b063c0b481d504aa02b417c8070823f03f40b781139a8e042a07ec00701fa0534088cdb9028903f600380fd021203dc33e819e8213365c295810881fb001c29580fd1b2e042606880ef062e06c408e40fd81ee02c40178071054e03960e7813a81ab056c575813281a703bc07e40c393ce068a013c0e50182091a00fcaeb021d001e01c8007004e0a6400f826c804f034c09480650186009c0848b031911009e006807100ca131c18485b706da035401380e081a70194003800d00e20c2406941098006042450880d081ff1ac400b40fb82de355c08540d181a2053207bc14301de0512071cc8b00c903760cc8037818600da06ac41b078211e4152848b02b1030e2db80b90072030c00680710616019400380d38782131c69340c38252030c03283c10c9e27740ce40c380720194061814d082a031464540d181de04d2067c1c3032103360b781cb021503260e78070818b069c0a7848b02a103061ce80c4814b0e7c062409b8742031204bc44f0189025622a80c4811f018439b81370f35023628680cc802b32bc00a407980e2031c33b407380ca01c406388d680df004c1c8406785260a440a4405582ea05646ab8168809b143c284850d00e2019451780e300e100960e78114803f00340388065040e1f7a00dc3470175001e003801b1a5609ec189801f00120d140ab81931926034200fc3090a5600bc039836d00e200e406a81c9039e042c0e180fa8037001c0bc800903c1001e00f800700360034004852b004a130408d840b081201c40328111158e019a012c17900f1001e0038009003605e4174833a800f006c0bc800900aa007c090801b001214ac01c831102f20f3420b8c8f1b32054c003808a8037006c026800d00e20194061808d004a01ba046c07100cf0374517404d861227ac00d80090a56019a00fc00d003e01c40048179009a0cec32582e90506071c46b8064809b007c004852b061227ac026806785d206a407f81c700ca003446b8070809b0c24295808d04de025c141804d001a019a046c01f061227ac1ed8065196e0fec01c802505a101be287801719ea0492033c1530375007e004801f003605e402ac52b00f1006e2db801a803f007c064840b0812015405482430506030200fc52b025a02e400d801f0816102403384c1097e0254328840709fa13d408882b303da02940468126803f14ac0048179025a01e400dc52b061201bc033809a8013069406781a1003e065c00482850a32034c0a08d070036057c0478d1881a706e40af8d19083e18fa00fc197019e22e400485190342007c2a085211a31033e032819705120c3429580cf1a3210341a682070a1e00240388419002e14c409240cf834214ac144852f001201c41868197069a081c20c4027801a01940388341004a131c0138a290189009e032800d00e2030c1848397098e00e40138c8b003600741be841101ed009e032830900720094067815101a2231453c8347040e068c1898333004d033e01c822100c9030e0cb80c302ca033c0ab817b032606540ef80e0819f0c4429580d302a2033c0cf40d3832e047c069813d02a9034e508814901a60562061c19700ca003403884c70a56044c06141259a0205ca089c039004a0882061c31100ca054406880cf033e0a6401c8025035e2314061847c80cb0494032807081230c5c09e406580ca062c0898185025e36e40a5826300ca062c0be8113044a04bc0bf8181036a0d1c0ed84b106960c6c06f8090822701940c581611a8e044a0c2c0390312075c032818b025e06140b0818d006e052c18b8d910c3e0d120c2c185025e06ac032818b099e04a40d98313062e29b40a541b380ca0d1c0c54185825e0604032818b1a7e06120c6c065031606340d980fc83af075c0b0802f017e01c20ebc065031604bc0eb8a110309075e0eb814b05320c24097821902f9075e032818b1b7204ba0e4c1c90f9907560e4873880e3072403841d3839208a20e2c1c90775070e0e483f680f7072403d40ab839202aa040c1c9010106fe0e482ce8007072400140178392005a0dec1c9088506d60e48342836707241e34025839200920d8c1c90425047e0e4811e8213072408441af839208c20d6c1c90cb106ae0e48b22834f072469b41a3839221ba0cfc1c9116d06760e48986832b07244504193839224020c8c1c90da9063e0e4871a831b0724393418b839224320c4c1c912e106160e48892830307244e1417f8392) (ReplayFast.packedGroup 6 0x16c0468062802f005c046805a802f003400b803b139634044ea401780aa02bc00a801680ab01540fb80578122016a02ac03b0022078c05180570076003400a803700b60244445805501661f5429580f2814700ec21b800d002a04c2018c0b5014600dc00580bf007e016c0488017017600c205fc451016b013405a40a3809a005403184250145018e00a85510016026c065825300c5028e00a80a3016b026c35b800a8147005400680370016154c29580b5184a03d439d409b808a028c01f809b1715028e63580c11721012607380f5009100c61fe83fb18da14742558030810301e40778080805300a4051838e800f039c03c4005800a001a027c0050799000e0278002814f001405340bd800a1082007c00f000502ee002833c8163001417440ad8cae000a055c00502b902960028434813f00141ee40998c56000a04bc2df0005024e2d7800281231684001408d8b3e000a042c005120d020600286f880f700143b74079800a02ea039c0050ded01c6002833680db001447f406b800a1dca033c00512090196002883e80bb00143b8405b84f2000a02cc0050fc50156002884480a70014484404788da000a01ac04307010096002844901c1002e0018517000a000c029820f008e0044012846700b202bc05183df07f602a463b8b8f03d231a401a80550016315431082d280ab014c0b8805480b3000c289802506520e3a02ac11717f9011e00180250a1a02d40db40258006144c0018c2300a611ac012873b008e01543cd81d10e6d015602984470b4e31dc247803a808f000c0028c23004a01545c7805308d61cec0b380a10402004462a8267051a027c023805c80ab048c02940259846014c02a8c55004a048c5c740258402009202ac00300a614341438123004a059c00881f300520e4a012c00300a6119c01240538006143463a805500a62e3a02ac0170726028c3594053814a33bc6344047891e31da021c467000500ee01c80030a2e000c029879708ce1e8c02187b50916127401d8745012e31e416f875905220fb4023403b800a000c29580530f2e1e8c02187b50eee00ec1a3806b04b61082029c7a300861ed42098449001a27e43de4043801a1ef40cc8042809711ac00140478a261ef2021c6d707ea000c12d87590f4600e418a850d0f8100ee01c8009088e3592018c0030062144c4de825b0a1a1ed444289c10132061a018c0030a2626f40248d0d0f6900860048cef0305007e01087970006007c01088630a260b1c4b54021800a02ec5088003003e144c010885a803f000c00f80310f2e085428b80f9009100c60018031042a0122018c01f002a025c25780030a26123c06f896a803f007c05e80028043001405d8a1102d5007e06f8788800b000c17080030062007c0b68021088e011c002804316de0122002c0470006144c00180310a2e065c01d804d0062007c3c887970f1e001409b87348077000c01084470075011e0018031003e145c0cb8021088e1b3c3c48b0d00ee00343cd40318006144c00180310a2e01340cb804700a6012c6778003008e013428b802102460142025c00302da007c39d80a10866012c33e405180aa3082025c01f0205011e001804d0a2e01440ec40318006145c0268197003e0d0402c806503b22b5c32a830d008e0a240258bef1716097c629803100b60042032c003039e145c02c801f0702308202cc0d7000501565be80c1041a308a029c04d01d1010e0d28197003e0ce201dccbb162e01dc3694037811a000a017c5930b2a0182016c077085900961c0809d18d100160788004803f01b4001401d99de1adc62e80c118c1005e001850d072900260018517000617242e2825b003a144c00f82790ae2002400b83850862155c19481190219007e001850d0b62007c0228016803f000c28685bb0afe00ca00ec0030042171428684048037279c3a94017800600545338665002e167c00180210059005e00182bd023609e200ac517000500260018517000600742868392800f1b2c0e786f6800700e4001802f018a001c0ce84b10a2a03d2003c41b000600bc06280e2800700dc01c80170926106c2ca8009000e000c06e801b00e22d640e0847908f60c6418d808103a60a9c22280d90029005e003800301ba01c4099821d033d000e01b800700e2005c0638002802f00e40388037002e124c00d841b08f6165422280db1902009418d8319002b014c0e88a9709ba0a8401d8359052a005408040178036001c038813300f607340764007804a00240038037003600e400b801e806f01c406f8172804b0d1c00dc009022a0024012800700360652012c071001202fc0b1401f82a20c5c0cf401b8192364200bc5d900c9000e001813309ba00e402c89dd02d20f441624009802e002403940178a12002400180170a2a14a400d80930725006e00b851519d60e4a00bc017001201e2001c025000600dc00f801b05b6019c00480850541000e00d801f00060b6c00d80090086030c33e80fb02ed010e012801b00120152001c01b0012007c0df82db0006355c067401f804a007c00d80090086072c06680d502d1010e048801b0012007c1538043037e03446ab8b5d060e000c1478c9100ca168c07f4091804a00dc6c880aa8087364407b4025834a006a00fc01b034a03b40b9817504d60f3a00dc025015a007c00d80910526))) (q (q (ReplayFast.packedGroup 5 0x7400f800d0da603bc002805e803b006c006801d1042016400b80050f9d007600d8013001a072c00280231aae0072011c0050396006c006843b00c9007609586e880270014009803b003600341f340138036164c004801d001a001400985d4803b0034011801d0012006c00286ab0f9e364413e883319ce0c2c18982a1051e087c103822e804300340104023801a006c00e8021800a019200ec00900362cdc0068d5700b1006e00882cb003d005e0048b36802701ec18c87528023010c02680150041002e026800b0022002450880668023002c004801114220172008c2c700170024005800f809a221a005c009009a037c3aa4009801a14c400480050eae037c444400994220024163853100d500262988a11001a0212000c0990001001604b8000800700040028097039e1ba418c804d0e3a3364298871e80030004025804d000208340018001008e0074096800900860244005800f008a109401985b500a200f41648011001a004c0fe80491715004e0008043008e027428e803a801f0004023801d025a004c1ca8003015e013c007401380060004023801d025a024414c80328013003400080470261000e0268001008e007400d8009001a004c01d80030046009c00b809d18421cec03f80a51a8a023a00bc16500e202f400b4027801a00d40004023801a04b4112852b03360e0404e8b8b025a051c03e808b17a1000e009801b003a003409681470002076419482250a56066c001809d1716008c2e6807d17a1004e00681310025008e2ff8a5d0aa5004e0068001006a006c00e80eb086e154400580010126153c0538011025a008c04f80ad072600e400085b50cba004c034805103fa091c17d813e804716d432e806f007202241c68139004d0076091800080370004021800d001200a401589e70036007c011888b00460074575886880370004223801f005a006a015c029009a00240008447005600bc00f80ef0d9e1b4c03b8cba805f00440008447005e007c07785450dca1bb42ca8356805f078c03080b70106123c53c80808057002405881f68053011c000401d93ce21fa00bc01d171100260258001802a000402686b680030134006800b002a026c018805b0ae20004014803f0056015c00b807f014a0c64004809d0702317405d83948057002c00a8001013600a401f8057002e00bc006807f014a028418c80370bad00a605488bb19d60d940208029005500fe612803f19de308201bc49300710026004827f056612241b88a790e5a1d542f287528003005402680b500c6003401b8001006100de054804100520772000c0370a56154c00083ff1486041c1214017802e) (ReplayFast.packedGroup 3 0x1b2003c0130012005c001801b001a01940f184e9000e011c188852b00720664029808700da12742468c44800f004418880790a5600e40438019017201b4003809505e9002600680110012000c03c801b162601ca004c00300360082001c00d000a007400b801b0012007c0cc86e9000610ea00fc009003a006c0cc87208013001400d801f0b26002459b803910fe12342e9401f803626f4008801b12d6007c2248990803f004400d896b007232cc03a401d8022007c077801b001a007400289e711150076004800d00362cdc002886915ce00e200bc01b0076003400b80050ea5005e006801700f5004e008801b0026)) (q (ReplayFast.packedGroup 2 0x2cdc0034013800a002c00180771a0a00140008b370ea90046008885c801f00444b3400980221e42003c001001d000e0018001009a037c02e4003800201340334001800a003400980090622000c00b801b09d201940f180070b6e16e400080ab010e2b72003c0110036004c0018009001a01e400380b9004a) (ReplayFast.packedGroup 1 0xa800d009a0004001800f000a0024163801080070004002800313962244163803a80070014001800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24126 : (runProg 6 (evenMask 217) (s24126,get4 s24126 0) p24126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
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
  have good : Claims4 f s24126 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5278 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,Z6006,Z982,Z982⟩,⟨Z2030,Z7262,Z2030,Z2030⟩,Z3384⟩,⟨⟨Z290,(R Z5490 u117 117),Z290,Z290⟩,⟨(R Z1205 u56 56),Z6202,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u126 Z2386 126),Z4371⟩,⟨⟨(R Z514 u12 12),Z5636,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1497,Z6478,Z1497,Z1497⟩,(R u116 (R u99 Z2649 99) 116),Z4997⟩,⟨⟨(R u71 Z746 71),(R Z5796 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u102 102),Z6810,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2964 121),(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5302 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),Z6048,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7523 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3503⟩,⟨⟨(R u71 Z321 71),Z5519,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6262,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z4615 u107 107)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5674 u107 107),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1574,(R Z6546 u28 28),Z1574,Z1574⟩,Z2738,(R Z5046 u127 127)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5818 u109 109),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1836,Z6887,Z1836,Z1836⟩,(R u121 Z3048 121),(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5439 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z6098,Z1114,Z1114⟩,⟨Z2208,Z7608,Z2208,Z2208⟩,Z3613⟩,⟨⟨(R u71 Z361 71),(R (R Z5562 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,Z6368,Z1375,Z1375⟩,(R u80 Z2498 80),(R Z4713 u117 117)⟩,⟨⟨(R Z649 u109 109),(R Z5697 u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1606,Z6600,Z1606,Z1606⟩,(R u120 Z2857 120),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5846 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1879 38),Z6926,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u126 Z3205 126),(R (R Z5186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5471,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),Z6146,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2281 76),(R Z7736 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z4116⟩,⟨⟨(R u65 Z424 65),Z5612,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1439 76),Z6426,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u116 Z2590 116),Z4953⟩,⟨⟨(R u80 Z693 80),Z5769,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1692 65),Z6678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5111 u84 84) u117 117)⟩,⟨⟨Z917,Z5960,Z917,Z917⟩,⟨(R u7 Z1981 7),Z7026,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321,(R Z5239 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5284 u107 107) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,Z6014,Z1032,Z1032⟩,⟨(R u120 Z2064 120),Z7314,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3413⟩,⟨⟨(R Z297 u102 102),(R Z5495 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1223 120),Z6218,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2401,(R Z4407 u117 117)⟩,⟨⟨(R u76 Z520 76),(R Z5642 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1535 126),Z6492,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u120 (R u116 Z2693 116) 120),(R Z5022 u107 107)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5801 u107 107) u127 127),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1763 u102 102),(R Z6839 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3018,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5309 u117 117) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z6060,Z1079,Z1079⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7530 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u71 Z326 71),Z5530,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z6276,Z1341,Z1341⟩,Z2454,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z599,(R Z5680 u109 109),Z599,Z599⟩,⟨Z1581,(R Z6554 u28 28),Z1581,Z1581⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R u80 Z808 80),(R Z5826 u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u99 Z1849 99),(R Z6891 u28 28),(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5170 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5445 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z6106,Z1126,Z1126⟩,⟨Z2243,(R Z7646 u28 28),Z2243,Z2243⟩,Z3725⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5567,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1381,Z6382,Z1381,Z1381⟩,(R u57 Z2518 57),(R Z4907 u84 84)⟩,⟨⟨Z657,(R (R Z5753 u107 107) u109 109),Z657,Z657⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6618,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,(R u120 (R u116 Z2911 116) 120),(R Z5089 u84 84)⟩,⟨⟨(R u26 Z869 26),Z5855,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6972 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u126 Z3209 126),(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5475 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z6154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2286 76),(R Z7743 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R Z4131 u84 84)⟩,⟨⟨Z436,(R Z5618 u107 107),Z436,Z436⟩,⟨Z1461,Z6434,Z1461,Z1461⟩,Z2613,Z4960⟩,⟨⟨(R u7 Z716 7),Z5777,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6690,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u121 Z2952 121),(R Z5117 u84 84)⟩,⟨⟨Z940,Z5974,Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z7097 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5290 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,Z6028,Z1046,Z1046⟩,⟨Z2083,(R Z7356 u28 28),Z2083,Z2083⟩,Z3427⟩,⟨⟨(R u7 Z308 7),(R Z5502 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6232,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2411,(R Z4435 u107 107)⟩,⟨⟨(R u76 Z574 76),(R Z5652 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1546 126),Z6512,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2700 116),(R Z5029 u109 109)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5806 u107 107) u127 127),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6844 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z3022 57),(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5423 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6070,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2180,(R Z7588 u28 28),Z2180,Z2180⟩,Z3525⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5551 u107 107) u109 109),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1359,Z6292,Z1359,Z1359⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨Z620,(R (R Z5686 u109 109) u127 127),Z620,Z620⟩,⟨Z1590,(R Z6568 u28 28),Z1590,Z1590⟩,Z2836,(R Z5060 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5833 u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1853 99),Z6896,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u116 Z3106 116),(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5452,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z6122,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,(R Z7688 u28 28),Z2248,Z2248⟩,Z3818⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5576 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,Z6400,Z1389,Z1389⟩,(R u121 Z2541 121),(R Z4914 u84 84)⟩,⟨⟨(R u80 Z679 80),(R Z5759 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),Z6656,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z5094 u84 84) u109 109)⟩,⟨⟨(R u26 Z882 26),(R Z5862 u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1925 38),(R Z6993 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3231,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5480 u107 107) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z6180,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R Z7754 u28 28),Z2306,Z2306⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u26 Z460 26),(R (R Z5624 u107 107) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6452,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R Z2635 u52 52) u179 179),Z4977⟩,⟨⟨(R u7 Z723 7),(R Z5784 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,(R u121 Z2956 121),(R Z5122 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5984,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2012 71),Z7146,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3355,(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1060,Z6036,Z1060,Z1060⟩,⟨(R u57 Z2093 57),(R Z7491 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3445⟩,⟨⟨(R u7 Z316 7),(R Z5512 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z6252,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2425,(R Z4559 u109 109)⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5668 u117 117),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1560,Z6532,Z1560,Z1560⟩,(R u116 (R Z2716 u84 84) 116),Z5037⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5812 u107 107) u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1818,Z6869,Z1818,Z1818⟩,(R u57 Z3032 57),(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5430 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z6084,Z1105,Z1105⟩,⟨Z2187,(R Z7593 u28 28),Z2187,Z2187⟩,Z3550⟩,⟨⟨(R u7 Z338 7),(R (R Z5558 u107 107) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z6358,Z1369,Z1369⟩,(R u80 Z2487 80),Z4667⟩,⟨⟨Z628,(R Z5692 u127 127),Z628,Z628⟩,⟨(R Z1602 u127 127),Z6586,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2842,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z5839 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1861 116),Z6909,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 Z3197 126),(R (R Z5179 u84 84) u117 117)⟩⟩,⟨⟨⟨Z160,Z5466,Z160,Z160⟩,⟨(R u7 Z1141 7),(R Z6132 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,(R Z7696 u28 28),Z2256,Z2256⟩,Z3854⟩,⟨⟨(R u1 Z392 1),(R Z5586 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z6410 u28 28),Z1393,Z1393⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4927⟩,⟨⟨Z686,(R Z5763 u109 109),Z686,Z686⟩,⟨(R u1 Z1666 1),Z6664,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5871 u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R Z7000 u28 28),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z5484 u109 109) u117 117),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1177,Z6192,Z1177,Z1177⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7763 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4315⟩,⟨⟨(R u76 Z479 76),(R (R Z5628 u109 109) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1487,Z6462,Z1487,Z1487⟩,(R u116 (R u99 Z2645 99) 116),Z4986⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5790 u107 107) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u38 Z1729 38),Z6735,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u121 Z2960 121),(R Z5128 u84 84)⟩,⟨⟨(R Z969 u67 67),(R Z5992 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2019 71),Z7185,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373,(R Z5273 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5279 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z6008,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u38 Z2041 38),Z7266,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3385⟩,⟨⟨Z294,Z5492,Z294,Z294⟩,⟨(R Z1206 u56 56),Z6212,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u126 Z2390 126),(R Z4387 u107 107)⟩,⟨⟨(R Z515 u12 12),(R Z5637 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1498,Z6480,Z1498,Z1498⟩,(R u99 Z2655 99),(R Z5017 u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5797 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u102 102),Z6813,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5305,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),Z6050,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2136,(R Z7526 u28 28),Z2136,Z2136⟩,Z3505⟩,⟨⟨(R u71 Z322 71),(R Z5520 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6264,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2451 u109 109) u127 127),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5675 u107 107),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1578,(R Z6548 u28 28),Z1578,Z1578⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5049⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5819 u109 109) u117 117),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u99 Z1845 99),Z6888,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z3059 121),(R (R (R Z5164 u84 84) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5441,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,Z6100,Z1123,Z1123⟩,⟨(R (R Z2210 u35 35) u171 171),Z7623,(R (R Z2210 u35 35) u171 171),(R (R Z2210 u35 35) u171 171)⟩,Z3661⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5564 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1376,Z6370,Z1376,Z1376⟩,(R Z2501 u128 128),(R Z4715 u117 117)⟩,⟨⟨(R Z650 u109 109),Z5700,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z6606,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,(R u120 Z2858 120),(R Z5071 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5848 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,(R Z6949 u28 28),Z1885,Z1885⟩,(R u126 Z3206 126),(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5472 u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),Z6148,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R Z7738 u28 28),Z2282,Z2282⟩,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5613 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6428,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u116 Z2599 116),Z4956⟩,⟨⟨Z696,Z5772,Z696,Z696⟩,⟨(R u65 Z1694 65),Z6680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2949 121),(R Z5113 u84 84)⟩,⟨⟨Z926,Z5962,Z926,Z926⟩,⟨(R u7 Z1986 7),Z7031,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3322,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5285 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,Z6016,Z1038,Z1038⟩,⟨(R u120 Z2073 120),(R Z7322 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3422⟩,⟨⟨(R Z298 u102 102),(R Z5498 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1224 120),Z6220,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2402,(R Z4408 u117 117)⟩,⟨⟨(R u76 Z522 76),Z5645,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1536 126),(R Z6496 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u116 Z2695 116),(R Z5023 u107 107)⟩,⟨⟨(R u80 Z787 80),(R Z5802 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1764 u102 102),(R Z6840 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z3019 57),(R (R Z5149 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5312 u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1082,(R Z6062 u28 28),Z1082,Z1082⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7561,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u71 Z330 71),(R Z5547 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,Z6278,Z1352,Z1352⟩,Z2459,(R Z4641 u109 109)⟩,⟨⟨Z606,(R Z5681 u109 109),Z606,Z606⟩,⟨Z1582,(R Z6558 u28 28),Z1582,Z1582⟩,(R u126 (R u120 Z2813 120) 126),(R Z5056 u127 127)⟩,⟨⟨Z811,(R (R Z5827 u109 109) u127 127),Z811,Z811⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6892,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z5171 u84 84) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5447,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z6108,Z1127,Z1127⟩,⟨Z2244,(R Z7649 u28 28),Z2244,Z2244⟩,Z3729⟩,⟨⟨(R u71 Z366 71),(R Z5568 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z6384,Z1384,Z1384⟩,(R u57 Z2524 57),(R Z4908 u84 84)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5754 u107 107),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6626,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u120 Z2914 120),(R Z5090 u84 84)⟩,⟨⟨(R u26 Z875 26),(R Z5856 u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6976,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R (R u126 Z3210 126) u128 128),(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5476 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z6160,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),(R Z7744 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z4135 u84 84)⟩,⟨⟨Z440,(R Z5619 u107 107),Z440,Z440⟩,⟨Z1464,Z6436,Z1464,Z1464⟩,Z2626,Z4964⟩,⟨⟨(R u7 Z719 7),(R Z5778 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6692,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 Z2953 121),(R (R Z5118 u84 84) u107 107)⟩,⟨⟨Z941,Z5976,Z941,Z941⟩,⟨(R u7 Z1997 7),Z7099,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351,(R Z5249 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5291 u109 109) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,Z6030,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z7359 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428⟩,⟨⟨(R u7 Z309 7),(R Z5504 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6240,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2413,(R Z4467 u127 127)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5663 u107 107),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1553,Z6516,Z1553,Z1553⟩,(R u120 (R u116 Z2703 116) 120),(R Z5030 u109 109)⟩,⟨⟨(R u80 Z794 80),(R (R Z5807 u107 107) u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6845 u28 28),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u57 Z3029 57),(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5425,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6078,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2183,(R Z7589 u28 28),Z2183,Z2183⟩,Z3545⟩,⟨⟨Z334,(R Z5552 u107 107),Z334,Z334⟩,⟨Z1360,Z6350,Z1360,Z1360⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z4649⟩,⟨⟨Z621,Z5688,Z621,Z621⟩,⟨Z1591,Z6572,Z1591,Z1591⟩,Z2837,(R Z5061 u84 84)⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6897,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u116 Z3117 116),(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5453 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z6124,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,(R Z7689 u28 28),Z2250,Z2250⟩,Z3823⟩,⟨⟨(R u71 Z370 71),Z5579,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,Z6404,Z1390,Z1390⟩,(R u121 Z2542 121),(R Z4915 u84 84)⟩,⟨⟨(R u80 Z680 80),(R (R Z5760 u107 107) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1649 80),Z6658,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R u120 Z2928 120) u128 128),(R Z5096 u84 84)⟩,⟨⟨Z897,(R Z5864 u117 117),Z897,Z897⟩,⟨(R u38 Z1928 38),(R Z6995 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),Z5220⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5481 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z6182,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2308,(R Z7756 u28 28),Z2308,Z2308⟩,Z4197⟩,⟨⟨(R Z462 u12 12),(R Z5625 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6454 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2637 u35 35) u52 52) u179 179),(R Z4978 u127 127)⟩,⟨⟨(R u7 Z725 7),(R (R Z5785 u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1723 38),Z6723,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z2957 121),(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5986,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),Z7147,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3357,(R Z5269 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5297 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,Z6038,Z1070,Z1070⟩,⟨(R u57 Z2095 57),(R Z7502 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨(R u7 Z317 7),(R Z5513 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z6254 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2427,Z4584⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5670,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1563,(R Z6534 u28 28),Z1563,Z1563⟩,Z2731,Z5040⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1829,Z6878,Z1829,Z1829⟩,(R u57 Z3033 57),(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5435 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z6086,Z1107,Z1107⟩,⟨Z2188,(R Z7594 u28 28),Z2188,Z2188⟩,Z3609⟩,⟨⟨(R u7 Z340 7),(R Z5559 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,Z6360,Z1372,Z1372⟩,(R u80 Z2489 80),(R Z4671 u127 127)⟩,⟨⟨Z637,Z5693,Z637,Z637⟩,⟨(R Z1603 u127 127),Z6588,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2848 u56 56),(R Z5066 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5841,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1863 116),Z6911,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z3198 126),(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5467,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),Z6134,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,Z7727,Z2259,Z2259⟩,Z3866⟩,⟨⟨(R u1 Z398 1),Z5588,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1426 76),(R Z6412 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4931⟩,⟨⟨Z687,(R Z5766 u109 109),Z687,Z687⟩,⟨(R u1 Z1677 1),Z6670,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z2945 57),(R Z5102 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5954,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z7003,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,Z3318,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5486 u109 109),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1182,(R Z6194 u28 28),Z1182,Z1182⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7808,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4319⟩,⟨⟨(R u76 Z481 76),(R Z5630 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1490,Z6464,Z1490,Z1490⟩,(R u116 Z2646 116),Z4989⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1746,(R Z6769 u28 28),Z1746,Z1746⟩,(R u121 Z2961 121),(R (R Z5129 u84 84) u107 107)⟩,⟨⟨Z971,Z5996,Z971,Z971⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7217 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3375,Z5275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5281 u107 107) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z6010,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨(R Z2055 u56 56),Z7267,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3386⟩,⟨⟨(R Z295 u102 102),(R Z5493 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1207 u56 56),Z6214,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u126 Z2393 126),(R Z4392 u109 109)⟩,⟨⟨(R Z518 u12 12),Z5638,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1499,Z6484,Z1499,Z1499⟩,(R u99 Z2658 99),(R Z5020 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5798 u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u102 102),Z6814,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5306 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z6052,Z1076,Z1076⟩,⟨Z2151,(R Z7527 u28 28),Z2151,Z2151⟩,Z3506⟩,⟨⟨(R u71 Z324 71),(R Z5524 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6272,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,(R (R Z2452 u107 107) u127 127),(R Z4623 u109 109)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5678 u107 107),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1579,(R Z6550 u28 28),Z1579,Z1579⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5050 u127 127)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5821 u109 109),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u99 Z1846 99),Z6889,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z5166 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5442 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z6102,Z1124,Z1124⟩,⟨(R (R Z2215 u35 35) u171 171),Z7627,(R (R Z2215 u35 35) u171 171),(R (R Z2215 u35 35) u171 171)⟩,Z3663⟩,⟨⟨(R u71 Z363 71),(R (R Z5565 u109 109) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z6378,Z1378,Z1378⟩,(R u57 Z2509 57),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R Z651 u109 109),(R Z5703 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6610,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z5849 u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R Z6961 u28 28),Z1888,Z1888⟩,(R u126 Z3207 126),(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5473 u107 107) u109 109),Z194,Z194⟩,⟨(R u71 Z1158 71),Z6150,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2283 76),(R Z7740 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z430 65),Z5615,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z6430,Z1447,Z1447⟩,(R u116 Z2602 116),(R Z4957 u107 107)⟩,⟨⟨Z703,(R Z5773 u127 127),Z703,Z703⟩,⟨(R u65 Z1695 65),Z6686,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2950 121),(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z935,Z5964,Z935,Z935⟩,⟨(R u7 Z1987 7),Z7082,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3323,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5286 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1041,Z6018,Z1041,Z1041⟩,⟨(R u120 Z2075 120),Z7337,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3424⟩,⟨⟨(R u7 Z304 7),(R Z5499 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z6224,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2404,(R Z4419 u127 127)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5648 u117 117),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1541 126),Z6500,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 (R u116 Z2697 116) 120),(R Z5024 u107 107)⟩,⟨⟨(R u80 Z788 80),(R (R Z5803 u107 107) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u99 Z1797 99),(R Z6842 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u57 Z3020 57),(R Z5150 u84 84)⟩⟩,⟨⟨⟨Z35,Z5418,Z35,Z35⟩,⟨Z1088,(R Z6064 u28 28),Z1088,Z1088⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7568 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3522⟩,⟨⟨(R u71 Z331 71),Z5549,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1353,Z6280,Z1353,Z1353⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4643 u109 109)⟩,⟨⟨Z609,(R (R Z5683 u109 109) u117 117),Z609,Z609⟩,⟨Z1584,(R Z6560 u28 28),Z1584,Z1584⟩,(R u126 Z2816 126),(R Z5058 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5830 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1851 99),Z6893,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5449,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z6118,Z1128,Z1128⟩,⟨Z2245,(R Z7651 u28 28),Z2245,Z2245⟩,Z3754⟩,⟨⟨(R u71 Z367 71),Z5570,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,Z6386,Z1386,Z1386⟩,(R u57 Z2525 57),(R Z4911 u84 84)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5755 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6628,Z1637,Z1637⟩,(R u120 (R u116 Z2916 116) 120),(R Z5092 u84 84)⟩,⟨⟨Z877,(R Z5858 u117 117),Z877,Z877⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6987,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3228,Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5477 u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z6168,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),(R Z7745 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u26 Z450 26),(R (R Z5621 u107 107) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6440,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2631,(R Z4965 u127 127)⟩,⟨⟨(R u7 Z720 7),Z5781,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z6700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2954 121),(R (R Z5119 u84 84) u109 109)⟩,⟨⟨Z942,Z5978,Z942,Z942⟩,⟨(R u71 Z2007 71),Z7103,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3352,(R Z5254 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1050,Z6032,Z1050,Z1050⟩,⟨(R u57 Z2089 57),Z7364,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨(R u7 Z314 7),(R (R Z5505 u117 117) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6244,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2415,(R Z4483 u109 109)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5664 u109 109),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1554,Z6518,Z1554,Z1554⟩,(R u120 (R u116 Z2704 116) 120),(R Z5034 u109 109)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5809 u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z6857,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u57 Z3030 57),(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5427 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z6080,Z1103,Z1103⟩,⟨Z2185,(R Z7591 u28 28),Z2185,Z2185⟩,Z3546⟩,⟨⟨(R u7 Z335 7),(R (R Z5555 u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6352,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u80 Z2484 80),Z4651⟩,⟨⟨Z623,(R Z5689 u117 117),Z623,Z623⟩,⟨Z1600,Z6580,Z1600,Z1600⟩,Z2839,(R Z5063 u84 84)⟩,⟨⟨(R u1 Z830 1),(R (R Z5837 u109 109) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1857,Z6898,Z1857,Z1857⟩,(R Z3120 u128 128),(R (R Z5177 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5464 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z6128,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,(R Z7692 u28 28),Z2253,Z2253⟩,Z3824⟩,⟨⟨Z387,(R Z5582 u117 117),Z387,Z387⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,Z2560,(R Z4919 u84 84)⟩,⟨⟨(R u80 Z682 80),(R Z5761 u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1654 u128 128),Z6660,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2939 57),(R Z5097 u84 84)⟩,⟨⟨Z909,(R (R Z5865 u117 117) u127 127),Z909,Z909⟩,⟨(R u38 Z1931 38),(R Z6996 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5482 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z6184,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z7759 u28 28),Z2310,Z2310⟩,Z4199⟩,⟨⟨(R u76 Z467 76),(R Z5626 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1475,(R Z6456 u28 28),Z1475,Z1475⟩,(R u116 (R u99 Z2642 99) 116),(R Z4983 u109 109)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5788 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u38 Z1724 38),Z6725,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u121 Z2958 121),(R Z5125 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5988,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7158,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3359,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5298,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),Z6040,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),(R Z7512 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨(R u71 Z318 71),Z5515,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z6256 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z4591 u107 107) u109 109)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5671 u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1564,(R Z6536 u28 28),Z1564,Z1564⟩,Z2732,Z5042⟩,⟨⟨(R u80 Z799 80),(R (R Z5816 u107 107) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1831,Z6884,Z1831,Z1831⟩,(R u57 Z3034 57),(R (R Z5160 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z6090,Z1108,Z1108⟩,⟨Z2196,(R Z7596 u28 28),Z2196,Z2196⟩,Z3610⟩,⟨⟨(R u7 Z341 7),(R Z5560 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z6362 u28 28),Z1373,Z1373⟩,(R u80 Z2493 80),Z4687⟩,⟨⟨Z646,(R Z5694 u117 117),Z646,Z646⟩,⟨(R Z1604 u127 127),Z6592,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2849 u56 56),(R Z5067 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5842 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6912,Z1871,Z1871⟩,(R u126 Z3199 126),(R (R Z5182 u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5468,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),Z6136,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2264 u12 12),(R Z7733 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3868⟩,⟨⟨(R u65 Z415 65),(R Z5590 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,Z6416,Z1427,Z1427⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4933 u117 117)⟩,⟨⟨(R u80 Z689 80),(R (R Z5767 u109 109) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1678 1),Z6672,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z2946 57),(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5956,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z7023,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,Z3319,Z5233⟩⟩,⟨⟨⟨Z268,(R (R Z5487 u109 109) u127 127),Z268,Z268⟩,⟨Z1193,(R Z6196 u28 28),Z1193,Z1193⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7812,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4356 u117 117)⟩,⟨⟨(R Z491 u90 90),(R (R Z5631 u109 109) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1495,Z6472,Z1495,Z1495⟩,(R u116 (R u99 Z2647 99) 116),(R Z4993 u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z5794 u107 107) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z6796 u28 28),Z1753,Z1753⟩,(R u121 Z2962 121),(R (R Z5130 u84 84) u109 109)⟩,⟨⟨Z973,Z5998,Z973,Z973⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7252 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3378,(R Z5276 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5283 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z6012,Z1023,Z1023⟩,⟨(R u120 Z2062 120),Z7278,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3388⟩,⟨⟨(R Z296 u102 102),Z5494,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1212 120),Z6216,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2396 u102 102) u109 109),Z4399⟩,⟨⟨Z519,(R Z5639 u117 117),Z519,Z519⟩,⟨(R u126 Z1530 126),Z6490,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u99 Z2659 99),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u71 Z751 71),(R Z5800 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R Z6829 u28 28),Z1762,Z1762⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5137 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5308 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z6056,Z1077,Z1077⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7528 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R u71 Z325 71),Z5525,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6274,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z4631 u109 109)⟩,⟨⟨(R u76 Z596 76),(R (R Z5679 u107 107) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1580,(R Z6552 u28 28),Z1580,Z1580⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5052 u117 117)⟩,⟨⟨(R u80 Z804 80),(R (R Z5822 u109 109) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6890,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R Z5168 u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5444,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,Z6104,Z1125,Z1125⟩,⟨Z2242,(R Z7633 u28 28),Z2242,Z2242⟩,Z3696⟩,⟨⟨(R u71 Z364 71),Z5566,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,Z6380,Z1379,Z1379⟩,(R u57 Z2512 57),(R Z4904 u84 84)⟩,⟨⟨Z652,(R Z5707 u127 127),Z652,Z652⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6614,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u120 (R u116 Z2910 116) 120),(R Z5088 u84 84)⟩,⟨⟨Z864,(R Z5852 u127 127),Z864,Z864⟩,⟨Z1897,Z6965,Z1897,Z1897⟩,(R u126 Z3208 126),(R (R Z5192 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5474 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z6152,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2284 76),(R Z7742 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z431 65),(R (R Z5617 u107 107) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,Z6432,Z1459,Z1459⟩,Z2611,Z4959⟩,⟨⟨Z705,Z5774,Z705,Z705⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6688,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u121 Z2951 121),(R Z5115 u84 84)⟩,⟨⟨Z938,Z5968,Z938,Z938⟩,⟨(R u7 Z1992 7),Z7096,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3324,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5288 u109 109) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,Z6020,Z1044,Z1044⟩,⟨(R Z2078 u102 102),(R Z7354 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3425⟩,⟨⟨(R u7 Z306 7),Z5501,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z6230,Z1235,Z1235⟩,Z2407,(R Z4420 u127 127)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5649 u117 117) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1542 126),Z6502,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u120 (R u116 Z2698 116) 120),(R Z5027 u107 107)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5805 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z6843 u28 28),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u57 Z3021 57),(R Z5151 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5422 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6068,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2177,(R Z7578 u28 28),Z2177,Z2177⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z5550 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z6284,Z1358,Z1358⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨Z615,(R Z5685 u109 109),Z615,Z615⟩,⟨Z1585,(R Z6566 u28 28),Z1585,Z1585⟩,Z2825,(R Z5059 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5831 u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6895,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,(R u116 Z3105 116),(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5450 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z6120,Z1129,Z1129⟩,⟨Z2247,Z7659,Z2247,Z2247⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5571 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,Z6392,Z1388,Z1388⟩,(R u121 Z2535 121),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5756 u107 107),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1638 80),Z6654,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z5093 u84 84) u107 107)⟩,⟨⟨(R u26 Z879 26),(R (R Z5859 u117 117) u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6992 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3229,Z5216⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5479 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z6172,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2289 u107 107),(R Z7747 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u26 Z459 26),(R Z5623 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6448,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2634 u35 35) u52 52) u179 179),(R Z4975 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5782 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6708,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2955 121),(R Z5121 u84 84)⟩,⟨⟨Z943,Z5980,Z943,Z943⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7129 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3353,(R Z5257 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5294 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z6034,Z1051,Z1051⟩,⟨(R u57 Z2091 57),Z7367,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3443⟩,⟨⟨(R u7 Z315 7),(R Z5508 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z6248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2417,(R Z4555 u107 107)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5665,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1557,Z6524,Z1557,Z1557⟩,(R u120 (R u116 Z2709 116) 120),Z5036⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5810 u107 107) u127 127),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6858,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u57 Z3031 57),(R (R Z5156 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5429,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,Z6082,Z1104,Z1104⟩,⟨Z2186,(R Z7592 u28 28),Z2186,Z2186⟩,Z3547⟩,⟨⟨(R u7 Z337 7),(R Z5557 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,Z6356,Z1368,Z1368⟩,Z2485,Z4665⟩,⟨⟨Z625,Z5691,Z625,Z625⟩,⟨(R Z1601 u127 127),Z6584,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2840,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u65 Z840 65),Z5838,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1860 116),Z6900,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5178 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5465 u109 109),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z6130 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R Z7693 u28 28),Z2254,Z2254⟩,Z3825⟩,⟨⟨(R u1 Z389 1),(R (R Z5583 u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z6408,Z1392,Z1392⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z683,(R Z5762 u109 109),Z683,Z683⟩,⟨Z1659,Z6662,Z1659,Z1659⟩,(R u57 Z2940 57),(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5868 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),(R Z6997 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z5225⟩⟩,⟨⟨⟨Z247,(R Z5483 u109 109),Z247,Z247⟩,⟨(R u71 Z1175 71),Z6188,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,(R Z7760 u28 28),Z2313,Z2313⟩,(R Z4240 u117 117)⟩,⟨⟨(R u76 Z470 76),(R Z5627 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1484,Z6460,Z1484,Z1484⟩,(R u116 Z2643 116),Z4985⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5789 u107 107) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1726,Z6726,Z1726,Z1726⟩,(R u121 Z2959 121),(R (R Z5126 u84 84) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5990 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z7179,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5301,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),Z6046,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2119 121),(R Z7522 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨(R u71 Z320 71),(R Z5517 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1282 u90 90),Z6260,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2449 u107 107) u109 109),(R Z4595 u107 107)⟩,⟨⟨(R u76 Z586 76),(R Z5673 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1566,(R Z6538 u28 28),Z1566,Z1566⟩,Z2735,(R Z5043 u117 117)⟩,⟨⟨(R u80 Z800 80),(R Z5817 u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1833,Z6885,Z1833,Z1833⟩,(R u121 Z3046 121),(R (R (R Z5161 u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z6092,Z1113,Z1113⟩,⟨Z2202,Z7607,Z2202,Z2202⟩,Z3611⟩,⟨⟨(R u7 Z344 7),(R Z5561 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1374,(R Z6364 u28 28),Z1374,Z1374⟩,(R u80 Z2495 80),(R Z4695 u117 117)⟩,⟨⟨(R Z647 u109 109),Z5696,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1605 u127 127),Z6598,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2850 u56 56),(R Z5068 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5845,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1876 38),Z6920,(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u126 Z3204 126),(R Z5185 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5469 u117 117),Z164,Z164⟩,⟨(R u7 Z1146 7),Z6138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,(R Z7735 u28 28),Z2279,Z2279⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z418 65),Z5611,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),Z6418,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u116 Z2589 116),Z4935⟩,⟨⟨(R u80 Z692 80),Z5768,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6674,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u57 Z2947 57),(R Z5108 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5958,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z7024,Z1977,Z1977⟩,Z3320,(R Z5234 u127 127)⟩⟩,⟨⟨⟨Z287,Z5488,Z287,Z287⟩,⟨Z1203,Z6200,Z1203,Z1203⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7843,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4367 u127 127)⟩,⟨⟨Z493,Z5632,Z493,Z493⟩,⟨Z1496,Z6476,Z1496,Z1496⟩,(R u116 Z2648 116),Z4995⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z6808 u28 28),Z1758,Z1758⟩,(R u121 Z2963 121),(R Z5131 u84 84)⟩,⟨⟨Z976,Z6000,Z976,Z976⟩,⟨(R u71 Z2023 71),(R Z7254 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382,(R (R Z5277 u107 107) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24126 ok24126)
