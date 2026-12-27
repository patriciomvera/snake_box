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
private def s21662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906483658850332) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 8560009903114404757516) (lf 95119232770189) (lf 95119232770189)) (node (lf 12913148743045081579550) (lf 891820490707484740) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211591)) (node (node (lf 112711552835717) (lf 7114063930) (lf 112711552835717) (lf 112711552835717)) (node (lf 13356277955) (lf 828759098391920660) (lf 13356277955) (lf 13356277955)) (lf 131407277777123) (lf 3408249)) (node (node (lf 1252017190694215698) (lf 109958277021768) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 58829174300739) (lf 8560226081394077073430) (lf 58829174300739) (lf 58829174300739)) (lf 1007667) (lf 119852807700491)) (node (node (lf 10805805200) (lf 134702523793446) (lf 10805805200) (lf 10805805200)) (node (lf 6510223433) (lf 8560172045895129923620) (lf 6510223433) (lf 6510223433)) (lf 3260685) (lf 112155286781976))) (node (node (node (lf 1204363) (lf 1116978477548601372) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 909828289194442764) (lf 7449485359) (lf 7449485359)) (node (lf 123710025113761) (lf 1044957171689521246) (lf 123710025113761) (lf 123710025113761)) (lf 3260753)) (node (node (lf 1187857) (lf 123151745466426) (lf 1187857) (lf 1187857)) (node (lf 125907571876035) (lf 8560181044298291658772) (lf 125907571876035) (lf 125907571876035)) (lf 7047274597) (lf 123154362793995)) (node (node (lf 981870491076804746) (lf 9150611993433217990732) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 44535388872717) (lf 118759605092378) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 109960223178824)) (node (node (lf 8338730055520019054755) (lf 134704134553680) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839167571) (lf 891813892429758502) (lf 5839167571) (lf 5839167571)) (lf 3162395) (lf 126450682822680))) (node (node (node (lf 10000375941) (lf 94563637657644) (lf 10000375941) (lf 10000375941)) (node (lf 1450128) (lf 7231817312605183361044) (lf 1450128) (lf 1450128)) (node (lf 106993846205060452603936802) (lf 8560289163674697580624) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3162463)) (node (node (lf 14027202705) (lf 112155823800384) (lf 14027202705) (lf 14027202705)) (node (lf 12027736550504854519879) (lf 7674584207470803320854) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 136355080093896) (lf 9060401176)) (node (node (lf 103914386186389) (lf 1035947767908483158) (lf 103914386186389) (lf 103914386186389)) (node (lf 130305886822541) (lf 8560081971703559094304) (lf 130305886822541) (lf 130305886822541)) (lf 2105581) (lf 119853881704459)) (node (node (lf 6912598055) (lf 6051198665889813790732) (lf 6912598055) (lf 6912598055)) (node (lf 136354476007624) (lf 8560226090190170095654) (lf 136354476007624) (lf 136354476007624)) (lf 3309863) (lf 119852807913496))) (node (node (node (lf 352267) (lf 1116987273641639980) (lf 352267) (lf 352267)) (node (lf 101167016493206) (lf 6493992585651732906004) (lf 101167016493206) (lf 101167016493206)) (lf 128108474179749) (lf 3359079)) (node (node (lf 12013756563) (lf 1008926169741606976) (lf 12013756563) (lf 12013756563)) (node (lf 12101532530700077023300) (lf 8191147084731138834454) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16040911055) (lf 85771235803164)) (node (node (lf 2214846487) (lf 1103512759985618956) (lf 2214846487) (lf 2214846487)) (node (lf 7449731143) (lf 972868789983297572) (lf 7449731143) (lf 7449731143)) (lf 3195139) (lf 981870486713761816)) (node (node (lf 94569476931722) (lf 6493929530858903093260) (lf 94569476931722) (lf 94569476931722)) (node (lf 999920078253867162) (lf 1044936280431722544) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391803) (lf 123152416636952)))) (node (node (node (node (lf 286731) (lf 900805693018800156) (lf 286731) (lf 286731)) (node (lf 130304007577765) (lf 828753600296828940) (lf 130304007577765) (lf 130304007577765)) (node (lf 123160269373646) (lf 1044942878038360132) (lf 123160269373646) (lf 123160269373646)) (lf 3342663)) (node (node (lf 7527046280383705464964) (lf 981894675969933370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 13624729795) (lf 882806691967041556) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3506553)) (node (node (lf 18143619768341) (lf 8486511190180933402696) (lf 18143619768341) (lf 18143619768341)) (node (lf 113813212455107) (lf 828750302701420570) (lf 113813212455107) (lf 113813212455107)) (lf 13651140118577370775602) (lf 7114014731)) (node (node (lf 1335331) (lf 1103496269055787046) (lf 1335331) (lf 1335331)) (node (lf 123709085573321) (lf 8560226089090658467876) (lf 123709085573321) (lf 123709085573321)) (lf 3244303) (lf 123151745237016))) (node (node (node (lf 1597587) (lf 981870487788011548) (lf 1597587) (lf 1597587)) (node (lf 3288719405) (lf 8560289126291302236172) (lf 3288719405) (lf 3288719405)) (node (lf 141302345441489) (lf 8560199085085080240196) (lf 141302345441489) (lf 141302345441489)) (lf 3424597)) (node (node (lf 5435957261) (lf 119853881704506) (lf 5435957261) (lf 5435957261)) (node (lf 125907571875973) (lf 8560226080294565445652) (lf 125907571875973) (lf 125907571875973)) (lf 8121032805) (lf 94560952975371)) (node (node (lf 18143888236565) (lf 136347495612500) (lf 18143888236565) (lf 18143888236565)) (node (lf 1495239061920055308) (lf 972867690203217952) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 25233924214) (lf 109958276907019)) (node (node (lf 827429) (lf 134705745166440) (lf 827429) (lf 827429)) (node (lf 14698569923) (lf 999900283486847014) (lf 14698569923) (lf 14698569923)) (lf 3293467) (lf 109956800512024))) (node (node (node (lf 13221666949) (lf 1026915279751872556) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 6051252713483388846100) (lf 1466515) (lf 1466515)) (lf 15504007331) (lf 3342687)) (node (node (lf 1812111379) (lf 119852807913536) (lf 1812111379) (lf 1812111379)) (node (lf 8486430125394151096454) (lf 828753600967917590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13355992209000575549482) (lf 123154362794008)) (node (node (lf 103914654638229) (lf 1117018059967332438) (lf 103914654638229) (lf 103914654638229)) (node (lf 8707854109071898132620) (lf 8560172043696106668064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941725) (lf 123154362876000)) (node (node (lf 3288653861) (lf 828743704692031500) (lf 3288653861) (lf 3288653861)) (node (lf 136354476007624) (lf 8781695105466144456742) (lf 136354476007624) (lf 136354476007624)) (lf 3375405) (lf 7114227736))) (node (node (node (lf 1400971) (lf 981879283881033772) (lf 1400971) (lf 1400971)) (node (lf 1414197357163397146) (lf 972867689397911572) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 9003056068993060733092) (lf 3441003)) (node (node (lf 5704425491) (lf 123152416636992) (lf 5704425491) (lf 5704425491)) (node (lf 119311039013063) (lf 1044936278686892054) (lf 119311039013063) (lf 119311039013063)) (lf 7449747505) (lf 94563637493771)) (node (node (lf 6375596055) (lf 792721503602212896) (lf 6375596055) (lf 6375596055)) (node (lf 14966989007) (lf 972870989006585892) (lf 14966989007) (lf 14966989007)) (lf 3318163) (lf 1116978477548142616)) (node (node (lf 26941055131685) (lf 8559964867118130970636) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101305051) (lf 8191237171017337569328) (lf 15101305051) (lf 15101305051)) (lf 3350935) (lf 136347495776280)))) (node (node (node (node (lf 1106053) (lf 918820091528314908) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 7453250294686092181516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 193520556818464) (lf 1044943977549987910) (lf 193520556818464) (lf 193520556818464)) (lf 3244363)) (node (node (lf 385055) (lf 112157300195386) (lf 385055) (lf 385055)) (node (lf 15235375299) (lf 7453367392674450538516) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 3375485)) (node (node (lf 1261025489527685140) (lf 112157300260940) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 927853687049044106) (lf 8560009910810986151962) (lf 927853687049044106) (lf 927853687049044106)) (lf 1859795) (lf 112155286831115)) (node (node (lf 11476967587) (lf 134702523875376) (lf 11476967587) (lf 11476967587)) (node (lf 123709085524113) (lf 8560054953404329705510) (lf 123709085524113) (lf 123709085524113)) (lf 3195157) (lf 136347495383064))) (node (node (node (lf 106501) (lf 9150611967044938924060) (lf 106501) (lf 106501)) (node (lf 4362477613) (lf 828744804740546580) (lf 4362477613) (lf 4362477613)) (node (lf 9445746397716005191888) (lf 8560289157077627813956) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359063)) (node (node (lf 3288604689) (lf 136347495776314) (lf 3288604689) (lf 3288604689)) (node (lf 8412634141899923931268) (lf 7305604289999667413014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 991337) (lf 9060220952)) (node (node (lf 1279039888305635348) (lf 123152416637012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112713566560397) (lf 7231871362397781671968) (lf 112713566560397) (lf 112713566560397)) (lf 136904835801273) (lf 5772050443)) (node (node (lf 94569074278532) (lf 1103512763877933126) (lf 94569074278532) (lf 94569074278532)) (node (lf 186922681647124) (lf 972885282792177702) (lf 186922681647124) (lf 186922681647124)) (lf 3522845) (lf 1035937872303685656))) (node (node (node (lf 1368199) (lf 8043681230626878980140) (lf 1368199) (lf 1368199)) (node (lf 20669825044) (lf 7231844334202947633172) (lf 20669825044) (lf 20669825044)) (lf 1603338648727339044) (lf 3539297)) (node (node (lf 5570224147) (lf 7114227776) (lf 5570224147) (lf 5570224147)) (node (lf 1646665) (lf 8191102048734865047574) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 136348502523928)) (node (node (lf 121506572181645) (lf 8486511200076538052698) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436465227) (lf 972891879459389472) (lf 5436465227) (lf 5436465227)) (lf 2105583) (lf 136347495776267)) (node (node (lf 401445) (lf 7674512144379207122956) (lf 401445) (lf 401445)) (node (lf 12765696389844703002698) (lf 118759605223466) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522861) (lf 126450683002904))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641803820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 21475369008) (lf 828753600833699860) (lf 21475369008) (lf 21475369008)) (lf 61029942616135) (lf 3408241)) (node (node (lf 5704425477) (lf 918844282260521032) (lf 5704425477) (lf 5704425477)) (node (lf 128107132035269) (lf 8560172038198548529174) (lf 128107132035269) (lf 128107132035269)) (lf 202317522141232) (lf 94565113888779)) (node (node (lf 53328528777241) (lf 1044923082735419424) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040714443) (lf 7453277329477995986980) (lf 16040714443) (lf 16040714443)) (lf 3178761) (lf 918828887084204056)) (node (node (lf 1351106279510458404) (lf 7305604284502109274124) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101304989) (lf 8560181059691454447664) (lf 15101304989) (lf 15101304989)) (lf 3506497) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597573) (lf 981870486714220572) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 7305703363693911605260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123710025212113) (lf 1044946176573243466) (lf 123710025212113) (lf 123710025212113)) (lf 3490125)) (node (node (lf 1695889) (lf 123151745450042) (lf 1695889) (lf 1695889)) (node (lf 55531042054213) (lf 8560172037099036901396) (lf 55531042054213) (lf 55531042054213)) (lf 1071984270166769830) (lf 3473789)) (node (node (lf 85232590831888008332066826) (lf 8265123241897275113548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1679437) (lf 828755800259641370) (lf 1679437) (lf 1679437)) (lf 2040053) (lf 123154362794048)) (node (node (lf 12013854883) (lf 1103496269726875696) (lf 12013854883) (lf 12013854883)) (node (lf 1008921229322190992) (lf 8191147093527231856678) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227927) (lf 5771886616))) (node (node (node (lf 1409392645) (lf 1026915279751823404) (lf 1409392645) (lf 1409392645)) (node (lf 11879678096) (lf 8559964871516177481748) (lf 11879678096) (lf 11879678096)) (node (lf 1859683) (lf 1044953874094161990) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 11879456909) (lf 1008916274136809536) (lf 11879456909) (lf 11879456909)) (node (lf 56630687899719) (lf 972865490508840982) (lf 56630687899719) (lf 56630687899719)) (lf 136904835915977) (lf 112159246352408)) (node (node (lf 88521223397525) (lf 1117019159478976596) (lf 88521223397525) (lf 88521223397525)) (node (lf 114912724033677) (lf 8560036935707285307424) (lf 114912724033677) (lf 114912724033677)) (lf 1007723) (lf 123154362794070)) (node (node (lf 1026915284114751620) (lf 1103512766159634536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12618104422856248672326) (lf 972886382303821862) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277089) (lf 981896874993221656))) (node (node (node (lf 1188989885655154692) (lf 1026915279752036396) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1515671) (lf 972865490374623252) (lf 1515671) (lf 1515671)) (lf 128108474425509) (lf 3424613)) (node (node (lf 14161191059) (lf 125351037157440) (lf 14161191059) (lf 14161191059)) (node (lf 7047028807) (lf 7231916392896497319958) (lf 7047028807) (lf 7047028807)) (lf 7449960551) (lf 85771235622940)) (node (node (lf 8117414157133615939724) (lf 9150621013826612281444) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5302214727) (lf 6494001601647080685604) (lf 5302214727) (lf 5302214727)) (lf 2105593) (lf 900805692213133336)) (node (node (lf 1333122667527847972) (lf 8781316788803793485836) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 122610245066955) (lf 882806693846089776) (lf 122610245066955) (lf 122610245066955)) (lf 3473717) (lf 1035947767908483096))) (node (node (node (lf 112710479126669) (lf 5771886650) (lf 112710479126669) (lf 112710479126669)) (node (lf 4765294659) (lf 8191102047635353419796) (lf 4765294659) (lf 4765294659)) (lf 61029808136231) (lf 3359091)) (node (node (lf 10470203538) (lf 1035937872303784008) (lf 10470203538) (lf 10470203538)) (node (lf 1044949476249747652) (lf 7674755344256643710998) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 974931) (lf 9328656442)) (node (node (lf 87045020344130017658339344) (lf 1103496268921569316) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1712209) (lf 891813892295540772) (lf 1712209) (lf 1712209)) (lf 3326217) (lf 1008900880973791256)) (node (node (lf 97318390292645) (lf 828750301761896460) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332690034775) (lf 999917876343980080) (lf 53332690034775) (lf 53332690034775)) (lf 3195205) (lf 900805692213428252))))) (node (node (node (node (node (lf 155653) (lf 1035913683047809052) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 6125057699778824273932) (lf 130303739125925) (lf 130303739125925)) (node (lf 123710025195727) (lf 909834889216999492) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 112711552966797) (lf 136347495432250) (lf 112711552966797) (lf 112711552966797)) (node (lf 13624713411) (lf 7305703368091958116372) (lf 13624713411) (lf 13624713411)) (lf 128108608643271) (lf 3424633)) (node (node (lf 10256777031044749778962) (lf 1117002666804428872) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 99739700883462732043010058) (lf 999917874599149590) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091) (lf 123154362794042)) (node (node (lf 123156108116112) (lf 101166210834470) (lf 123156108116112) (lf 123156108116112)) (node (lf 101553310987325458780586000) (lf 972886382169604132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326221) (lf 5637619736))) (node (node (node (lf 1335435) (lf 1008892084881113116) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 936849886958714892) (lf 3154468903) (lf 3154468903)) (node (lf 123709890961617) (lf 7674737355146901635140) (lf 123709890961617) (lf 123709890961617)) (lf 3342673)) (node (node (lf 139277) (lf 126450683002938) (lf 139277) (lf 139277)) (node (lf 125907840311491) (lf 7674755343157132083220) (lf 125907840311491) (lf 125907840311491)) (lf 8121032807) (lf 85770966892568)) (node (node (lf 119857237680266) (lf 9150621000632472748108) (lf 119857237680266) (lf 119857237680266)) (node (lf 1495239061920104516) (lf 972886381498515482) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2039929) (lf 1008916276754251848)) (node (node (lf 1351717) (lf 114361558327376) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 909828290939273254) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 7114063896))) (node (node (node (lf 11074117765) (lf 94563771875372) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 7305604288900155785236) (lf 1466419) (lf 1466419)) (lf 15504023779) (lf 3211615)) (node (node (lf 936845490254913676) (lf 112155958018112) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12027736550504854511682) (lf 972867689532129302) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136355080077512) (lf 9328836632)) (node (node (lf 103914386186381) (lf 1117012562409111638) (lf 103914386186381) (lf 103914386186381)) (node (lf 8707854109071898132676) (lf 891813892027105312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105533) (lf 1026943869403299936)) (node (node (lf 1324114368627269666) (lf 6124985642184786214924) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 15034163400) (lf 999917875672891430) (lf 15034163400) (lf 15034163400)) (lf 3457321) (lf 123151745450008))) (node (node (node (lf 614411) (lf 8265123224305089069100) (lf 614411) (lf 614411)) (node (lf 2031801) (lf 828752501322055700) (lf 2031801) (lf 2031801)) (lf 130307497435301) (lf 3408231)) (node (node (lf 14161240211) (lf 1117012562409111616) (lf 14161240211) (lf 14161240211)) (node (lf 114912455614661) (lf 882806692101259286) (lf 114912455614661) (lf 114912455614661)) (lf 16040902862) (lf 981870486713761803)) (node (node (lf 6375612447) (lf 792714906532446228) (lf 6375612447) (lf 6375612447)) (node (lf 7449862223) (lf 8191102056431446442020) (lf 7449862223) (lf 7449862223)) (lf 3227907) (lf 1026906483658555416)) (node (node (lf 11544125578) (lf 7231799293808627335180) (lf 11544125578) (lf 11544125578)) (node (lf 999920078253801626) (lf 7305793455477668479024) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440955) (lf 1117015860944044056)))) (node (node (node (node (lf 548883) (lf 8043681221830785957916) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 7305658327697637818380) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843297) (lf 936857586492899398) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 7527046286980775231620) (lf 1035937872303685690) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 14161600707) (lf 891813891221798932) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 3539321)) (node (node (lf 1677910037) (lf 9150593976835685220424) (lf 1677910037) (lf 1677910037)) (node (lf 120410416455883) (lf 7231844337501482516506) (lf 120410416455883) (lf 120410416455883)) (lf 2007267) (lf 136347495383051)) (node (node (lf 2885984291) (lf 118758396878886) (lf 2885984291) (lf 2885984291)) (node (lf 123709085556937) (lf 8560289139485441769508) (lf 123709085556937) (lf 123709085556937)) (lf 3260687) (lf 125351036928024))) (node (node (node (lf 1597603) (lf 8412724189696705167388) (lf 1597603) (lf 1597603)) (node (lf 4362477615) (lf 6051207677487115059220) (lf 4362477615) (lf 4362477615)) (node (lf 123709622460577) (lf 972891881875308612) (lf 123709622460577) (lf 123709622460577)) (lf 3473749)) (node (node (lf 270353) (lf 1117012562409111610) (lf 270353) (lf 270353)) (node (lf 125907840311429) (lf 1044953870738718740) (lf 125907840311429) (lf 125907840311429)) (lf 7047258185) (lf 9060171800)) (node (node (lf 18143888236557) (lf 1026940568519524436) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912724082885) (lf 8560027928508030550048) (lf 114912724082885) (lf 114912724082885)) (lf 25233924200) (lf 1026932871938015243)) (node (node (lf 6778363941) (lf 1103512763743715396) (lf 6778363941) (lf 6778363941)) (node (lf 14698569875) (lf 1044936279760633894) (lf 14698569875) (lf 14698569875)) (lf 3326235) (lf 981894675969933336))) (node (node (node (lf 13221798021) (lf 1116987273641459756) (lf 13221798021) (lf 13221798021)) (node (lf 20669939748) (lf 6125039689778361270292) (lf 20669939748) (lf 20669939748)) (lf 1035953273856082082) (lf 3408225)) (node (node (lf 3422724115) (lf 123151745450048) (lf 3422724115) (lf 3422724115)) (node (lf 1035937878814244998) (lf 7231871356900223533078) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13355992209000575352874) (lf 125353386082328)) (node (node (lf 103914654638221) (lf 126450951569494) (lf 103914654638221) (lf 103914654638221)) (node (lf 8707854107422429315212) (lf 7674737335355692335136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941693) (lf 123152416636939)) (node (node (lf 319525) (lf 7231790286609372577804) (lf 319525) (lf 319525)) (node (lf 136354476007624) (lf 7305703380186586021930) (lf 136354476007624) (lf 136354476007624)) (lf 3440941) (lf 136347495596056))) (node (node (node (lf 1663115) (lf 9150566939844758159404) (lf 1663115) (lf 1663115)) (node (lf 11585104749883086422042) (lf 8191093040436098662420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9003074083391570215076) (lf 3457387)) (node (node (lf 1946361877) (lf 1117015860944044096) (lf 1946361877) (lf 1946361877)) (node (lf 128107132035271) (lf 7305793441184017317910) (lf 128107132035271) (lf 128107132035271)) (lf 7047094321) (lf 981879282806915083)) (node (node (lf 1318945) (lf 134702523744288) (lf 1318945) (lf 1318945)) (node (lf 16040730831) (lf 828759099465662500) (lf 16040730831) (lf 16040730831)) (lf 3350935) (lf 94561892663320)) (node (node (lf 26941055131661) (lf 6272586616372495335436) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832853197) (lf 8560172052492199690288) (lf 14832853197) (lf 14832853197)) (lf 3408193) (lf 774704902110019612)))) (node (node (node (node (lf 1138821) (lf 918820091662532636) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 972870987395973132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1585320401457250336) (lf 1071965575314260038) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342667)) (node (node (lf 9961593105864873607178) (lf 1117004865827602490) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 1613893) (lf 7674728321559367811092) (lf 1613893) (lf 1613893)) (lf 1071984270166999238) (lf 3391869)) (node (node (lf 1269787) (lf 1117004865827668044) (lf 1269787) (lf 1269787)) (node (lf 981897982156300426) (lf 6272640667264605274138) (lf 981897982156300426) (lf 981897982156300426)) (lf 1859763) (lf 9060384832)) (node (node (lf 12013838499) (lf 101166881923120) (lf 12013838499) (lf 12013838499)) (node (lf 1008921229322191048) (lf 828759099599880230) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227925) (lf 109955995140120))) (node (node (node (lf 172037) (lf 1116978477548781596) (lf 172037) (lf 172037)) (node (lf 401453) (lf 7305586274501646270484) (lf 401453) (lf 401453)) (node (lf 9445746397716005191840) (lf 8560199086184591867974) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424599)) (node (node (lf 5436088337) (lf 918844280247222336) (lf 5436088337) (lf 5436088337)) (node (lf 1026930679425286276) (lf 6125039690877872898070) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 860233) (lf 4295163915)) (node (node (lf 1279039888305635340) (lf 1117015860944044116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 130305886871693) (lf 7305658338692754096160) (lf 130305886871693) (lf 130305886871693)) (lf 1153058410180968664) (lf 119852807913483)) (node (node (lf 125355869642914) (lf 118761215451216) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531270608053633044) (lf 8191237165519779430438) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178785) (lf 109958276907032))) (node (node (node (lf 1630343) (lf 8486403088396713525292) (lf 1630343) (lf 1630343)) (node (lf 1515699) (lf 7305631310497920057364) (lf 1515699) (lf 1515699)) (lf 13134550210374361710628) (lf 3309923)) (node (node (lf 10134659219) (lf 136347495596096) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453701) (lf 6494019608349008805910) (lf 44535120453701) (lf 44535120453701)) (lf 15906480301) (lf 85765799510027)) (node (node (lf 6936696433977169445004) (lf 1026940568922259546) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5436465223) (lf 8560226086891635212320) (lf 5436465223) (lf 5436465223)) (lf 2105567) (lf 774704900767711256)) (node (node (lf 7046832165) (lf 972858892767887372) (lf 7046832165) (lf 7046832165)) (node (lf 12765696389844703002650) (lf 1044936280029069354) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375413) (lf 136347495612440))) (node (node (node (lf 81000833945388945089052676) (lf 109955995140154) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 21475368992) (lf 7305658332095684329492) (lf 21475368992) (lf 21475368992)) (lf 61029942616103) (lf 3441009)) (node (node (lf 83418980732527781374738436) (lf 9150503904843137646664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 128107668906181) (lf 972886381230080022) (lf 128107668906181) (lf 128107668906181)) (lf 1657385142991847472) (lf 1116987274916986924)) (node (node (lf 53330676293661) (lf 1103473179177041956) (lf 53330676293661) (lf 53330676293661)) (node (lf 14966972615) (lf 972874287541518372) (lf 14966972615) (lf 14966972615)) (lf 3211529) (lf 94563637493784)) (node (node (lf 1351106279510458380) (lf 972862191302819852) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14832738461) (lf 8781541988576371720240) (lf 14832738461) (lf 14832738461)) (lf 3522881) (lf 85767544586268)))) (node (node (node (node (lf 1204359) (lf 1026906483659014172) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 972874285930905612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123710025179345) (lf 999913478834339920) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 1695883) (lf 125351037141050) (lf 1695883) (lf 1695883)) (node (lf 55531042086981) (lf 7674737328758622568468) (lf 55531042086981) (lf 55531042086981)) (lf 1071983720075411622) (lf 3506557)) (node (node (lf 85232590957989897477251082) (lf 8412697194487219961932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 44535388921925) (lf 7453250302382673575962) (lf 44535388921925) (lf 44535388921925)) (lf 2007269) (lf 125351036977163)) (node (node (lf 15235080355) (lf 134704671359024) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322158224) (lf 8560081975002093977638) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3277079) (lf 119852807749656))) (node (node (node (lf 2483134469) (lf 94565114003500) (lf 2483134469) (lf 2483134469)) (node (lf 1450156) (lf 6051225691885624573972) (lf 1450156) (lf 1450156)) (node (lf 6913040483) (lf 8560289160376162697290) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 14026940557) (lf 1035937872303685696) (lf 14026940557) (lf 14026940557)) (node (lf 56630687883331) (lf 8560009908611962896406) (lf 56630687883331) (lf 56630687883331)) (lf 136904835899593) (lf 9060384792)) (node (node (lf 88521223397517) (lf 136347495776340) (lf 88521223397517) (lf 88521223397517)) (node (lf 121510062301325) (lf 7231916398394055458848) (lf 121510062301325) (lf 121510062301325)) (lf 1007707) (lf 125353386082390)) (node (node (lf 125355869642884) (lf 5534689831825006821388) (lf 125355869642884) (lf 125355869642884)) (node (lf 12618104422856248672278) (lf 8560181054193896308774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326241) (lf 1008918473160097816))) (node (node (node (lf 1138699) (lf 1116987273641623596) (lf 1138699) (lf 1138699)) (node (lf 12416508055) (lf 8560009907512451268628) (lf 12416508055) (lf 12416508055)) (lf 125909316706469) (lf 3457381)) (node (node (lf 10403111059) (lf 126450683002944) (lf 10403111059) (lf 10403111059)) (node (lf 5436416069) (lf 7305703369191469744150) (lf 5436416069) (lf 5436416069)) (lf 7449927759) (lf 85770967351324)) (node (node (lf 8117414155484147122316) (lf 1103463281961631756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6375989323) (lf 828753601907441700) (lf 6375989323) (lf 6375989323)) (lf 2105569) (lf 918820090991050776)) (node (node (lf 1400875) (lf 6051207673089068548108) (lf 1400875) (lf 1400875)) (node (lf 122610245001371) (lf 891813893100847152) (lf 122610245001371) (lf 122610245001371)) (lf 3506485) (lf 1117012562409111576))) (node (node (node (lf 112711552868493) (lf 119852807749690) (lf 112711552868493) (lf 112711552868493)) (node (lf 5033730115) (lf 8560036929110215540756) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798918) (lf 3506547)) (node (node (lf 10000416900) (lf 1117002666804412488) (lf 10000416900) (lf 10000416900)) (node (lf 1663051) (lf 972888580253368342) (lf 1663051) (lf 1663051)) (lf 974899) (lf 9060384826)) (node (node (lf 87046200935750735069642768) (lf 1103509463061299236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6510223439) (lf 936849888569327652) (lf 6510223439) (lf 6510223439)) (lf 3178765) (lf 1026915279751708696)) (node (node (lf 97318390292621) (lf 7231844329804901122060) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332690001951) (lf 1044953872617766960) (lf 53332690001951) (lf 53332690001951)) (lf 3227973) (lf 85767544635420))))) (node (node (node (node (node (lf 548869) (lf 85769021030428) (lf 548869) (lf 548869)) (node (lf 103915728511141) (lf 972867688861040652) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101321435) (lf 936856486981271620) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 6346382602072256233604) (lf 918844280247222330) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 14161584323) (lf 972874286467776532) (lf 14161584323) (lf 14161584323)) (lf 128108608643239) (lf 3449251)) (node (node (lf 1252047977422446610) (lf 8486484168583169130568) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 99740291179273090748661770) (lf 1044953870872936470) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811059) (lf 125351036928011)) (node (node (lf 15033704604) (lf 1103489671985922086) (lf 15033704604) (lf 15033704604)) (node (lf 114912858317001) (lf 8560181053094384680996) (lf 114912858317001) (lf 114912858317001)) (lf 3162383) (lf 5771837464))) (node (node (node (lf 1597579) (lf 1035913683047989276) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 1044936278015803404) (lf 7449468971) (lf 7449468971)) (node (lf 123709890961569) (lf 972886384317087812) (lf 123709890961569) (lf 123709890961569)) (lf 3375445)) (node (node (lf 2214731789) (lf 136347495612474) (lf 2214731789) (lf 2214731789)) (node (lf 125907840344261) (lf 972888580119150612) (lf 125907840344261) (lf 125907840344261)) (lf 7047274569) (lf 85763786211339)) (node (node (lf 119857170497674) (lf 1117004865827848268) (lf 119857170497674) (lf 119857170497674)) (node (lf 1495239061920104460) (lf 6125057710773940551712) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 206716307161192) (lf 1026930675263766600)) (node (node (lf 368677) (lf 16443441336) (lf 368677) (lf 368677)) (node (lf 6107619411) (lf 936849888703545382) (lf 6107619411) (lf 6107619411)) (lf 3244315) (lf 136347495432216))) (node (node (node (lf 13221601413) (lf 981879282807078956) (lf 13221601413) (lf 13221601413)) (node (lf 483379) (lf 972862191839690772) (lf 483379) (lf 483379)) (lf 15369789635) (lf 3244383)) (node (node (lf 1204243) (lf 1117004865827602496) (lf 1204243) (lf 1204243)) (node (lf 127007486189767) (lf 8560027923010472411158) (lf 127007486189767) (lf 127007486189767)) (lf 61030076604459) (lf 119855827861528)) (node (node (lf 121506572230797) (lf 1035951066443415638) (lf 121506572230797) (lf 121506572230797)) (node (lf 8117504253868195217548) (lf 1044936279357980704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007277) (lf 1026943867054456843)) (node (node (lf 15503515811) (lf 6272559594774731063308) (lf 15503515811) (lf 15503515811)) (node (lf 16644833497) (lf 1044953871946678310) (lf 16644833497) (lf 16644833497)) (lf 3162411) (lf 125351037141016))) (node (node (node (lf 1155211) (lf 8412697176895033917484) (lf 1155211) (lf 1155211)) (node (lf 1414197357163462698) (lf 7305649324896429572116) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 9003074085041039229124) (lf 3424615)) (node (node (lf 7748434236364146507923) (lf 1026943867054456896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 119310502125765) (lf 891813891356016662) (lf 119310502125765) (lf 119310502125765)) (lf 7449944145) (lf 900814492534374444)) (node (node (lf 2080595991) (lf 134702523645972) (lf 2080595991) (lf 2080595991)) (node (lf 14027448523) (lf 8560036937906308562980) (lf 14027448523) (lf 14027448523)) (lf 3260675) (lf 1035913683047514136)) (node (node (lf 11476942986) (lf 7453160222693544607756) (lf 11476942986) (lf 11476942986)) (node (lf 990912328639266970) (lf 7453367408067613327408) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473723) (lf 1117018059967332376)))) (node (node (node (node (lf 548899) (lf 8486403079600620503068) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 8560036924712169029644) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332689952801) (lf 118760544862278) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 253969) (lf 109958276907066) (lf 253969) (lf 253969)) (node (lf 15235342531) (lf 936849887495585812) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 3187075)) (node (node (lf 2214797335) (lf 9150611991234194735176) (lf 2214797335) (lf 2214797335)) (node (lf 120410282221763) (lf 7305631313796454940698) (lf 120410282221763) (lf 120410282221763)) (lf 2007251) (lf 136348770959418)) (node (node (lf 2886000675) (lf 1103509463195516966) (lf 2886000675) (lf 2886000675)) (node (lf 114912724066449) (lf 8781695104366632828964) (lf 114912724066449) (lf 114912724066449)) (lf 3293455) (lf 126450682773528))) (node (node (node (lf 7158066364012550996100) (lf 8486511165991677591580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401455) (lf 6124994653782087483412) (lf 401455) (lf 401455)) (node (lf 141302345441441) (lf 8560226106682844512324) (lf 141302345441441) (lf 141302345441441)) (lf 3490133)) (node (node (lf 401425) (lf 123152416636986) (lf 401425) (lf 401425)) (node (lf 1026932878649893058) (lf 1071975468502990868) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 860261) (lf 3892510731)) (node (node (lf 15944730714125) (lf 119853881704532) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082829) (lf 6494001599448057430048) (lf 114912724082829) (lf 114912724082829)) (lf 141303956185305) (lf 112157300195339)) (node (node (lf 125905692565667) (lf 1103496271203270726) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860928987282) (lf 1071957877524906022) (lf 119860928987282) (lf 119860928987282)) (lf 3375389) (lf 1008916274136809496))) (node (node (node (lf 882795696851353733) (lf 7527172396562072010796) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 20669939732) (lf 6493974571253223391252) (lf 20669939732) (lf 20669939732)) (lf 1876069) (lf 3490145)) (node (node (lf 5570207763) (lf 125351037141056) (lf 5570207763) (lf 5570207763)) (node (lf 1035941177416278150) (lf 7674593214670058078230) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13355992207350703931434) (lf 126452897726488)) (node (node (lf 121506840682637) (lf 1117019159478976598) (lf 121506840682637) (lf 121506840682637)) (node (lf 8707854109071898083468) (lf 972886381901168672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1810621) (lf 1117015861950873696)) (node (node (lf 401447) (lf 7305577262904345001996) (lf 401447) (lf 401447)) (node (lf 1794139) (lf 972874287944171562) (lf 1794139) (lf 1794139)) (lf 3457325) (lf 119852807929880))) (node (node (node (lf 1155085) (lf 9150593961442522431532) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 8560027921910960783380) (lf 12684992669) (lf 12684992669)) (lf 9003074085041038983332) (lf 3285391)) (node (node (lf 5704458261) (lf 136347495776320) (lf 5704458261) (lf 5704458261)) (node (lf 128107668906183) (lf 7453367393773962166294) (lf 128107668906183) (lf 128107668906183)) (lf 202317522337872) (lf 1008900880973791243)) (node (node (lf 53330676293663) (lf 101165808181280) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893198023) (lf 7231916400593078714404) (lf 13893198023) (lf 13893198023)) (lf 3449251) (lf 94562295316504)) (node (node (lf 24741897609229) (lf 828747003226963980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832853149) (lf 7674737344151785357360) (lf 14832853149) (lf 14832853149)) (lf 3440961) (lf 774704903452196892)))) (node (node (node (node (lf 1204357) (lf 918820093004709916) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 828759097855049740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 193520556703776) (lf 936859785516154954) (lf 193520556703776) (lf 193520556703776)) (lf 3440973)) (node (node (lf 1187979) (lf 5772050490) (lf 1187979) (lf 1187979)) (node (lf 46734412161093) (lf 972885281584218132) (lf 46734412161093) (lf 46734412161093)) (lf 1071984270166999206) (lf 3416479)) (node (node (lf 50031738724379) (lf 1035940071327055948) (lf 50031738724379) (lf 50031738724379)) (node (lf 981896882577490058) (lf 828753601236353050) (lf 981896882577490058) (lf 981896882577490058)) (lf 1728691) (lf 5637668875)) (node (node (lf 15235063971) (lf 1103489672657010736) (lf 15235063971) (lf 15235063971)) (node (lf 8265082710607389065360) (lf 7305703377987562766374) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162391) (lf 112155286831128))) (node (node (node (lf 303109) (lf 94563637608492) (lf 303109) (lf 303109)) (node (lf 4362477613) (lf 7674521155976508391444) (lf 4362477613) (lf 4362477613)) (node (lf 9445746397716005126304) (lf 972891882009526342) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490135)) (node (node (lf 5436219409) (lf 109956800512064) (lf 5436219409) (lf 5436219409)) (node (lf 1026932878448541828) (lf 6493974572352735019030) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 136904835916005) (lf 9328656408)) (node (node (lf 1279038238836817932) (lf 125351439925332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 121510062301381) (lf 7674593220167616217120) (lf 121510062301381) (lf 121510062301381)) (lf 1153058410180968632) (lf 123154362794068)) (node (node (lf 1026915284114751620) (lf 1103509466014089296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 186922681532436) (lf 8560172046994641551398) (lf 186922681532436) (lf 186922681532436)) (lf 3211553) (lf 1117002666804314136))) (node (node (node (lf 204805) (lf 9150485875051465343020) (lf 204805) (lf 204805)) (node (lf 12416606375) (lf 7453205263087864905748) (lf 12416606375) (lf 12416606375)) (lf 1603338648727093284) (lf 3375461)) (node (node (lf 10403094675) (lf 119852807929920) (lf 10403094675) (lf 10403094675)) (node (lf 4899528773) (lf 972870988067061782) (lf 4899528773) (lf 4899528773)) (lf 130307430383788) (lf 85771235573788)) (node (node (lf 8117288054694580748428) (lf 1117012562409242714) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6376005711) (lf 999917875270238240) (lf 6376005711) (lf 6376005711)) (lf 1958111) (lf 85765799510040)) (node (node (lf 860197) (lf 8191020978444014092300) (lf 860197) (lf 860197)) (node (lf 12765696388194831515674) (lf 972888581595545642) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391797) (lf 1008926169741606936))) (node (node (node (lf 81000834017446539126980612) (lf 112155286831162) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926222913568) (lf 7674593213570546450452) (lf 175926222913568) (lf 175926222913568)) (lf 57731273252903) (lf 3457393)) (node (node (lf 85771907383428) (lf 981894675970031688) (lf 85771907383428) (lf 85771907383428)) (node (lf 128107668971721) (lf 8191246163922941165590) (lf 128107668971721) (lf 128107668971721)) (lf 202317119488048) (lf 9060220986)) (node (node (lf 53330676293657) (lf 1103478676735262756) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040714439) (lf 8560081973902582349860) (lf 16040714439) (lf 16040714439)) (lf 3227913) (lf 94563771711512)) (node (node (lf 1351104630041640972) (lf 8559982881516640485388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008927827197264028) (lf 8560199074089963962416) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3547567) (lf 85769020981276)))) (node (node (node (node (lf 1335431) (lf 1035913683047972892) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 882806691430170636) (lf 3288719403) (lf 3288719403)) (node (lf 123710025179297) (lf 1044949475108126800) (lf 123710025179297) (lf 123710025179297)) (lf 3211601)) (node (node (lf 1695879) (lf 7114227770) (lf 1695879) (lf 1695879)) (node (lf 97926090784102505085681668) (lf 972886381095862292) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1908841) (lf 3539325)) (node (node (lf 120407060603027) (lf 9150593979034708475980) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535388921869) (lf 972870988335497242) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 7114063883)) (node (node (lf 12013887651) (lf 118759067967536) (lf 12013887651) (lf 12013887651)) (node (lf 1008921229187940496) (lf 8781442903887011250214) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326231) (lf 123151745286168))) (node (node (node (lf 4630618117) (lf 1116987273641410604) (lf 4630618117) (lf 4630618117)) (node (lf 11879678096) (lf 6125012668180596998164) (lf 11879678096) (lf 11879678096)) (node (lf 7181475939) (lf 999917878491463760) (lf 7181475939) (lf 7181475939)) (lf 3473755)) (node (node (lf 11879587985) (lf 109958276907072) (lf 11879587985) (lf 11879587985)) (node (lf 12027664488512367419458) (lf 6272631657866327261206) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 136355080093924) (lf 5637341195)) (node (node (lf 103914654638235) (lf 1008926169741606998) (lf 103914654638235) (lf 103914654638235)) (node (lf 130306155323533) (lf 7305703374689027883040) (lf 130306155323533) (lf 130306155323533)) (lf 1007675) (lf 7114244107)) (node (node (lf 1368103) (lf 5682263784414951669772) (lf 1368103) (lf 1368103)) (node (lf 12618104419007622332438) (lf 8560199068592405823526) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943) (lf 1117004865827602456))) (node (node (node (lf 106507) (lf 1026915279752052780) (lf 106507) (lf 106507)) (node (lf 1466535) (lf 6125057704176870785044) (lf 1466535) (lf 1466535)) (lf 130307766132933) (lf 3506533)) (node (node (lf 12013723795) (lf 7114244160) (lf 12013723795) (lf 12013723795)) (node (lf 7047028805) (lf 7674638250666331865110) (lf 7047028805) (lf 7047028805)) (lf 7449927727) (lf 85767544340491)) (node (node (lf 8117414157133615890572) (lf 1103473177566429196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7449731147) (lf 7305658340891777351716) (lf 7449731147) (lf 7449731147)) (lf 17249018081) (lf 85767544340504)) (node (node (lf 58827831877675) (lf 6124994649384040972300) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410684874907) (lf 936849889374634032) (lf 120410684874907) (lf 120410684874907)) (lf 3522869) (lf 1026943867054456856))) (node (node (node (lf 95118293049477) (lf 125351036977210) (lf 95118293049477) (lf 95118293049477)) (node (lf 6644342851) (lf 6494019607249497178132) (lf 6644342851) (lf 6644342851)) (lf 108203214782563847118798886) (lf 3252619)) (node (node (lf 85771907383428) (lf 1026930672914841672) (lf 85771907383428) (lf 85771907383428)) (node (lf 58829174317131) (lf 8560199059796312801302) (lf 58829174317131) (lf 58829174317131)) (lf 1007715) (lf 5637619723)) (node (node (lf 87046201075363972919787536) (lf 1103512761596231716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436448841) (lf 118759605174308) (lf 5436448841) (lf 5436448841)) (lf 3195149) (lf 1116987273641295896)) (node (node (lf 130304007577771) (lf 7305631306099873546252) (lf 130304007577771) (lf 130304007577771)) (node (lf 12913153249393756520526) (lf 8560289146082511536176) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3342661) (lf 85767678853148))))) (node (node (node (node (node (lf 155659) (lf 1116978477548437532) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 8560027917512914272268) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101321423) (lf 118760410644548) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 7526974222789667537028) (lf 109956934729786) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15235326147) (lf 8560081965106489327636) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3473785)) (node (node (lf 10134634630) (lf 9150566955237920948296) (lf 10134634630) (lf 10134634630)) (node (lf 99740291233317385788735498) (lf 1071975468637208598) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 679987) (lf 126450682773515)) (node (node (lf 15033704592) (lf 1103490771497566246) (lf 15033704592) (lf 15033704592)) (node (lf 123709085573325) (lf 972891879727824932) (lf 123709085573325) (lf 123709085573325)) (lf 3211535) (lf 119852807700504))) (node (node (node (lf 1335443) (lf 8265123215508996046876) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 8560181039900245147660) (lf 1450033) (lf 1450033)) (node (lf 123709890896033) (lf 8560181070686570725444) (lf 123709890896033) (lf 123709890896033)) (lf 3391829)) (node (node (lf 3288473613) (lf 1026940568519524410) (lf 3288473613) (lf 3288473613)) (node (lf 112713432342661) (lf 972891878654083092) (lf 112713432342661) (lf 112713432342661)) (lf 860263) (lf 85771235328024)) (node (node (lf 1286173) (lf 126450683002964) (lf 1286173) (lf 1286173)) (node (lf 1495237412451287052) (lf 7305649331493499338784) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 206716307161192) (lf 109960223342664)) (node (node (lf 6778363941) (lf 14497022075) (lf 6778363941) (lf 6778363941)) (node (lf 5839151123) (lf 118759605190694) (lf 5839151123) (lf 5839151123)) (lf 3277083) (lf 918844280247222296))) (node (node (node (lf 11074183301) (lf 1008900880973955116) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 8559982885914686996500) (lf 1466531) (lf 1466531)) (lf 15369789603) (lf 3318163)) (node (node (lf 1543675923) (lf 5772050496) (lf 1543675923) (lf 1543675923)) (node (lf 927851487757353094) (lf 6494001593950499291158) (lf 927851487757353094) (lf 927851487757353094)) (lf 13355992209000575549514) (lf 119856096296984)) (node (node (lf 88521223348365) (lf 1035953265466703958) (lf 88521223348365) (lf 88521223348365)) (node (lf 8707800064226900869260) (lf 7305793446681575456800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007229) (lf 1035951068658057312)) (node (node (lf 126455045701766) (lf 6493920523659648335884) (lf 126455045701766) (lf 126455045701766)) (node (lf 16644776136) (lf 8560289140584953397286) (lf 16644776136) (lf 16644776136)) (lf 3309867) (lf 126450682986520))) (node (node (node (lf 1269899) (lf 8486484153190006341676) (lf 1269899) (lf 1269899)) (node (lf 1414197357163462682) (lf 7674584206371291693076) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 9003074085041039229092) (lf 3359083)) (node (node (lf 1220629) (lf 1035951066443415616) (lf 1220629) (lf 1220629)) (node (lf 128106595147973) (lf 909828289865531414) (lf 128106595147973) (lf 128106595147973)) (lf 7449944113) (lf 918828887084204043)) (node (node (lf 6375596059) (lf 134702523662358) (lf 6375596059) (lf 6375596059)) (node (lf 14027448519) (lf 8781397866791225835556) (lf 14027448519) (lf 14027448519)) (lf 3293443) (lf 85769020735512)) (node (node (lf 1417261) (lf 7674521151578461880332) (lf 1417261) (lf 1417261)) (node (lf 999919527894007962) (lf 972885283463266352) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522875) (lf 1117019159478976536)))) (node (node (node (node (lf 9518817198302440800260) (lf 9150485866255372320796) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 130303739076749) (lf 828755799320117260) (lf 130303739076749) (lf 130303739076749)) (node (lf 193520556818512) (lf 999907981276201030) (lf 193520556818512) (lf 193520556818512)) (lf 3195211)) (node (node (lf 385041) (lf 1117002666804314170) (lf 385041) (lf 385041)) (node (lf 14161633475) (lf 7305793440084505690132) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 3219847)) (node (node (lf 2214797333) (lf 1026932871938080844) (lf 2214797333) (lf 2214797333)) (node (lf 8043708269824413548682) (lf 972865490777276442) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007219) (lf 109960223064128)) (node (node (lf 11208532131) (lf 1103478677137915946) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556881) (lf 828755801064947750) (lf 123709085556881) (lf 123709085556881)) (lf 3326223) (lf 7114014744))) (node (node (node (lf 1089541) (lf 1008892085552283676) (lf 1089541) (lf 1089541)) (node (lf 4362477615) (lf 6493929535256949604372) (lf 4362477615) (lf 4362477615)) (node (lf 141302345375905) (lf 1044953873959944260) (lf 141302345375905) (lf 141302345375905)) (lf 3539285)) (node (node (lf 663569) (lf 1117019159478976570) (lf 663569) (lf 663569)) (node (lf 918844288368394372) (lf 8560289130689348747284) (lf 918844288368394372) (lf 918844288368394372)) (lf 7047258185) (lf 9328607256)) (node (node (lf 18143888187405) (lf 1117012562409111636) (lf 18143888187405) (lf 18143888187405)) (node (lf 130305886871749) (lf 828753601639006240) (lf 130305886871749) (lf 130305886871749)) (lf 141303956185273) (lf 9060401236)) (node (node (lf 125905692565637) (lf 1103509465343000646) (lf 125905692565637) (lf 125905692565637)) (node (lf 186922681647172) (lf 7305793449980110340134) (lf 186922681647172) (lf 186922681647172)) (lf 3440925) (lf 1026930672914726936))) (node (node (node (lf 1237127) (lf 900814489246040108) (lf 1237127) (lf 1237127)) (node (lf 169328146415636) (lf 828750302298767380) (lf 169328146415636) (lf 169328146415636)) (lf 1603338648727339076) (lf 3514795)) (node (node (lf 1812127763) (lf 126450682986560) (lf 1812127763) (lf 1812127763)) (node (lf 1035941177349128326) (lf 972868789043773462) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906676941) (lf 7113736203)) (node (node (lf 103914386137229) (lf 136347495776342) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695823) (lf 8560181050895361425440) (lf 1695823) (lf 1695823)) (lf 1153055660864929980) (lf 125351439925259)) (node (node (lf 860199) (lf 7453151215494289850380) (lf 860199) (lf 860199)) (node (lf 52232909840411) (lf 8191147095726255112234) (lf 52232909840411) (lf 52232909840411)) (lf 3506477) (lf 123151745466392))) (node (node (node (lf 42334217805837) (lf 9150611975841031946284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684984476) (lf 6494001592850987663380) (lf 12684984476) (lf 12684984476)) (lf 1892455) (lf 3375473)) (node (node (lf 5704491029) (lf 8486421118188385828936) (lf 5704491029) (lf 5704491029)) (node (lf 119311039013061) (lf 7674728322658879438870) (lf 119311039013061) (lf 119311039013061)) (lf 202317522337840) (lf 1026915279751708683)) (node (node (lf 35736342732825) (lf 936836691678330912) (lf 35736342732825) (lf 35736342732825)) (node (lf 14966972619) (lf 7305703376888051138596) (lf 14966972619) (lf 14966972619)) (lf 3482023) (lf 900814488306286616)) (node (node (lf 26941055082509) (lf 7231817308207136849932) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101305037) (lf 972886382974910512) (lf 15101305037) (lf 15101305037)) (lf 3473729) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335429) (lf 9150503880653881835548) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 7231916387398939181068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123710025212121) (lf 118760813297738) (lf 123710025212121) (lf 123710025212121)) (lf 3457357)) (node (node (lf 1187975) (lf 119852807913530) (lf 1187975) (lf 1187975)) (node (lf 55530505183301) (lf 8191237155624174780436) (lf 55530505183301) (lf 55530505183301)) (lf 1044962122311188646) (lf 3441021)) (node (node (lf 85231410240267290920763402) (lf 1117004865827684428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 981897982089117834) (lf 6494019610548032061466) (lf 981897982089117834) (lf 981897982089117834)) (lf 134155586912434) (lf 9060401216)) (node (node (lf 11476983971) (lf 1103490772168654896) (lf 11476983971) (lf 11476983971)) (node (lf 941365585509941392) (lf 972874287675736102) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211543) (lf 5637668888))) (node (node (node (lf 565253) (lf 94563771826220) (lf 565253) (lf 565253)) (node (lf 532529) (lf 972859992816402452) (lf 532529) (lf 532529)) (node (lf 9445746396616225063072) (lf 8560226107782356140102) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3359067)) (node (node (lf 10805715085) (lf 109956934729792) (lf 10805715085) (lf 10805715085)) (node (lf 1026932878649892996) (lf 828750302432985110) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 128108608659657) (lf 109960223064088)) (node (node (lf 1279039888305586188) (lf 1117018059967332436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 130306155323589) (lf 972868789714862112) (lf 130306155323589) (lf 130306155323589)) (lf 1153058410180837560) (lf 7114227723)) (node (node (lf 125355399856260) (lf 134706148081774) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232641372183) (lf 7674737338654227218470) (lf 52232641372183) (lf 52232641372183)) (lf 3244321) (lf 112155823800344))) (node (node (node (lf 598041) (lf 9150503889449974857772) (lf 598041) (lf 598041)) (node (lf 1515687) (lf 7674566191972782178324) (lf 1515687) (lf 1515687)) (lf 128108474425541) (lf 3391845)) (node (node (lf 12013707411) (lf 123151745466432) (lf 12013707411) (lf 12013707411)) (node (lf 5436416071) (lf 828759098526138390) (lf 5436416071) (lf 5436416071)) (lf 1957999) (lf 85766202163211)) (node (node (lf 8117414157133615939732) (lf 9150621011627589025888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7449747535) (lf 1044953871544025120) (lf 7449747535) (lf 7449747535)) (lf 17181819102) (lf 85766202163224)) (node (node (lf 860209) (lf 8559955859918876213260) (lf 860209) (lf 860209)) (node (lf 122610379350227) (lf 8560199070791429079082) (lf 122610379350227) (lf 122610379350227)) (lf 3424565) (lf 1026940568519524376))) (node (node (node (lf 95118293082253) (lf 5637668922) (lf 95118293082253) (lf 95118293082253)) (node (lf 1597507) (lf 972868788909555732) (lf 1597507) (lf 1597507)) (lf 61029808365639) (lf 3482023)) (node (node (lf 85771907383428) (lf 1026930672914825288) (lf 85771907383428) (lf 85771907383428)) (node (lf 972891882211819716) (lf 8560181045397803286550) (lf 972891882211819716) (lf 972891882211819716)) (lf 1007735) (lf 4295442443)) (node (node (lf 53330676293649) (lf 1103490771363348516) (lf 53330676293649) (lf 53330676293649)) (node (lf 16040845519) (lf 882806693040783396) (lf 16040845519) (lf 16040845519)) (lf 3260681) (lf 981879282806915096)) (node (node (lf 1351106279510409228) (lf 6272613637970259607564) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1826911) (lf 972891880533131312) (lf 1826911) (lf 1826911)) (lf 3178821) (lf 1116978477548388380)))) (node (node (node (node (lf 1597575) (lf 85769021194268) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 891813890684928012) (lf 3288719399) (lf 3288719399)) (node (lf 141302345490641) (lf 127557845844072) (lf 141302345490641) (lf 141302345490641)) (lf 3244369)) (node (node (lf 113259362467974) (lf 136347495596090) (lf 113259362467974) (lf 113259362467974)) (node (lf 97926681079912863791333380) (lf 8191246162823429537812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274597) (lf 3383707)) (node (node (lf 85772310036618) (lf 8486529206778466173004) (lf 85772310036618) (lf 85772310036618)) (node (lf 42336231399437) (lf 891813891624452122) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479) (lf 136348770959424)) (node (node (lf 15235113123) (lf 1103509463866605616) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 882806693175001126) (lf 1728595) (lf 1728595)) (lf 3522841) (lf 125351036977176))) (node (node (node (lf 4630683653) (lf 900814488306450476) (lf 4630683653) (lf 4630683653)) (node (lf 11879678096) (lf 828747003763834900) (lf 11879678096) (lf 11879678096)) (node (lf 7181492323) (lf 1044953874765250640) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 14027071633) (lf 1117002666804314176) (lf 14027071633) (lf 14027071633)) (node (lf 12027736546106405347394) (lf 6493992586751244533782) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 128108541542600) (lf 9328820248)) (node (node (lf 86322065875085) (lf 1026940568519524438) (lf 86322065875085) (lf 86322065875085)) (node (lf 121509793800333) (lf 972874287273082912) (lf 121509793800333) (lf 121509793800333)) (lf 3113082) (lf 1026940568519524363)) (node (node (lf 6912532515) (lf 5903624713299868942348) (lf 6912532515) (lf 6912532515)) (node (lf 136904298930377) (lf 972891879862042662) (lf 136904298930377) (lf 136904298930377)) (lf 3260711) (lf 5772050456))) (node (node (node (lf 221195) (lf 1035922479141011500) (lf 221195) (lf 221195)) (node (lf 1466519) (lf 6272631656766815633428) (lf 1466519) (lf 1466519)) (lf 130307766132901) (lf 3539301)) (node (node (lf 14161207443) (lf 136347495612480) (lf 14161207443) (lf 14161207443)) (node (lf 7047094345) (lf 972874286601994262) (lf 7047094345) (lf 7047094345)) (lf 61030076833839) (lf 85771235786780)) (node (node (lf 2214846491) (lf 1103478675124649996) (lf 2214846491) (lf 2214846491)) (node (lf 6375989319) (lf 7674593222366639472676) (lf 6375989319) (lf 6375989319)) (lf 3162371) (lf 85767678558232)) (node (node (lf 90068884478223274941366282) (lf 6272568601973985820684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999920078253867210) (lf 118759605272624) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359035) (lf 1035951066443415576))) (node (node (node (lf 112710479093893) (lf 126450682822714) (lf 112710479093893) (lf 112710479093893)) (node (lf 5033746499) (lf 972870987932844052) (lf 5033746499) (lf 5033746499)) (lf 108203214782563847118569510) (lf 3375481)) (node (node (lf 10470203524) (lf 1035937872303800392) (lf 10470203524) (lf 10470203524)) (node (lf 58829979623499) (lf 972891878788300822) (lf 58829979623499) (lf 58829979623499)) (lf 1007699) (lf 5771837451)) (node (node (lf 123705863938193) (lf 1103478676869480486) (lf 123705863938193) (lf 123705863938193)) (node (lf 6510223437) (lf 1044936279626416164) (lf 6510223437) (lf 6510223437)) (lf 3244301) (lf 4295442456)) (node (node (lf 103915460059301) (lf 972865489837752332) (lf 103915460059301) (lf 103915460059301)) (node (lf 12913153249393756454942) (lf 8781695110963702595632) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162439) (lf 981870486714056732))))))
set_option maxRecDepth 524288 in
private def p21662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc1394287850e0a1428b4cbd8086083c1a08088996f059c2c245378ab214da65ac67b0c9a103a640c0bf07291a7e30c867a8d3b0104672469b803231a234cc05d196d1a5e0298c808ad70d642b5468f815e33f2346c35b19691a1602e8cde8cfb0584688467780a6341a336c16119e119ae02e8cf88ccf14f465e4665808e06c2265c5390995133629c84cc899314e426444c78a72131a1e8c53b07a1045e02f811680eb017403a41df80c2077a08cc05f023101c602e8070860b018c182411b80be046a181c063060501ce02e80728cb30dfc191430780c60c1a132c53d04c90f5629d83d487a714ec1e9426b8a7a09aa134c53d04d1099e29e82668c9f1a1433246338d0a18ca306c6850cb1158e33e85628b2719f42c945858d1a16122afc68d0abd17d6346860c8be717d42f945e78bea179a2eec5f50bb917462fa85d08b6317d42d8459f8bea167a326c64f0c9918fe327863e8c6b193c31a462d8c9e18b230cc64f0c31198633b866a8c2f19dc30b460b8cee182a32dc6770cb5159e34f85668c931a7c33346478d3e19822f4c5e90c91188e2f486228bfb17a42fe44418c8e11022dcc66d0b71158634785608bf31a3c2fc453f8d3a14fa33dc69b0a7d19e634c853e8ca71a5c29f45098cf614222b3c6790a1111063298440801f159c00745658aca003a2b1c563001d15862b0800e8abf157c0074c73819e31ca648c5191921318e05f8c62861f01ac187408b80ca022a044c0650111119e28d8466862301ac188431580d60c520e3c051038d079603481e483c301a40f045338a3214ca164c0530591021e0328086810b019404244658a361192236c51b08d911a628d846888d7146c23545358a3214d2090c0670241047e033811e8597014c16542cd80a60b3263ac28918e9345e2ad854e9a2b133c2a745cd86720e5a0aac6770b99054e0aa854d02a531ae2108c6a830710740c142cf80a60b3a309c5e90c25168634685a09a27017405381ef007601c2688c0c702120402687c2191a1b02e41204d0b80520ad2684c0671a09162e0c781b68127162c0494d0781820d9c04f4d0581820da404f4cb7996e01d2681c5ff0ae115ae031856b19e9340618c83968c1f1a3c3074cff80d2027a189c06b062532c60498cb10205001602c800505790c5e035831699fb0b6c1c14cfb813208f267cc03100e933de04c824099eb0d4413f82d7057d33ce215839a8b1f163c0494cf1821a040a677c5750c3d16162c2809299db0ba41cd4ceb808e03d2674c03705ba01622e3c6470b8d041e02780d3020d17ee33e85fa99cf013c08346098bd21822672c0d301f532de65b809299c7010c10081910361161e2c3809299c3335413a4cdf814601c402c8cdd8aea15fa34ac23104e9178634a85e08d271a54349853e99b714c41314cd98c4617a42c142c780a60d9c14082c699af011c07d4cd38172334a65cc0650172081c65c4cd58d0617b23e4c7c901d603b440f47c98f9203bc3b34cd3840e08f2293c52719a314fc34086950d25170e33b85c2995b024c6568058999f1fd4077889c8c731a5431c4ccd89ae1252665c2eb072d332611b82708d071a14341458d8b1a024a313c6950c4d331e122824c998b09141254cc386d6027a65ec2451979171634685c48b7b19f42de4cc18b6e15d633e8574997f024c6588104997b092c0cd82668bbf1a7c2ef4cbb817e10ac0c34ca184963284293457d8d1e15f265cc043010932de2c2868d0af515ae30480930ad6163a2c4c5890125180e33e8602996b09fc1db82c299670d9404f4caf995e024a2ccc67d0b3132c62cc867d0b1132be2c58c83020116563468594995b32b42b845a78cda169a639c1650201168e34785a28bff1a342ff45bf8b6605ea091c0670245166e2cd866d0b7d17062da85918d1e16420f1c06903c515a60358c72837715a42e041b38366005c0dd412580ce036c0924cad8d1a1612655c051031e071a33ac4ef0adf15bc33a4ca980a60a041654ca7803200ac0d846918d2214fa64bc0670249066e64b85de833306640cd8516994b01e41a64ca3822a04c2650c6810bab1a542ea456d8d0615b42f68270993f0e841d843b98a420ae41dc4c9d98ee00b264dc17504e5326611b8c588baf175c139856d0bd9325e34f85d2992b093463cc53f18f2175a314c6850c5118de34f86368c631a7c3184c938b5e112e34285d6873b009c014844a87270e4c04c839c9923156429a4c8f87420eba646c01500520aba62dc28918b5322e035836d05120c5a48fc91f093e12a4491491f9242128c48f4c8981321022643c053058d32163028c838cda166a640c2c90907120c28b4c7f813602740164c7d88aa31ee29f865918f31a1434b4c778326065428b4c7580a60db41634c7386de0c5a1e5c531079531c61bb809e98df03641d64c6d87de0d22635c369081131a601480fc8c831a343204c6781a603da632c3ef069914de28c853698c71084630c3690735317e05e824098bb0e0c2ff868d0c35316e035836d061d10be21784270a9d107e20f84190a9d316629f82710d261a542f54c5787e609b42a74c558a760bfc1e88c538a7e18dc34f86908caf1a5432b4c5183e2313e29f85cd0cee1a62626c3ef0a9d0e261c48391013d312e28f8528989313ec1254c47846a13d2622c37d07022472621c2b905c1) (ReplayFast.packedGroup 6 0x14c42084735812e090237dc1cf03ae2cb236dccc50d55104e36d8e4c8823006c00880fb012e061c7408e8908261044328ce870e25104e37d80ed0d55104600d801101f63a2420887350826192c32885d50be633140e88274882314f407684110d913a361f6854e9d13014452d81cf14953a0600d801101f6025c0288e811d121c6436480ed048208dc745ca87039e29ba744ce8702ea1aac207853d1bc13a1e38b86b10dea3a160768e691d07387c6634e818d761cd40ba871296bf073c5af4e7799220f0c17a8e769cff014c0278ae5021a2d0a73ec6cd0d6e0ae43604e7b80a22e4c0e88b5a9cf307340e58b6a9cef01445d28097048207345ee4e7589a211b2739c05300a239c622184969cdf014c0e68bda9cdb004400e81b69cd7027404b839a9cd303b464f40058aee181416b800498ff144428a81a0859331fc1644e6786ea0b22732c48b19552d065a081cd1671398e04c81869cc30cc472fc283061d397611080a70b11396e148851698b70f6c62d4e598446070a72bc0490569335666a852a9cab0dc414883109ca736c44f3463d8cc218f2728c6490ba5393e727876301da206a727c0eb01de1f12726c6a301de1aea36dc0eb01da1b6a725c51d0a49392621e844e9c4713e427d8e2293cf0fc421a469f8886279a15bc43d056e131a32cc69f0cb1391e26c843f098d0aa613684d30106085a150c2a1055200b2685c0151a15022e022808a9c8b2e7c16a8ba09c872e3c5d184c5175919ce30686729c832f4c51281eb17c134c60358065004a004c698834493cf12dc23249e39c82279c18d89e29c830c7418f8aee882337842084e3f871610da71ec62d075d38ee0d58cc49c730fcc1a44a3f949e28fc09589c89c5b0fa47164e3780ca01a410b821109a2382271ac65b0bb138ce524812b138138c663c8cc49c5f10f42284e2d80d6019c20283e29c5712b42284e2985fe0f42713c3a30761389671280eb01de1afa712c6a701da1b7a711c3b11c43093470fc5dd0c5d387603280210026019c07d81529c3706943334e198026008c0d84e178902145a70ac6790ade13b2709c1dd04d6132433085e49c2319d433c4e0f8cf2196c2274e0d842e382e04a82409c13004c01181b69c0f19e42b784f09c0b14f43494df78a7a37da701c39b069138061228c949bff15bc33c4dbb9b76194a6fecdc9075d37ee29286810caf195c34984fd08a127fe09689fe9bf3065c0e34df783ba1a442ef82649beb06740cf85169be7373413680869aaf0a046ab4df180c60d6c2c24def83ae2eaa197c3ef065e153a6f6c0bd013d37ae54682db151137a61ba82cc9bcf012c6a04d03863a0c6c4e54b07846a316256ac4ef155b15bc3434aa59a060af253fcaa514fe042c58384c515a929fe53f84c515593796018831d00e5378e1e78302822f059406781169bc3193433d4ddf81c2325a6eec04b1bb711840db4dd9809600b26ebc55b0aad082e1058dd5817202222f6c44b0bd9374e1f9808302b9374621d845081ff191c32a40f981fe005407c42b7889e183433442ad855a006415b4dcf8cf215bc27a4dcd817602226e5c04506620a0c1574dc98c5a19ea6e3c05d00c236ba6e2c6910c92132a6e1c51108ce11940258285055d172632485c88bc7178c2258cc69b83111c0164dbf8c5a1a242944dbd80be018c6ca83a30c7718ec6ddc629076136e6152834c9b6f05d420a4db5888e11140164db389ae155a66accd504e536c60bf809e9b5f08d40f9413581de04d26d6c6610cf11c1e6d387069b5714fc27b85289b4f14f402f80611b4d36a629e8da78d2209142ef826a9b4b06440f04da380c601746ce4d9980c601846cc4da18d0619a26cfccd10a5136761bf83249b37017c02e81730265366621e84cc9b2f0dc42714d9587460f526c9c065016e027a6c8c0150361363e1f583e49b1b0a041728c869b1701140434d8986260c5c1418c649b0f011c0db4d858afa1802346c3b70d1a32140824d83807202946c0867d0b2a15ea6c0c12f00e135fe28d81b69afb029c18f803d00e935ee053831f007a1a626bcc03705aa0afc681cd0300b135de5f78be785aa2f9a6bac36b09c535ce06d811e9ae3134c1a54d6f815200f419080749adb047c09180e307bd35ae02080fa9ad3030411e4d67879a10226b2c48d0a2d2a96552810b15f50a361df826285170a3414585169ac710ac1c94d61850e0aba6afc3670591085610582149abb09b410c4d5b817a08e26acc0c10481355e17382c89aab0d542c24d538842061a6a8c461098533f60238cfd0cc9353e01882db0642016466eccdd00e53536027809e9a9703041cb4d4984f20af26a3c04f198535166738029190d350e0bd80730afa16d26a0c287056534fe1b982ce9a7b0dcc1664d3b998205ea69cc373190d34de01380fa9a6b09141324d33864201ca698c2b3099e31b2697c367190d34b62f582709a57121c1674d1b88c2346a2b2c1031906159219dc20f041a153a0a8c0bb02a20cec0434d298502321a693c531078d34961db81048b7f16142df4d2388360e6a690c12701f9347e00e81b09a3b09e415f4215867a0222108c2150a96084268dc28105ce0aca68cc61b070534460a580848c6b118415945098c6a1422683c63707a133f601380fc98e716546394cf98afe16640804cf181760ce40444cdf8a7e)) (q (ReplayFast.packedGroup 6 0x4bc6a149fd8852153c04e8097067a0e5a0a4c05300a227f40a48e8114e505264fe81491d02014c6ac81cd150505260a482db13fa014c7408a9a946b07345f643cb83de01d2170c42b1cd505264fe83cb02920b4402982e118460b7c0298c011a4e309a170c2d1013a025c1cd8053079627f40288baf039e0b82519c44308c90b861e589fd00a6013c575814908562d1c08683791802309c17085310c161b44518c6870a5527f602b8a6502920f2c16a82d913fa28b61db86c08bd317a42ce49fd809e2b8c57885310da214ac34085d5198e1aaa1e5c2d1003e0044157801b002203ec18c8a65146605241fb809700a229ac1e583ef145a05a451882d9155229ec19583390856275c52d89fd039a291c543823f1ba635b2518c149146a28c253ac1cd138d28d6298873505a2130c2308a3500a207340e88a5c946b014453781cb14c128b60278a35145a35645174a2d809e01440e68a2c879729ac5198a3105a2052416c8a7505a20f2a53ac09d012e3aaa535c2d7146728c40a4805314663a0454d805305be2a84534c53105a20f1a519c14914ca0b445348e810846014c215801f0022294c1578053009e28cc08680ab02d2102c1fb831906560ce44e6803113fa290c6b681271a8527f608680ab13f928c61688a9f0292299404e809700a6013c00f801114d629d454b82af06320ce45188a8b15ca287c0b48b1f07352d0e2ee8250963f014c051804f15ca10ac2148e7f1686153c67c89fd163d28c67408a7505a20524532809d012e013c51883b7073610ac74a86c0951b2a2c16b8a8c94eb29d47408a8c94eb0b5c0298a7494d7014c5358a759d022a2a535c2d1003e004415783f3066a006c16b80fd151905260a482d1003e006c0088a6b07de0fc415780fd17ed29ae535814905a2027404b8395066a29d45fbc053153a0b5454a4a7582920b44535809d012e3acc1ca49fd819e27f2535c053003a3ab45fb8a6b14ce30d416d8a7518492fde7538051003a0b5416b8eae82933adc0a48bf700a63af45354bf780a20b5c5df81cd17ed3ae60e68ade8293299475f82d11d6e29a416a8ec102920734542414985a20fdc0a48eb917cf07345f34ec187ee014453b8bb102923ae275fc05300a22ee475b80531d7b07345f74ebb974e07345ef4eb9953e2a5c68b41498a8605242194eb79d023564756c053153a0b5c5534c39984a0b7461c4739876e1ce2753c2d705b230fa747ce3508a9348e1688eb6952f027404b8a96987b089c0e68b5c97d31cd45fb4b839d1e30f20a4c01b0022052407a4a9f803e004428d82b2952f0cdc1cb4a659d022992547cd5917d129e627d824c94eb3ab40e58b8294d7014c0288bb894cf30d416f8c3894cb299c0298a6b15360b7c5508a8f00a229cc168863503962992535c05314ce2a7c534841b153929a61688e6a94cf0b4404e809705ae0b645338aab1552348c5574a6785a229a473582d505ae2a4c5358b0d14cd29ae02881cb14e929a616882d505ae01445358a6914ea3a9c5494a6988362a54028863514d129ae0288a79152e18d40e58a6a9d6f027404b839693fb04ac4fe4eb58886119a759c01b00220fcc07e4eb189861304221846a9d5f2efc6158ead170f072c5c34ead88c2361a755c39b15513aa604b81869d4f18d40e58a669d4b303416c8c1e9d47302c750c2d5180918d600f80110c6939ee73c8e7a99f3006c008814101f92c362308e6c93fb00c467c807293e327c4586812d13f927c6097812913e13a7e269808306993a7613f83029d37006c64b4d798d0217541254b298352331235cc097030e3a52208c41116521ae42988b57012e014c02882d7174209047374b579af22ca435c8531093a0144027826104863a6c25d84b90d962d5c3664e9b8d6e35e659486b90a621b2604b801b0022061c07d8e948d731b2435c810b021a025c0c3801b002203ec74446c9812e1ae40c38051009e1b2455d81cf15651b26028804f0036004408780fb1472073c51646b9882235e4208837900a61b2435b82f90d821aec14983a1075e18ac32d805306f20be414986b1012e014435c82a50d96090425682371736072c22a46b986fe1ae274cc03700b20a7c2fc8572951f014c16b82db151d3a560278e869d270b5c16d8c00981f0b5c6074e9189a2153a534ca77039629a2594ce93165239de2ac85329653025c008801d16521adc35884bb048206dc74a82371d212ca604b81870022007474b81cb039a2ca40db84bb1cee090459f4e938822025c0c38d7900a6013c16b8af3021a2d326bcc3810d912fee11b8274978b09e46bc4b5d80a601445ae81d117292d5e0d48b519ba22c1671a824a88231044582809716a2072c0e681cf16ae2f141208bf6978b004400e8d591d2606dc5b94b57812e09045fd4b51812e01445df8e951d262f140eb8241172d2c1604b818708223a6474b8b0516a23a4c0e78b56960b013c0868aff039e3a4c5824e99812e061c2088011003a06dc74b81cb1653013c561cac3021a2ca274bc051009e2b3c0868b369d27027404b8e929d2b0144008801d036e1b2c0d48b609d2712ec1cd4e9183962dca747cd5917f13a1e743810d021e28c2743ca4f02162ada2cdc1c30b360412740c01b002203ea6e9c26d1ba539de39186b702ea1c3a726ce7305652cb6029805105b2073c5db44119cee) (q (ReplayFast.packedGroup 6 0xee01d83ca8de30fbc69846ef815234ca376c0391b011b9e0548d4e8d0b00c4342452d809614b219ac351066919ae01c8a6a8c2b0fcc74f45d181b6339a2e7c49f1ba1133605d8df2842b02ec10a44cb814619aa0a8c04102a10c9e02f806104d10c961b98d8c83e707cc19241f586fe103a0f9c1f303ea018c02e84cd0996174433c8617064e0a6c39b44cd899a07cc0fa86f11b8e173c0aa86190dce368c202874a899b07cc38e432583e607d42a4854100c6017430a8da3064a1d2c1bc84cd0861185630b86148dd70dc42ab46e78e8214ec33c46698a7a19e230ac6790ba314f438444cd83e607d439b85d10e520efc3a886cf099a1cf22e8c06300ba0df414a83250c2a18a4647873c899b147c6df8e68899713443a741f383ea07cc2a0806300c217446cc84cb099a135c28185570cd20fdc29c867918aa185c39f8da3080a1d12334c5410aae0fdc29c84d10cf2315430b86eb1b461014376460d896a14d412b84948ba314e46d641f38a72018c0308dc500c601740308c4f03e613a433c8617064907d602e806103ea1344267872d0dce14e42e88c4f03e5174611a871083eb07d402e80610e56134c377874f0ba207cc11a871a8ba314e462741f583ea19a4269860d0e5907d6030805d035607d42e5844b0ba2092c280853e8cd31bc4306cd99087a19a43068a69835238aa533c027002a06da532c0b71a2128b636883bf0d820edc5ab4a178a26125a505c4f5155a14aa4ffc51504c106360c68e5893e727cc4ff8b0e93bb0b5c54346a39d4e299a339c67309dd14b60fc8461082706440da433584f60c6c1814203890e399a0ffc461009606d426181ff040614b4547854f066a0e4a1e4c0e307ba325a0ccc199038d0b86028804f07910526027814900a20b842098acf05ae2bfc6ac8eb88293052402782e108260b4402882d71cd62b3439a81cd15b918d61f9815c8b9b33442954429825e2baa1e4c1cb03a22b1a0a4c2e1082605241e4841b0856014402784290b9a058c5688d59039a2b822e6c04f00a21732214c42b009e014421485cd956635640e68ab488530b541688051009e10a42e68acb1ab2073456c45cd809e01442e689dd1ab207344f04429821e02ac019840b14ca0c6469143c985a2104c17083c9009e014416b82d916022b3431a81cb15810f2602782d505ae2bba170c6a31416104c16a82d705b229a41708cdb18590b8635182d105c2052408584130d460b441e481490216104c16a8a690d46031c1688051081610a420d8423166202ac5168bb3039a2bd450b4a2d8292042c5168412966301445988d59039a2cea596c13b010d0f2659b83c894d31a8c5058a6916592d161d183ae965b05240858b2c966f28b42084b2d88260b4400f80111c9a39f22b6c56d0a552c9e6f08414963f0f6c0904b0d87362a3e21184290a9d285e0b080c7151e16642db817b025e356450b4af58816058405580970022173454785990b6e05ec0e58127010a09044ca833b16d92a3e4bb8a8e95630eb428b46a388260b5c3518be900a207345df46a388260b540288b0d08262ac40a4810b163e28b457a82d100a217343518b371ab2073459f46a382161a8c2028e9a8d47039c0a986a313e704bc09489f2963f2ac420981490216108436083b715e92c365d88d5917cd2bd620982d700a22f0c0e68b8295630b4404e80970736104c16b82d5185601445df8ea705a218d45c34a9f8c9a105254bc275082a19342f84a738a2609822e6c09d012e1732505c41305b20b5c029805114163a8c5d28c1d03962c345bd4a0b88260b540288a0b173e07346ac8bd89417282c6ac8b0d1cf5282e168841305b2027404b8a0b18320cac1cb4a0b88260b640a48051175607345f081cb16fe013c57480c700a63a9401982d104fe282c2cb82e10cfa2d12505c0511756025c5398bd303f208e24bbc169076e040a209c4130e6a282a209c0530e6a104c5f78a9f08270b4454b84130e6a0b845588b0d12ed2bae0f7807095c705a40804ab18e6a014c0288ab1177607345f84ab185be2cb254bc41300a60b4454b8c3905c22a1a54bc05308262a5c5348a82953f014c0288a9e952f1cd40298051152e35dc54fc1cd17712a5e2158ea8950f2a1c16d82dd186d2a1e61182df184d2a0e61282db186928d60a5854e8827014c2098a35167a014c0288b3305a2072c0e78b27169e18d46ac8b4705b62d2a51ac41300a601440e68b328827104c39a805300a22a0c51a8bb695070b44029805105b60b7c4bb8a83039a2ebc31a8bba9507014c5f1863517e1282e02980511cde2e824fec143023d104e168809d012e014c027841302c2057c0b18ab115ea3a6c202839a88270b4404e809708260e6a4bbcc3d00a62a5a209c149021e039c04b80111506282c20989771be61a8c04b8053002200746e9823d03622a7a4bbc05305a201444bb898713fa2ee24bbc413021e039c168809d012e07340e5897713fa1a8c1cb809700a6374c19c823d1aed27f621189fc92ef014c008801d1afe25da505c149015600cc2da857d05a2027404b8a87141634040394a9f987a2a5e5ae81cb16dd28660088d1e9417014c0288a0b039a356450c4a8780a6006c093811f13e12a0e2058149021e02ac0bd81490827049c2094a6b825e29aa539c061031a1582535c0a500e5164e2c985a494cb) (ReplayFast.packedGroup 6 0x136e3a380970482014438c8237173a13643a441c1829208dc2538bff00a6013c0e08f0f17de2b6c5f982f51d520bcc26d8bed167a2f8c0578161021a00dc6564f0f88f213ba5ffc05300a22ffc5f8847917353c362588749087a28c60d48a309e1712440e34429807210a2002c353000935c60848f0a96d3020c6b8494387de250a01dc0a700751bb605286ec823b0fb408e4a2d89a22da20ffc2f103fd0d1e51686b6868b0d1c2a483449e1705840814aa585b600dc02c466d821a001416b8c830cda002c0018aa48bdb17b46634f058ab60fa47824f09991a3bba783c049055d328e6518c939926331a782c40508693b96032806b06950f96033806b07c93b860338065012a3b92728c46d08ce11141574bcd8b4615ca5b4c447035a119a0cfc19f03c92d460ae815901aa335a0f8c1dd03e113260ee8efb1ca2132255cc1db1a69286e5a881e0942701ac55c4a05940a2f3450d81ed16e5281650281e903de284a502ca0503d62da208ec11d1dc109960ee82649e07012c23246ef807a1bba764c51303263b226c8c0271b212fe65e181cd17f12ae6141802c946f2ae452c810d146d040e06381029573042c0878ab89e0313140ef4eff99ce09822ebc5d704953bf677a85169de300cc02c419b834a066a73ccef11cf22d6a6fbc2451bed3bee0d28cc49df3098477bc0df0a2d3bd61238ef499e301146784ef183a23bc277ac24900592b1e5ca83b7158d2e660e781d717313bce5f081cd175538e60418e389de339e45c94eef809203ea776c3f1168d3bae06b80d90a2d3ba625a84969b730fcc6dc4ee783ae073c5c94d7187e635c2772c18702a53b8e1be8dce8e1f052411b870e9dc30eac1f04d89846e3842636c3a906210c266368d89061215a2747ce8f04951b960a486e49dbf147c293492f853624ba535c4d914d53b76307861c9c7f15741df8df3897214ca4a1c55d077e38fa497c29911e51f6e6f9892f128630e43ed4d4f8746353a1c3c38f070e027a518ca3108a136ce1fb8db29db733641c14ed98bea15ea518c65b1461347e68f86529c3f387c1d94eaf9d5e174a683cd070ca919ce25682370ce638ba76bc65f0be609c276ac627193d3b4e1e18e7682af044c0ab4b2786fe2c9a768c0ed15c3194c64a862915c13b3e21e84c89a8714e46a14b05960a38ba766cec504e1254e29d853912a52a7e0ba8a9e9a6f03b43cc438d802e34da1c2c385071918f631e84c69d970bfc191465d85361972279c23309e53b26232804b03613b1e25d8e769d8b15bc2f7460d88861832761c4d71d830fdc6cc4ebf86ee102275ec17518ab315429f4eb9846613ba505c37f096208cc5054eb7846a3842759c2351c0d3abe31b83d29d5b0224022815a9d570a546fe42a185421192753c2931bf930d6013802b075919be0768c348c8f191c3374ea5846213ba751c1a303ed3a7e1b783109d370a546474e958a721a4a73fc0ed1c4d39f62af85f7053d39be0d184689cd7110c2344e6782ea09d272ec3f707a102260ab815b016e022272dc01700560aba72cc51b0886145a6d5cdab0bba3936125850109f6367a701c50104952ebe29d8539125901fe1f984cf003201fc1558bae8137019403580950136380a725c3a11bf939260a486b6994b02fc6524e3d862638ae1b783711b31388621f84d90991387604a81871c39311e1c08c469c03055c0ad8dfb816e061a6f9c53b0a7225526d5c68b1b552ebe5d7834a9bc314ec62c45c181e617040bd4dd185060c426e3c1a50495371624b84951b830dd46434af5899e2bd26dfcc77036136b62678a3295bb2b741274da38bb2196c5344ad995b237ea691c53b1a450c5614183149b3315642ab4d818b5e16c4225853f0a0209326bcce351ba12b6627d8ad89a9f0e94494465d9c9238f432e4ca587e632926a1cc7b1c9134ce07683b0989317746244d3185320eba691c3a31bf9347e2258c48976706ac5d94d119c420ed25f4cbe90cb934061d08adc99f3191c33f4ce188da119c1558dc099a338d41284c558be61a5261ccc390cf530f60768758987318b47344c359c4239a2612c28f1cb52d0e5a1853e983306ac1284c0181de2baa5fbc043010d2bae7118aea97d318b41da4be786ca0c425dfc5db0bba18b429f84ff07652ee66e483b4976f0a241b68310976714e421e8c7b08a12ec60b9816f0fb92ebe18b836506991cfe39f8800970f05cc3b34b8380520c5a393c1490e4d2dbe758846c96db044c1344b578052006407d4b51804e325a1c6c38d013d2d1e28c855d0a9d2d066708528967719243374b378886126a598c53d1c012c3e316865c85230a441418464833f067c0c8846695ff128c7254af5854a1a7a577c0db02412bae294872b8d021754313872a95c3141c1d84add9c3e0ec256ccd790a5529e634986530d02112c53c852495a31cf41d84a33896a28ca566cdc907652b2e2258250958303bc07687568bdb17b413a4aad803206da0cdc26903363312535c2b908f5277614c8c8e8ea30a94235474f835229b23a5c1a304a11d1627b86928e8308dc6e7473f82e21e7a39ece1f04a1065e0cb81e48e6f0794013811e8e5b06440db472b8762141c12647298a3e367a38ec49f16a110a60588428800b02bc00246fb8df62d0238dc05d1cb91a360b4868c8ad702bc2b5471186f227721e5c0bd030d)))) (q (q (ReplayFast.packedGroup 6 0x1fb2592c77301de1d4a454c53b0a7a22a2549cd0315252a8e5928aa3063e2742592c3210636273a543c375150d162e28d858a950f3c2c248802b059d29be02582b481fb010407e49658a32098c4b24a6186ea0b3a005c00b0579207640e8b7f03962eaa40ec1cf03aa2d6a3b2c76501da2072522cee71de528f60ea863b839e2c921e8c3a30c760f4236ace8b0daa073453d4a3b81c2047a4fcca3d16791c76159802b0e3927ce0248ce4882b0dfc20a470d81de325237cc9f314891b7e1f88d1684b712c412d463d85fe18f41e846d985be0b7454946d5839e075c53746c39b92327a35fc1ed03d6298235ac4d318ad150e24e82d9150d096e04a870d04b6150c1208e368a87025411c81d503ae004c01181b116b2095c5b5425b893a150c29a86d5196612742a1853503ae073c04a826d03021b0c102825b03aa075c66285db0c5a1b7c009802101ea1afc0b780eb1499096e04a81810026008407a806500ce1b6435a80eb13f2293412d82e08d8702540c08013004203d40ea806500ce1b0c36c86b501d638cc51d46c383aa33142ed862d0d861b7e35386e11cd21b7a361c013004203d437c86bf8d86389464f86be8df305bc0758a488dab07540eb80950042004c659826d0df21abc07a81810daa05bc0758a4d040a2922659c25716b302540098023047206c451ec1cf03ae07545ac470d8e1a075c51e45cb83e2172c2258cc487a70e941e94a3d8f3a1c7a04dc4cf01360a9477249f193e228f2656c12b02f531f62678ce097ff133c2324bf380520ea408f8d8e88070c2c20183de97db14e46cf4be3936a0b5c4d74bcd815e2f125e1c3db08112d560d48b54973b14141254b5588aa197c2ee8e0318f917de2ff85f68fc70ce46c547dd815e2a923dfc1ab0fc91eee07688208f5b24dc24f89388ebf1d7c07787be84d709140ee826a85230a44188479d8a7a31620dec1bd0fba06a43f081bd0fba12b4717865f0bba33143c444a9834e38ba0ecc4a903b11a1e1308ef919cd170e2258e3a83b306a456c41bd8f761e7457a81bd1da61f8a0dec7bb15ea1eb4259879d0886133c75a81a30a561a1c2e1856f16aa076427781bd19991eee3dd87e3173a14e43f04b9d9b3e147c3e747bb96aa1eec3ce84430c1a1f3c26b87c307421f8429c8e07173a1de46fe867905260c840aa8ea308d12e763e783a1088613447538464973714ec3294b6589a2119a306c5590c191e765aa879c96bb0df427a479d8f3a12d43f1849d0ad92d5611b879c94d712945354b3d967a07340e58b74967b2d940e88b9a966f02b410e8092966715242a58158962334146cc45c1818e05842e04b098a92153410b4b03808637320fec1fd047510f61d1843d0536113c17f8d0693db2c2458189ec9617133c2364b09825e27b2525c367059927ee21880bf086527be4f7812d025227ea4f7c9ef025e2c2a51eca3d139927e64fc89c2948b274c522812b14b1290e520812b14a128f6529812b148527e651e812b149527b64fc812913d92c0e0968b08948f296c4eb812b148d2566258895895b704bc0968b1092b312b42538958806b00d402c4acf839a2b3a562c10d15bd2b0e0188070956f033c08c4ab39bea078251ac36f07b6397a517c3cd145d28c655482d7154128be1b78e5e93d7118438e42e385c60b1a416c27f06b20afa401c03100b11e66030805f13d51d3622d871c8bfb17f42c1474989a211923a3c82d0eca05d440147438aba10da39dc443096a119a39cc36d05120b3a397c72f02ea05cc3af472f8f3205c43fe472385063a7a390c3e9080a0f8238ec04b03711c660e281b0861f0dbc18747178aba0efc299471380ce02fc65946f5829a28d2364c4d304751ae601980c9025202ac35bc119179a0162358c35904fe0af2355c0c902be0462208c1691a490b86087810d145d07060e082e10d921b020e0c26305c21b040e084111d021cbc07686ab1d523a240ba87168d5714c435c441185c2052439086c1009e004400e8ec71d521cec0db81a915850d1e6808cc685c3025c17083f70822061c1e28347009e006c00886b0868f1b441a386aa85c30b840e086b702ea1bd474287128d6f1c6404b818705c2014c00d80110e461c6404b81870e3a0b8435b804f156e073c131853115751c8e1db810b01f6294a38ec05300a2013c55983b716651ade04b804f003600440c386b181f628da170c1490d6e1aac12282e1068e1b4473b8ec709721b2c36686a183521c721a3c53d0e510b86355853d0d6205241e2852305c20d1c62c86a11c610b86355853d0e6a0b84718471988221c643688c4b0d021aac2ea8cc5078a01440e58bc28e33025c0278719160604340c38b548e3310441e243b186a632ba1d3c0c7074e0eea068c0d1018e0ec2133c24504cd1c0e0558179198201622b3c2d51859136e29e82450acd07060e081490e461c0c3a684b10e3212dc3a181a90e92136c71747198e061d3425881c100a6014424b8e73087228c43a1470382921c8c0e08053009e004400e84110a5212e43a181b7095a06a4562873917091a8611381a303922d72294c44300a6014477444db8cbe177466287028383070404e84e28383014402981c1166e1d0c24c81490e4612e4786874c83831c6411b809704821a843a384a717fe136c56d874d0982147429486870ade070256dcec10821) (q (ReplayFast.packedGroup 6 0x3712163cc75058e0d22596c0b716592d7e0238c9c958702946564a8383d62b0a50dcc97143603544f649e193c22a0a402ce9318150d0e1f784cf07160a941a147a38f4605c40ba88048f472e1c3d14a9782e62a5a587c43b043e127c58786768c9705d466f440f8d260e043258e151b66103a33ec5b70b3219f25acc44d09792bb60c881e4834307140d04ad586de2d5c18b4abd87de345a552cad50a49055e07381568c57146c748460b894a3a6c14a862b0c16310a227cb0f089d0ed607783b4826303bc0984a7587d6133c18682a3069501be0378c4f03ed27660f2821093af10ac64049bf80920aca0f6c9bf03da277a127c245049d27560d48cd114d1274e0cc826093a32cbc0868ac8939f06a4228465b89ea15bc2ec44518cf214fc32d85dd08a1195e0d5865688a32e7422849cd85ea0e4a4e5c16102f51ae608786b88ff703ac07687fa9393091474749c7880e13842ab49c5854a2c2a4e1c9e315d927060248b57056526fe03681ed157a07bc56947c78516321a3b2c76501de03ac3e349bd869a0fac18b834493770d6c6f1495b808e010c0ad481981aa0482229c1a908a6094234bc37f09d91a363468bc903962e32346c1cf03aa2d9a31dc68d03aa18ec34b840d16bd1a5e0e78b628d1b1a345958b8b081a2e22346c68d03962ce42068bc68d1b072c5e046778536113a336c16f01d617b2229ce3508a5163e76684ee8b1b0d341a48283062d14b611a86951d8a13ba273c51f0a3a250223fc0ed01d620621abc06b06de027a175c38b18c90b2615c847e857b134c1cb428980a20baa111c4d108d5087e1d0829b075d080e2698e3883f303e4743400981663552003c34509a6322c1f5834c8007000c5ac89c3043e088c0e589c7138a07e44e04003800600244e682c90132001c4e1820306ae0d444ec89cf0512073c69589d684070b244e880c114e9001e1648007138214b400489cd06aa0d5c4ea89d90922080a003c009139a39944eb818f038e001c27389c680130d4c1b0835f13a2276400489d4800f0b240608dd913a227641a984911399000e15e8c5713760b2405081cd039e072c4e389d71382030405e89d1137e04340b080070b0a15c42c68003195d001e62b89bb059202f44df8161021a001a2c6c2c901420264552805913960b5c71b452d93a203040e889c688f310741d842eb831e2dfa003c2c90182274462b89bb0142018400389c5020214b464189cb0aee2a92167c41b18c10b2623c8241138d0af65ac89c285770d4c1698d1c84070dcc167802b038d070e24384e2837702fc1b58ce480ab0a04101402382c637c2006c0c11985002600480550e6a271a004c0091a0a0032004c0090046004c012806b04b6273c4eb8359139a121c17582c880ab0144692400d938e073467089c2801300a433b89cd037626f4004834f06be0d642c689d4801300244ea82bd001a06ec4de8677139a315c4dd801b08f2271c68489d100aa19b44df405588f2317c4e3400d8012275415e8c571376274c5ac89c30012275400d8021001a05844df841d039a271c7318dec801b19dc4e68c57137638cc06281c30b0e32bc00682bb16b2270c06281bf00aa1582006cc57137638cc0628caf0b1216f43018b59138619dc00689cc8b1b273c1ed831688f32d6469243b186de2f0a15ec01b00420284057809f06d22742004c0091386315c4dd81690cee27341db8e33018a0af465f8061032e271215ec0270d1a11bc0e340098cee273415e89d908f2315c4dd8169076e38cc062868d001232fa15ecc57137605a433b89cd076e38cc0628c85197e070e013806103ca27120ddcb59138629d40dd89d918ae26ec0b2805f0cee273471980c50036008464281c3013e02f406089bf13a204341d841c38376276462b89bb02ca017c33b89cd1c660d3c1b8837706d6163c4e789d513a2182413f83b705ae0af20ddc677139a0d845ac89c308f2315c4dd816500be38cc062868d0b1a163c65781bb0c1200360e1800d00ae0afa346c677139a315c4dd80c50036008405080af013e27441b4836513aa1a344e7440986d2106c20444e78922139a33bc0290cee0d9c1ba89d113b2274c34b82cb05da32ca34bc67706ce27444e9837513b20b144e484e51a4e275a33bc029190e1a5c4e18677138e274c1768e3a8cef009c73986768d2f073c70189d68cef315c4dd8e33018a00a400d802112b6027c33b80a1017a27444df810d02c204046578c8300be00042bb89bd00b2038407182d105be1a5c4eb4e739bb23c2c4ec4e3b83ae275a642c01b00420284057809f06d62742082c105190a1ac2719cb591c65123e24785169c6f27346c689d29c67270c11189c5004e0792701c2ed13a537d61758d2e9bb30d5c1b0835d13a227344e7806b0ced33864e381d713ae12246558ce08e73121c39c4dc9844a3c02273c4e713b1363e0dd818c9a9b0b4c6a44d25839a270a683cdf503c9340e1748c749a030edc1604ce585ea33ca670c1d11381333605e8d4c8b370d4413d83048013001c004859a9983037477b4cb389ca275a62bc259139107e60fc823a96ff0a1c6ec4b5984ae272259ec3db19152afe2f18266947f081c678420385ce080a4f6c26d00ee05724f0c2d505ae30aa454c5391151276e4f68a3e83db276c0f681e913c1276e4ed81eb157d2c9659280eb01da) (ReplayFast.packedGroup 6 0x298469f855698970a8c5ff4c3d9b22329c0d883ad18ed30862218e7105023712440c53d0a72220260ac81707bd12662a084989813036477742a189a20a82602c23b01851f7e3a3816f02e61f7a5fbcbf7042d300e2898ec908cd2fee1ce8eea97f303bc6dd4b9d805600640da4b5f850237025a0c213195a085a24cc549086d0b161628498967f0d9c3e340b187d202c2563c55b158d2cee0e2849684c3269c6cf40d381a6098256ec3a101de2b722e0c1090b812ce61d18e1f198d2cae04183f302b12ba610b8c771959195632a86491d9d2b1e56385568cdb08dc3364a25982228946108c1d15d2014c6044a218132060250ecb2b14420c7418d8a1c9443300c1908a209657288c60a831f18092c460ee84d91c422cec7524afb958e3662294c26d0a512b9e687821295b7144428a8ada820b05a4063810495bf03bc61e4acf812e3252008c011197d270e00889c2902f004440b4ac7802232ba562c01116bd0a8600882a0849300441244a7f80222e721abc01106ad29ae0088e52801b00440064a6580223bf251ec0111b6928660088b108e2700443894a138022284a1c3c011070d28160088ef4870b00441c2492f802231f2486c01119fd23de0088dec911b00446c947a7802236c239ac01118e1027e008809e871300441c4402d802200b2387c70f15f51c9e0b98bfa8e4b1cf4734471185361e9a387cafd0a622b9a372c173164d1b6e202872118da0f8a368c2370f391b361bf8cb48d9735b41f146c5851a1942360ce2b0621194632888f68d7708dc6594651812e23f461c87ae89f337f427c8d9e8a53134c0418218856f12b414d82ff087a3b0c15b428d812e273a11cc4b51da5070647d892f121905260b98414816300442028e2d195e02762028dd6812f14f429c888c80a70edc64c40519982339a027c43f14d5007e13c829c800b320c002401d8962173200dc53d1c610046058828d19b6004400d81cd0e6a052200dc05300a23a5c5b08c5f03a22e5a008c01d003600440db828d016212ec131401b83821cd400f80530162006c00e804f02161c3c0a48a8519d6361c1398262809f01440278acf15bd007e0298651012e013c11c86e504622b1459f809d0ca21b9411880970472007400f8665029301445b981cb172d027632886e50462025c11c8149002200740da8725034e2dca00fc09703021b9411c8011003a286400f8a6503c2281200fc0b100a60274027801f003a098c2948eed099e0c440f084e314fe1c9a146c01d00220a340288097047206c44fc467f947a2cac0e58b38851b014404b824100a602c4328804f046e0a34131867f0df63a04170467f812e061c1398180851b014404b82411cda27e2029c1c11c920a3433f86c10d9619440298051009e38fc36686bb0e6a08dc56381cb18c21b6a35dce490cfe0efc39a87110ca208dc2028de10d890a360e080b11c920a347638262851b02c41468e488c63128c318467f84c602c2318c51d0c6119f61498c8e8c631364552421b84da020c269821a84e709b42688eec811b023402c40b199b21aec66c8ce117f2194467281c101e203bc168840b0da21b0428f8c4b07421a2c2f980b104e602ac0568b4084e701642bb85b904e60eee0b1817a8163312c34585f30cfe18c428f840b077609cc1388161016219f40bd4ce595d62fe466c86d097f314dc5fc8ce19c923366328804f00a209841218097048239ec11b81a315ae04342eb4bf9877e0702276c4d909d91c460288bf88acf1c442b38c36977f0a945ff4acd977e0934280850715993346223818f08cd330e18e84ca8c6b18d41f9854b069932fe033809e996f0fa41d640b5996e288c05a8a14996f029c0548bdc990b0acc15784cf1d6917de190803d05a609e415d85f7053d2be60128065075a2c241f149e5881a3212082c3b70209278e1a8831d0706336403a49c38a2e205e1d583a90059204e4f189c313ca0c8457c42eb89a60baa394c8170e52204a659c37f09e2135c6cc81f587ee07d231ec43f09b218f2657c55b08662e74218433f867e362a656c043036d32760778b4299370dc41884c998e9a36146b74c9380be32da642c3510166008c68c4aff95fe368471046bf8d7e000a640c15302ba0fb464b4be980c208742c4467785362fa433b4c6583522ca4630c4a11af1315e13687f70a7a326440349c9835212b44e44adb8f8e126a4e7c4ad139d16362a6854b0b1928061bf84f493eb2b6c500812913e9313e25b8eb4988717ac64d4bf380ca08423f9c0ef0fe50a8651682a0979304547578cc6978f012c68d447f88fe03bc3e04b17816e06023ddce831c4d04c60778d8102611da63b480eb0f751da63e580ef0ed12c4e29e85cc960b296c0eb8a4c9577296c0858aba93a7144c4e948e9848a06a458242498a260924150482f962e073458947f3992604c23f0c7e10fe603b43aa47e181de03ac3c147a38f4623a4417816f0fc12f0e72a83de8a1f143c28a8d06892b144c12e849497830e041be89189587057c5614b9d817e330a35cc15f0d712e361af8d00861b0c345f94b3780c22cda5b1c51116c52e2e2678db8970f07346f74b7f86b23a722cdc31b0b351d361a98d4c88070fa42014195832a1d32401c0a310051aae09486aa938f156c4e3479980ba1e623f1c0bb0fc507fe0c881fe96cf092477c4b638752))) (q (ReplayFast.packedGroup 6 0x317630686c4989b0b5c5dd4849846e08cc4244c45938e027a608c1af035a00b2571c0c715c52eee6088058972b2e540eb81cd17752e565f881cf172930fe0cc8255091d2d6603183590b11239e16988e688b3116453348e78afe17ec301827905760a7c2378b588fbf12b439f47478352069442441718e8e1f7c0b888e6979f12d45b245c9834a21620f8c06500d60d220eec1dd03e217247674bcb87423aaa262c4c509e12d762598b5c8ea3133c3a84b038346006a569cbcf15a60edc5e54a1f8a36287a266c68f1dba0cd220fc043099a2c0c107841e985f0c8462e82ba9857121c6f440a7814e2fa2347c35106361a3a1afc5f50669002e2ca85ff076e0d7c0058976966b00dc02c87dd01562cd260fcc3518ed306e19d8088982b08cc11b876c97070a2c53047cf8e5e1f3a104c20904752cfe20e811f14152a2e3e38b3f17052a2611b8ce094470f2c0ae490b802a242a50fc4cf1899281617081d714a51a6e50f82d7144503d654582d51511034e34d80f5140a034a609cd3d1bd2155a5f9c36b1b311efe3df877c975f2e841af8ba88a6b12d429a4b8386e610d25bec4e31b3124be516802d035e24ba223c4d1088e06b42354b738a322dca498c9310c292dce2ac86b496a7157429a4925870e3c12491c8931246215c492824518f92be629d83f90d992ab626c8eb6838b071440b42eb894a0baa411c16f104529f61f98d1494e7071c61a8198944b0a8c1558a049427284c1a44a1b906603bc49d49e390b603bc3f845039bfa140c707493399563bfa242c48514e51afe00186bf03de29f2343c7cb126605c4410439d80a20e7467346478a7a14e43c744ff8a32144428a868689db0ab42a142eb85d613b2227c4fd09fe025c69884ab089d0bae323804e854f020415382ea8807004c01282b31dc90f961f783e50806027a4d3c06917e524c6041826d07e6374c40a815892232e0c64b46eb86ae1baa40ac0d51ddd1fd60158aac82af331c0ab82668e53205429c87288e2332cc388472581da1c920d0c449034111fe0338af88493049c23f4247848e09223a2ca1b024501be119806e803b254c00e45cd8466384227cc26d19fd052625881490b9a2ad414984f88b9b12c42918263078e269c2e644f989f2278a260ca13182905260a4874504da13442608223088e2892260c523122212c40a4874504da13043fa8930944b079410c821300ee09024f1cb0b0b9924c61318cae8e8b24442588744922312c465f84b1103e05ac66a88810b9920ee2ad85571aea279a40fc09d1aea3c123fac4d105e6098c5be81cb144a2e9a344c0a913c513062588523078e13041318c1e829312c43fa883b09ee14e45d78525103e244446886db0d1224c43268148961714f429c889c8feb12c42e6872b0a7a14e43fa44f98a561a0431384f889b70e8426d4a7988fe1d8241dc5270a3e14744128a79124d1d1629586810e8a20ec6cf49d38a22274a0d0c247034110c61198b2485e30bc417984308e5703bc711872b0a4929e60778a78956b12dc7354a43896e0f02512cdf915cd282e1f483e0933b385c6b2854305f21b124c5cd5907ba080a1a6c3850699256e7208a24909726740e6898a89c308dc42542c589c20b1232ac6551c5d255e1518b0a8113256c04448ad894e255a448c0431931212e119884a907714f429c883b115a282c44849218a7614f43c341c1924207024f7c9ef1486000a4f8c2d913e1293629e853911610b861708a4d02162ad2515c10d1455297e35f8a5e95630a1c55847ef82ea1fba21dc43b08f92d3e202809d07d2365c36547ef82de1fba5a4ca910216204a0f6c10b03d91ebe58387a48e231ea438887ae957724ec60d889e86270064015806b13860c4a490cabb126e0a5414c892095770a5c14c891288e731142394aa38fbe1e8232ec3a10cb92a4e5a982d7169d294e55d810f021a28e2520c9f105aa27bc0018a5302562902548caa315262a42529ca5105aa294a485c029056523ce5a4810d15e111d65b982db05ba30fa239c8f306fe242a238c47108e611d46094471974211c45d64b9797420b5c5d24b73985e0b7c6154b6196c2072c0e68b7296c32e5c0e88b609a0312446f44b7b85aa2eea5bccb7905ae2dea38ec4610e3930765ed82d517b1304601980310005159e055817c8a87150c2b34c0b98163042402c8051d263a82608cc1d05ae3042606cd3d1bd23662603cc0d180d306e0ee885a981f303c60d4c0d85aa3032634c04918d226fa33bc49f087619da67fc3ed0c5533e667c85248db70fa4202809d0d960dc418886db19d700a408f4ce580d2019470643b38a060eca585c4cf1d622c2a423c171108d2f3617682f317b62f345ec4ce18466210a66ccc5f04352ec60f282189583393c52747fb95821fec3cb48e58c2a284c10144ed870213b2400c077013d1cfe4008bb10e7e2392535ce2d14d52a0e0518a82925f20ac4974c4b817e354a415c445189500260b18008809f1484027480190021d8c0ba882a906f323c41b4cc1899e119a65fc8a90b9932d628a8a3b0e4132ce14c82970f6d32be1e28c1e94d710144e3855b14d532661038dd498fb10fc7094c71874638a25e1c3e917852fde5fb821298170b7c16c8c0a98db146c2678abc89f313e427f83ae907714f429c883a978714442028bc301393186136862a94c3) (q (ReplayFast.packedGroup 6 0x29c5d280990b062e3c10e84130ad5160e05c8ce31cf1104e23784e2862702e45c980a7174a0d541ae80a101322604209838309d20c641898bac885337445cf4413816e2cbc0538ba506aa0d74050861b0e3602e45c98099130208845d6841306270c4472a8312882702e45c9821d08262e3a048cba9085219545d18091141202e42c18b92882701ec6d28e7881232ea42148655174602441ae80a10b062e4c05e8b2f082629c4087812f1a76200a209c0a7174a0d541ae80a101321ce42bc862308251ce61ae88e5100519560538ba506aa0d7439c861f0c3a15d42fd860f0afa19545c980b9017a2824597831d0cd626fc40148e5820e274232ac221043a089c5228bad06ba029c5d2849d00aa2e7c01b831b04f6166c14f81d10ca91ce61ae80a7174a02841c1831d063628245cf80b9172608844724429814e2e945d48429141202e405b8b930e7213a42758583175a2eac5d180550d1e2e7a39ccb2f014e2e941aa835d0142186c38dc001192624bc4e840018c3e186c2ba8009000201622c1c0a7174a13a42758bad0e722eaa214c0a7174a2ea41aa835d0142026402e8583159205a42c284288b07029c5d28ba906aa028404c80950b062cbc6668b930e36324c497c5d1162923962758bad00aa2eaa38dc35d014e2e94050861b070613a45c38321175a01545cf46ed80622e4c0538ba506ba1a240f381eb129a39e22c1c05d014e2e945d4835500120d740538ba501420264214c61b08270e0c1908b9f1b1a2e9a1aec35d174d0d8e53880d517450d761ae809906c636345cf4363814e0b6c5d2435d814e2e5a0ffc92f0b0d070e0538ba501320c6418e8dd11745029e0508981018202ec05f8b9314122cbc02e803106ba2eb41b180a703a201645ad82d10e362e1c75d81c317423914472846103fe15f45c78a93043a2e8c1ac858683870d745d680c1172602ec5048363014e2e1c01880a100b20b4461540a786ba2eb405f8b2f017628240608b93014202642b985750afa160c38d842914e21bb405382e3173e0b740e18baa814f0b440188ba11c8a2ebc16c8049014e2eac5c7841316b600ec6898319024e04ac646811f1629104e4ab84610632104c0f380748ddb2e9c018841b0dda2e8472282d900922eac4e68319007601d45ad81e703d611844e1c413171d1bb65d382d1064a2e7c61582dd1755160e2c18ba681ab049c0958b1501aa2c7a2c1c35d175a02fc59780bb141203045c9842914e2160c1748c2b148910a62b9857d025e10a43768a8316b6079c4a6cda5171d1c6e0b185551751160e5d0836306ba2eb42b885551752002c204c10715910d8e05f8361944a2cba1aec0bb141200c405f8b2f014225341ae8e4506c2289402c436186ba2e841b08363175203045c982210176282402e80bf165e02842b889c30b0a057c58a435d974e0d8c5d4894d173e03045c980bb141202641748c87081231d413b83cd17460d7418f83030c26160c1198d7c86c702fc5978163017628241b180c1172608845d3894d173e1c6c2ba81d717560bd453a8e451cf237d463a8ba31af6079c6534a75965e29b64018a2593a2262e087898a938715cc2be8571129a2e7c0608b93044202ec504803100ba02fc59780a1138616140b08ac901b6289418f8ba307b60492512c073024e047a4e1c09506c20d745d08ba318b60f6c1c38c88929b2e9c1718ba106c203045c982210176282402e80bf165e0284177894d0b0e15f44728e78937f27444c5c10714e123960258031170e11844728b9d03ce01d418c8956929b02fc597892f82be058458a85d11591239615889bf063219ac53847c38f8605cc3ae48af994e36441d64553896a154a0adc15b03b62db2404c53117dd1b7e6d1824a8c2b086c57682a88adb06cc11d8b748aa7133c28c8a3315ea110c1558a250a2e270c6688b6284072b7c3d480eb101106be346856d13f106b653681cb14f505c60b88aa28137026c6e9826d165603541018529055206bc0d68d5911c9080e04d8dd304da2cac06a80670106146c1018c11054629d45b48ddf1849080e04d8dd304da2cac06a8c97043609b404d8b2b0a36262c683409b89a2026c28d826d0dbd026e1f9826d0a36026c731820314fa22bc18b894d0c2a24bc2a9811c8c2b18542308cd8929b0fcc04d8c4b023a2532457c4d1054632940c34203840602fc457494d98223362457c20316d20a941cd47e78fce22ba1d9c62d076524e60b58b268fcf091449c87e70cde2532579c1a500352a4e19582ac94bf02ac2df495788c20ab2405c48919550f9647a80ef10150f860d28856842f101426983ef0a1a151c1f083e5070e01ec39b8f05017a085a480c3db061d23fe1b4809e81cb144428980e491fb2bdc2988af283db07b435fc6bf14bd0abe54982d905be2d2a009c013004a0aba45bc4df0609221e51e8bfe90df06a40d2886e909f148c4ab81489057347c6cf45278a7e3124293456d99ee138a283c0ed188609362ea8627049913be27788b6849b09342838d3289df240427788ff09b2025c2538d8889df025c27789cf11f913be44384ef1c0a19c2277c56d09ae20ac24e84ef046e22da415c82b109e24046fb88869057110c5b281a318f91c66221882b17fe0aac6e28719190931f600d88868adb22dc11b856c9207025c62c456d8d8a183448184b10ad9) (ReplayFast.packedGroup 6 0x2e4c01d85fb1726282400f803b864215fc265803b03ce0c4a00fcb93064200f43018b8703ae39e405b801f17422e9c17684e918562eb200fc27906a60afc00f874d053e148476a866309d210ea05bc98102162e9c56480b717420bb406e8ce70052037c24182ca816f09e414f844d14ce339a053cce7159102460b58a24808f02540238b2f016e282406a81270122043c538804101a5024605b8a0901722e4c0678ba9008e2cbc0538ba50142035c5c78091040239e206bc163081a0d5459b85b9046e05f2048c0d70121035605b80d5141102de0678ba9008e2cbc0538ba5081a0d541ae80a103260e0c30e857d016e00c403940b781fa29c40238b2f016e049c09581ee8327029c5d2832103862e7a07ec0a7174a033c5d48047165e10341aa835d014200e40978361173e070c76d8072808f024404c888d017a28245c98413008d035e0ce81e0808f011c2bf8099111a282401880b7014e2e940508d6f198601d45cf8ba30632397a023c04714e202644468a0901220d742ba880302161912023c099111a282401880bd012214541ae80a7174a02544c080d7008e03f40c98ac504ee29140db81b1089a11840f38b9f064235bc2fe829e81fb02f473c4047817a011a05bc3cd0452097c58a80b7141204ac0968b2f14e202f407e8047808e39e207ec091079a08a412f8b15016e28240968a7101ae348205bc091079a097c58a8229024e02dc597812914e2035c07e425f8452049c51d80908453029c5d280cf17520d5404880a101aa282412f8b2f017a2e4c1ed80dd159208a455b83fb162908a6018805d0b4e1604049822900e10fee05e8b9301220d7451d856b02721a140858a7087b7033c5d4809102d219121b0c3211db61bba12fc0cf1752058c0538ba5081a05ac04880a104be05ec06e89d084bf033c5d48163014e2e9420683550b66046e32083fe81ab024412f80a7174a033c5d480b7165e103405c8b9306ba028404c8ac913a2272c2db85b30aea002c59a83db174213a45cf8d57090e2eb2067c09106ba029c05085cf165e195408d8b9f06c22cd42b885770b4216e42148b15019e035450485cf165e10a458a812914e2024406b83fb01f910a608d8b9f06ba029c2e78361166a15c42fa83fb01222e940708121163e10a206ac11b173e0d7405385cf06c22cd42b885f507f62cbc0488ba50256035458a8ba301c204841e6833487f70fec58a812702362e7c04885cf165e19541ae80a701420d8459a85710aee16842dc80cf82f6102c64483cd04be04640678ac887f7049c08d8b9f0122173c59786550a2a0d740538ba5014226041b08b350dce15d450480b907f601dc03c8b931566316c5c78ba306a22fa232ac1610c8b097c564411b82362e9a06ac12f01a9046e04885cf165e0c945d0811b01722e4c3228ac902c2029c5d2835301420d8402286550aea2fa434cc50f171d19560488e7907b6064c6ed46458122037606e8ce686c30d842e7c099014e2e9404a88f7172613a42c1c555175910a61e684288ad70244209c5151302079c0f5841288530cd45d1441395662e3a1edc35d1006282405c8a4485830d445d140d581aa29c2048c091174d07be40c8b1481ff0a3414f4091882628240f78ba101220d7404c809502362cbc47b8b9307b60b0473c80ff08522e7a07fc1a3012a026459788f71726029c5d282c1093a00c41ae82790ad615fc30185fb0e9a0aec14f84e90a4210ec07f85ce8ad7107401880a100e6049c0c2442985e6118436243db8632104c50480a7174a0c845cf8091063a1c8c5d1411b941200c40538ba506a60d74050898302d615ac06183610afe16942db86110c3e089c2148b9f02360e0c5618319063a0d8e58a8a351745046e0538ba50142102c64483cd06c60c745d183db162a04ac0af81790f3a046a1b1c0a10cd601cc5bf83628853200c2b985f90ae217fc01883210e9a19ac361801e882707bc05c80b717260d841fd8b9f008a39e40eb8bab05e6255c03d871c87f702e45c980a7174a2e841a980a101322f1423784e909c62eb20f7c981013207bc5d580a7174a13945d68555012107be17687c68123029c5d2809913022ea4048840d165e2e9c05e8b9303de2e8416082ed18560b3456d84828583029c5d284eb175507be0538ba517520dfc04c80a7174a1034597888d141202f45c982c103ce07bc189c1eb129a2d6a160c099014e2e942068b2f111a282401880bd17262e9c1aa835d0142132c2bf8603170e39e4116869907f61d341608b9f08de118417984be81232ea40488ba1062628242098b2f017a10a43768ba2885302f45c980a7174a0d541ae80a108520e0c30e8e790afa132c0f381eb129910a60538ba501320c6419084288827104c0538ba506aa0d74050856b0c3e0e0c18c831d06422e8c5cf8283193515ae0b5835d0ca9104e0538ba506aa0d740508bad08262e4c05e8b2f0ad62e8c13f831d0706279430f861d0b06183c45b456b975a104c5c980bd0c8a15aa32ac57514d919162098b93017a2cbc0b180a7174a0d541ae80a1013213746178b9f0b06187c322838307fe0c641e68e5e8b070d743018575171a200c4c58ac88ad72cbc02e80a7174a0d74004857114e9104e05384e917490c4e0488ba11752029c5d280b917260c4c20984e91759104e5d48ba3016e2cbc0b180b91726))))) (q (q (q (ReplayFast.packedGroup 6 0xb4463a8e44802300140678a7100222c540968b9f007e007c0248319042900463898ba70ba22b2423c8ba9000a29c406380cf173e007c0238ba502322e841b6801082330b4c1a980fd92ee0edc2ce86091a91033e5d3800514e2007c0678a09045a2e8407e8ba5006a02a4097812d165e2c545cb8bbb0ae21744564800b08f22ea207ecba706ca0bbc11440cf81fa2e9c6e582f305de2e945d58371019d03f61988dd0807310841cc4035806a291401a8b9304be03f4025801f08c200e434281e703d6270a01ccbc7172d00d612f811903ce00d41688b97050233ec64340358232079c12f800514e200d40648b15174a00e400f804906320c745d1828312022ea40e18d5b165d03f673c80fd0233097c00f868505a22e5c1408cf7190d00d601a8ba681fb079c07e403584be2e940028a710072007c01a8ba3063a01241688b9705be0c945d58055016e36641e0403584be2e94054800514e200e4036801f045a2e845cb8c4d009215c42b983190b2a16842c880f3029a2cbc1bf8035175225dc5648ce70ba2037c0c38a0b062900d6002801f015201b41168ba1189a15e43118353050601ac20e8035076204620a6cba5000a29c412f8293038605345d4840b0762348c3558b1484bf2e945cf801f0dcd08f605b83c282330f3408c8b14845b0b9463a41658856059459742298656053c4eb8b2e83870014538812f081a053208cc00514e204b406485710ae616842be81c3023108560028a71162a04b400f8047173e1b9c5d28ba706ca07be215839883870014538812d008e059c5d4836f121a23dc0f74187808e061a0a7c365000a29c402380ab029e15dc2dc81c3024e04bc504808700320c420e1c365008e0e640b2c01f0816106c0bd81631751053e055800514e200cc1b2801f008e01641688396828f19ac504413f83c607942a8826d002e00ac31582b4816f04fc14080b71952271c643413f973e102c5d2801f008e00dc5d1806b01ab0db404f40378fba33bc347403586de0c3c7308319141202a41c1400581f20014205801f024e03545048147027e2cbc58a815f006a2e7c01b8ba5016605ec020c5b70aea1f7201bc035173e03545048147165e04fc58a815f029e0014093840b003e011c4c08037015605ec2db857500b20b447228ba706ce0e5c19e8a8e806b03545048147165e04fc58a815f029e01040938005006a0b8c205801f130202ac0bd85b902ca2d6c0e88b93174e0854547416599e20ce44c08a3f0402107c5c98b8f175e2cda01ac0d51412051c597813f162a057c02f8127000a102c00f8ba5016605ec2db85bb0aea188c0b28ba106a616fc5cb8035033a08b45ad88911725059606a8a09028e2cbc09f8b1502be0014205801f024e2e94059817b0b76188c2db8575029e0fc40238165006a2d6c65e8b47033a224452282e71aa1067618c833105820e0a0b2c28101aa28240a3813f174a053c16882df17563c1c5e38b2b01f9035600283f1024e102c0368165173e035459781c3174a0534168819d172e150414082c71e0d0536051801f100605342bb8ba90b720eea0e1c1c3162a05040b28b9f000a26045d382ef151e0cdc156845d08c620720f7cb8f15062e4a0e1c0d5165e00c40518165173e0014093840b003e2b0c2db85b50aea15f4401807305a20c64784419d87e210dc4f38325172d0356093800502722c5420480d503262e94051801f0af615c46f2880317460b4463a8b968327007c6394165814600145d38107159200f414981270816007c02386e7174a10ac59789cb0b6e16d42ba857d100633a40398e4517560c641b38cca8093200c0518cdc800b0014095804905ea2e9a024c049174d00160028ba6829b02cc00f8031100615cc2bb857d0b7201cc6f28ac306320d8a000c1630166007c30f8621000215d42dc8803006a159c504822b16b632e45c940f7803e15d44018a09148a334c40e4005974a001407c801f01ee2e7c597812b05a2049c3738a09027e2c5402f815f029903de09582f3009332441e24005974a04ac168801f008e064c5cf804905ca2e840b2818301ee319c5d480c515920edc002897682cb2e940578ba1003e049c0a3813914122c5401888030ae215cc2d0857d00e6379418c8ba31dde27cc0628ac902ca002c08c8a2f1751064e07c801f024e051c3738a08829b02cc00f8047006e1f7438185710aee16e40bd837b0b0a08bc0a5c241172504ae1e18ba6821713742c140fd808e2d6c0e8823d1725037624f84a30fc9035e1b4839881230b8c5d0401f803e2e940488b2f19762e9a06ac42b174d007e023801f01220604597401f81222cbc0238187003e02445978ba7029605340238981085a153c06a8b9f008a32f41a0820b1cf1035600f8091165e04ec58a8ba7083a2ea4216840b01aa2e8c1e784cc81ab0244597801f029a26040a5854f028e04ec1998c1b18be39e2069c371007713745d6401f8076007a067c4e5175902de1728ba6803f2e9c73c80b7003e2e7c5c980cf17460a0c5c3804b05e611840d982b10e5a0aa2067c0b7024e282400f8b9f172602a46f2857f09d229143018bad05e6118402a84bf174211bc67a40b7803e2e7c5c9837909d213ac5d68bab00aa2e5c5d382f3016e2b240858a7118d2118473c40b785e627cc1018a70803f0b6c00f803b8122317c597401f9412) (ReplayFast.packedGroup 6 0x1034059816307ee00040028a71003e011c2db817b02fa049c094822f010a0cfc58a8b9303f6081c06d8aef098231fc1ef403b808e00ec0a54055800a29c4063802d173e008c008801f00a9023e00580351412011c1128b8f03f608fa01dc00b174a13a401d8bac80ab25dc5af8ba08077001453880c7005a2e7c008800b174a10340598163003e13ac1178bab02fa01542db8ba10b3225da011c02d173e008c5d3402d80022e8c008800b174a103400f803680470b440058035141200445d2840d0166058c00f804705e603dc2db861f005a05ea005c01102c600045d1800514e2007c01d8b9f007e002c5d3802305a20ba40558ba08047002c01d8b9f002200045d1800514e2023c50480a5063e19ac011857a811f00ec0478ba11c8a0322047c08f01222e9a064c00b000a29c401d8b9f007e00440b180011746007c055c0ab16b215d402c4091808e260404840c59db20c0a048cd2f003200a41b3809113fa2c32048c33d057a3732047c08f00022e8c01d8b9f04f600440028a71162a0f3c35585ab0c2626ec14a86b8811f0014538803b173e00fc00880011746007c0488b15019204a41e7808f01e502460558091018a2b245d384230816002c0028a7100762e7c01f8001174600441ad816307ee018c00f8a5f0b12049c2ba8aef00b20f7c72283a91a5d0316048840b00160014538803b173e00fc0008ba300220d6c0b18063003e031c2e08cb1024e0edc5d08ceb1a5d02460058001174600ec5cf827b000a29c401f801106b6058c031804707260e6c18c8367015616242fd8e450539023e2c986aa8017023c0028a7100762e7c01f8001174600441ad801f01960b4402c8571018a2e845e2800b174e2b2417a809117562e4c12d800d08e1032e01d8b9f1302032c16e8e4517560d9c1668487175a1f1c1128698819700ec5d3808f000a29c45cf803f003e01642bb85b9078605940938202818b0ba45d34091808e08741108b8f175a01a46a3403b8022058c0028a71003e00ec0628ac9012235c42cc85b70196023c06640cb802203145648091000a29c4063800117460d6c0b18063003e02ac6584091876e0242062c0cf162a03141e68124818b0b8c5d080cf162a032c0008ba3018a02ac168803b00220d6c0b18063003e297c2c3840b0c1e2dfc18c83928197019c023809f06d62eb411080ca819f02ac0028a71007600045d1801106b6058c031801f079e1aac2d385a1012616cc066c1790456032e6ac8b92818b00ec0628b1500ce00045d1801106b6058c0028a71003e011c01980ab00b215c42bb85ff0bea008c2dc817b013e0dac1b38bad174209fc358882d07f2137c18340c5802200045d1800514e20f3c35c403b800a29c4093812f0fc62822016c127033a362a008cba7175200440168b971752031402382ce805b2ea4062800514e2007c02380cf006602ac02c85730afa00b41b4841b072a0c6419c8146805b007c0028a71006602ac02c85710b2a00b456480c702c20402016cba9019e00d4504804500ca03142778011174200045d1835904fe007c0028a71006602ac02c85710bfe0afc2908063008e26044c1803b02be195458a80db0e6a2eb41438477005a06242af80cb019a14241d3403b80ca00045d1835904fe17fc15f8063008e161404f8377007500d60028a71025e00d2067c047019e0da406280d50735033e0008ba300222e841ac827f018a2e7c06a80cf01fe0afc0318ba50166042c0ff40ff818a00045d18011174209fc1ac86010c06187c067840b08362e94059831b0705033e2fc800514e200fc0008ba3008e033c5d28369072a0c6407f40cf8bf20c6c07f40c5819e031406780d5973e00045d1801f0816106c01b8ba4819f0b440008ba300222e8413f8359000a29c400f804705de0bcc5d28bab016600cc02c825b0ae217fc15f873508e1031602380c506d20bd45d5825b013d03165cf8001174600445d0827f06b2007c5d280b306361f745e285710bea0cd4043c30500830f3426c8ebf175900460008ba3003e011c1928b9f04f600445d280b30636010416882ed175601262568e988083011c11e801186e6106c6764001800a29c45d38011165e0004504812f006a340c0008a0900222cbc0028a71025e00d40678b9f007e2e9c00f814f06323914024400180222cbc0628ba902c6021c1968ba5018a01040938087065a2e940088b2f018a2ea4206835501660c6406a8001070503160628ba100222cbc0028a7118ea2cf41688b150d720f34645404180222cbc059801f17520104206817a818b0464043832d174a033c5cf82d306a6004459780b306320014538801f06de0c2c5d4804102c610340bd8383024e04a430d8b1500162bbc564408780222cbc0678b9f000a29c400f8047018a2e940598119069e0dbc5d4804102c610340bd81270252021c58a80150fba04842b883cd023504660358047013d01060678b9f003e010206ac0cf173e0b441698c75174103160088b2f029e2e9a008cba7008e004450480c506ca0cb40f740c580d6011c5d280c501aa2e82069c3cd062d031600f80cf173e1f742b885ff0aea02bc02382bb02322b242e88b1500be034c0b380c481a70d4c03580470b12034c04f4119814e007c0678b9f0fba15c42ca804712ee03161ab8ba8814f001453880c5018e029a008c0cf0022)) (q (ReplayFast.packedGroup 6 0x2c40268a6b1c5a0e241e340839c5a020c1c4808e812307144ff408f809a0f1c0584083807e29ac07c404d807e271c716808f0f4e03e401f809d138e146405883bf1c5a027c039808f14fe22343d38cb50db6154c186804d09a626f46a08de70105013601f8e2d138e023c3d384050ab61b6c2a983e90d9632d404e888d14fe14640f1826f03660684197899d009a205a047c03f0162023c25a809d091214c471683e91e0a0e1c4e38405013e01cc27f83df17ce1fd473c408f807e156c7168f05070e2f0c05883bf07d21464648825304ae2a2c24b4073817a0304782403f903e38b4202855b07d200fc039817f02720f8c37587a680e703e401fce2d007e1e9c5a7403f807e01cc04e84d7016210ac202855b07d20dc451083e307be04741e3811302761454178834504c612f44998a1d18c20524491403f80e602c4215809d080a38b41f48b4f0f4e05fc1a7837106ea0f8c09e813b04820fa420283df0a1a156c74683e30ba200fc6308a1f03c6029c0488263011d029e0a484b108c6098c4ad4091880a293402980911576234c494823515a5024607687ae80a71df4076885a807f02c41e382d107d210141f185d108160f34048834509aa079c01f84b1123e029c3f38a9101da037201fc0ab00a62a846198c37144e00fc3444053815a000c51c8aaf00a62aa2056c03f016602b457e8b010d1227a2056c0c7015902ce61d8a290d123102056c3b7082217a41fe40ab985230c454c8af1020a309a053c4b10f5902461f4840507be027404881e30c2a04fa048c3a9000a1854537821080e70fa4058842b013a10145a784e302fe0dc41f1813d027609041f48b47080a027427183710162156c5a7811d19ce0efc0398b5304ae02445b98c6d014706cc4fc4091981a024427686c481233184048846313f102462a184ef172a02444098b49076e30545cc8bfc812323c44428df7109901ce1f48b47080a0274271837107be14540588b4f023a339c1a783bf181a12742988eff016a065c655821100e6135422e8805143a221442688b311de2c44478407387d210141ef8515024e0efc28c840b079a0c6463683450d8a3504607869b005e01cc2bd85f50c820ffc0b4870f16fe2b92047c4e11501023625a8532810f14fc6e785f306f209d40b58742810b1c5c6488519088618340428719010e39ac6108c8d04aa2ac2043cd91194e0eb461f8dc48093110c75a80491879021638b8c9109a228cc12b8c208107005c4ec405981de2b3202ac2030eca0ae43af40499e06119a023ca0703962832020cedf09dd00ee222846a803f06a400f40398466381a007c03f04fa15840078e7d0882165c15c8ae3077900de258852a806b0fcc136808302b614a2019c51d19f211f2016c8cb0da22262011c6750cd1004611b89cf1dae13f4534400982de3152002c023000a004456c8008804706a4002401f834a1dea002c849002208ec00284bd04c62f82002c84900120044295868b0be600143a38275047611bc1318be117be130c17982ed05ea2f645ed8bdd0bee0d4c50a8bcd021e0434540869d15ad001642481b300090046258800989c206cc43780058476098c5b54001974e0024168800500022e8c00f82e905da0b945d28bab173e02bc18d827b009100260088ba500460024597804719e62e9a008c001174600445cf827b003e02bc16d831b051a3a62011c011173e00140008ba3003e0d9c1b98ba517520b6c3ee803709de15c41fc835e802304ac00880b7000900461718005974e00440048b2f001600045d1800514e2007c0238ce70ba2037c0c18b1517520f9c1e78a7880230024597800b00022e8c0028a71003e049c0198ba7014e174458a8011083a10ac5d48ba5172e059c1e780af0d6d00460048187165d002e5648ba100022e8c0028a71003e00cc008800b00461ac2005c011000a29c4019800b1592031c0008ba3174209fc1ac8009165e018c00f82d1172e0b645d38bab03762eb40168ba902d225dc2b285970b3a06243078609060a0b0c72184df196202b40518b93141207ec0f0402d8012318c5974011805a002c5648ba100122cbc1db8ba9174e00441688c63172d00460048b2f083a0014538803300022e8c5d0827f06b2007c0088ba5015e01642b885ff0bea20b40438b7e80232e840048b2f00022e8c00f8c6b00220f3419c8b7f141218442ba8802805b0014538803300162b24063800117462e8413f835900122cbc00f8b9f1c8a03f45d48ba7083a00b45d28c6b079a2dfc30886030bf620b414f84a1089a2eac17a86c4805b00045d18359003e1f740578571178a17d42cd8041066900460048b2f083a011c06b400b800a29c456480c700022e8c5d0835900122cbc00f80470632002c5d28011173e391407e8ba906d200e2011c6050c12320c2bc808d02050046564800b174a0c640048b2f174e0bbc6b1400b863200045d18009165e0c7418d8a09173e01145968b15015e0de40028a71003e2e5c0198059032615c2004c01100162e9420680b300022e8c1ad816300c60014538801f004600242c485bf0b661664093812902fa2c540058ba5130635cc5648055175a13a462c4023805a2e7c011803b159200d40428b5f175a08840478b92810b002c5cb857500162e94059800514e2007c7784035801600d4504802d173e01140328011174a) (q (ReplayFast.packedGroup 6 0x2c820a2c05d0d02178402d81430962148c03082530a1e05045e88bd3002a290a0a1c3270e09050631c85e100be018c0a183270281050e2f083270df905066ca8700826b076402d4133864e1c2202ec03700b7017c031805b0b5a18dc2ef814502860c9c380405b8286016c02f805d028204cc37181350e65050602d805f00ba050436b413380b6017c02e815f026605e40b786bc82bf1b740b486a4828b36541ea83a50e61050e6d380150106050c6d386f70dfa366c07785af0c5205820a1cda700b61b4a0a0c1350e29016e02d8da70e15016e0b3805a827b03b401641098a7619ea02dc15f028a38ac08481e300b6027c02f80610f322c6405c8257105d04260af81e3028a050c0af81f3076238ac2ac851900ba01846cc84d70792283c12c825313be145c21c89111d1a050409e800313ee0424354800f09921b3a0a2c15f00be018c030814503c62c6a0a2c15f030e050e2ac8519028605140bd418780c6017403081e3142105fe2688a3282bf09b428c855902be017c030817f030e36a4380418780be018c29d8c531b2905fe02f80611b521bf20bdc1f30a9d059e0bd816682fb005471e417b84da05ea0b3c17d02fe03b46de8167002a1c020bfc05d00c21acc35486ad064e17940aa8dae82fb017c03086e903361bf20bdc1f31dd905e602f805d026905a60768dbc82cf178c19341658912071a0b0cc9f0dfd057e0f98e8c82b70944062c01b0f2203b444f40a9998e003a03ac0a9063a031403a414f95d2084a0a6c53f192a17741228251034a20f20a5ce4f034e2c920a3c18f195904e609c8d38827f0b9c69c4047808e07540e78a02827714645c141399be634fa098c01b001d04be07c8cd70d6a3642096c6a3195211d2095ca6719ad047e076873c823b331c04140bf817e28da08dc4871a72366208ac97112de13ac4b4410b8216045208cc1cb03aa2e4208ac7530eda05cc3bc410b8fde211c3f541058f861e5a081ca530d4d034660e81cd000101fe0768acc809f33140414039939e1942007c10301ba01fc041801512421e0c32986290c66193c00787811d361e12007c07f010600543c383a3124203fc2ac80390d5a0c643c289dd191e1b0c3c58293099e28cc3c6804f05720ee429083bd07ee03442ab84d7059211ec0df800e820703fc03f808301aa1e2c00a8921139d01fe3c287830c8e01fc3aa83a117f101fe3c7810300fe1e32081c78501fe04143c5860d09ae042c2688a330f060a4c081410b8a721dac6ff80390d2e042c3c08af501b9041629c80ff007204143c08b730ed631ec254410b870200e411984f4820b00e432e878280ff042c3c38785074a0fe403f878b020a18f43c0407f82161e1c3c283f9074a03fc35782eb0c7a03743c084bb054a27145b9807f1b22221a085c10b0f09041607f8b73020a1daa085c3ed0a7203fc2ac8039021631843b58aad0efd042e07f85590a321e2c085876b0d6a1e04587878282171e2c082cbb300731e0c3c286470072020c08282931c95041624e80ff020a1c5c06e41058f0a12b43c586470f0603fc2528bcb0f1a36b43c040398f061e14256878b0c8e03fc25984a701ba1e3457a878106fe183426b810305261a7c26880390ed5040e3238e4a820308dc50040ff8f221e1428f80ff002a1e1c25885250d062e6a07fc7910f0a147c1e2826304c103f60a480f7834636aa079c0f70a32157406e86b501e61dfc3ab853d048a1c343cb40f3895608dc07989c916520b6c32d40f3895603ca07bc1a901ba12ac07b845505321dca07bc1a90cbe1774662876a81e71e0c3aa829901de06a412884530766176a06ec0dd0f65037e62c801b0a7e089c0d185e71572084a06ec0dd0ede025c583879281bb1e4c11b80dd0f62129c26c858e81bb1e4c07984d701be037404b84d1019628cc0d182930ab21ea464e8d230eb213e43d540f398ba037206fc651035219ca053c443014d03763da80418962025c02040db9c9e0b4414b82990e2203ac40840d787e2318206ac3bf1d8d033e00a8c96819b112459d40cb88862f3a064c02108fd031e772834c816f142c4e940b580961c7204ec0ef013902ce25a8e6a810b12d404240b18ca62b3422582931cde0942056c653034a2b2a055c237010d029e25a8c2108d1027608a8abe81232aa416d8a98811f33dc6a54083805a1e2402688a080e7275427e89ce809b19bc2808c38807f0e845684015814e023c716809d096224940b58cd50ff600fc053804d0162005439083c715ea001402682630121005604e8405007e12c429586810baa023c71680a7124a05ac66a89c7111a311403983e90d9632d4041811307ba047c39b8e59004e0054055874b042102ae0dc86bf0fd604c4420409d814e023c041804d007e027426b855b0162271c71680ab0e42044c04f838700e63c140b5888d0ed202cc59f826f03c6009c00a8a1f037202b435f883d0fe6216a059c0a7015600fc04e8e2d138e023c0268769013e01cc65a8083042e385c24786d48157013405880ab01660f1c048c0a7075600fc71682a719ce0242059c39f011e0134053855b013a135c1378a1f015a1da452680b317f2216a059ca4d016a02cc0d58bf9126d02d65fc889e8167091412785d30bbe099449d8add129d02b63fb8807106620c43f8823503560772055c04d04c5029e36d808f807e) (ReplayFast.packedGroup 6 0x25e00a808480c71b140318059012e23e448280dd1cfe18b40844097847200e2031c0390d8a156403183c30119018e36280390ab2018c27c8059121223e440688bb111603bc0b982370bd9018e1e180390d8a156402c8097011a22ec583885280b3025c253805900c620fc0cd85cc80c7016401c86c510e6018c45c801504e600143fc809d1169018e02c803910e60374122806311662dcc3fc80eb159d018e02c8873012e018c0cdc4d91179016611b8902808312b447440398082025c01c8059101e22fc04b819b04da134406f888e8337215445f8097160d0166362819d033621542688b6f0526016447d419b812e06940cd419d812e068c0cdcc9d11f505ee21f807280ff28c416c807e82f303e45bb80db14c5021e0bd8015125614ec01b893702f221640cd86c5077e1c5c24e8033010e393c0564087846614ec043419b82f205ec00a8037126e008c2598859046606cc2e4819b047615b42988b6a82f305ec00a8037126e1f140198237033a1b14259819f16e605e20cfc92b0a763b8c487419d806e24dc019823702f61f1400a892b0a760efc38b849d113619b440d808787e2021a0cdc92b0a763b8c04383ef121d05ee3e2802d006e24dc01982371cce17ac74a893482f3226c336881a82bf34d40414037806e1a043498b0b02be191a0a0c9db143a07e43ad40f787de100c1c581f081270ab4047c17b0a8501fe54d82df154101ce29084da803b00743f380370d023a544a5401d803a068c00d88a2803b0074039894709a2249c03f8141104a03dc46d8093122a01cc4a3849d097613bc1be82371dc6264c04789a28283024c48a892700e6251c0778141097613bc14a8acc82830074039894709a211b4149805881ef249c00e8073128e134407b807f88da0a4c03f87d081ef007413688db01262454039894709a2146c24e84bb0a5e13bc7468237128214ec771409380e6251c00e809b104a249c0778b31114501ce49387d101da01ca00ec093128e217c46d8235003a024c25689468127217c049885f11b608c43e8823b028225140ba8e670bde17c42b7864d01ee13bc75e8db7082a25a41bc8915030a398c4468b8a82831f4406a805709dd024e04987e681ef12cc62340238066234c01188cf028203dc46641418066076446940338046233c0cd8e3f0281008e0ce802311a6147401188d3006610fc468402382f22334253819f108221dc29e81a1005a006c0118e1506fe05240d18227043623020d0c0d50335067e75c86710baa3bec43b4033896200cc55280370d0217540e48cc510ed067626c88d083371e5c02b88b482f3319443b4141805a231c2ac814910ee0504579884116e613e44608af9119105263fd8b3110ed05165bd8bb481fb20145478c0681ef05e407b80fd0136133c22180370d02189c6d581a308d60a4c0d28837106903de01b86810baa03dc0a481a31c9903de01b868101ee381444a851f17da227207bc4cf088605140d1846b05560a4c07b884f006e1a0431384b10e56110c28d83af191e0e7c3708a64828b00dc34085d5198a092c12884fb17da333a07bc44301ee0512049c4b1034a149c27b85011941016e02d8092832f016c2b1406386fe018a0c9c56f140106261198dce830f14d42a0873a82f714c440241359a0e30d40f2412981fe04a400280570fad00360068a18825302142ac800505a2303409a81690f361b1c3e687d9057212cc0bd823b19ee23dc06b8761024604a429880f904922a82094c761169a2c8c09480f9153905ee00284b3046e20245f84135826a05a602b8004826b00141688c0d0ab21f043cd87cd0fb224841d0823705723aac5ed87b918be34346ac86c907de0c2421a40ff889a03fc002829909560b442278502803b195c6964005800a04d400e80fd013605a426884b10a561a042ea817b09f6139c12581a3189d05ee5f68829180224b200ec13503b200720bcc4b1162505a647a83e515d504d600887da800b00440b4800502f604d40a4816715ea05e4434863110cd05e60d28178826b04d4435417b834605ec43588ab11c608d42e5895482f7068c0bcc4b11152149a0b4c8510022241c04b81a5105504d64558df712a900460b4817b026a00440c38179127e3a1445341798a0e03540bc8082830f08dc4908c5882f705a43cd88d5009a04d20bcc5071d0a24f20b4c8f50f5613bc742888882cf08cc11b884482c30e047338a9f0be1057e076824c82b713f428081a90dbd05163a8814882872e2416b8b84828303144664135828204d444b41418e2e12ec07f4135919200b429e864b0f8104ce0ba802c81ff24ac44b80c58a7a273a031c01b1c0a385433881d309e1017e3d280ff0f96017c1a387d280bf1da429e805f0fca1fa46fb877d00c3134413680de80bf017c3de87cb05362b340d480c480bf1fa422685390a7e17742f3805f001e056c05481a30f7e039c01a405f8a7214fc2ee8769015101762a58341166620540ae405b826a017c383805d0d02178402d806115fe04ca02fc05d0d0217840a181451cb20e7c02d86270bc2148c02f8061028200540f9815f04ae05841e0806303c607942238293075e09a437e406380be018c0308bd507922c720b0c44300b612c40318061096e2efc162819f05222f5a0afc05b0962148c030815f078212dc0cf8bd282bf017c0318c170792)))) (q (q (ReplayFast.packedGroup 6 0x294c03d80db001a07345f540bd81f201dc1df80550836021401c80bd15320b5455040bd80aa324412b80f904b6003436a40859b3230341718d2f185612343a487f480ab0efc02a8c0d138e34a40bf8077077e015460689c7020d015603b8015038a0efc01c855d00aa109420e8129010a09b4510808f017a024e04b8b7c810b015403b855d084a04a400a81c5077e00e4315813480ab01dc2ae805507e209b40948b5080ab01dc1df80390aba0154107812900860834103820107de105c5fb809901260efc01c8077011e03ac4ab814904ae285c5be405580ee00540e283bf0072015404780850179015603b8015038a0efc01c8055026b023c05ec2ad0096242c1f784d31425015607c8077077e00e40f3808f08c2116c64882af00fe1d94252805114a6015447e8d83144d01de00a807702b6026406080b9017a0fbc269858d02e502f609a83bf00ee056c05c80c1017a02640e58c0d1a5231d46438d45019600a45ab814107e227b20a0c3bf00720054090819b0a6205020cdc015000a024472780db095623cc4f7819a839704d41df803900ee056c060855d011e0ab472d8c8d1dde032c06b81c719ce002c03f8765035e13643e4400b807214c45bc81cb001504d603b815b0172030405e87430932153409a821882b7090403bc07702b5067e12b89f883371d9c3b1875d056e1d6a0bec0f90df228dc3b387630eba10f43ad407780ee15242a68135042503ce05d841903363662048c6d9012101ee1df80f31c9d01de0be89a70aba01dc0cf807b070e060421a81e1880e027a0cfc9a702fa01dc1df855d03ae2c5c21a8407033e01141568e5b09a2032c72881c703b314c473c419f8072023c606819f03b212540eec531091639e20ecc4e3090e2a1c4fc41d7877e106c05d8bf3072d01de1df855d01ae01dc5b982ad03ae106c2158397138e20ea0ebc3bf0aba311401c84bf1826150a0bec9a715f6101c446809f01761d0a0adc211026b005409a401d803a23640ad801d139e236200ec8dd0a720774461802302fa235c1bf81e1093a129c00e844303c505f601181dd1186076446e817d002a075c06a80050ffa00e417f827309660a54421823b151206945f28bf508c22dc20f1cd37016107860ec85391c2a135c26c860d003907760f081dd0ff9078646e809b108637dc43c41dd8046075e07781d683b300dc46f41d7966221e20e9c0150009074629c8ae0800300046df4135800204d20e4c00117f504be000812e829f00040a74049800201220e2c001183d070e000839c837f000453941bb8002341a0dcc001133906a60008ab080a3000402841a780022af20d0c0011589067e00087c6833b000414441998002123a0c8c0011c2d063e000819882e7000468b416980021ad20b3c0010de905860008b66829300046b0414780023baa096c001051504a6000833a821b000463b4109800210ba07fc0010a9d03f6000851681d7000454780fd08c2302a02cc3eb000900465ae8038800b0044002803900ae1e6a002c2d10009004607f810902520434075801100b2218c0b381610eed0166075801105a2016411c809b178204b44a8802d1232182c49e412d81d6004416880590472156404d839317820f0c4d9812d093a103a094c10d01d601644328b730022246c49f89531796021a086c0050212015c00284b30faa311c33885d51df6003a084c12901d700dc3ed40dd86fa00e202cc169006e0164094805e80b301643ff887b029203bc1a388d480b3016406e8059000a08dc0b0876081bb00141c08237152d01664708083104e19b43ea402f86ea34aa000c0dd005e14640e68263000100be01780590a36037408680eb0a3226644c7897f039e267c2618147021226520a3c46f00b2051c4cb82bb1b1e181a0a3c059031d00be06e80eb00b2146c28c81470366064467181e71afe00bc0258173133225fc4af8995039e35bc19082db133e239c01c8997031f0bb44cd4173828e06446bf804b005e146c0d981e719c6043406e80eb0a32075c0e6898912ba26144c68d6f0642130c473898709d2121c17689b6828f03740a381d1039a25ca0a3c05912ea072c4bf410d81ba016428d8519097a256408640dd80b2146c28c80dd097a25646fc899f033a016428d85470a8a063c0b940dd81ba067c0dc8147034203ac0d481a6837303ac28d851905a2130c5f141a98a3606cc0d48489033906a601c851b0366142c24982f3035213a44db41a78a36067c0a381b30342037407581b90912069c0dd41b997c60be401c419f83420374075848b092226d427489b8828f068406e80eb028e26b44d7848909d226c20a3c1a101ba03ac0a3848917c600e417c819f0339051e0f381a108de03ac28d81b9037606fc4d582bb0c0215f46b781d112c2051c4be41bf89d206820ddc257134106e60cf81a7035307444bc41a789d207444be41a180b2095c4c8410985e6266a06ec10901b9067e025858a833b07444bd419b86d6027a0b9cb41036504364cf81cd131903ae07581098a32098a083c7f5190d03ae28d851901ba26a426182f51349037602c81d71321016662f8058813b00dc3b4405980b21464031c03700bd016628c826312d6043c02c810712c901664b3810d12d500e601c806301ba157402c809d11761b14445866d101a0fc46308af310a50276362803900c6) (q (ReplayFast.packedGroup 6 0x23601b8856811700dc48b4085806e231203fc037123901e601b885a80ef00dc436405f806e1bca024c0371125011601b883c807700dc44f402f806e1fda014c03710c1009601b8820803300dc45880191276286c1a3894e803300dc4768037116229345838cdf0d2214fc438816b0bbe177413680df0a92055a00bc4cf054600ea00ac22f04e1004e14a8038801b252402f804d126d002e01783bf0072005c009808f001600bc03b83bf001a34e40158019002a32440d8819e802b00bc03b83bf1a7200640158d3d0016003429884b5091606d473c400b802601dc00b802f077e00e4047800b004a34e2005c077080e027c05c8013005e107400b83bf007200340478d3d1a7200ac014801916ae033c0a9800b009206c4059400b805e01dc1df8013002e00e40478d3916ae34f4005800d0a6212d46f581b3029605e2009c02f00160efc1568e5b00f2004c03b8f09082e10742038017001a005404f823b018601140a480970362071c6ef8ead0a9607646014079805e01dc005841d002e003403c808b180901e601783bf0016004c0f0807680bb039451e400b805e005c1df86f100ee105c20e8407002a027c005807900fe0174184407f80f20d1456a8634801700bc00b83bf0de201dc203809f001601fc017853100ee101c00b83bf007200340d980851a7a363463a834501720772042c1b301f22de40a58a8c80ff002c01780f900ee005c1df8039001a06cc024832500fe393c0a584af028501260d980f90122393c0a584af17120b6c5c0400b899e021400582ab001a005402481bf010e07140d84087847627e2005c02f00ee0c9400b83bf002a12d4230845700a206fc0054085899e00bc03b8017077e00e45198d3d011d01de6cc8017005e0efc01c8085011e01dc12b802f0a6202341df855d002e00340ca8087055a0fbc21a8c5f13f1021e017807704ae14c4006808d032a3664289851109ae39640d74077811a366400a8c9100ee024c22b808681270234289802f077e3bfc4858086811b00bc1df8d99001a0054043808d192202d411d80771cf10236298825301fa06a44578c8d1982242a043c02f077e005c01c8d99011e02166158dc11922094c0964017801a00546b4801716ae31bc042814701fa335c129825d1cf10216017841b002a005c5ab8c6f001a36646b4836b0a26021404384810332028a043c02f083636641b58b7c810b144c72c8b7c802f005c017842b010e0214017841b1b320dac00b800d1ad2108c21583bf00720054002853b03ae05740a9854b024a033c646808d01263a1c1708531109212b452940938eea1dcc5e58770810b005c017842b010a024c00781d702a6044c70d4093805e005c2158086811b28cc5be4085805e005c2158085010f021c0328386810f054c0338386810b00bc20d8d9906d6005c0068d69084610ac1df801503ae0e5c0a98745024a033c6c881ec802f00bc21583bf0072005c6488259010a021c2598a52810f00bc20d8d9909ae0de400a80050a76021c75987fa810f02a4017841b1b32135c1bc83bf007217642b784b309e502160068b25010a068c00a80050a762d0a042c00d005e0054592841b002e324412c8d9906d610ac1df8039010e02145be8443014e02cc39d8d0105260cdc64681a90486024c67880cf0119024e6888772811b001429d8a5313e202c43f64087805e003459280171922096421583bf0072005400280870956294a043c00f0f761dca042c77b10ba021c7428838802f00bc20d8d99077e00342988c2b002e00e46ac8c1d086203d200bc02f083614c46cc836b077e003404680b5002e0acc0c38b7c802f00bc298841b1b32005c042408d9b3200ac4f580859ab2059473c4077891206fa017c00d047600bc29b825716c100be73b800d03661184017809300a900be0068e770a6e06cc06a80390476118422f855d011a329c6af8d7700ee04247768cfd04b200ba03bce77001a06cc11d80d500721184653855d011a357c6bb8d911c3200542a68afb18d6339c0178c6f034100be51b8c14801b157403b802f001a01940798128801b01dc0068e770156299c0428d99002a00bc63583f708321fd46738569017a299c24e800500f6030205ec00d010a366403b85371cee02ac3fa80bd002a00bc635841904ae134c4a1834b097e3774224849a815700bc0428d990832101c0068e7700ee134423080ab071e3b9404f40ab810a01dc0178d990832157406b80150246035401c800d011a292c73b846118d6101c29b849d000a14ec1cb825901f202fc52080ab0ead02162aa8084818304840be4085810a0034017836b0aba10cc2a4854d19ca03041c8809e81830034042855d086600bc73b8d5900ee03043fa8a67161212fc2878cb703210306006855d005e0dac0468b7c810b0034017836b00ee1574210842715f6382404684e2805f021400680771cee024c3fa80bd005e366205ec55d0271024e2ae808d01aa3032042c00d00aa01dc025800d1cee11840db8015038901564f082f70071003602a841b1b320dac049807700aa10ac211855d025201ec1df841b010a36641b5803901b60034298880b017a0e5c06080d0817b02f402a40db855a02f626980f7070d01ee1368b50801b015420d80771922095c1df80850072079c05e8e4f0956389407c8c9104b210ac1df8039028a) (ReplayFast.packedGroup 6 0xbe25d8004805309b40b4815d01fe01f410540258cce003a00dc00b0785006664880048017002c002401793ea291a00ac1ad03aa036a000c04b0001004609d8010802700e461b4011827e0504613400d828e3bba004c02302660412002c0b300c63b4404f8063000a00240068011005a004c04d803b00f2008c29e8ebc8027002400883c5013a03e405f818514b1004603180ed03a20062006c063001a0134009809d0021004e002803b0a7a2cc400d869101ce068c0d585df006a01e2004c1d30a7600141f7855b00c6004c014838b086a101c0048169002a0d0c00b80d2802b0034026865300f2170c01d400981f20274009802903a614ec0318015005e0094011800900f100be0e9853b0d8500562ad800507de0e2c21a83f703a6029c01b80ab179200ec049816f002a295a014c05700c5004e2ad800502d6004c1e3802902d200bc00283ef0ab62b1c2ab825b0146017c26b852c805f00a42ad800502d20f1c2038c630de223dc13180b117bd00a61e3800507de027407c802918c62a9c0a0813b027e2a7455580c9152900a62ad89fb0301004e0b58063002602740148e690c522e6c0e9402983a60094651803a802700142ad804d0025005620583191d0a39a41e886250c5e0bec1a886370b3e16c42ee834307a6044400680af1832050c30e85a30afa045c2658136802705ac1c58169004601e434a85eb0baa004c00681ab198a00ea009c4cf02ce2e2a008cb3100750016017853d0ca618a40028011011e323c0454011803200bc29e86530896001466281a3011e004c3488293011a273c0068ab50446033c21c8072800b0014008801515f2027a00ac02f0a7a0044329844b198a068c002837f002619e4330861700323b2c17f82930536391c06f800c800b00bc009853d0d22194c314844b000a008c66281a3003a087c647800d05260102002c02f0a7a004429f85f3000a00543938024802b001401782450a7a004429f85f30d22177c329844b0cf2185c0148d3503b601140bb816d192a331400a8c59160e03c407486ab0346062c11380c10b4a16a42d38211032e171c02d806d03be0c046ce4045805e14f466f4029805e14f434885df04cd0016008802f0a7a19ec32681f50052004401782450a7a1a442ef86790c2e325407380050226099a002c53d000a0bec6ce806d1272054a009c0190026003405a80f2802700bc008840b0172006402280130a7a008c37280250092018403c40498a7a194c2258cc503ce0512009c53d0d22177c32986290cf2185c0278013164e1b345dc83b50cb20ca46478dfd02c602941fb80f105f60bf4200839f0c86046c2be811304d601c2022c53d010a04943a04041956a00640bd80ce80230114008801900920034020802e8093156c01780d70092030c598404983a600bc00c8049019e110c268853d0cf22c0c30b846b189e0a4c06e8eca8093074c17f802f1c8e19843344011805e011400d81a300221274024800d09a23ad405e4049818a00ba008c02f003614f404880450032273c0d186690ade01fc29e800d09a208dc0088d89189e03ba022c02f008a014c5984045803237dc017c0970092011411981a5005e033c253806f094e01dc2e6406f8a7614040e9824b0106064c2ec402f8166052402280b30a7e17746e38505046619e40d2815503ee198433d863f0032110c017831d06fe131c04184d700ea074a017c0b3008a06941198101052601140d2823300de19e429f80d1031200bc0aa85f301ce1274049802903ee1a54232806d02d6152c0ae41018166006433d867918a218642b784c50645025e00c85390092024c0a680830cf619e4316856f139e08dc080800d0022129c26880cf00761a7c33e8096829b14e40e982ff0d2219e4324856f1c8e033c2ad89cf046e003400884d1189e035c0d1802f193a00ea083c4d10a22041c1508dc281df136406740758ab6155c0538e5c807b294452a8a57007a09ec03a40c789a6016406340df956a033a061c08f01de1ca203bc4d9003100a607b853b0a7e17cc0148cc9004500a607b853b00ee1a4431b802918e2006203bc0f70a7615241f9854d0092021406f83f30092030c00d404f8026348a014c3f101ee14ec2a4854d0052013c1fc809101be020a027c0f70a7615242a6809701be0072014c53b0a7e177434885df00520fe4048815f009e01dc0f48c58805300745838028811b02346fb8048802f329c00b414b80ca20020a4c9cf001905160d2807881e703cc6a1414385a20e0a01cc2d50071050616b8038827f0b6c01c413b85be00e209ac2d90071015e02b8038825b0b7401c4125896600e2091c3cd07e904861e683ac823f0f3464b400587c6001208dc3e70009043e1ec800482130f5c00241078756001207bc3ed000901d61a8807480d712e408d406980d601a207ac55902750326140813e80d301a406440f3895600e2039c073011500ce29d864b0066047c73f40eb8cfe294c08781d5145503960dd814e81b7073c52e40d5957e020a01bc4d3034d003601b800c81a300dc0a64053806e014a067c0370fcd030e01b83e0818300dc4f140bf806e1a1a05ec037115902e601b8472816b00dc0e040b3806e2932058c03709c102ae01b8c56814f00dc6a740a3806e1c7a04fc0371251025e01b88a4812700dc4414091806e23aa047c0371225))) (q (ReplayFast.packedGroup 6 0x4ac01b805f16ae0e340e48eef1ad60794002821119ee3564027806b00a900160008003008a08ec01a812b16c1000e5ab800b006a000401d8037001a000c0088d59072604bc5b04003800200ec01b806314c1000600c8cdb0002001c001819f001608ec67b8053012d000e00c8cdb0006000400a800b07860bbc1498009000a2d5c72b80351262021a00ac01900160f2c0cf40058032336c00182930002002400c829304ae00144fc854d07e634346858c808013002c0c280f90029001e00c8003001600041498cdb000e00241e580350cfe005c3ef8b550e7d005e00c80091a1a002c1e5823b19b6000c0008007006e05a413680f71a163bbc0ae4015802a393c2568b54802b010452d81d51491002600c8cdb0002067a003c019033e002c11d83cb0482014c2688a2d006a06bc0f2867f00661e8c26c8170800b0064005803704ae09644fc823b079600a433f80eb00dd000600c80010006012c66d800b006e0f0c17782e5000e14441428005005e134c53381b70242033402c81290055001600c80010006002c1e1800700120a140d1829319b629bc0838005001e33142ec85db0ade18b43268b45005a008c02b87b68027002c1e58d0d02a5001600c80030016001c000829319b60a145378009020e01b40d18004801300640018c0919b6002c033802100ca025412d8e0b00d23b846738183002e040a003c019009604340db845b04a603f2000c1a300060a4c0008d911c320e7c28a8c09033a339c003800f182a14f466285db0c5a0ebc62c8022800f006466d823b0daa002c502813d02d603b4011864b0a02175a001c01919b600dc00d803900060024653801305f2298401a80190366133c0058cdb0476001c6c88cd70a92152c044811303461b54028803f0049004e70c81b30086007a004c01919b6000c11d803513f1001e0c280f90025000e005801d002a068c0048019003600e466d80030e92144c2218061003d000e00c80150036007407c800b030a079c01c8cdb006e1fd40238d0d040a082417c80ff000e016c0918031007a000a023c019034603e400581850072336c5828e4f022a12b422840158032007466d8e750029010600587df0e9e1cfa018c7e1018a393a00ac0f90016061401a867f002a1cfc06287e0803b00640f380390016006c66d803702d209b417c80491cea00d44fc8d0d079601040ae80ff02b2039c5ab8bb703fa044c530846f003200e40938cdb006a27e412080a11a1a011c01880710af617142bf85bd00160f2c33f80d50c761554346801d0232062c0c68dc903aa2ef200ec02502ea007401188810d85010600583cb04da152407b8ae700820e340f240418032002c67b8d0d1ace054c1298c810082038c0dc80608093006401c801b19b60be40058e1d00920f2c686820900f6010c07b812b14ce023a024c019034600e400d8cdb05f209b401b800b009231840958e010226006466d8035009a1b52028c00b027a06f2026c00b004a04f401fc0ed007d0126005826d1c3a152407b80430fea299c09080e48087091c34f80608073006466d80371ab200e407c8043006a27e466b812b01b231840dd81511611010e00c838d1ab2336c332819e807f008c585864a807300646ac801b04ae00e2009c013164a042c5824039803232ec66d800b13f21bec0d18039007e002600480850e4a04c201fc01919b627e465d800b1dc2006408681a304a6096407e8a05001e199c0898153008601740db40398daa002c2888051140a003c66286670baa044c2f580391dc2054c1c280bb073223fc046403999921fea01ac257003100b601c802c8027079c0098035046203e411d8963015900d60098023034a00fc00e40138ff608c462c85390f91004600c805519b60044009402f805e2efa00fc01900aa336c17c4019806e002c00c8077005e00d4024804d001e007c0498245010201d40b480fb00fe1a8403e404d809a012400c8077006a020c0488e87011635aa041c01900ee00d401781c2809b01240058dfa8093012404c8093009a002c29e8083046e05d44c98c5f12d90266049804d0016194c66f844b02ea04f408e4093809a1b44007404d803201dc01a802f003a008c026879f0f2a2c3c3d0404d804600740268e8510e9013603b8023003a006401a802f1d0a03b443e867710fd012600c8077006a013400582f505e60d140248093012f359c0274093803201dc01a804d05ea0bcc1a28093031e00bc063823b036639e2049c049003201dc01a8511051e022c090810f009d00ae02c83490056012402740918032121405b4077801601da047c11f02a502361b580408117009c0e38160803f08ec00f4085803a1f3c397882280ff03e40c2807e80eb009c0e38d0d00e901f60c2876500f901fe39f8ac080fb05c452740798a92152c511406f80de1cfa00fc1b3003e30545b540778786013203ace79148a00bc533407381c6038407e402b8056009c0908109021e0d22037c9c9001d01b609e8083167200b2019c09902963572009c033025a004a019cc2d026a308a006c9c108ae0032002c033000901ae09c800480c701ac002406181ea001202fcdf30009016e360800480af1aec002405381960012027cb7d0009013629b8004809338ac00240459d8e0012020cd99000900ee73b800480730efc00240378ab2001201ac4b90009) (q (ReplayFast.packedGroup 2 0x45b04007800e002c1e580350002002409e80ed0046212c3254009800e002c1e58003006a000454281cd14ed001e0018001146e096400c40058032000c000800b030a096451b800f048a001c0d180050495001e01a800116c2089c0078007000a02a2003c79d0ff50016007853d18f1000e0008003008a) (ReplayFast.packedGroup 1 0xe002c0028003000200ec01b823b079634340098079005209b407b811f004e01cc22c8bb0800f001c0078b03006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21662 : (runProg 6 (evenMask 217) (s21662,get4 s21662 0) p21662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4985 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z6944,Z1108,Z1108⟩,⟨(R Z2427 u63 63),(R Z7741 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3644⟩,⟨⟨Z292,(R (R (R Z5517 u93 93) u96 96) u117 117),Z292,Z292⟩,⟨(R u65 Z1689 65),(R Z7118 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2640,Z3859⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z5676 u107 107) u117 117),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1883,Z7285,Z1883,Z1883⟩,(R u57 Z2944 57),(R Z4391 u93 93)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z6410 u28 28),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u56 Z2047 56),Z7544,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3376,(R (R Z4815 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5019 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z6995 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2489,(R Z7766 u28 28),Z2489,Z2489⟩,Z3692⟩,⟨⟨Z334,(R (R Z5552 u93 93) u107 107),Z334,Z334⟩,⟨Z1741,Z7156,Z1741,Z1741⟩,(R u20 Z2670 20),Z3947⟩,⟨⟨(R Z647 u79 79),Z5741,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1937,(R (R Z7358 u28 28) u44 44),Z1937,Z1937⟩,(R u57 Z3032 57),(R Z4478 u107 107)⟩,⟨⟨Z859,(R Z6550 u28 28),Z859,Z859⟩,⟨(R u57 Z2086 57),(R Z7590 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441,(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5237 u96 96) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),Z7060,(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1233 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2530,Z7846,Z2530,Z2530⟩,Z3750⟩,⟨⟨(R u71 Z370 71),(R (R Z5598 u96 96) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1790 u3 3),Z7210,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z684,(R Z5791 u107 107),Z684,Z684⟩,⟨Z1969,Z7442,Z1969,Z1969⟩,(R u126 Z3201 126),(R Z4635 u117 117)⟩,⟨⟨(R u20 Z924 20),Z6887,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z2289 u106 106) u107 107),Z7625,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3505,(R (R Z4860 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7084,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,Z2602,Z3784⟩,⟨⟨(R u65 Z430 65),(R Z5625 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1839 u44 44),Z7245,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u127 Z2868 127),(R Z4088 u107 107)⟩,⟨⟨(R u7 Z710 7),Z6098,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1996 7),(R Z7497 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319,(R Z4743 u76 76)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6906,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2344 u125 125),(R Z7695 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3591,(R (R Z4885 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4992 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1115,(R Z6961 u28 28),Z1115,Z1115⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z7746 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3651⟩,⟨⟨Z296,(R Z5524 u93 93),Z296,Z296⟩,⟨(R u65 Z1698 65),(R Z7129 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3863⟩,⟨⟨Z547,Z5688,Z547,Z547⟩,⟨Z1898,(R Z7297 u28 28),Z1898,Z1898⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z811,Z6430,Z811,Z811⟩,⟨Z2061,Z7559,Z2061,Z2061⟩,Z3385,(R (R Z4819 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5032 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1183 20),Z7034,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2497,Z7806,Z2497,Z2497⟩,Z3710⟩,⟨⟨(R u7 Z338 7),(R (R Z5562 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1754,Z7165,Z1754,Z1754⟩,(R u56 Z2677 56),(R Z3983 u76 76)⟩,⟨⟨Z653,(R (R Z5759 u106 106) u107 107),Z653,Z653⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7407 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4499 u117 117)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6562 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u121 Z2126 121),(R Z7594 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447,(R (R Z4839 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5241 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7068,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 Z2548 121),Z3757⟩,⟨⟨(R u1 Z392 1),(R (R Z5609 u96 96) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1814,(R Z7217 u28 28),Z1814,Z1814⟩,(R Z2741 u54 54),(R Z4022 u76 76)⟩,⟨⟨Z690,(R Z5805 u107 107),Z690,Z690⟩,⟨Z1974,Z7466,Z1974,Z1974⟩,(R u126 Z3207 126),(R Z4658 u117 117)⟩,⟨⟨(R u20 Z971 20),(R Z6891 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7632,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3527,(R (R (R Z4864 u76 76) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5288 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z7091 u44 44),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2610,Z3805⟩,⟨⟨(R u26 Z450 26),(R (R Z5634 u96 96) u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1849,(R Z7255 u28 28),Z1849,Z1849⟩,(R u56 Z2888 56),(R Z4215 u106 106)⟩,⟨⟨(R u7 Z723 7),Z6307,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2012 71),(R Z7508 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3326,(R Z4749 u76 76)⟩,⟨⟨Z1077,Z6915,Z1077,Z1077⟩,⟨(R u126 Z2377 126),Z7709,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613,(R (R Z4899 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5002 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1123,Z6976,Z1123,Z1123⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7752 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3665⟩,⟨⟨(R u7 Z314 7),(R (R Z5538 u93 93) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1704 65),Z7146,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,Z3873⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5713 u106 106) u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1920 u117 117),Z7305,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2961 121),(R Z4427 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z6494 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2074,Z7576,Z2074,Z2074⟩,Z3413,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5045,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 Z1193 20),(R Z7043 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2501,Z7815,Z2501,Z2501⟩,Z3716⟩,⟨⟨(R u7 Z342 7),(R (R Z5582 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1761,Z7181,Z1761,Z1761⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5770 u106 106) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1957,Z7415,Z1957,Z1957⟩,Z3117,(R (R Z4555 u106 106) u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6650,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7608 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3458,(R Z4844 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5250,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7074,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R (R Z2582 u54 54) u58 58),Z3764⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5613 u96 96) u106 106) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1818,Z7224,Z1818,Z1818⟩,(R u126 Z2816 126),(R Z4042 u76 76)⟩,⟨⟨Z696,Z5818,Z696,Z696⟩,⟨(R u7 Z1981 7),(R Z7479 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u95 Z3246 95) 127),(R Z4715 u117 117)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z6896,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z2316 u46 46),(R (R Z7648 u28 28) u44 44),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3534,(R (R Z4871 u76 76) u107 107)⟩⟩,⟨⟨⟨Z268,(R Z5308 u117 117),Z268,Z268⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z7097 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,Z2619,Z3827⟩,⟨⟨(R u26 Z460 26),(R Z5659 u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1856,Z7270,Z1856,Z1856⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4239 u117 117)⟩,⟨⟨Z771,Z6343,Z771,Z771⟩,⟨(R u71 Z2019 71),Z7516,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351,(R Z4773 u76 76)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6925,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u126 Z2390 126),Z7716,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3618,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5013 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z6985,Z1127,Z1127⟩,⟨Z2482,(R Z7757 u28 28),Z2482,Z2482⟩,Z3677⟩,⟨⟨(R u71 Z322 71),(R (R Z5544 u93 93) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1726,Z7150,Z1726,Z1726⟩,(R Z2664 u123 123),Z3877⟩,⟨⟨Z621,Z5725,Z621,Z621⟩,⟨Z1924,(R Z7333 u28 28),Z1924,Z1924⟩,(R u126 (R u121 Z2992 121) 126),(R Z4442 u96 96)⟩,⟨⟨(R u65 Z851 65),Z6514,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2080 u120 120),Z7585,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3425,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5229 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z7051,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2507,(R Z7828 u44 44),Z2507,Z2507⟩,Z3735⟩,⟨⟨(R u71 Z363 71),(R Z5591 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1773,(R Z7198 u44 44),Z1773,Z1773⟩,Z2700,(R Z4006 u76 76)⟩,⟨⟨Z679,(R Z5781 u106 106),Z679,Z679⟩,⟨Z1963,Z7421,Z1963,Z1963⟩,(R u62 (R u57 Z3129 57) 62),(R Z4594 u107 107)⟩,⟨⟨(R Z915 u90 90),Z6710,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2210 u44 44),(R Z7614 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3472,(R Z4851 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z5271 u106 106),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z7078 u44 44),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,Z2590,Z3778⟩,⟨⟨(R u65 Z422 65),(R (R Z5619 u96 96) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1828 4),Z7240,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u56 Z2826 56),(R Z4072 u96 96)⟩,⟨⟨Z702,Z5855,Z702,Z702⟩,⟨(R u7 Z1990 7),Z7490,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4739 u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z6900,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2332,(R Z7689 u28 28),Z2332,Z2332⟩,Z3568,(R Z4878 u76 76)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5512 u93 93) u96 96) u107 107),Z288,Z288⟩,⟨(R u1 Z1663 1),Z7104,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632,Z3833⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5667 u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1867 u68 68),Z7278,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u57 Z2940 57),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨Z779,Z6382,Z779,Z779⟩,⟨Z2030,(R Z7524 u28 28),Z2030,Z2030⟩,Z3359,(R Z4777 u76 76)⟩,⟨⟨Z1103,(R Z6936 u28 28),Z1103,Z1103⟩,⟨Z2402,(R Z7727 u44 44),Z2402,Z2402⟩,Z3633,(R Z4979 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4986 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,Z6946,Z1109,Z1109⟩,⟨Z2429,(R Z7742 u28 28),Z2429,Z2429⟩,Z3645⟩,⟨⟨Z293,(R (R Z5519 u93 93) u96 96),Z293,Z293⟩,⟨(R u65 Z1692 65),Z7121,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2642,Z3860⟩,⟨⟨(R Z515 u3 3),(R Z5678 u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1893,(R Z7287 u44 44),Z1893,Z1893⟩,(R u57 Z2945 57),(R Z4394 u93 93)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z6411 u28 28),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z2052,(R Z7548 u44 44),Z2052,Z2052⟩,Z3380,(R (R (R Z4816 u76 76) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5022 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z6996 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2491,Z7798,Z2491,Z2491⟩,Z3696⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z5554 u93 93) u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1744,Z7158,Z1744,Z1744⟩,(R u56 Z2671 56),(R Z3974 u76 76)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5745,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7379 u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3071,Z4486⟩,⟨⟨Z864,(R Z6551 u28 28),Z864,Z864⟩,⟨(R u57 Z2089 57),(R Z7591 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,(R (R (R Z4834 u76 76) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5238 u96 96) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z7061,Z1235,Z1235⟩,(R u121 Z2535 121),Z3752⟩,⟨⟨(R Z386 u68 68),(R (R Z5599 u96 96) u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1791 u3 3),(R Z7211 u44 44),(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z686,(R Z5794 u107 107),Z686,Z686⟩,⟨Z1971,(R Z7446 u28 28),Z1971,Z1971⟩,(R u126 Z3203 126),Z4650⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z6888,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z7627 u44 44),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3512,(R (R Z4861 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5285,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z7085 u28 28),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,Z2605,Z3786⟩,⟨⟨(R u65 Z431 65),(R Z5630 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1845,(R Z7249 u28 28),Z1845,Z1845⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),Z4091⟩,⟨⟨(R u7 Z714 7),Z6127,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1997 7),Z7498,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321,(R Z4745 u76 76)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6909,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2345 u125 125),Z7705,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3593,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4994,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,Z6964,Z1118,Z1118⟩,⟨Z2454,(R Z7749 u28 28),Z2454,Z2454⟩,Z3656⟩,⟨⟨Z298,(R Z5527 u93 93),Z298,Z298⟩,⟨(R u65 Z1700 65),(R Z7130 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,Z3864⟩,⟨⟨(R u4 Z548 4),Z5691,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1899,Z7299,Z1899,Z1899⟩,(R u121 Z2951 121),(R Z4415 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z6435 u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2067,Z7564,Z2067,Z2067⟩,Z3386,(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5036,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z1187 20),Z7039,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2498,(R Z7808 u44 44),Z2498,Z2498⟩,Z3712⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z5564 u93 93),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1757,(R Z7168 u44 44),Z1757,Z1757⟩,(R u56 Z2678 56),(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z654,(R Z5762 u106 106),Z654,Z654⟩,⟨Z1951,Z7409,Z1951,Z1951⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4531⟩,⟨⟨(R u26 Z882 26),Z6626,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 Z2128 121),(R Z7595 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3449,(R Z4841 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5245 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z7069,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2556 u117 117),Z3759⟩,⟨⟨(R u1 Z395 1),(R (R Z5610 u96 96) u106 106),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1815 u107 107),Z7219,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2743 u54 54),(R Z4026 u76 76)⟩,⟨⟨Z692,(R (R Z5807 u107 107) u117 117),Z692,Z692⟩,⟨Z1975,Z7469,Z1975,Z1975⟩,(R u126 Z3208 126),(R Z4659 u117 117)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z6893,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7636,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3530,(R (R Z4866 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5290,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1472 u30 30),Z7092,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2611,Z3806⟩,⟨⟨(R u26 Z452 26),(R Z5636 u96 96),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1850,Z7265,Z1850,Z1850⟩,(R u56 Z2897 56),Z4223⟩,⟨⟨Z758,(R Z6310 u28 28),Z758,Z758⟩,⟨(R u71 Z2013 71),(R Z7512 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3328,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z1079,Z6920,Z1079,Z1079⟩,⟨(R u126 Z2382 126),Z7710,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3615,(R Z4924 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5003 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R Z6978 u44 44),Z1124,Z1124⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7753 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3670⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5540 u93 93),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1712,Z7147,Z1712,Z1712⟩,(R Z2660 u123 123),Z3874⟩,⟨⟨Z599,(R Z5715 u106 106),Z599,Z599⟩,⟨(R Z1921 u117 117),Z7320,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2962 121),(R (R Z4430 u96 96) u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z6495 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2077 u120 120),(R Z7578 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3415,(R (R Z4826 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5052 u117 117),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z7046,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2503,Z7821,Z2503,Z2503⟩,Z3719⟩,⟨⟨(R u7 Z343 7),(R Z5587 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1762 u106 106),Z7189,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u56 (R u20 Z2685 20) 56),(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5772 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1960,Z7416,Z1960,Z1960⟩,(R Z3118 u123 123),(R Z4559 u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6675 u44 44),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7609,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3469,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5253,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 (R u91 Z1368 91) 95),Z7075,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,(R Z2584 u58 58),Z3773⟩,⟨⟨(R u65 Z415 65),(R (R Z5615 u96 96) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1819,Z7227,Z1819,Z1819⟩,(R u126 Z2818 126),(R Z4067 u93 93)⟩,⟨⟨Z699,(R Z5824 u117 117),Z699,Z699⟩,⟨(R u7 Z1984 7),Z7481,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u95 Z3247 95) 127),(R Z4734 u76 76)⟩,⟨⟨(R u20 Z983 20),(R Z6897 u44 44),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2318 u46 46),(R Z7650 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3563,(R (R Z4874 u76 76) u107 107)⟩⟩,⟨⟨⟨Z269,(R (R Z5509 u93 93) u96 96),Z269,Z269⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z7100,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,Z2620,Z3828⟩,⟨⟨Z462,Z5661,Z462,Z462⟩,⟨Z1858,(R Z7274 u44 44),Z1858,Z1858⟩,(R (R u56 Z2903 56) u64 64),Z4248⟩,⟨⟨Z774,Z6350,Z774,Z774⟩,⟨(R u71 Z2021 71),(R Z7518 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z6928 u44 44),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u126 Z2394 126),Z7717,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3619,(R (R Z4969 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5015 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z6988 u44 44),Z1128,Z1128⟩,⟨Z2485,(R Z7760 u28 28),Z2485,Z2485⟩,Z3689⟩,⟨⟨(R u71 Z326 71),(R (R Z5545 u93 93) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1729,Z7153,Z1729,Z1729⟩,(R Z2665 u123 123),Z3878⟩,⟨⟨Z623,Z5726,Z623,Z623⟩,⟨Z1925,Z7337,Z1925,Z1925⟩,(R u126 (R u121 Z2996 121) 126),(R Z4447 u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z6518 u44 44),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2081 u120 120),Z7586,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3427,(R (R Z4830 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5231 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),Z7054,(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2509 57),Z7840,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨(R u71 Z364 71),(R Z5593 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1779,Z7200,Z1779,Z1779⟩,Z2706,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z680,(R (R Z5784 u106 106) u117 117),Z680,Z680⟩,⟨Z1965,Z7436,Z1965,Z1965⟩,(R u62 (R u57 Z3130 57) 62),(R Z4598 u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6884,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2212 u44 44),Z7616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3475,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5275 u106 106),Z194,Z194⟩,⟨(R u91 Z1375 91),Z7080,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2596,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z5620 u96 96) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1831 4),Z7241,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u56 Z2831 56),(R Z4082 u106 106)⟩,⟨⟨Z703,Z6030,Z703,Z703⟩,⟨(R u7 Z1992 7),(R Z7491 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u126 Z3293 126) 127),(R Z4740 u76 76)⟩,⟨⟨Z1023,Z6903,Z1023,Z1023⟩,⟨Z2336,(R Z7690 u28 28),Z2336,Z2336⟩,Z3569,(R Z4881 u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z5513 u93 93) u96 96),Z289,Z289⟩,⟨(R u1 Z1666 1),Z7105,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2634,Z3840⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5670 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1871,(R Z7279 u44 44),Z1871,Z1871⟩,(R u57 Z2941 57),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨Z780,Z6394,Z780,Z780⟩,⟨(R u56 Z2038 56),(R Z7526 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3372,(R Z4778 u76 76)⟩,⟨⟨Z1105,Z6938,Z1105,Z1105⟩,⟨Z2408,(R Z7728 u44 44),Z2408,Z2408⟩,Z3635,(R (R Z4981 u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4987 u96 96) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1113,(R Z6955 u44 44),Z1113,Z1113⟩,⟨(R u127 Z2430 127),(R Z7743 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3647⟩,⟨⟨Z294,(R Z5521 u93 93),Z294,Z294⟩,⟨(R u65 Z1694 65),(R Z7124 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2643,Z3861⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z5682,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1894,(R Z7288 u44 44),Z1894,Z1894⟩,(R u57 Z2946 57),(R Z4399 u93 93)⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z6418,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z2057,Z7550,Z2057,Z2057⟩,Z3382,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5024 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),(R Z6999 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2493,(R Z7799 u44 44),Z2493,Z2493⟩,Z3707⟩,⟨⟨(R u7 Z336 7),(R (R Z5557 u93 93) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1750,(R Z7159 u44 44),Z1750,Z1750⟩,(R u56 Z2672 56),(R Z3975 u76 76)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5748 u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7398,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4490⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z6554 u28 28) u44 44),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u57 Z2095 57),(R Z7592 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445,(R (R Z4836 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5239 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z7064 u44 44),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u121 Z2541 121),Z3753⟩,⟨⟨Z387,(R Z5606 u96 96),Z387,Z387⟩,⟨Z1797,Z7213,Z1797,Z1797⟩,Z2735,(R Z4018 u76 76)⟩,⟨⟨Z687,(R Z5797 u107 107),Z687,Z687⟩,⟨Z1972,(R Z7451 u28 28),Z1972,Z1972⟩,(R u126 Z3204 126),Z4651⟩,⟨⟨(R u91 Z958 91),Z6889,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z7628 u44 44),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3517,(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5286,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1469 u30 30) u31 31),Z7088,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2607,Z3787⟩,⟨⟨Z436,(R Z5632 u96 96),Z436,Z436⟩,⟨Z1846,(R Z7250 u28 28),Z1846,Z1846⟩,(R u56 Z2884 56),Z4206⟩,⟨⟨(R u7 Z716 7),(R Z6130 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2007 71),Z7499,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323,(R Z4746 u76 76)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6911,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2346 u125 125),Z7706,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3594,(R Z4892 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4997,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,Z6969,Z1119,Z1119⟩,⟨Z2463,(R (R Z7750 u28 28) u44 44),Z2463,Z2463⟩,Z3661⟩,⟨⟨(R u7 Z304 7),(R (R Z5528 u93 93) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1701 65),(R Z7132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,Z3866⟩,⟨⟨(R u4 Z551 4),Z5696,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1902,Z7300,Z1902,Z1902⟩,(R u121 Z2952 121),(R Z4416 u93 93)⟩,⟨⟨(R u1 Z823 1),Z6442,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2069,Z7566,Z2069,Z2069⟩,Z3388,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5037,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z7040,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2499,Z7810,Z2499,Z2499⟩,Z3713⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5568 u93 93) u117 117),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1759 u106 106),(R Z7169 u44 44),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u56 (R u20 Z2679 20) 56),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z657,(R (R Z5764 u106 106) u117 117),Z657,Z657⟩,⟨Z1954,Z7412,Z1954,Z1954⟩,Z3114,(R Z4539 u117 117)⟩,⟨⟨Z897,Z6634,Z897,Z897⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7596 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3451,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z5247,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z7071,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2560,Z3762⟩,⟨⟨(R u1 Z396 1),(R (R Z5611 u96 96) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1816 u107 107),Z7222,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2744 u54 54),(R Z4030 u76 76)⟩,⟨⟨Z693,(R Z5809 u107 107),Z693,Z693⟩,⟨Z1976,(R Z7470 u44 44),Z1976,Z1976⟩,(R u126 Z3209 126),Z4666⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z6894,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z2295,(R Z7639 u44 44),Z2295,Z2295⟩,Z3531,(R (R Z4868 u76 76) u107 107)⟩⟩,⟨⟨⟨Z247,Z5296,Z247,Z247⟩,⟨(R u126 Z1546 126),Z7093,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2612,Z3823⟩,⟨⟨(R u26 Z456 26),(R (R Z5648 u96 96) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1852,Z7266,Z1852,Z1852⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),Z4227⟩,⟨⟨Z768,(R Z6311 u28 28),Z768,Z768⟩,⟨(R u71 Z2016 71),Z7514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3333,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨Z1082,(R Z6922 u28 28),Z1082,Z1082⟩,⟨(R u126 Z2384 126),Z7713,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3616,(R Z4927 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5008 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R Z6982 u28 28),Z1125,Z1125⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7754 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3674⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5542 u93 93) u106 106) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1723,(R Z7148 u44 44),Z1723,Z1723⟩,(R Z2661 u123 123),Z3875⟩,⟨⟨Z609,(R Z5720 u107 107),Z609,Z609⟩,⟨(R Z1922 u117 117),(R Z7322 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2963 121),(R (R Z4431 u96 96) u106 106)⟩,⟨⟨(R u65 Z847 65),Z6502,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2078,Z7581,Z2078,Z2078⟩,Z3422,(R (R Z4827 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5225 u93 93) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u56 Z1197 56),Z7048,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2504,(R Z7823 u44 44),Z2504,Z2504⟩,Z3722⟩,⟨⟨(R u7 Z344 7),(R (R Z5588 u96 96) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1763 u106 106),Z7191,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2694,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5775 u106 106) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1961,Z7418,Z1961,Z1961⟩,(R Z3119 u123 123),(R Z4562 u106 106)⟩,⟨⟨(R Z913 u84 84),Z6682,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7610,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3470,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z5256,(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R u91 Z1369 91),Z7076,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R (R Z2586 u54 54) u58 58),Z3775⟩,⟨⟨(R u65 Z418 65),(R (R Z5617 u96 96) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1822 4),(R Z7234 u44 44),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z2821 u117 117) u120 120),(R Z4068 u93 93)⟩,⟨⟨Z700,(R Z5833 u117 117),Z700,Z700⟩,⟨(R u7 Z1986 7),(R Z7483 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u95 Z3257 95) 127),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z6898,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z2320 u46 46),(R Z7674 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3564,(R Z4876 u76 76)⟩⟩,⟨⟨⟨Z270,(R (R Z5510 u93 93) u96 96),Z270,Z270⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7102,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2623,Z3829⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5664 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1861,Z7275,Z1861,Z1861⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z4370 u93 93) u96 96)⟩,⟨⟨Z777,Z6358,Z777,Z777⟩,⟨(R u71 Z2022 71),Z7520,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6930,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2396 u106 106),Z7721,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3620,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5016 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z6993 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2487,(R Z7761 u28 28),Z2487,Z2487⟩,Z3690⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1734,(R Z7154 u44 44),Z1734,Z1734⟩,Z2666,Z3879⟩,⟨⟨Z632,Z5736,Z632,Z632⟩,⟨Z1928,(R Z7339 u44 44),Z1928,Z1928⟩,(R u57 Z3020 57),(R (R Z4455 u96 96) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z6519 u44 44),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2082 u120 120),Z7587,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3430,(R (R Z4831 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5233 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z7055,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2512 57),(R Z7843 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩,⟨⟨(R u71 Z368 71),(R (R Z5594 u96 96) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1787 u3 3),Z7203,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z681,(R Z5789 u107 107),Z681,Z681⟩,⟨Z1966,Z7437,Z1966,Z1966⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z917,Z6885,Z917,Z917⟩,⟨(R Z2213 u44 44),Z7621,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5279 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z7082,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,Z2598,Z3782⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5621 u96 96) u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1834 4),Z7243,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u56 Z2832 56),(R Z4083 u106 106)⟩,⟨⟨Z704,Z6050,Z704,Z704⟩,⟨(R u7 Z1993 7),Z7494,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3302 126),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨Z1032,Z6904,Z1032,Z1032⟩,⟨Z2339,(R Z7692 u28 28),Z2339,Z2339⟩,Z3570,(R Z4883 u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z5515 u93 93) u96 96),Z290,Z290⟩,⟨(R u1 Z1669 1),Z7107,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2635,Z3854⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5674 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1874,Z7281,Z1874,Z1874⟩,(R u57 Z2942 57),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨Z783,Z6398,Z783,Z783⟩,⟨(R u56 Z2042 56),(R (R Z7527 u28 28) u44 44),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3373,(R Z4782 u76 76)⟩,⟨⟨Z1106,Z6939,Z1106,Z1106⟩,⟨(R Z2422 u63 63),Z7730,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3641,(R (R Z4982 u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4989 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z6957,Z1114,Z1114⟩,⟨(R u127 Z2435 127),(R (R Z7744 u28 28) u44 44),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3649⟩,⟨⟨Z295,(R (R Z5523 u93 93) u107 107),Z295,Z295⟩,⟨(R u65 Z1695 65),Z7126,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3862⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5685,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1897,(R Z7289 u44 44),Z1897,Z1897⟩,(R u57 Z2947 57),(R Z4403 u93 93)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z6422,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z2058,(R Z7557 u44 44),Z2058,Z2058⟩,Z3384,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5029,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z7020,Z1182,Z1182⟩,⟨Z2495,Z7801,Z2495,Z2495⟩,Z3708⟩,⟨⟨(R u7 Z337 7),(R Z5560 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1751,(R Z7163 u44 44),Z1751,Z1751⟩,(R u56 (R u20 Z2673 20) 56),(R Z3976 u76 76)⟩,⟨⟨Z652,(R (R Z5756 u106 106) u107 107),Z652,Z652⟩,⟨(R (R Z1949 u46 46) u54 54),Z7404,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4498 u117 117)⟩,⟨⟨(R u20 Z877 20),(R (R Z6555 u28 28) u44 44),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u57 Z2099 57),(R (R Z7593 u28 28) u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3446,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5240 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7066,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5608 u96 96) u106 106) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1813 u107 107),Z7216,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2740 u54 54),(R Z4020 u76 76)⟩,⟨⟨Z689,(R Z5802 u107 107),Z689,Z689⟩,⟨Z1973,Z7461,Z1973,Z1973⟩,(R u126 Z3206 126),Z4654⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6890,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z7630,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3524,(R (R Z4863 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5287,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1470 u30 30) u31 31),Z7090,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2608,Z3801⟩,⟨⟨Z440,(R Z5633 u96 96),Z440,Z440⟩,⟨Z1847,(R Z7251 u28 28),Z1847,Z1847⟩,(R u56 Z2885 56),Z4211⟩,⟨⟨(R u7 Z720 7),(R Z6194 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2010 71),Z7500,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3325,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z1076,Z6912,Z1076,Z1076⟩,⟨(R Z2347 u125 125),(R Z7708 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3596,(R Z4896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z5000,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1121,(R Z6972 u28 28),Z1121,Z1121⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7751 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R u7 Z305 7),(R Z5530 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1703 65),Z7145,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,Z3868⟩,⟨⟨(R u4 Z557 4),(R Z5711 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1919,(R Z7303 u44 44),Z1919,Z1919⟩,(R u121 Z2953 121),(R Z4422 u96 96)⟩,⟨⟨(R u65 Z840 65),Z6450,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2071,(R Z7568 u28 28),Z2071,Z2071⟩,Z3390,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5038 u117 117),Z35,Z35⟩,⟨(R u56 Z1191 56),Z7042,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2500,(R Z7813 u44 44),Z2500,Z2500⟩,Z3715⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z5579 u93 93),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1760 u106 106),Z7170,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u20 Z2682 20),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z663,(R Z5766 u106 106),Z663,Z663⟩,⟨Z1956,(R Z7413 u28 28),Z1956,Z1956⟩,Z3115,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z909,Z6646,Z909,Z909⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7605,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3454,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5249 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7072 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R (R Z2581 u54 54) u58 58),Z3763⟩,⟨⟨(R u1 Z398 1),(R (R Z5612 u96 96) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1817 u107 107),(R Z7223 u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2815 126),(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z695,(R (R Z5812 u107 107) u117 117),Z695,Z695⟩,⟨Z1977,Z7472,Z1977,Z1977⟩,(R u126 (R Z3210 u125 125) 126),(R Z4679 u117 117)⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z6895,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z2310,Z7640,Z2310,Z2310⟩,Z3533,(R (R Z4869 u76 76) u107 107)⟩⟩,⟨⟨⟨Z267,Z5301,Z267,Z267⟩,⟨(R (R (R Z1547 u90 90) u93 93) u96 96),Z7096,(R (R (R Z1547 u90 90) u93 93) u96 96),(R (R (R Z1547 u90 90) u93 93) u96 96)⟩,Z2613,Z3826⟩,⟨⟨(R u26 Z459 26),Z5658,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1855,Z7267,Z1855,Z1855⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),Z4231⟩,⟨⟨Z770,Z6331,Z770,Z770⟩,⟨(R u71 Z2018 71),Z7515,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335,(R Z4772 u76 76)⟩,⟨⟨Z1088,Z6924,Z1088,Z1088⟩,⟨(R u126 Z2388 126),(R Z7714 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3617,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,Z6984,Z1126,Z1126⟩,⟨Z2481,(R (R Z7755 u28 28) u44 44),Z2481,Z2481⟩,Z3675⟩,⟨⟨(R u71 Z319 71),(R (R Z5543 u93 93) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1724,Z7149,Z1724,Z1724⟩,(R Z2663 u123 123),Z3876⟩,⟨⟨Z620,(R Z5723 u107 107),Z620,Z620⟩,⟨(R Z1923 u117 117),Z7332,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R u65 Z849 65),Z6506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2079 u120 120),(R Z7584 u44 44),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3424,(R (R (R Z4828 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5226 u93 93) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z7049 u44 44),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2506,Z7825,Z2506,Z2506⟩,Z3733⟩,⟨⟨(R u71 Z362 71),(R (R Z5589 u96 96) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1764 u106 106),(R Z7192 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2695,(R Z4002 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5777 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1962,(R Z7419 u44 44),Z1962,Z1962⟩,(R Z3120 u123 123),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6698 u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2207,Z7613,Z2207,Z2207⟩,Z3471,(R (R Z4849 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z5266,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u95 (R u91 Z1372 91) 95),Z7077,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,Z2589,Z3776⟩,⟨⟨(R u65 Z421 65),(R (R Z5618 u96 96) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u4 Z1825 4),(R Z7238 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2825,(R Z4071 u96 96)⟩,⟨⟨Z701,Z5845,Z701,Z701⟩,⟨(R u7 Z1987 7),(R Z7484 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z6899,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z2322,Z7676,Z2322,Z2322⟩,Z3566,(R Z4877 u76 76)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5511 u93 93) u96 96) u106 106),Z287,Z287⟩,⟨Z1659,(R Z7103 u44 44),Z1659,Z1659⟩,Z2625,Z3830⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5666 u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1866 u68 68),Z7276,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u57 Z2938 57),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z778,Z6374,Z778,Z778⟩,⟨(R u71 Z2023 71),(R Z7523 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355,(R Z4776 u76 76)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6934,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2401,(R Z7723 u44 44),Z2401,Z2401⟩,Z3632,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5017 u106 106) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R Z6994 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2488,(R (R Z7764 u28 28) u44 44),Z2488,Z2488⟩,Z3691⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z5549 u93 93) u106 106),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1735,Z7155,Z1735,Z1735⟩,(R u56 Z2667 56),Z3881⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5738,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1931,(R Z7355 u28 28),Z1931,Z1931⟩,(R u57 Z3021 57),(R Z4464 u96 96)⟩,⟨⟨(R u65 Z856 65),Z6526,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,(R Z7589 u28 28),Z2083,Z2083⟩,Z3439,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5235 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z7058 u28 28),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2518 57),(R Z7844 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨(R u71 Z369 71),(R Z5596 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1788 u3 3),Z7204,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z683,(R Z5790 u107 107),Z683,Z683⟩,⟨Z1968,(R Z7440 u44 44),Z1968,Z1968⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z4627⟩,⟨⟨(R u20 Z921 20),Z6886,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z2285,(R Z7623 u44 44),Z2285,Z2285⟩,Z3503,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5280 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z7083,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,Z2599,Z3783⟩,⟨⟨(R u65 Z428 65),(R (R Z5623 u96 96) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1837 4),(R Z7244 u44 44),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2838,(R Z4084 u106 106)⟩,⟨⟨(R u7 Z707 7),Z6058,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1995 7),Z7496,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z1046,Z6905,Z1046,Z1046⟩,⟨(R Z2342 u125 125),(R (R Z7693 u28 28) u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3589,(R Z4884 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z5516 u93 93) u96 96),Z291,Z291⟩,⟨(R u1 Z1672 1),(R Z7114 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2638,Z3858⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z5675 u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1879,(R Z7283 u44 44),Z1879,Z1879⟩,(R u57 Z2943 57),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z799,Z6406,Z799,Z799⟩,⟨(R u56 Z2044 56),(R Z7529 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3375,(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z1107,(R Z6942 u44 44),Z1107,Z1107⟩,⟨(R Z2425 u63 63),Z7732,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3642,(R Z4983 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21662 ok21662)
