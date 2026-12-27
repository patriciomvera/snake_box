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
private def s40474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 828753600833699860) (lf 57349)) (node (lf 88521290514576) (lf 139646433312792) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166948361) (lf 1035944469373550668) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429720636300764741676) (lf 134703731900490) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 139647037456408) (lf 7969930271034297679894) (lf 1138699)) (node (lf 783720904639398026) (lf 1116978477548781596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1144039658134208602) (lf 14966972619) (lf 14966972619)) (node (lf 66528440295513) (lf 5903624711100845686792) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570256915) (lf 9329000524) (lf 936849888569327652) (lf 5570256915)) (node (lf 34638576050203) (lf 864793388808405050) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882073) (lf 1103503963892465676) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 855785093397463048) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 94565113888792) (lf 936857586492899398) (lf 711654513434574986)) (node (lf 13624713411) (lf 8412670166292385923136) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103492970118201376) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 7231844329804901122060) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3375481) (lf 7674737328758622568468) (lf 1597575)) (node (lf 12013854883) (lf 837755299711893532) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 125351439925324) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452495) (lf 1130522266477199422) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017446539126980612) (lf 900814492534374444) (lf 7969741122048971030554) (lf 81000834017446539126980612)) (node (lf 11611185293) (lf 864785693569187884) (lf 11611185293) (lf 11611185293)) (node (lf 5839151171) (lf 1144050653250650218) (lf 5839151171) (lf 5839151171)) (node (lf 2056379) (lf 7010438362724686807048) (lf 2056379) (lf 2056379))) (node (node (lf 5704491029) (lf 136348502523990) (lf 972867686445547556) (lf 5704491029)) (node (lf 12953559197) (lf 954865381221695546) (lf 12953559197) (lf 12953559197)) (node (lf 16644776136) (lf 1103489670777962516) (lf 16644776136) (lf 16644776136)) (node (lf 3227927) (lf 882780300735184904) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 105558888153112) (lf 130854232637544) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 8486529200181396406336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1103489671851704356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490121) (lf 855785093665898508) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 828750302432985110) (lf 2483200005)) (node (lf 1026915284114751620) (lf 9150485866255372320796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1035944469373599828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 1103512763877933126) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 102263910219834) (lf 828753601639006240) (lf 1695889)) (node (lf 12819226795) (lf 94565114150956) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 1103496267042521096) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975096895) (lf 693629116385280008) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5838725143) (lf 126453166194790) (lf 8191210143922015158310) (lf 5838725143)) (node (lf 106115691405471) (lf 1026922976333479994) (lf 106115691405471) (lf 106115691405471)) (node (lf 8523604055) (lf 1130512368188047382) (lf 8523604055) (lf 8523604055)) (node (lf 3211553) (lf 5903624713299868942348) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 116553870311448) (lf 999906876395864132) (lf 2214846487)) (node (lf 56629748359235) (lf 1144024264971223112) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846502) (lf 134702523793446) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473749) (lf 8191029990041315360788) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 109960491499544) (lf 8191102048734865047574) (lf 319495)) (node (lf 162734700544036) (lf 1026906483659030556) (lf 162734700544036) (lf 162734700544036)) (node (lf 1695823) (lf 7114276950) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 138004682096744) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 1144019867529101376) (lf 936836690403262496) (lf 5435957257)) (node (lf 20669825044) (lf 1026915279752085548) (lf 20669825044) (lf 20669825044)) (node (lf 52232641470487) (lf 1103473177566429196) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 8191093033839028895752) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421454868) (lf 85767007469592) (lf 909828291207708714) (lf 10330573015638421454868)) (node (lf 12953575613) (lf 900825484362317888) (lf 12953575613) (lf 12953575613)) (node (lf 1585318751787155488) (lf 1130525562596212762) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3522869) (lf 675616916899020812) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 125351037157400) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 109958277054536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930564976683) (lf 1103512761730449446) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 7010483405318030360596) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3211631) (lf 7969741118750436147220) (lf 286739)) (node (lf 105563922071696) (lf 7822194192156302082076) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729796874249) (lf 6040502348) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 138002669437008) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 900805696709787676) (lf 999881587628425238) (lf 614411)) (node (lf 1417261) (lf 837764093791649836) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 136347495776346) (lf 16040845519) (lf 16040845519)) (node (lf 206716307046488) (lf 7010429355525432049672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161191059) (lf 116557292978260) (lf 8191210142822503530532) (lf 14161191059)) (node (lf 103916399583387) (lf 864793390150582330) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 1103512759985618956) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 936849886690279432) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 102259682131992) (lf 1071965575314260038) (lf 1286173)) (node (lf 14161600707) (lf 9371900858127027437632) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1130525562998865952) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 7969714092754625363980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3473785) (lf 936830093333495828) (lf 1335443)) (node (lf 1351717) (lf 864776896402423836) (lf 1351717) (lf 1351717)) (node (lf 972888033719779464) (lf 1117019159478976588) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958125) (lf 1103490773510832196) (lf 1958125) (lf 1958125))) (node (node (lf 702640716170477700) (lf 954857684640038919) (lf 936849887898239002) (lf 702640716170477700)) (node (lf 1433647) (lf 900814489246040108) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1130488177992351752) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 7674521149379438624776) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 126452897726554) (lf 855785095410728998) (lf 117108525670533)) (node (lf 4362592315) (lf 1116994970222952506) (lf 4362592315) (lf 4362592315)) (node (lf 50033349713947) (lf 1130517865612050452) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 8191246156226359771144) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638221) (lf 105560230330392) (lf 999903577860980798) (lf 103914654638221)) (node (lf 125908377182403) (lf 9150620994035402981440) (lf 125908377182403) (lf 125908377182403)) (node (lf 65428391796839) (lf 1103492970386636836) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260747) (lf 891789699013197836) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 720658410730946582) (lf 11074084997)) (node (lf 1368103) (lf 1026906483658948636) (lf 1368103) (lf 1368103)) (node (lf 113263322349706) (lf 8486529211176512684116) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1035930178205564986) (lf 747685506053357600) (lf 1302663)) (node (lf 16040583343) (lf 954857685043019820) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237781) (lf 134699302060040) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902398014) (lf 7010483398720960593928) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10134634630) (lf 1144040757645852683) (lf 7674737338654227218470) (lf 10134634630)) (node (lf 140200551866543) (lf 1144016568389943354) (lf 140200551866543) (lf 140200551866543)) (node (lf 14966964382) (lf 137998776467478) (lf 14966964382) (lf 14966964382)) (node (lf 3522857) (lf 828743704692031500) (lf 3522857) (lf 3522857))) (node (node (lf 4228112411) (lf 126450682920984) (lf 8191327255104513048646) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 8486457146985404858440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1103489671985922086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408215) (lf 6125012668180596998164) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 116557561364504) (lf 855785094336987158) (lf 1368199)) (node (lf 1400875) (lf 1144000075715493916) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 125351439925334) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 5903588682303826657288) (lf 991351) (lf 991351))) (node (node (lf 1187981) (lf 109960491614280) (lf 828753601907441700) (lf 1187981)) (node (lf 7986470935) (lf 1144008871808548908) (lf 7986470935) (lf 7986470935)) (node (lf 65427317907479) (lf 134702523580428) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 7010510420318724866056) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 1026906483658555416) (lf 999892582744703018) (lf 50029725442067)) (node (lf 12953575585) (lf 9150485886046581620800) (lf 12953575585) (lf 12953575585)) (node (lf 7181475939) (lf 1130493677161185312) (lf 7181475939) (lf 7181475939)) (node (lf 3506487) (lf 6272586616372495335436) (lf 3506487) (lf 3506487))) (node (node (lf 1318945) (lf 139646433148952) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 1026930673317609544) (lf 57729259987013) (lf 57729259987013)) (node (lf 58830516477995) (lf 1130511270018580522) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490145) (lf 7674566191972782178324) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 882806691967041556) (lf 1106053)) (node (lf 2886000675) (lf 774704904928591900) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 136347495612492) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 16443179112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 85771235803164) (lf 828750302701420570) (lf 1663115)) (node (lf 1351139264859291684) (lf 837764095804915756) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12396576851988690042896) (lf 9150621013826612281444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1121531563521802424) (lf 8191020976244990836744) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 1144030862645379156) (lf 882795693897973796) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 7822320309438543102010) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 1130488178797658132) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 7453340364479616499720) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1026922976333217816) (lf 111063023288394) (lf 18143888187405)) (node (lf 1613893) (lf 105560230510656) (lf 1613893) (lf 1613893)) (node (lf 13134568224772871192612) (lf 1103473179177041956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162439) (lf 738667311682322444) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3219847) (lf 5903651740395191353366) (lf 1089541)) (node (lf 6778363941) (lf 9150449837458353291292) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 1144050653250650188) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007735) (lf 1130525565414785092) (lf 1007735) (lf 1007735))) (node (node (lf 253969) (lf 94567328858156) (lf 7674728324857902694426) (lf 253969)) (node (lf 4228243495) (lf 900814490588217388) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1130496974085505032) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 8781325793804024987656) (lf 2007229) (lf 2007229))) (node (node (lf 116558232961156) (lf 9329000538) (lf 936849888703545382) (lf 116558232961156)) (node (lf 8523358271) (lf 8486457139288823463994) (lf 8523358271) (lf 8523358271)) (node (lf 12765696388194831515674) (lf 1130488178931875862) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 8191264170624869285896) (lf 3195163) (lf 3195163))) (node (node (lf 6936696433977169445004) (lf 954873077803057176) (lf 891820485338775620) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 9372062987713613070400) (lf 125908377182341) (lf 125908377182341)) (node (lf 56631493189671) (lf 1130525563267301412) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 5903633724897170210836) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 9060401163) (lf 7453223278585886048278) (lf 13221601413)) (node (lf 1035923583015338118) (lf 954848888681562140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 1035944469642133588) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056371) (lf 1130525566220091472) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 1144016568994218042) (lf 972878685319921696) (lf 1695903)) (node (lf 1417361) (lf 9150539918246993887276) (lf 1417361) (lf 1417361)) (node (lf 9003002018649834406036) (lf 1130485979237498892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310257855) (lf 7969714090555602108424) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48929945346069) (lf 139647037456490) (lf 8191291208715307974694) (lf 48929945346069)) (node (lf 1144019871287689374) (lf 9371972912422530613306) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 139652943691934) (lf 1130494776270176282) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326251) (lf 7453151215494289850380) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 116554004594712) (lf 936859780147445834) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 109957203279944) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 1103492970520854566) (lf 8121032807) (lf 8121032807)) (node (lf 3342681) (lf 7231817312605183361044) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4899086345) (lf 9328869400) (lf 101165136936982) (lf 4899086345)) (node (lf 58827831894059) (lf 1116978477548650524) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1117019159478976598) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7231754255613330292744) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 1035937874518523976) (lf 7969741127546529169444) (lf 14026940553)) (node (lf 170432221462550) (lf 1035922479409578028) (lf 170432221462550) (lf 170432221462550)) (node (lf 5973401685) (lf 1130507969470382092) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 7674593206973476683784) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 1144000075715018776) (lf 972881985465417790) (lf 85232590831888008332066826)) (node (lf 869299194305118368) (lf 105559156686912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181459523) (lf 1130496975696117792) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 7305604284502109274124) (lf 3440955) (lf 3440955))) (node (node (lf 4362346525) (lf 136347495645208) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 9150620998433449492552) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 1130522265135022122) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 6125057704176870785044) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 999900282278887444) (lf 1597573)) (node (lf 11476967587) (lf 837755297698627612) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 7114276940) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 1130511271360757822) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932933) (lf 85771235967004) (lf 7453205266386399789082) (lf 42333143932933)) (node (lf 12684992683) (lf 864785692227010604) (lf 12684992683) (lf 12684992683)) (node (lf 1728595) (lf 9372063007504822370404) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 6051207670890045292552) (lf 1007723) (lf 1007723))) (node (node (lf 5704425491) (lf 126452897726550) (lf 8191264186018032074788) (lf 5704425491)) (node (lf 12953559227) (lf 8486403096093294919738) (lf 12953559227) (lf 12953559227)) (node (lf 136354006204616) (lf 1130496974890811412) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 7453367386077380771848) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 1144016568389681176) (lf 999917876880851032) (lf 88521223397517)) (node (lf 55531042054213) (lf 1035933474257322048) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 134702523777060) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 7969741114352389636108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8191048005539336503318) (lf 4630585349)) (node (lf 125905692565667) (lf 900805693153017884) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 116555346788436) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 1103496271203270726) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 828752502127362080) (lf 1187979)) (node (lf 1433767) (lf 94563771973676) (lf 1433767) (lf 1433767)) (node (lf 1531270608053633044) (lf 1103489669972656136) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1126034063100707004) (lf 7010456377123196321800) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1677910035) (lf 139647305891930) (lf 1071957877524906022) (lf 1677910035)) (node (lf 69823216705583) (lf 102260621885498) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376087639) (lf 1130496975025029142) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 936823496263729160) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 1035937872303685656) (lf 8191291225207982391364) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 1026930672914759752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118569510) (lf 1103512761596231716) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342673) (lf 828744804740546580) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 102263641554968) (lf 828753600967917590) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 954848890023739420) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 1144030862041235540) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 1130525566756962392) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 105562445135936) (lf 882793494874718240) (lf 1140957193)) (node (lf 12550824083) (lf 1035922479141011500) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1130491476795719692) (lf 52232775721031) (lf 52232775721031)) (node (lf 1148555360443547838) (lf 7010501413119470108680) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 18143619751945) (lf 774704900767711256) (lf 8781623047872106397734) (lf 18143619751945)) (node (lf 1581121) (lf 1144016568390074426) (lf 1581121) (lf 1581121)) (node (lf 5973352481) (lf 1130511268944838682) (lf 5973352481) (lf 5973352481)) (node (lf 3391797) (lf 6124994649384040972300) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 116555346771992) (lf 972891875701358672) (lf 14966595743)) (node (lf 927851487757353094) (lf 1117002666804428872) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032777) (lf 1130525563401519142) (lf 8121032777) (lf 8121032777)) (node (lf 3473755) (lf 6051252713483388846100) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 9060565016) (lf 7969876227838769135638) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 9150611967044938924060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 1144050653250650198) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 8190984947447971807240) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 1144024265575612488) (lf 855785095276511268) (lf 1204243)) (node (lf 2031801) (lf 1144008871808679980) (lf 2031801) (lf 2031801)) (node (lf 8120901719) (lf 1103492968776024076) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 8781397851398063046664) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 94563771711512) (lf 909834889216999492) (lf 102815008792731)) (node (lf 5033746499) (lf 1116998268757835840) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130507970812559392) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 6125039685380314759180) (lf 3309887) (lf 3309887))) (node (node (lf 87045020344130017658339344) (lf 1144039658134208536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852101) (lf 9372062992111659581512) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 138001461477438) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 7305649324896429572116) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 7231871355800711905300) (lf 155653)) (node (lf 105563922088092) (lf 1144050653250650136) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729259970569) (lf 116555346772044) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 111063023444042) (lf 1941733) (lf 1941733))) (node (node (lf 106507) (lf 139647305891864) (lf 936831192845123606) (lf 106507)) (node (lf 837765199746654346) (lf 1144000075715657756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 126450951569498) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264484952) (lf 6051198663690790535176) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10134659219) (lf 136348770959436) (lf 972878685588357156) (lf 10134659219)) (node (lf 1414197357364863018) (lf 864793389076840506) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 5973385289) (lf 1130525561656688652) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 882806691161735176) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759242) (lf 1116987273641295896) (lf 972886383511928902) (lf 837756402579759242)) (node (lf 14161584323) (lf 8486457142587358347328) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520133) (lf 1130514567882424352) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522881) (lf 7305631306099873546252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3408249) (lf 8191246162823429537812) (lf 1204363)) (node (lf 15235080355) (lf 9150422815860589019164) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013001) (lf 1117018059967332428) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203773452463) (lf 1130525565012131902) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81000834017453136398098442) (lf 94567060308012) (lf 828755800259641370) (lf 81000834017453136398098442)) (node (lf 12684992653) (lf 9150449846254446313516) (lf 12684992653) (lf 12684992653)) (node (lf 6107586627) (lf 1130480481410842632) (lf 6107586627) (lf 6107586627)) (node (lf 1007725) (lf 7231799291609604079624) (lf 1007725) (lf 1007725))) (node (node (lf 5704425477) (lf 136348770959446) (lf 999889284209819684) (lf 5704425477)) (node (lf 12684992669) (lf 102260621803578) (lf 12684992669) (lf 12684992669)) (node (lf 136354006204616) (lf 1130512368053829652) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 7453376393276635529224) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 105559156588568) (lf 7453367415764194721854) (lf 88521223348365)) (node (lf 97926681115943860034904068) (lf 1026926275271098432) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099008066820014244) (lf 1130511269615927332) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162443) (lf 972878683977744396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7674566193072293806102) (lf 4630683653)) (node (lf 125355399856260) (lf 9371846795140289593372) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 116555346821204) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007267) (lf 1130534361642156102) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 102263910252602) (lf 7305658338692754096160) (lf 1302667)) (node (lf 16040452267) (lf 1116987273641558060) (lf 16040452267) (lf 16040452267)) (node (lf 121510330785989) (lf 1130517864806744072) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438225983) (lf 6051252706886319079432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 1117019159478976519) (lf 7305793449980110340134) (lf 84023517438318590189256710)) (node (lf 140200686117051) (lf 1035930175722438714) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 1130514567211335702) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 6051198665889813790732) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 5771984920) (lf 7969930297422576746566) (lf 4228128799)) (node (lf 56630687899719) (lf 954873077937373256) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 101166210834470) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490133) (lf 675621314945531924) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 9060319256) (lf 747680008495218710) (lf 581639)) (node (lf 1333122666856742920) (lf 1035913683047989276) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5436465227) (lf 136347495645270) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 5460866824533992112136) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 954873077803057159) (lf 8191327234213792120864) (lf 5436088337)) (node (lf 20669825044) (lf 1035922479141044268) (lf 20669825044) (lf 20669825044)) (node (lf 47834326425623) (lf 1130494775330652172) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 738665112659066888) (lf 3227907) (lf 3227907))) (node (node (lf 10330573011789929414664) (lf 954848888546885656) (lf 972878685991010346) (lf 10330573011789929414664)) (node (lf 106115691421857) (lf 900825484630753344) (lf 106115691421857) (lf 106115691421857)) (node (lf 193519952724000) (lf 137999044902938) (lf 193519952724000) (lf 193519952724000)) (node (lf 3359031) (lf 5903651734897633214476) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 126450683002904) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1117002666804461640) (lf 1646665) (lf 1646665)) (node (lf 61030076801099) (lf 1130534359494672422) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375457) (lf 7231844334202947633172) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8191102047635353419796) (lf 548883)) (node (lf 1335331) (lf 774704903586414620) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 125351037157452) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 134704671424600) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 85771235721244) (lf 6051252716781923729434) (lf 1155211)) (node (lf 24741897609229) (lf 7822257251347178405932) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 139646433312858) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775325369) (lf 7305577260705321746440) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 1035944471588290644) (lf 7305793448880598712356) (lf 10403111059)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972287513) (lf 1130534357749841932) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 972878683709308936) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 954865381221548056) (lf 936859785516154954) (lf 18143888236565)) (node (lf 15235342531) (lf 105559156768832) (lf 15235342531) (lf 15235342531)) (node (lf 13134568226422340206660) (lf 137999447556128) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227973) (lf 6125057699778824273932) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3506553) (lf 8191327227616722354196) (lf 1597587)) (node (lf 303139) (lf 8412580074508629049372) (lf 303139) (lf 303139)) (node (lf 972891882211819656) (lf 1144040757645852748) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1958097) (lf 1130512371275055172) (lf 1958097) (lf 1958097))) (node (node (lf 774698310208405636) (lf 954857684640038923) (lf 972878684917268506) (lf 774698310208405636)) (node (lf 3154468903) (lf 900814489514475564) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 1130491476527284232) (lf 116562394103954) (lf 116562394103954)) (node (lf 2056381) (lf 7969669054559328321544) (lf 2056381) (lf 2056381))) (node (node (lf 85771907383428) (lf 126453166162010) (lf 882806693175001126) (lf 85771907383428)) (node (lf 35738356244527) (lf 1144016568389828666) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696389844703002698) (lf 972858891627593748) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490073) (lf 891787499989942280) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 1116998268757737496) (lf 7674737355146901635140) (lf 121506840682637)) (node (lf 125908377215173) (lf 9371981922920320254016) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 1130514568150859812) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293515) (lf 909804097522712588) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 6125057705276382412822) (lf 13221568645)) (node (lf 319523) (lf 85769021128732) (lf 319523) (lf 319523)) (node (lf 44535388921925) (lf 1026937270387376212) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 134703731245130) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 102263641948218) (lf 8781397864592202580000) (lf 1433735)) (node (lf 1433773) (lf 8412670155297269645356) (lf 1433773) (lf 1433773)) (node (lf 119311307415701) (lf 137997836943368) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544365527102) (lf 7231844327605877866504) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10604437638) (lf 1144040758518464614) (lf 7969885243834116915238) (lf 10604437638)) (node (lf 140200551866527) (lf 8486529196882861523002) (lf 140200551866527) (lf 140200551866527)) (node (lf 17047478430) (lf 1130534358420930582) (lf 17047478430) (lf 17047478430)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 7114162200) (lf 972886378143219782) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 954873079279550536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1130511269750145062) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 6272586620770541846548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 9060401176) (lf 936849887629803542) (lf 1630343)) (node (lf 25841543503907) (lf 1026906483659063324) (lf 25841543503907) (lf 25841543503907)) (node (lf 5302214727) (lf 1117018059967332438) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 6051162634893771505672) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 109960223211592) (lf 7010510435711887654948) (lf 14026940557)) (node (lf 7986274327) (lf 1026915280154820652) (lf 7986274327) (lf 7986274327)) (node (lf 103367511432038939215151174) (lf 101164466003980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1035913683047514136) (lf 891817192172601406) (lf 50031738724379)) (node (lf 12953559225) (lf 9371846814931498893376) (lf 12953559225) (lf 12953559225)) (node (lf 6778806307) (lf 1103473178908606496) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 828747003226963980) (lf 3522871) (lf 3522871))) (node (node (lf 2214846489) (lf 125351037190168) (lf 2214846489) (lf 2214846489)) (node (lf 40136939708425) (lf 9150611991234194735176) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 1130512369530224682) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 891813891221798932) (lf 1138821)) (node (lf 6644097059) (lf 9150359765465805717532) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125765) (lf 139646433149004) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538181550126) (lf 16845832296) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 85771235835932) (lf 7010483408616565243930) (lf 1155085)) (node (lf 11068532857727317475340) (lf 9150422824656682041388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448521) (lf 9371981942711529554020) (lf 14027448521) (lf 14027448521)) (node (lf 136905573990584) (lf 666607518621007880) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7748434236364146507923) (lf 9060434006) (lf 8781532974780047196196) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 900822185827434554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 1130491477332590612) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 8191210127429340741640) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 1035930175722176536) (lf 972891881070067792) (lf 1279039888305635348)) (node (lf 46734412128323) (lf 1116998268757917760) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134568226422339960868) (lf 1130494776941264932) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3211591) (lf 828753600296828940) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3375485) (lf 6125012669280108625942) (lf 872488965)) (node (lf 303109) (lf 9371810766343270563868) (lf 303109) (lf 303109)) (node (lf 50032947060803) (lf 116554273046612) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 134703328591940) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 1026915282369413164) (lf 882790196339834906) (lf 385041)) (node (lf 7449468967) (lf 9150485875051465343020) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 134702523547656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1941725) (lf 5903651732698609958920) (lf 1941725) (lf 1941725))) (node (node (lf 954848892909928580) (lf 136348502523994) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 4228341807) (lf 954865382698156090) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1130491477466808342) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 909801898499457032) (lf 3244315) (lf 3244315))) (node (node (lf 8117288054694580748428) (lf 109956934729752) (lf 7674755369545411149892) (lf 8117288054694580748428)) (node (lf 1026937276696404162) (lf 954873077803089992) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 65428391780423) (lf 134701181108260) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178833) (lf 6051207677487115059220) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 85763786211335) (lf 7969732112650693017622) (lf 11074183301)) (node (lf 126455045701766) (lf 954848888949997596) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 9150621005030519259220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 134704133898320) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 1144016569262653498) (lf 999900283084193824) (lf 1695919)) (node (lf 1581201) (lf 9371900847131911159852) (lf 1581201) (lf 1581201)) (node (lf 9002984002601856041108) (lf 1103466580496564236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773386943) (lf 8191075019440519381000) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143619768329) (lf 139647305891946) (lf 936839988938145830) (lf 18143619768329)) (node (lf 9371810785588751483038) (lf 1035930175990972474) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6376071249) (lf 1130496975293464602) (lf 6376071249) (lf 6376071249)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941))) (node (node (lf 10805829787) (lf 116554273030168) (lf 8191327257303536304202) (lf 10805829787)) (node (lf 113812943986883) (lf 1026930672914841672) (lf 113812943986883) (lf 113812943986883)) (node (lf 7047274569) (lf 1130514568285077542) (lf 7047274569) (lf 7047274569)) (node (lf 3359067) (lf 7305604288900155785236) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899151881) (lf 125353386082328) (lf 8191210135125922136086) (lf 4899151881)) (node (lf 58827831861283) (lf 1144000075715526684) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1144040757645852758) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 7305541231908302716936) (lf 974951) (lf 974951))) (node (node (lf 1319057) (lf 109960223342664) (lf 8191102056431446442020) (lf 1319057)) (node (lf 1573049) (lf 9150620983040286703660) (lf 1573049) (lf 1573049)) (node (lf 48934106603593) (lf 1103489670241091596) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 7969741112153366380552) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 900814488306286616) (lf 999903583229689918) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 1026926274868248640) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 134702523744288) (lf 7181459491) (lf 7181459491)) (node (lf 3473723) (lf 7453178237092054122508) (lf 3473723) (lf 3473723))) (node (node (lf 2214797329) (lf 139646433181720) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745223) (lf 9371981927318366765128) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 1130525563669954602) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 828752501322055700) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 101165002719252) (lf 1138823)) (node (lf 12013838499) (lf 7822257242551085383708) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125705) (lf 136347495645260) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 1130512370872401982) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 1116978478823964700) (lf 7674566195271317061658) (lf 42334217805837)) (node (lf 11611234445) (lf 864785692495446060) (lf 11611234445) (lf 11611234445)) (node (lf 5839167571) (lf 1117019159479009382) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 6124994647185017716744) (lf 1007707) (lf 1007707))) (node (node (lf 1946361877) (lf 126453166162006) (lf 8191291207615796346916) (lf 1946361877)) (node (lf 12685107373) (lf 900822187169611834) (lf 12685107373) (lf 12685107373)) (node (lf 14564360392) (lf 134702523645972) (lf 14564360392) (lf 14564360392)) (node (lf 3277077) (lf 7674728314962298044424) (lf 3277077) (lf 3277077))) (node (node (lf 121506840682651) (lf 900825483422728216) (lf 118759604682840) (lf 121506840682651)) (node (lf 55531042086981) (lf 105560230543424) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 101166076616740) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 8191102043237306908684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 693636812966674454) (lf 1409392645)) (node (lf 125905692565637) (lf 8412616103305648078876) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1117009263874195540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130517868967493702) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 102263910137914) (lf 7969732118148251156512) (lf 1187975)) (node (lf 1564847) (lf 94564040409132) (lf 1564847) (lf 1564847)) (node (lf 1531272257522401300) (lf 1130511267736879112) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089087) (lf 7231817306008113594376) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 1035953267949748324) (lf 7305766428382346068006) (lf 2080579607)) (node (lf 8523341871) (lf 102261695627322) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 134702523662358) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 8191327221019652587528) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 109958276907032) (lf 936856481612562500) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 1035937872303718472) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563297027211302) (lf 1130534359360454692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375445) (lf 7305586274501646270484) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 102263909990424) (lf 7010510428015306260502) (lf 1105927)) (node (lf 7046750245) (lf 9150539909450900865052) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 9372062998708729348180) (lf 59928551661581) (lf 59928551661581)) (node (lf 2040053) (lf 138003608305758) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 105562445267008) (lf 7674737335355692335136) (lf 2214731789)) (node (lf 102266595197074) (lf 94565114232876) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232775720983) (lf 1103472078054785036) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148555359906676926) (lf 7305649318299359805448) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48930482233365) (lf 837755296490422296) (lf 999890383721447462) (lf 48930482233365)) (node (lf 21475369022) (lf 9372062984415078187066) (lf 21475369022) (lf 21475369022)) (node (lf 193520355442768) (lf 1130512368456482842) (lf 193520355442768) (lf 193520355442768)) (node (lf 3424565) (lf 7231799293808627335180) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 1117009263874179096) (lf 999913473465630800) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 1144024264971305032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 134701315325990) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490139) (lf 6125039689778361270292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 9329000472) (lf 8191246163922941165590) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 9371972895929856196636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1035953265466703962) (lf 14966989007) (lf 14966989007)) (node (lf 17114783975) (lf 630578721601978376) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 9060401228) (lf 882806693040783396) (lf 1543675923)) (node (lf 16644571321) (lf 9372062976718496792620) (lf 16644571321) (lf 16644571321)) (node (lf 5973401625) (lf 1130514566540247052) (lf 5973401625) (lf 5973401625)) (node (lf 3260681) (lf 7010528434717234380808) (lf 3260681) (lf 3260681))) (node (node (lf 102814874558611) (lf 94564040146968) (lf 936856486981271620) (lf 102814874558611)) (node (lf 5570650179) (lf 1144019866924712000) (lf 5570650179) (lf 5570650179)) (node (lf 15504007363) (lf 1103489671583268896) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 6272613637970259607564) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910173) (lf 126450951569432) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874309) (lf 116554004594764) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 134703329247300) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 7674584206371291693076) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 7305658332095684329492) (lf 548869)) (node (lf 864779649745649808) (lf 7379472334386467536924) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333810761) (lf 1117009263874179148) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941677) (lf 138002266783818) (lf 1941677) (lf 1941677))) (node (node (lf 221195) (lf 774704907143184412) (lf 8191327228716233981974) (lf 221195)) (node (lf 837764100167843978) (lf 9372062967922403770396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972615) (lf 1117019159478976602) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161192) (lf 6124985639985762959368) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 116557292945492) (lf 999900283352629284) (lf 10403094675)) (node (lf 1414197357364863002) (lf 8412580091001303466042) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 8120901717) (lf 134699570495500) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 891813890416492552) (lf 3260685) (lf 3260685))) (node (node (lf 837755303000948874) (lf 864793387331960856) (lf 999907981276201030) (lf 837755303000948874)) (node (lf 15235326147) (lf 954868681233039424) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 1130517866417356832) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3424633) (lf 891794097059708948) (lf 1335435)) (node (lf 12013887651) (lf 7379562406379015110684) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211819716) (lf 1144039658134208588) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1144045712428351662) (lf 138001460822078) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81000834017453136196747268) (lf 94563100622859) (lf 855785094605422618) (lf 81000834017453136196747268)) (node (lf 15906218125) (lf 900814488574951468) (lf 15906218125) (lf 15906218125)) (node (lf 6107586579) (lf 1130484879457419272) (lf 6107586579) (lf 6107586579)) (node (lf 25502367852) (lf 7305586267904576503816) (lf 25502367852) (lf 25502367852))) (node (node (lf 83418980732527781374738436) (lf 139647037456470) (lf 828755801064947750) (lf 83418980732527781374738436)) (node (lf 864795044787617948) (lf 1035930175722324026) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 52232909905947) (lf 1130514567077117972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 7674737322161552801800) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638229) (lf 1026926274868150296) (lf 7969885257028256448574) (lf 103914654638229)) (node (lf 117111478853827) (lf 9150611986836148224064) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 999900281742016524) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 7969714098252183502870) (lf 9463472261)) (node (lf 1026915284114751620) (lf 85767678951452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13826089098) (lf 1117009263874228308) (lf 13826089098) (lf 13826089098)) (node (lf 2007219) (lf 1130517869235929162) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1026922978682372154) (lf 7969741125347505913888) (lf 1433739)) (node (lf 12819226791) (lf 1144008871808434220) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 1130522262853320712) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529118) (lf 6125039683181291503624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 7674728331454972461094) (lf 86871553228934)) (node (lf 140200686117039) (lf 102261695660090) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 1130517865746268182) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408169) (lf 6124985642184786214924) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 6040420376) (lf 8191291226307494019142) (lf 6375612447)) (node (lf 56630687883331) (lf 954873078205808712) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 138001058676774) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539285) (lf 5903651739295679725588) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 9328754712) (lf 828755799991205910) (lf 1122439)) (node (lf 162734700544008) (lf 85769021210652) (lf 162734700544008) (lf 162734700544008)) (node (lf 5436465223) (lf 139646433181782) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 5534653800828964536328) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 954873081494143048) (lf 972865487422292000) (lf 9731940489)) (node (lf 4228177943) (lf 94565114265644) (lf 4228177943) (lf 4228177943)) (node (lf 65427317907527) (lf 1103475376589717516) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 6272640657369000624136) (lf 3252619) (lf 3252619))) (node (node (lf 10330573015638421438472) (lf 85767678558232) (lf 999900283755282474) (lf 10330573015638421438472)) (node (lf 12953575609) (lf 8412616123096857378880) (lf 12953575609) (lf 12953575609)) (node (lf 1859683) (lf 1130534358689366042) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 6051225687487578062860) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 7114244120) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1144024264971337800) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801067) (lf 138001058709546) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408225) (lf 7305631310497920057364) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 747678908983590932) (lf 548899)) (node (lf 2885984291) (lf 774704903854850076) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877828) (lf 126450683002956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61030076833839) (lf 122058139721822) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269899) (lf 954848892238331932) (lf 6125039693076896153626) (lf 1269899)) (node (lf 59926403964941) (lf 837764094731173932) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 1144050653250650202) (lf 1712209) (lf 1712209)) (node (lf 136905708437720) (lf 7674512142180183867400) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013723795) (lf 116557561544788) (lf 7674728330355460833316) (lf 12013723795)) (node (lf 102816351084699) (lf 9371810782835944980538) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 675621316220600340) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 999900281473581064) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 102260353220632) (lf 972888582535184458) (lf 18143888236557)) (node (lf 14161633475) (lf 1026926274868330560) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422340206628) (lf 1103512761327796256) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260741) (lf 828752500785184780) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 3539321) (lf 972858890352525332) (lf 1597603)) (node (lf 3020202019) (lf 8486367050803601473564) (lf 3020202019) (lf 3020202019)) (node (lf 972891882211803272) (lf 136347495776332) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941713) (lf 1103496271069052996) (lf 1941713) (lf 1941713))) (node (node (lf 774704907479523466) (lf 954857688331354156) (lf 999900282681540634) (lf 774704907479523466)) (node (lf 4228243499) (lf 8412616112101741101100) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 8191029983444245594120) (lf 2007277) (lf 2007277))) (node (node (lf 954848892909928580) (lf 7114276871) (lf 891813892429758502) (lf 954848892909928580)) (node (lf 69823350956091) (lf 954865381355978810) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765696389844703002650) (lf 1130525562193559572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522841) (lf 8781541966586139164680) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 1144019866924613656) (lf 7969885260326791331908) (lf 103914386137229)) (node (lf 117111478853765) (lf 1116998268758081600) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 1130517866685792292) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 8191327223218675843084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 6272631657866327261206) (lf 10000375941)) (node (lf 843815) (lf 1116978477548535836) (lf 843815) (lf 843815)) (node (lf 59928820162635) (lf 9150611997831264501844) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023603) (lf 138002266128458) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 102263910383674) (lf 855785095008075808) (lf 1695879)) (node (lf 1581231) (lf 8486457131592242069548) (lf 1581231) (lf 1581231)) (node (lf 121510330671253) (lf 1130534357481406472) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310388959) (lf 7305631303900850290696) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768341) (lf 136348502524010) (lf 8191246172719034187814) (lf 18143619768341)) (node (lf 864796144299262110) (lf 1026922976736215098) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 139652943691934) (lf 1130491477735243802) (lf 139652943691934) (lf 139652943691934)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 136347495530520) (lf 999907975907491910) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 9150539933640156676168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1103490771497566246) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 828747003763834900) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 9328836632) (lf 972878684648833046) (lf 1122313)) (node (lf 58826892337187) (lf 1035913683048022044) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 1144039658134208598) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 6124949611188743929864) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715081) (lf 109960491647048) (lf 7231871364596804927524) (lf 10805715081)) (node (lf 170432221659174) (lf 9150611975841031946284) (lf 170432221659174) (lf 170432221659174)) (node (lf 103367511432038939215151126) (lf 138001058463756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 85769020735512) (lf 909831590682116158) (lf 50031738740763)) (node (lf 12953559201) (lf 954868679756578880) (lf 12953559201) (lf 12953559201)) (node (lf 7181492323) (lf 1130494776672829472) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7010456379322219577356) (lf 3359035) (lf 3359035))) (node (node (lf 35736342732825) (lf 126450683035672) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 9371972920119112007752) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 1130514568553513002) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375461) (lf 8191075026037589147668) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 936849887495585812) (lf 1204357)) (node (lf 6644129827) (lf 9371720694350722990108) (lf 6644129827) (lf 6644129827)) (node (lf 110514274869385) (lf 125351037190220) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361574202983892762670) (lf 134706147819630) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 24740957921293) (lf 1026906486276390940) (lf 7231844337501482516506) (lf 24740957921293)) (node (lf 1351139264859242508) (lf 7379562415175108132908) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14027399313) (lf 1117018059967381604) (lf 14027399313) (lf 14027399313)) (node (lf 2056315) (lf 5682272789415183171592) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 9328869462) (lf 7969885242734605287460) (lf 1220629)) (node (lf 9224218816401005428890) (lf 900822186095870010) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048106303450790821912) (lf 1130493676355878932) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178773) (lf 8781505937789120135176) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305586188) (lf 102261695397912) (lf 999913478834339920) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 1144019866924793920) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 1103475378200330276) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227975) (lf 7010510422517748121612) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 828747003898052630) (lf 1409359877)) (node (lf 827429) (lf 900805692481929244) (lf 827429) (lf 827429)) (node (lf 58829040083011) (lf 1026937269984608340) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 1130534361507938372) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 1035922481624170540) (lf 936833391868379162) (lf 647199)) (node (lf 7449600047) (lf 9371846803936382615596) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 138001058430984) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1941693) (lf 6125012661583527231496) (lf 1941693) (lf 1941693))) (node (node (lf 116558702747780) (lf 136348770959450) (lf 999900283486847014) (lf 116558702747780)) (node (lf 4228341791) (lf 9150539925943575281722) (lf 4228341791) (lf 4228341791)) (node (lf 14832795804) (lf 1130493676490096662) (lf 14832795804) (lf 14832795804)) (node (lf 3277083) (lf 7969930263337716285448) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939732) (lf 109957203165208) (lf 909834883848290372) (lf 8117414157133615939732)) (node (lf 954873085387358340) (lf 109956934762568) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808136231) (lf 90168208719908) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 6124994653782087483412) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 85771235328024) (lf 8191093041535610290198) (lf 13221666949)) (node (lf 126455515504774) (lf 8412670146501176623132) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928551710733) (lf 9371981933915436531796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1859763) (lf 138002668781648) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 900825487650652224) (lf 101165808025632) (lf 7600842271574581133446)) (node (lf 105564794618000) (lf 94564040491052) (lf 105564794618000) (lf 105564794618000)) (node (lf 9003002017000365523092) (lf 1130488178260787212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678942) (lf 720650714149552136) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 48930482233367) (lf 1144050653854679160) (lf 8191327237512327004198) (lf 48930482233367)) (node (lf 1144019871287591070) (lf 9371981919621785370682) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6376071201) (lf 138001058578458) (lf 6376071201) (lf 6376071201)) (node (lf 3457325) (lf 666609717644263436) (lf 3457325) (lf 3457325))) (node (node (lf 10805829783) (lf 1026937269984591896) (lf 999910174930747466) (lf 10805829783)) (node (lf 127007083520195) (lf 1035937872303800392) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032805) (lf 1130517866820010022) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 7453178241490100633620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726488) (lf 7453367393773962166294) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8486529180390187106332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 136347495776342) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 7453115184498247565320) (lf 974935) (lf 974935))) (node (node (lf 14027071633) (lf 1117002667811340360) (lf 747687705076613156) (lf 14027071633)) (node (lf 16644571321) (lf 9371981911925203976236) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882133) (lf 1103490769752735756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 8191102041038283653128) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 94563100622872) (lf 1071961177267748926) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1035933474257207360) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 101165808181280) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 7674539165976971395084) (lf 3522875) (lf 3522875))) (node (node (lf 4362346521) (lf 1035953265466703896) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964745) (lf 1117002666804592712) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 138000118644778) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 7010501419716539875348) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 7453367392674450538516) (lf 1204359)) (node (lf 15235063971) (lf 837755298369716252) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013061) (lf 139646433181772) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718415) (lf 1130514569895690302) (lf 17114718415) (lf 17114718415))) (node (node (lf 80999653353768227677749252) (lf 837764097751072812) (lf 828753601236353050) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 8412580083304722071596) (lf 15906218155) (lf 15906218155)) (node (lf 6107603027) (lf 1144040757645885542) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 6272568599774962565128) (lf 1007675) (lf 1007675))) (node (node (lf 46731190542357) (lf 9060565078) (lf 936838889426518052) (lf 46731190542357)) (node (lf 12685107357) (lf 9150485882748046737466) (lf 12685107357) (lf 12685107357)) (node (lf 16644776148) (lf 138001058529300) (lf 16644776148) (lf 16644776148)) (node (lf 3162391) (lf 7969876220142187741192) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 105558217064472) (lf 122058139566174) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 1116998268757950528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 138001058660388) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408201) (lf 747674510937079820) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 6051252714582900473878) (lf 2483134469)) (node (lf 94569074278532) (lf 8486403079600620503068) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1144030862041071700) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666398940256026706) (lf 1130525565549002822) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 1302673) (lf 954865384912748602) (lf 8191093047033168429088) (lf 1302673)) (node (lf 1958063) (lf 1026915279751970860) (lf 1958063) (lf 1958063)) (node (lf 121510599237843) (lf 1130512367248523272) (lf 121510599237843) (lf 121510599237843)) (node (lf 69826975227999) (lf 7674539163777948139528) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 5838675991) (lf 1117018061242564708) (lf 7453340380972290916390) (lf 5838675991)) (node (lf 96114251527134608856825886) (lf 1116994970223034426) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8523604059) (lf 138001058545686) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 972852293282758664) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 1117002666804314136) (lf 8781587035567761784900) (lf 1302559)) (node (lf 1026937276696404100) (lf 109958276939848) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143297191) (lf 1103475378334548006) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 7674521155976508391444) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 105562176487448) (lf 7305658333195195957270) (lf 73735)) (node (lf 7046750217) (lf 9371900838335818137628) (lf 7046750217) (lf 7046750217)) (node (lf 12249124497688531386436) (lf 125351037190230) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007269) (lf 1130534363252768862) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 1116998269764829248) (lf 8191246169420499304480) (lf 5435957261)) (node (lf 2523172) (lf 1116987273641639980) (lf 2523172) (lf 2523172)) (node (lf 48934106488855) (lf 738667312957390860) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 7674584199774221926408) (lf 3187075) (lf 3187075))) (node (node (lf 48929945329673) (lf 864776894657298456) (lf 8781650069469870669862) (lf 48929945329673)) (node (lf 175926223028256) (lf 900825483691229248) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520355442720) (lf 1130514567479771162) (lf 193520355442720) (lf 193520355442720)) (node (lf 3473717) (lf 7453160222693544607756) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 1144030862041055256) (lf 999917871512141912) (lf 12819095707)) (node (lf 1035937878814244998) (lf 1026930672914874440) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084363) (lf 91267720347686) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244383) (lf 6272613642368306118676) (lf 3244383) (lf 3244383)))) (node (node (node (lf 109960827576454) (lf 136348502523928) (lf 891795196571336726) (lf 109960827576454)) (node (lf 102816082665643) (lf 1035913683316555804) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040730831) (lf 125351439925338) (lf 16040730831) (lf 16040730831)) (node (lf 139654621749478) (lf 5534689829625983565832) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1812111379) (lf 9328869452) (lf 891813892295540772) (lf 1812111379)) (node (lf 16644571321) (lf 7379562422871689527354) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 1103496267310956556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 7305676339897124077576) (lf 3326217) (lf 3326217))) (node (node (lf 102815008776339) (lf 1026915279751708696) (lf 999906881764573252) (lf 102815008776339)) (node (lf 6644392003) (lf 954868679890862144) (lf 6644392003) (lf 6644392003)) (node (lf 15504007331) (lf 1103490771094913056) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 828750301761896460) (lf 3375425) (lf 3375425))) (node (node (lf 106113677893777) (lf 1144040757645852696) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120437257) (lf 116554273030220) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 134703463465030) (lf 7315693613) (lf 7315693613)) (node (lf 3342697) (lf 7969732111551181389844) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 7674593213570546450452) (lf 155655)) (node (lf 105563922088080) (lf 774704902915325980) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852041) (lf 1144030862041055308) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 134704134553680) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 837755301926486044) (lf 972859989864153110) (lf 352267)) (node (lf 837765199679471754) (lf 7379535393577343860780) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 1144040757645852762) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 828743704423596040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 116557561380948) (lf 101166076461092) (lf 12013707411)) (node (lf 1414197357163397146) (lf 8486367067296275890234) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 5973385241) (lf 137998105378828) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 909828288926007304) (lf 3326221) (lf 3326221))) (node (node (lf 837756402512576650) (lf 900822184887795736) (lf 108864000032838) (lf 837756402512576650)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 1103500666699710496) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178821) (lf 7674566187574735667212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3449251) (lf 7674755343157132083220) (lf 1597579)) (node (lf 15235113123) (lf 7822284264148849655836) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 126450951569484) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960209) (lf 1130534361105285182) (lf 16040960209) (lf 16040960209))) (node (node (lf 6346382602072256233604) (lf 94567328743468) (lf 882806692369694746) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 7822320301741961707564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 1130485978969063432) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 7453160220494521352200) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670547) (lf 139647305891926) (lf 7010528451209908797478) (lf 117108525670547)) (node (lf 1564735) (lf 102261695545402) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1103496267847827476) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7969885227341442498568) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682645) (lf 1035933474257109016) (lf 972881980096708670) (lf 121506840682645)) (node (lf 125907571876035) (lf 9371972915721065496640) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273482311) (lf 1130512369127571492) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244363) (lf 101164465848332) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 8191075027137100775446) (lf 10000343173)) (node (lf 125355869642884) (lf 85767947386908) (lf 125355869642884) (lf 125355869642884)) (node (lf 13624688778) (lf 1144030862041104468) (lf 13624688778) (lf 13624688778)) (node (lf 2056439) (lf 1130522267282505802) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 1035930177937129530) (lf 8191102054232423186464) (lf 1695883)) (node (lf 16040452263) (lf 954857684774584364) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 1130525561388253192) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902529086) (lf 828750301493461000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86871553228934) (lf 1144040758250029158) (lf 7969876236634862157862) (lf 86871553228934)) (node (lf 140200686117023) (lf 1116994970223067194) (lf 140200686117023) (lf 140200686117023)) (node (lf 17047478478) (lf 1130525562327777302) (lf 17047478478) (lf 17047478478)) (node (lf 3457321) (lf 6272559594774731063308) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 125351037075480) (lf 936857581124190278) (lf 2080595991)) (node (lf 56630687948871) (lf 8412670170690432434248) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 1130507971215212582) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359063) (lf 6051225691885624573972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 8191120063133374562326) (lf 1237127)) (node (lf 162734700527624) (lf 1116978477548617756) (lf 162734700527624) (lf 162734700527624)) (node (lf 6376005711) (lf 1035953265466703958) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 5682227753418909384712) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 109960223178824) (lf 999887085186564128) (lf 10805715085)) (node (lf 7986470951) (lf 1116987273641672748) (lf 7986470951) (lf 7986470951)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 828753600028393480) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 85767946993688) (lf 891806191687614506) (lf 1269787)) (node (lf 106115691389089) (lf 8486403099391829803072) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 1103472079396962336) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 6125012663782550487052) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627843104918) (lf 136347495612440) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 8486529204579442917448) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 1130507971483648042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 7453205263087864905748) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 855785094202769428) (lf 77978150488493595035746308)) (node (lf 6644080675) (lf 8412490002516081475612) (lf 6644080675) (lf 6644080675)) (node (lf 99135754527527676485861384) (lf 7114244172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324303) (lf 138003608961118) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 85770967367708) (lf 6272613645666841002010) (lf 1400971)) (node (lf 59926403915789) (lf 8486340038001930223660) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 1035953265735155812) (lf 5436448841) (lf 5436448841)) (node (lf 136905708437688) (lf 7969660047360073564168) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 8191237164420267802660) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 900822185156345914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 1130485979774369812) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 101164197412872) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 102260621656088) (lf 999910180299456586) (lf 15944730714125)) (node (lf 15235375299) (lf 1035933474257289280) (lf 15235375299) (lf 15235375299)) (node (lf 13134550210374361710628) (lf 1130534359092019232) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342661) (lf 8191093036038052151308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 999880488116797460) (lf 7158066364012550996100)) (node (lf 368677) (lf 864776897476165660) (lf 368677) (lf 368677)) (node (lf 1663051) (lf 139646433312844) (lf 1663051) (lf 1663051)) (node (lf 15973843152) (lf 1103500669115629636) (lf 15973843152) (lf 15973843152))) (node (node (lf 774704907278172292) (lf 94567328825388) (lf 8191210137324945391642) (lf 774704907278172292)) (node (lf 7449468971) (lf 8486403088396713525292) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1130494775062216712) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 675614717875765256) (lf 2007261) (lf 2007261))) (node (node (lf 116558702747794) (lf 9060565082) (lf 909828290939273254) (lf 116558702747794)) (node (lf 4362592303) (lf 954865381624414266) (lf 4362592303) (lf 4362592303)) (node (lf 12765696389844702937114) (lf 1130534358286712852) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162395) (lf 7674755336560062316552) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 109956263641112) (lf 8191246189211708604484) (lf 121506572181645)) (node (lf 125907571875973) (lf 1144019866924957760) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 1103500666968145956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 5682272796012252938260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 85771235328007) (lf 828752501456273430) (lf 11074117765)) (node (lf 95668720124038) (lf 1144000075715411996) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921869) (lf 9371972926716181774420) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 1116994971498381370) (lf 936849888300892192) (lf 1433759)) (node (lf 1581229) (lf 954857686116761644) (lf 1581229) (lf 1581229)) (node (lf 9003002018649834406084) (lf 1130484879725854732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388927) (lf 7674566185375712411656) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 13745439023113) (lf 136348770959466) (lf 7969930279830390702118) (lf 13745439023113)) (node (lf 1144019871287689390) (lf 9150611983537613340730) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 139652943691934) (lf 1130493676758532122) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 139646433067032) (lf 8781650087062056714310) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 9371900862525073948744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 1130512369261789222) (lf 7047274597) (lf 7047274597)) (node (lf 3178841) (lf 7010456383720266088468) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1677860873) (lf 9060433944) (lf 999900282413105174) (lf 1677860873)) (node (lf 58827831877675) (lf 85769021243420) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 126450951569494) (lf 7449731147) (lf 7449731147)) (node (lf 1040503) (lf 7010393326728413020168) (lf 1040503) (lf 1040503))) (node (node (lf 1187977) (lf 1026930675263766600) (lf 7674593222366639472676) (lf 1187977)) (node (lf 170432221659158) (lf 9371972904725949218860) (lf 170432221659158) (lf 170432221659158)) (node (lf 1777753) (lf 1103486371706159116) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 7453232278088559411208) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 1116978477548142616) (lf 936853188446388286) (lf 85231410240267290920763402)) (node (lf 12953526433) (lf 105558888251456) (lf 12953526433) (lf 12953526433)) (node (lf 6913024067) (lf 1103475377931894816) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 7231817308207136849932) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 7114276888) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874311) (lf 1035937872572366920) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 1130517867088445482) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391845) (lf 720657311219318804) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 972878684514615316) (lf 1335429)) (node (lf 11208532131) (lf 7379535384781250838556) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 126450683035724) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718439) (lf 138004682702958) (lf 17114718439) (lf 17114718439))) (node (node (lf 42333143965709) (lf 1035913685531148316) (lf 7305631313796454940698) (lf 42333143965709)) (node (lf 11611234469) (lf 864785691555921964) (lf 11611234469) (lf 11611234469)) (node (lf 114912791167120) (lf 1144039658134257764) (lf 114912791167120) (lf 114912791167120)) (node (lf 1040507) (lf 5903633718300100444168) (lf 1040507) (lf 1040507))) (node (node (lf 1946329107) (lf 125353386082390) (lf 891802893152731172) (lf 1946329107)) (node (lf 9224227823600260169882) (lf 8412616119798322495546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762026697) (lf 1130494775867523092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 1116994970222805016) (lf 114361558171728) (lf 88521223397525)) (node (lf 55530505183301) (lf 1026926274868363328) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 1130496975964553252) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 7305658327697637818380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 7010456384819777716246) (lf 2483101701)) (node (lf 6778363941) (lf 7822320292945868685340) (lf 6778363941) (lf 6778363941)) (node (lf 58829979623499) (lf 1035944469373567060) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 1130514570432561222) (lf 1007715) (lf 1007715))) (node (node (lf 81605370723245044590002182) (lf 94567328989228) (lf 6125057710773940551712) (lf 81605370723245044590002182)) (node (lf 1433771) (lf 954857684640301100) (lf 1433771) (lf 1433771)) (node (lf 12544182333624451366932) (lf 1130507969201946632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 828747002958528520) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 139647037456474) (lf 101166210678822) (lf 1237015)) (node (lf 8523341883) (lf 9371900854828492554298) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8191291192222633558024) (lf 3326235) (lf 3326235))) (node (node (lf 8117414157133615939724) (lf 1026930672914726936) (lf 7969930296323065118788) (lf 8117414157133615939724)) (node (lf 1026930679425286276) (lf 109957203198024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 137999715991588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 6272568606372032331796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 738672809240461334) (lf 13221798021)) (node (lf 1035923583015338118) (lf 8486457122796149047324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 1117009263874359380) (lf 59928820162629) (lf 59928820162629)) (node (lf 1728691) (lf 1130534362313244752) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 105562176667712) (lf 7305793446681575456800) (lf 1187857)) (node (lf 12550824099) (lf 1026915279752052780) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834291348) (lf 1103469879031496716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678910) (lf 828752500516749320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 48929945346057) (lf 1144050654123114616) (lf 972868785957175334) (lf 48929945346057)) (node (lf 1144019321196232862) (lf 1116994970223198266) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6376005665) (lf 1130507970409906202) (lf 6376005665) (lf 6376005665)) (node (lf 3375413) (lf 5682272791614206427148) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 1035944469373550616) (lf 8191327260602071187536) (lf 12819112095)) (node (lf 127007486189767) (lf 109958277021768) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258185) (lf 1103500667102363686) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 7674539170375017906196) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79174032212100) (lf 126453166161944) (lf 7674728322658879438870) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 1026906484061798428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 139646433312854) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 7674476113383164837896) (lf 17114800375) (lf 17114800375))) (node (node (lf 1712273) (lf 1117002668079775816) (lf 7231889378995314442276) (lf 1712273)) (node (lf 16644571321) (lf 1116987273641803820) (lf 16644571321) (lf 16644571321)) (node (lf 5973401673) (lf 1130512367516958732) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 747672311913824264) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 954857684640038936) (lf 891820490707484740) (lf 87421711769747)) (node (lf 5033730115) (lf 105560230428736) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 138001058627616) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 6051252709085342334988) (lf 3277119) (lf 3277119))) (node (node (lf 4362346513) (lf 125351439925272) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 1144024264971468872) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 1130534359763107882) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 7231862348601457147924) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 7674728321559367811092) (lf 1335431)) (node (lf 11476983971) (lf 837755298638151708) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1035953265466703948) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 1130517868430622782) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000833945388945089052676) (lf 837764098019508268) (lf 7010510430214329516058) (lf 81000833945388945089052676)) (node (lf 12684992677) (lf 8486367059599694495788) (lf 12684992677) (lf 12684992677)) (node (lf 6107619411) (lf 9372063008604333998182) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 828744803935240200) (lf 2089211) (lf 2089211))) (node (node (lf 5704458261) (lf 9329000534) (lf 8191327236412815376420) (lf 5704458261)) (node (lf 12953559213) (lf 9371846811632964010042) (lf 12953559213) (lf 12953559213)) (node (lf 136354006204616) (lf 1130507970007253012) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230805) (lf 954868679756480536) (lf 1071978769453793374) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 1144019866924826688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 1130507971080994852) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 828755799320117260) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 125355869642914) (lf 900805694495195164) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385855918090) (lf 1026937269984641108) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 138001997692998) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 102263641784378) (lf 738678306798600224) (lf 1433745)) (node (lf 11745452199) (lf 1035922479140929580) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 1130514566271811592) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975227967) (lf 8191047997842755108872) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 5838659603) (lf 126452897759334) (lf 7969849215037097885734) (lf 5838659603)) (node (lf 106115691405487) (lf 1144016568389910586) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376087583) (lf 1130507970141470742) (lf 6376087583) (lf 6376087583)) (node (lf 3178785) (lf 999873891047030792) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 1144024264971190296) (lf 972885278631592004) (lf 2214846491)) (node (lf 1630279) (lf 1117002666804346952) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 1130496976098770982) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424597) (lf 7969669061156398088212) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 109960223064088) (lf 7969741119849947774998) (lf 188423)) (node (lf 7046733833) (lf 85767947468828) (lf 7046733833) (lf 7046733833)) (node (lf 12249124496039062568972) (lf 126450683035734) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007253) (lf 134706147213416) (lf 2007253) (lf 2007253))) (node (node (lf 2214731785) (lf 1116998270033264704) (lf 891800694129475616) (lf 2214731785)) (node (lf 2523156) (lf 1144008871808516140) (lf 2523156) (lf 2523156)) (node (lf 52232641470535) (lf 1130493675819008012) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 7969732104954111623176) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233353) (lf 900805692213133336) (lf 855785095679164458) (lf 48930482233353)) (node (lf 21475368992) (lf 7822320312737077985344) (lf 21475368992) (lf 21475368992)) (node (lf 193520355377184) (lf 1130517866014703642) (lf 193520355377184) (lf 193520355377184)) (node (lf 3506485) (lf 7674521151578461880332) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 6040502296) (lf 1071978764487688286) (lf 14966579355)) (node (lf 1035941177416278150) (lf 1035937872303833160) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084331) (lf 137999850209318) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 828750302298767380) (lf 3277151) (lf 3277151)))) (node (node (node (lf 109960827576452) (lf 136348770959384) (lf 7674755344256643710998) (lf 109960827576452)) (node (lf 102815948431523) (lf 9371981903129110954012) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 1117018059967332442) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 5682263782215928414216) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 126452897726540) (lf 909828290805055524) (lf 1812127763)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 48934106505241) (lf 1130517865075179532) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 8191120055436793167880) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 1035922479140667416) (lf 107764488405060) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 954868680159297600) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 1130512368859136032) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 7010483400919983849484) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745649808) (lf 136347495776280) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745221) (lf 1026937269984591948) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 138001998348358) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 738671709728833556) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p40474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c42369376a713150c6a353878d3e1a840f08356a70b07741ab534b81ca4d2a974c10525fd344e05e80c325d1333e6899385199e062c66a5385832206346884d139a2635340c78cd89a2b34540a68d34a70709dc05b930d0e954e06032925b1c8a03c420c807ca6ff37b492d8deaa6fb07849bd47438e861be640f86f8a6f7019c0a55379997e496c65e53779ba6496c6e7537585ba4a84182537390861db29b8c0f5040d4dbe0688356a6db0244222536b85ba4da695d8684a6cf022c055536589b631829b1c18902e14d860239248a6bf374c2da8e36a6bb20c4380535b9aa235742da925b1ab5480e31e86a52406204a9acc6f30d914d5e02780a6a6ab20c43a55353890a4ce29a8c1bf031a02dc04f934f8e1220bc37f534d80a202aa9a5c08b008a029a03cc06700f24d2635586a9008a011c0dc533d88ee4cf29a3c46f08e638da375c79b016e1bac38953458e1a02da9a1c0b707961c349a0c81f0f294cfe03080631b9d4cf60458444a6770de427383d0a6731a7c2a8533780520a1a976c08d25d94cd692d8e3ca6671a8434f81d706ad4cc60238076a65f207c390532d80d201da995c721103e1c32994c5e71a854c9e04280871aa54c96027823c8e3b20bc38e46e580be1b92991c0b725d74bac37a5321858a4c7e034824e8e6b202c39a4da39b4632b41f58da6a63b0d640fc531b8d421a7c1b2834ea6330d641a75317811602a298ac19926114c4e4188730a62308641434791905e1e42987c731261b20c4385530b83ae1a8434f82bb06d20d4a370c0ff00be1b82984c6a1260f02340c14d2f9a5e06340458d0aa60b02f416a53038d421a7c0eb836706a51b9607f80b70dc31c2c38686e10dca1cc439081710a72050a980c6a10d3e0d5a97fc1dd259105160818144a5fb20c438b52fb8d421a7c97cc2bb06ad091e350808f048d48e60489238a5e7149c97952f7808a01da97ac845100320dc40052f3888a393a976c6a125d9091e1608282847f08fc00b8246a5e3108490d52ef811a4bb60858186a5d720bc3844d2f8312062c0c68d2f1a164ba602680a6a5cf11c423692e59c86496c72752e38d421a7c06480cb06ad4b86350869f069e0d9470b52df8d421a7c96ec0bd017e0d5a96dc069058a4b6610b824ea5af1a9c32786410092012c2d052d5a3e61a0a969c06b06fe0f72968c019259f00b411e521180964842966c66b0d8e1bce42086f3106720cc35252cb81da01da964c6a1258f02340c352c5890a15428fac4fd15bd0d4633191f4869f0d44067834e8ed7185c36b46f18de21daa950d2a10ed9088e11082230cb11a3632d85170d191bbe3e186870dde20aa961c65f0d714b060f7855ca57f198c9525291a5221db295ec2df2577208c3acc8370eb14ae641186868ddb2094376878106b51b7636e87b309214ade33883c309d54ad6069854ea54f1a942af92a710694ace10e802e8efb1bcc3be52b18cde1b22957c1f506b94ab63be876390861d8a955c55b25531ef4953c8370fc94a9634b86c88eb71d6c1ae86ed0f014a8e42092a190861d5a94fc2df247b1a9491e875aa53b1234317529b827a0bba94cc24d05d9205e40b863c8f7f209c3df52978d3e19dc36b472b8dde1caa94ac65b0cf20d9434752938f761f4e42187d2a523210c410528f81e60b52946c65b0d194a2e376876705dd4a2631e87d7104e205a943c4eb250b1eec3e3c8430f8d4a0e350831106260b5c140473b8e764a06413875aa4ff0b4c16680d4a4fb00a4015857ea4f7089c1618280a4f319d427d813d09d949de19086b8a4eb0afc14052738ab649c641288270fcd49be32e859b0d66133a936c4f324d7126c2595269802a00ac1da52678436086492a526586224954047821905820a02931c485245549861a18310a4bf019492ec0ef00ed496e048847f070e112292cd2591e6a0fbc7935259a49a3ce41f98f24a4af04ac0148242862b1a8418d8314a4ab1a8418a5253817a03042a452518d3e0c7c35c524f81820344100524d880a0fb4795524b80d60f62924c06501da01e2000c0050006000423283ed09ba0f240a192478f2e49164058722a487031c066802ea483164c91fc6a50fe248f64138838843b086c10e8658a47701ac23f83d8a473120422452378cee151a91ac06501ea108c03c52338c5e0af4918c48901a948be08484aaa45b11ec9155023a0563f0426e9022a45707642a4522981da0754100522781da48960328076a44703b4032842100f10826081812c8407082405e82028d27196c34952218cb619dc348521f819e081290ec69f0d422d6290dc06501de01ea90cccbf0a4e331a90bc1d90401110e04883810885152e23c806b08220dfc1ed45478a9603442a3521583b2153623d854ca427019423c841907b5484603280f1083e01e2221c4770885483e352835b106a20dc3bf520d8cd2144c343520b86461ae2904c69b086e17dc903c52b240b1a943e99203908620ca900c69b0bee10dc2f751ff8d0a16348fec8230fdf20dc3f751fb852247e63528755102220ea8fbc69b086e14c28fac6850d8e47ce41091f1908621028f7c6670a021a1a8f6c111030147ae329864b0b8a16fc163824ea3d317642878688a3cf19a434351e5894e12a401751e38d3a0ca41814257843e0afc12b51e18d3614e424f852a881b13dc24783c30819) (q (ReplayFast.packedGroup 6 0x496c2248da706e60e042738da30791505e9f3940f1b2d505671f941381a2033c06480c3049e00b4224825f1c9938fe9f381670eda38fc2f3940f1b2e504612f8df4a81f033c06492d89c7f4ea406780c900ba093c12a82170b4a4cec71f8dbb04be398271fc5bd1b4e097c71f540d87d60f2aa05c5a504a14ea697681df1a8e4ea40ee8d3f049634dc9f38d39055a074c69980df037a017404380b70e221f8440680cf0192502c69a821704a21694a068d4b0c56155c6a2540d8d86184aa05d2ed04be35229e7c47525cd4c761428df49a1f35c41428d688497077412582e5086b0974712424ba5da077c6a393a903ba34fc15881d31a66037c0b3876d037a034406780c300ba1a84a0580b70e1220bc37f931d19a200cc12593cf1a1e04140c28189013e02741448445272e350c69c844f0bce35143158d4a84974bb498e8cd10066077c6a393a903ba34fc15881d31a66037c0de805d019e502c05b870b10621b7c384882f0e7e1bfc0b3876d017a030c350824b086a06140c481f9013a0d6414482d4886b4bb40e98d3301a2030c01580f9020a11240078d0f1a8610d40c8809ea63b4bb40ef8d472752077469f82b103a634cc06f81bd00ba033ca0580b70e1220bc39f93911a1e056412c8d35263a4d5aa05c087010634e49fa8cd0a75311b42388d4324b6350298ec18903a64bb40de8d351a664c749d453b78d3e1a849db5409a65e1cca986c00f016e4c3436f474f8fc21d3a988c08f2621501e0819400a80b0af431253ffa7fe3592142c2190509500e0338148a803019c0f18146a7ff0c046fb53f980ce040c9fc478b903e1e2a9fec2b71b7d4fee03393f983aa051a9fbc77b0f354fd604586a105360a0a9f9d3ad27e34aec16e534fa69e02da9f7c21904794fb641893eb8e1602da987c301016e4c3c0b753e9857a18ba9cac0df01b235b49ca8ce2a7cf023c59d53e59a3a0d7a676c189031a4d5c67642858d42023c14b8284a79f053c9e753e38cfe0be29f0c05d01b2027403a93df8df21c0a9eec30104e94f6e24f85390a594f6603493b8a7af021c13a4183811a1aac35486a105720b5405e80e903064b2408281baa7ab0cb41ad53d3856e0a1a59dc6a116754f46422876f906e1dba9e7c1591a654b2e032804725954f36167823ca7971ee49ddc77b0e0d4ece035847906fe0f629d5cd4f274b03a415082d4a6af022c07482a126ad347641287809a2309746b14b3b843e0afc143495192a2046c08f8a5892a32764090896c8edb1aac354869f0eda2cec9dd8d1d03d2254468881b5066e2a0c08d93b2a7431a7c2a349518eda2cec9dd89511a391ba63a7800f0fc21ba268acd470d86352a4a8d2ed27364e844a8869f066e34549d58d3727724e9469a53aba5da34549d580bd066e023435581e90d521a849e5818503764f24046804f054202aa9e5c0bd25da343c046869f002a05dc9e48a830322334415080a6a7574bb468a81e912a24b2401493c71a6e4eac9e4cd3504b635229e3c2b9049d4f16342939d8d4a208c41b88349a2b4bb4172869f066e345468b814d1401345619b89510d3e4ee49e2939d045e345450053c5a7360b3c9d053c38eba1d1e40887469a3b1db459d895127364e8434f83371a3a35349768d3305ca35b49dc8d69274b08bc1678af89a3b4eec3b6939b2742347434f8b3b0eda0cdc4a9895127364e8435093c303a64b240c1801503fa01dc9d9836f196a053c9d253c396761db49d993c3278a04f40ea8d30a78b1db459d93b312a2052c9e1813d1a614bae05b92eb00e934761b78d1ca783005402281bb03094eee3b68b3b27764bb408292c903be4ecc9e0869f066e04f463b53c19a8e4f049e1c69f066e31da9e0c69f066e14e464553bfa77e34cc0af8ca6a77f055c0aa8caa92a31a7c19b8950a7772cec3b6939b27424e2469893b3277632a49dec065008e49729ddc1531aaa0dbc6a653b38d3e0cdc50053af817a0324998538980ce040c0a44b3ba7662cec69893891ac2078c35088cb02954e263508b45275e487259dd3b325da1a845a2921d0d3e2cec2a39388a7730ae496c53b5a4e215729d9c6a1132a04f459d476d8d421db49d993a71aae37e49da8d1f132a0bcc0a6836f1af14ed63508b45243a041496481df275e388a9d9c76d0d421a7c1a793b3276a4ede0ee92f8a76b1a8435586a91aaa34441b381b51442046c4ca53b3a5d24ec698d8d54a7531aac35480cf017a074c9d482d4a75f150c59d53ad8cc61a123b6c6950eda08a49ba53ab811a1a840c381830d561aa40148015020a08f49d4c2a103751f5641b87d48edb4ea434a83050eda1dd442187850eae212c16e82350d2a4ac4320864f0d4e167463e854318d14ea634a83050eda210c3ab86410c9e1a7c35382dd045208d42ce8c96904b209c41253a79aae4bb469f53a59a7a4bb46aa47bd906e1ef29d1c2871bcd4e6e1ac939b066248729d0c6a127362c229cec69f0d424e74548539f8b962d329cec33715f14e6e34f8329066e2eba3bec35b0efa1db2364c66d0a821b229ccce1d08de389a9cbc08d0d420a141418029019e4b229cac1d326294bb60ed92eca72302343509390a72702343508033006a33c468f9391820a06740c2538f866e0c12420c84310824afa38bc71710621bda9c6cd530bce357290cd21919514e2e23e80d4a6ef) (ReplayFast.packedGroup 6 0x34fc07f84e7079e1e4c4188731088a37e470e836f0a4e4d8c1015441a636075c6bb4b019602388c0eb8d889b971a7c2a38dcb287f388c98d8e0e9b970fdc068869f019e18ac31285a5037a372c0f0943f287703fca1d543f83d2092c0f3931b1a7950f637c87b6a87701740a984e70286491c1e74215842a50e62ff9202865f1a7c1975435855a0c04005800d02ea10e413d424f805a093aa19c4e70d862cfaa06d36d1c6d13a606880c300ba392492d84491c7a0dcc1c0940c85d30ba490144e18d86149c2f185dd0a8a13a42709202a85b496c7245347a68e390c2358e4ea847388c0f18d3ea5e71c2405b46e1a67a38720a4c6e103aa50b46b694231bb24bcc0a4542da85a508ca0d542f81c218ac6c2542d82921b840ea825d1b1618ac2ab8e54a853496c70d52f38c56155c6ea41498dc207840a492e7a5ce0acc15a8dc6a5cf378c1588e26829350a437081d503c2508c06780c30d4205246f18d8f1c4e39749738df7050e086412c8dbaa5cf092c6b28085037a017497380b70e1620c43a5873101a202f40618301042209d41448d2f25e605ca0a4d4290dc20784a11824b029237647118d61285a37cc180942f08de11cc99ad3351c9150bea168df30422092c6b08085037a0344061805d016e1c2c3868831103e1d2c3ca827b0bce392492d84491c7a0dcc1c085b5281b5034718542d819e030c3508287272b086412c8db0829311d4a14824b037a0344061805d02921db46a89395264e354c9c680b70bce496c224870d26b6356c1b98381103e35643ca940ca72b092c66fc28504b2353a0a4c6e103aa033c06480c30d4250b466f8d71050e00a40a44cdf88ea50a40de805d010a02dc386881f0f2a50b4a178709105e1bfc37081d503c2092c06780c30d4250cca1a94390d86337c2938ded05064fd4144939519f550e604280cf01861a846f3828327ea0a249ca8cf099bf1b840ea80d10192193c32385550aae337c6f58df11bde105ca1bc5c107bd337e12580cf0d561aa434f93f5050a06dc539818d04b2337aa1ac6ab0d521a7c6e38dd31b7e1b0c29393f5036e338c0c68a72a86711d4a1481bd00ba021405b870d103e1e54a16942f0e1e202c3ef870b10621e9437081e10c9e191c34a869f077e1724a198dc71ba61b0c293837908821514643856d0bba139426f9202a86711d40de805d010a02dc384882f0dfe033c06186a10b6a50c414193f5050a0a2412c939519bd50c634f8de71bda1b0c2938c86a85f034406780c300ba1a842178449005a0dcc1c082871bd236fca17937ea85b11d4a1481bd00ba021405b870b10621e943a586e103c203440618445285950be2da940ca85b021423a86950d3e50b46e393a31c3a149ca12c5e704ee322c21f84410d7a5092a16c6950d3e1a84361830116922d6429385250bca177c6e982e785ce480aa10c6a1284235e2a15c5e7168950a637081d503c2508c12580cf0d42037c06c80e11a9a35e46c48d8f19b236149fa933d1ae250866c183010bce149c5a246e18dc25082a13c0e10c563512a12c5ff06f60df490154238dc2078ca10cd3704ba3522a0ecd4b0c9e191c350827b16a61d2c2e4883124b61c2c6a1846f016d36766f282851b394cce2f38de6848f0b3c1234b0183b207946bc46e1a83a2c0437080cf04ba38949998d8a902b20dc40a863ca83f388c9998d88a83b0b94580541b84ba396aa0cc2110602505e144827496031b8412580d1019e030c34f86a11aa235b499981d91b8e376458094150a4e374c92d84491b9e00b427382871b7e0c041988b3ea82b1a7c350832906622d22580c6e11ada07646ec80cf2666371c1258d5101a2030c3508b011b7e0a1c141802d0892374c29382cf161b1a7c3508b9f066e2c0a580c6e11ada07646ec80cf2666371c1258d510d3e1a841809415161a2c0c2a18b00a82b1b846b6940f86de3712370d40f0dc24c6c6e24ced80a604aa370c1e52636383c37082591b391b861258d55010a054c06f81bd01a2030c02e828519da379437082ab016e11b42228e04a747033c06186a1041608449d1540f83d204dc12593a103cd4ea606880bd092d4e5e0c5818d1a3e33c402680a8a72b00cc0c6809ca72337dc1428dbaa6ef155c6f74e3f8c56372e2ab8e1e9a2f0344067869f08d611bc71e8e5d065f16f4312424b865e077c1258dd9281e36c412f8e5a8e03179c724432fa752092c0e981dd037a034406780c300ba1a8471f93951b8e35b40a993771a2e372c6df9397050e0a24014802d030a11240c48dd301120cbc4188701013a4fd4671432f8e161d0405b832f03f1372e1258d1726ee4ea40e98d6d02a607746e3939502ce1db40de805d010e0ab405b87090e1a20bc40f86f50f2a372c6e985e71bc6377c03a84090c56375268bc033006a338c9c88d16a823017401c840300e9372e125937727520344061805d24b611246e783730702139c1e483eb1b9538fe06880cf01861a7c71f846d08ea11c497386250b7a4b662228e369c7f077496c8e3f04be389271fd2d927ce38fca085413856a37da71fd2d91c7e1e5440f870d02ce1db40e981bd00ba021c15680b701be03846c294130bce18ac6c752d99c7e1e5440f870d03a607740de805d281e505c6cf8d69010e0ab406f80b69c7f4ea406780c91c7e505496c8da381a2030c02e806d1b56))) (q (ReplayFast.packedGroup 6 0x35da19dc24f01be036466c80e11b0a4cf46c1814927ce35c419d8d8f0bce1a846bc84e106022d142198b2689c3093c06f80d919b203846c2933d1b0605249f38d710676363c2f380b304964c9c6bc9421060236240f18d3301fe00dc6b4821705424c9201bc05d006e0834374827a8677093c06f942e849f052412580d1019e0cec1278d5b24b60cbca21424f8676092c0a493e7264e06f406880cf00ba093c37281d503ae07646d18d17016e1c2c387883110161cc43a587a50fbe38641978e1924b61a5434f84e11a7a34bc07f81750602388c70e85e7287610fc645800d06f60df435e943904ed34f66a58d3d1c4d138634a869f1bce4dfc69c8df31bee1b0c2708c8a9c3335046f58e1b1a7b03fc18081749a5f34fc6a1943528751b969d0814927ce1b94a2e80cf01a20cec6d192e1055e4c6c6f246e5a8ba052419d8d17049e092c9f39327037a017405b86e5263607849708e191a5e35dc92d824b02924f9c99381bd00ba02dc38588310f4a1c2441786f5049e34f40a9921d2876381290ec0d1019201741b9800507b20f8c03a4e19867637fa697c1490e7f4f9c6f246e58e1620c43d2874b0e624c9c0de80d1017a1b940b9817100161cfc1808e1b1c4e496ca1d8e1c8e7f37ac6b88df30aae15546f78df10e27105c24b46e5837a02f406181890dca1c4c39f93971af11cfe34f86a106021cfc5a48b4524b61c0636187008e27363c7138d2f06020a240ba800904e91b9634f8de71ae237cc6fb86c303de27ca174c713016d093e19d824b02924f9c99381bd01a2033c06480c300ba1b940ea81d703b251646d194571a2e02dc38588310e621d2c3d28e19049e496c96c931906021a5435f8e490a4a1b0c174921c8d7f0c0410ac6950d3e1a842f38529286a2d6413c827b087a1afc10a53199a8e149c6a152d99cba149c972424f9c7a149c71b824f089138660a480cf01a20cec37281d901860cbc71e852725b1368e6d182ad055e386c1978e269b474f9c6f38deb065e4ec2689c81f0dc51dde9d893188dcb4e84372473f831235fc0c5818d1a4633dc9ab8d13282e369a372c33b049605249f39327037a017434f86a128ae345c3bb81e7288e4b8415780b70e1220bc39f8da30dca351c70c8d888dcb368c0a493e70676515c125877703ce511c97082af1a2e4c9c0de852728c2496c6c186e51a85518619d824b02924f9c99381bd1afe3504372c1530dc9368e125814927ce4c9c19d8d17037a0174a2b877703ce511c97082af016e1c2c418874b031205ac6d194631c79368e0b58189049605249f393270676345c0de805d28ae1ddc0f3944725c20abc05b870d103e1e5438588310e96149ca30925b1b06350c0c5818d1a4a33ec9ab8d130512368aa30c52701a25032a23c1490496079c98d833b01a2033c1978dfe8eef052419d8d1727ce515c1259327037a01740f0945906020ab405b94610e1620c4398874b28ba05bc004827504f60a243bb8e3d1cba496c3804777849605249f39327037a017405b870f10161ddc19d80bd019e149c97286c3288e0cf268bc0d1019e51949e78e3d1a2e50b2a32c32f0c5638f42338e3aa8c306240a493e70676515c0f09459055a0c041259327037a017405b870b0e1e20c4405874b0eee5174a308e3d1cba518e6c4925b031606347248d2d1a06179c689828904f15186a2c82ad0602149c97286c3067a51846bf925b2841518634f86a128bf07b44cc545d8676052406880cf065e18aca2dce3d1afe155c71d54599c36388c92d85271c39515e9bf85271be551562f38e1ca633379c1578e269c33054c98c81f89b9711246e583811c313456993869f0d4251545a4817501fe3452a2ad3ff060234e46f986c309ce15126ddc0bd018602b26d1c24b02924f9c993827504f208346dd8db10bce368aa29c4cb0a355146265852285d3177c2f282e8a89f053c0a15417841a505aa26c05d02a6050a19dc33b02920efc06780c90c9e191c2df8254a897017405b870d103e1e541f58375079651262d28254a88f0d6416a54458d3e1a845a48b3f0a4e139c6a1544382924f9c12594418eda4e346b2543b8bce1102a09d3a11be54ee634f86c30a4e29ca9d8c2ad2825372e386881f0f2a0dcc016805d07d6502c1e5433b81a2030c315833b08d61194274c4451c890cee068869f019e18ac31285a50292092c9f39327037a030c02e8dcb067637d472a82ad07e202dc386881f0f2a11141e583791c990cee6e580d10d3e033c31285a5049605249f380c300ba0fdc9d884e906760f3c1e584e706e60de42248d4303aa360a19dd327037a0344061869f0d421e5440f870d016e0ab46a984451bda0cec1998527169113a602e80d1037a05249f3824b264e033c34f86250b4a372c1fb93b903b213a46f953b9a762017406881bd02924f9c1259327019e1a7c31285a51b960fdc6b884e9855a02dc38993f709d14ec602e80d1037a05249f3824b264e033c34f86250b4a372c1fb93b109d21e5440f870d016e0ab42a38df289d3017434f83cb06f2151c27453b1829218ac064855704be4ee46d653638aae357a6e5c24b1b964ec46ab4dcb81a21a7c067862b0c4a16940de8dcb1c4a39540eb81e103ca0fc46c58d492876396a6e5c0d10d3e033c31285a5049605249f39327037a030c02e83f71b962c04a208d7903aa) (q (ReplayFast.packedGroup 6 0x2140e582af00ba02dc4688e269bff496c01b869f0d424e5470d835306ca37fa468c8d12843386c98585571afd389e01b869f0d42371c713835291a31c443f0880d055e2342a0bc091282d4ec601b869f0d420d5c70f46e584f20b9c2ef81cb010a0c0437293b0a83711dc9b646e58d861a7c35086e4a7634ec406c80e11a5d4ec66f182ad0c8e496c32785c9279e017405b870d103e1e5492d8e4301224f3c01b93b1272a395ca0bc47701ee4e1e9c38448a72b01741f89394a7631a7c350824d16a94e56048854325c30f242f2c373088d177e2f282b70bca177c1734e2786ca37122efc0910d42177a70cd2e11c4d17962f28de71c320b9c59fc091167d179617380910bca2cfe06984448dcb14e459f45e585ce09e437285e527ce4f3c04281cb00ba4ec405b87110fc220346fb86c30c2614962d280690122149412846e5812200dc35080d701b203843728287003e035423b93f519fd179613c82e701221a842f285df2729502e01980a0a72b1b0c13c93cf010a072c19392e700ba02dc38887e1101a515c6df88d18b6a184a2f2c0910d4237dc2efc2870a4b00b422342e78a4e234417382bb1c390b9e46882b904f2149c72793951bda149c6e9869f0d861a841808b590bca177c292869505cd4e5615b88d09b5702dc38887e1101a184a468cdab04f2149c72780370d3e1a849ca9417281637b434f86a106021b0c46988d101ee0352a0bc2790a4e4e546f68dab006e1a7c3508d1728170d5c70e4d1788f238dc06683010296345a9b2ce4f0c9e191c34f86a126c94e562938148a6cb17249af8b54a5c74b8c72241498d4205226d5c27916571a9c3174279849618ac15e8b2b1ca200dc34f86a104f236ac6f9936503924e529b2c69f1656392401b86a1269a4e52718c46300ba0de4718534d8d3e18942d2846301c2021402e82ad016e1c2c3868831103e1cc43a58795286a4c0471e832f28363762980c05d1c630fc41e54dab96561a840478daa84f32cac7248e5104f2388c70cc037260109e659584871c7a0fc406080c708c6038470c808500ba07249928df3055a02dc384870b105e20c43d9874b092210dc225844f04f238c4681828926994c963508dab96764c92595c2bd0c5636ac9b68b2b0a4e3874722930b25c7155c6c14e47a5c649fa6d5ce191656149c24384831c6e391c29e9444965718ac1258dab055a4d9429381cb1c32021402e869f2632391407f80e108ce02dc385870d1062207c398874b0f2a05bc59586250b4a4e5c71b832f19f70b946e94b2b9c8a119c06380cd0182121c71b83f119f62cac13a53658c5638646d582ad0496149c0e5808500ba1a7c72280e108ce02dc386881f0f2a4d9431285a5272e38dc1978dd304ba39329cbc46700ba0fc429c83cea6cb02142938e4501c2072c02e8467016e1c3440f87950e1620c43a5873100ce00dc06380c1090e38dc1f88cfb04ea2cac0b780f9028d33ee02e820b001a08441e5940b1ba52cae0c48289015a1a7c3508cfb013614f45954149811e2cec0a44e199c324e5c16493651c454e5e01b869f0d424d949cac3571c454e1e01080d49c33092c70c8527006e1a7c3508e1d05920d5a9b2c6a1060237cc0478b3b05864c9614393951bb139669b68e1c9c8f387416493869c330c046d5c52704961ba63508ded011e2cec1618148867711f432786470d3e023c59d82c3049f1714312424b8122120c2224149850e374c10c82591b5500de125824f01b2038401b8cd51abe4cf43159442806f093c070814901a2033c350833b03ae076401b936d0dd213a47238e191c46392472e83012855386634f86e90d423864710cb490a822ce270cce47019e03440a4824f01c200dc27486e926da0cec0eb81d5060234fc7138e1d0bce38649b28e209c330cec0eb80d1049e038401b8e470602387c70c8e1a9c8f033c0688149049e038401b84e90dd20cec0ec81d703aa4f9c064869f1bce37ac69c8df31bee37bc3618c6509b637c420b8be507b20dfc6f484031be91ba612780d901c2034401b936d067607640eb81d502924f9c067869f0d425164a2b86e9060213a496c8e591c921b0c9928e4709b62cfa992c03701a2093c070936d1cb2391470c8e369cb300dc19d81d9019e03440a4824f01b2038427492d927ce515c0eb94590602075437486a10a4e179c71e93251cb2055c4ca5325849e03840ec8e5101a2386605e871289d30cbc3158e3a806f0cec0ec81d703aa093c07080d902924f9c34f86a109d200dc992939706022d1459c8b49282e179c3618d171c32351aa0bce5d09ce352a9cbce231a7e389c70f8cf109ce4cf4a2a8c60a64b1a7c6f38d391be637dc27386c318c900de274833b03b207540eb824f01c203640a493e70dca1ba437083011c3200dc68b4e199a5e386490ecd03267a394270cc69f0d4250ca697cd0b267a395a68bce4f1c921b0ca22403782924f9c12780d901c20cec0ec86e503ae1b8418081d50dd203fc27480b304964c9c06783790a4e397468185e7006e36c49ab81fb27491b867118e1f19e2149c37046e9a632334499e8d448dcb37cc6738def0a4e4cf46f644e9867607640ea81d7049e03840a493e7284e1384274862b0d42387c728830109ce2ce2274c62b0676093c06881d901c2030c728852709d113863158dee8677093c06f833b2636) (ReplayFast.packedGroup 6 0x23c141943f85a20352a1cc169010a00dc38588310e62155c0b88d6d03124c76079820099ef0724042805d056202dc385825d04b220c47268db70e621d2ca1a931c801b052c0b4808500ba1a5434f80c701a6118467b8e231c36072c92d84871c3a4b9c70c80b70e121c2c41788310dfe1d2c3d29433000a00341bd837d287e379c2f38c8b04ee10fc35e9438a87f1a8413d828319e20a2422780a0a86750ec21d8de7089e09ec67854278d863922a0cc69f27761b0c2478c1ca77739246f9843b04f6113c6814cf7829601740b48cf71c5712345954da78d86151269ac36f03fd343e0f78d0e9a2b05a434f86a11c7a373c72186c316920c046f5828504b2369a67bc1c908c2034c06380850d42120c2438e371b9e0ac405b87090e1620bc41886ff0e621d2c3d28d1508760014a1a8deb04f60a0c67b82890141345615880c1018e0214225844f1c5633dc13d80511bd65064055414b82d2021402e864f0c8e1a7c1df846507e2052c12792e70b9234547118dc71c32072c2da80b7190e1c3440f87950a821e6a68ac3bf0296093c97383f108ca05a40428167006e01740e480b70e161c343878831103e202c39887950fbe1e6c69a80f32776024422480210056035415b81471a294eee386881f0f2a1c2c41887a50c8e0efc32785c908ca05a404293bb2602509c9af85b5087650ec227942f9b7e09ec67154278e1a207c3ca846502d2191c1df864f0b924eec9808e619bc616bc73053bb8d3e0de41e28e491c9e1b0c6434d35877e093c386881f0f2a1c2c41887310e1220bc37a81c9264a4db41f884651a6a4c042da9426a64b3974970c5571b1d34d60b4808500ba0014005837900ea05c40f78d828f370efc1e483cf06e60de49ca935f1c9d052e1f88465077e05a4042805d0c9e191c34f814b1c46371c0e5879b1c324b9c2e485b5016e321c386881f0f2a15041e7479b88ca05a4042805d090638741bc879b1c6216bc712479b8f261e54418881f0f4a1c3421d80b7089e0aac374ccf104f6379a0a5c465077e1234042803700ba07240a592e7091602dc374879b019a031c0a3802b088d1e6e04281c900ba02dc387880b0fbe1c2c418873101a6031c0b481671a2a4c9414284e71a6a096469b46e98e1a207c3ca80c707e2119402e92e08297072406980cd018e1194042803700ba1a84374814b016e0ab41588dd91b7e139c1438d370052051a0a5c6e90906119401b870b0e1a20c440f87310f2a4e449808d49019a052a374c4830392034c06383f108ca021402e86a1285e02dc15682b10dd236fc1bc827b05060f2467182890f36113c9dd940aa85f0174385870d1062207c398879527220f22a13cdd90aae35b26a4cd490b5e37642738d369a93396c2738d48a72307240b4808500160de40ba83010dd14cae05b932b028505a60b4869f006e4e442a8542186e60de49ca8e44a7eb1a7c35081bf06ae35e29d8c69f242a4c2c70f5395812211229c8c169091211ec59552c58c162c9290ec47b090a38ea713c0690572035266cc69f1bfe48546b8827b19b137fe67f827b1bdd34be6fb827b1a15093e32786470d3e093a10ac7310e961e9410a432f858e0cba59fc64f0c8e1a7c15e862526a6171259dc62b04ba395210ac301055a07240428214849f0af4127471188f6122472b46e58122120422246bf806e4ce219dc2b5010a072402e80b70e1a207c3ca80370d3e37b46df833b258a37aa19dc0370d3e16d4718854d1bdd0b9e6fb808f1676378c12c939084f309e471b8deb08c60cec71d4279877e11ac2328ded067639120b4c27905ce05a435f943f0bcb1b9404281c906021792372c0d901c248722f2d25b1cba38f423982af00ba02dc386881f0f2a1b9403480370572505c72885e528924c022f2c0910bc91b9672e8e3d006e193c32386a11bb217242da88c705ca052c6a346bf85ce05a46f98091056e4c920b4c27905ce397401b864f0c8e1a84724816901ae037c06c80e11b12340c728930b0116388c13d8df30bce0c0446586bf0572035423c8e3d0b7e396c370c5ab16a51afe72e8dd90d7e16b472d46bf8c9e191c35085c116a5177e6ec8e5d0c9e191c3508e3d0b9214962da8b5284f70adc9fa416985ce3924a1f827905ce3974237808500ba072415a80b70e1620c4398874b0f4a05a49f386bf1be505a613c82e71cba11bc04281c900ba0ad405b870b10621d2c6ec81691be6179c180821104f505a617382791cba11bc04281c900ba0ad40b480b6886719d49014169811e1c2c41886df0e1220bc37f82e7010a017435082b727ea0a0c1438d030512082c019940b013a10cc0b4800e85cf09e401b82e70bbe1b94292871101be036407086e1058a37fa388c279279e02140e585df05ce1b942928e19055e017405b870d103e1e5401b82b9282e2cfc92d9421012201743884b3f9c3e4c6c704471187e214e497045258396021418082b924b61c4406c80e11a5e1b0c292864f0c8e1a7c35085bf16a91c4615693cf00ba02dc38887e1101a01a459f86c32892184a59fc037282e4f3c034925b1c86395ca24805d016e1c3440f8795272d1b961738b3f0dc923462d58dde8dcb0b9c01b86e511a2037c06c80e10dc237fea0b930b1b09234613c93cf010a072c2ef86e51c320abc02e80b70e1a207c3ca82e724b600dca0b93b11bfe)))) (q (q (ReplayFast.packedGroup 6 0x1a7c6c5833903924fd498585511be10ce619c8d8b06f64c6c35f8e0e86f70ce439f800d006e1a7c15c86a106a6362c0b48e211c8e0b3c498826f11610ce66c5800d006e0ce41bd88fd1afe388c9a98e1a925724ac70e4d7fa7ce05a401b869f0aa2343e3508e3d1be6397492d83012856392247ec32f0d7e38f21bdc08500ba362c00682b90672368c05b870b10621e949f381690d2a1a7c68788fd1bce386470d925b06f63872687cd8b001a0ae49f3806902d200dc350832f1c3637ac2ab83011afe230c68743399b1600349f38169010a017419c8dcb0eee02dc38588310f4a4c946f38e1926023962992c70b10621e9400693e7006e1a7c2a885e582d2021472e8df30bca4c047244dcb801a0ae49f386bf1c4605a43508df3269a0c049998e488673362c00682b927ce01a40b4808500ba0ce43bb80b70e1620c43d288fd1bce38649808e1d0122372a47ecd8b001a0ae49f3806902d2059c01b869f0d4223f407980d5118624e436193fe91fb14dc00693e702d21a7c35093250d862d24180843e8673362c00682b900d205a401b83390aae35e407980d5011602446788e1d11a3113c47e4339801a0ae46c5869f0c4a16949f3806902d2021401b805d0d424cd407980d50122230c49c88d1067202da99ac169010a017435085571aee35c405b830111a24cce4618444a6030de4a1d473f801a4c6c39f4e218d3e1a8471046bd859e02aa21fc5571ae10dee2f39433191610fc1bd837d0d7a11349014d8b9b1638aa97dd3e7282537c60e481cb1c45362e00682b900d2186412a4d779af20ab46b84b3b86de081a468c70d103e1e5438588310e6238c498093911c39153601b869f05761a841a98365261635da006c00d067700dc97d41498aae362a006c169006e00340a48e1f01ee0cec230862b27322344a14433b801a052470f80370d3e0cec2a68e22867700340a48e1f01ee371c0b48085006e017434a869f03960cec31592e71c3202dc38588310e961e944688e1b00d6496c70e892b01aa0adc6f38211284924ae04793331261234670c8dc70c9e191c35083bf0b6a1724494892b19062d0c06a82b71bce0b2c1378ae2867700340a48e1f1b8e021402e847708f211f470e8e1b25ce38641bc85b5016e1c3440f879507960fdc7124149801a05a401b869f029211842a8833a8e0311849b693468677118419d93cf1cba11cc237942d1c250cee230824f24b618ac728846d1c8905260a4800d0d7e05a432786470d3e1a8406380d308f6121424484810e2248746ea8e450b9216d46418b43190e179c196833b17320b3c1414149801a05a401b869f0d42234459d81491bb237546f186c301ee2d2449b893901aa0c049fe41498392021402e800d11a22cec97380b70e1e202c3ef81690d3e1a8499a83bf24b64eec0a48301168a1c045a44149a4b60efc0358037283237c49bf82b7029150667288df301ee1e6a6f8c06b03922cec0b480370c9e191c34f86c31b4e24e4a0c80d5056e37bc6f883e3286d37c60b486470d3e2f9420b8df1251a13e4646541982ce1aac35480f701d203cc6ff8d85036e4ee60c693b8a7770724042805d016e1c2c41887a50e961cc40b486a11cae0b9c97280f706020844a1a843b118605cc13a809b03120a240568d0aa66b4b9c0b480370c9e191c34f86a10b92384c99a85b512522d0c64383010d86341c6f953358e1620c43a58731039205a404286950d3e1a8472e82e7060208445a28b4902ea09d45a186c1020217e42d89202967718ac59d8dd491a300340b4869f0d424cd497388d11a2a11e47288dd51cae1b0c5a483011bde0a1412c8dac91a305a432786470d3e0efc2e493bb1bb2378c36188d1190d4eee0b4869f0d424eec2da8b43066e321a9ddc1c9010a017405b870b10621cc40b480370d2a1a7c3508e5d1cae0b9c23b8d1706022d145a481750bc217a436093a18202480a99ac1c9001a021402e848308fa121c7228dd51c760de415880b70e1a207c3ca8d9d07960fdc72a4d9d8b5e395269ec79319ef20c43d2479b811e0adc06a414b80ba0fc43cd400da742052c1ec800d086b10d46e343d988ce118c99a400d801a052c0b480370d3e1a8467b92e71c2601ac1ec8dd91bc61b0c5a489390602155c6df8d6d056e343e07980d487b3496c04281c900ba02dc38588310f4a05a434f86a11a1e0f646ce83011692509c0e4808502d21c2c4188731060205d407c806b006e051c69e4d9d8e1620c43d28169010a506417343d987c601ac1b983d89a1f496c38588310f4a1cc40e48169010a1a7c3508d0f1b3a0c045a4817303124eeca13d43b284d4eee01b93251a6a385a6ced25b00d61c2c41887a502d2021401b869f05ce4eec3618be50aa6341c9bf8df10876104c2258de89a1f1c2c41887310e1220bc37a81c902d2021401b805d000a002c03a817502e2096418081891b3a343c69ac0f31a69384e34f86a11c7a390c3618b49126e0c046f58d07856e510a67bc169006e1a7c350824f057a01ac92d944319ee341c6ec8dbf06023882683c1c902d2021401b805d0d420ac405b870b10621e946db84091c9a37d421d844f0602341c46180e901a936de02e80b70e1220bc3d9849104ba09647268e5b1c2636dc22785571a0e362c1b793a499ef0724042805d001633dc6ec8dbf28720ab405b54438d42) (q (ReplayFast.packedGroup 6 0xaf401b805d0d4202ac9768187005203e408282510b4a38c40378797055a202c6f98d391a321c8c273944e815710e49f3800d091210d423080c1018e18ac37582bd1aa60ab40b4844b089e356466a805101560b3c6b1825f275510e600684830d2a0034244843508c2031c15e80370d4210e4976818700520a1c27282ad0dbb0ac46df44e586f202241f8862b0dd6017403780b70e1a207c3ca8d49079110e60068489086a118431586eb1aa20ac403785af1ac5052631586eb057a003401b86ab0d521a840a48d571c3e02349848187003a041419c800d274e355c350808d006e061c0828d1f029e4e4c3b6805d08c2120c24484871c3a388c47e8e1a829318ac37582bd001a00dc35586a90d4210e40a484459abe0f660469309030e007408283398dba03520a4c62b0dd610e400680370d561aa4350844502920cbc6ad808d2612061c71381050db905260068149011a34446a841498c561bac21c824f24b601ac22282bd06720ab4043800d006e017459f80d5086a0f6407980b70e1220bc3d981491ba639342048db6829318ac375800d0eda10dc24884090292396a222c69f057a18ac37584390c4a169419c82ad010e003402e84650d7e10d405b84e50e1a207c3ca93971ac2392404684448dd7003401b80df01b203846c28cff262a357a21cc00d091210d4243848308c203340638339055a021c315803700ba1a8405b870d103e1c8421c892b0dd6357c1bd92ed030e351407c810509ce513c694492b801a00dc3508d5b0e03061c01493c68dd7003401b805d0d4213946ae8e4925da061c6a180f9020a139ca278d2488730ce404382ad001a122421a846100ba02dc38588310dbe121c24180c70c5610e43808dd50dd6391221cc087001a1db401b805d0d42356c6e78e37030e084421c80f9020a003c01a8d228e03003424484350906118427286959aba374c976860f85ca350a19cc62b057a003401b86ab0d521a84380869527ce37bc6a98339011a4c240c381050c1e389c36ec0e901e606ea307c00d1aa64bb469c86a1011a00dc0c381051a32053c01a876d00ba120c24484870c1e37cc36e88fd88721f7e1f884e700ea0f2439fc7910de9153600680370d42355c6f3808d0a991a5638082bd001a00dc34a824f00d60efc92d944326fe37bc6df8df50112118c158840926a610d46db46958e020af400680c70906122424386950dba183c21a82b10dd51c0606c80e11bfd1bae0448461001a017405b870d103e1e542728d5f06f63674976933b1a891b7600680370d42356c2a68dea8d2b003401b86a11aa215346df460f801a00dc3508d5d1bda153699b818689cb00343b6843702d110d60e681d11a8e4bb46b0416981120fc402e80d7816e1b74384406f80ba02243758e30801b01bc00680df0a9901be0b4800d01ae1a543078e1901c200dc21a82b901b21394a0b8e1d0bce01bc4f744358c1e10d2360cdc71c32193c32385c91c3616d4641460f8c1e035e0b4800d01b2038434a80df0d3e34bc66c86e901ae4f9c6f986c300de27ca06bc00d01b250bc06f80e119b21a54697803702d2035c34f86c10e02384c03594190d8624e406a82b704ba37d2380c64f0c8e1a7c1df85b50b9224a464386c328311b060b4800d01b2038434a84e50c9e191c34f84790b9234542da8c870d821b0c1fb8e5a8d83124c5ef44e58d42387c72b8dff060217945a28e510bce391424084e48d2b18ac00680e101b2387c6ff860f860200340b486a100de263a2f4d415161913a636185b5190d04060c480a8801b05a401b869f001a01a49f382b90202118419c85e909d21a5470c846f09ca03dc06a89390c1e24c234ad3cf02d200dc68793530e0117a619c846105720efc23584e5282e18ac9a344e5a6da391219cc46108ca11a423192e5065e5032080c00d057200dc19c810103924fd498593b11be1040600682b9006e1a7c350835702020ce400682b927ce01a40b4803705ce13a434a8d7f09ca17a234ace1f1c3203dca0b892b01a9139635083010bca230c27245e98d3e37dc6f38def0d8603dc49c80d485cf487417384df09c217a42f28d0e8bd3387c23c8e1a8bcb1a7c35083010d862d22270c2e71cae11e472144df9bde11e46f542e788fa121c71d4101801a0ae401b869f0d420d5c19c800d05724f9c0b48085006e017408084e10eee02dc38588310f4a137c992808500ba00349f382b9067204042708777016e01a40b480370d3e1a8417383011692230c36184e581aa03dc72b44e180ba1a7c312862b09c2169470f94211caa0ab41fb934282030ce400693e7010a0174080837b0eee02dc2728e1f08f6388a272c70b10621e9419c837b001a4f9c0b4808525f6179423d84810e224c04722437b891211f472841018672003415c93e702d2021401b805d06f61ddc05b870b10621e9408084df9bce387c70c941726023872080c08500ba02dc38588310e961cc429b8339001a0ae40348169006e1a5434f86a105ce0c045a28b49289605d436186c11c6a00240808e57088609d468b85f90bd2480a173c70f10161f7c19c800d05724f9c0b480370d2a1a7c1738def0d86369ca0b8c8b09ca137c6f685e30bba480a1bdc0850d2a1a7c350848308fa391470f8def055a0c0405b8b4516921c2c2f085e90d8220c439893a102e90ce600682b9006e) (ReplayFast.packedGroup 6 0xadc143800d04f203040a582111951052e01b8279090e0304350808f056e0a1c006814b042232da13cc6a1011e0adc143801f2885052e042814b0c5600dc04782b70d420a0c144828704f60a14134933f049e09e4060821105cd10e66898702886b1a7c35093191a8a33442278b23066e3072173c00d030632fa108c01f03ff005c03b4183801a32bc6618cad19460ac401e844f01ba05b69a780a0806f193c32386a1006e052ca2081c91be238746e38de71c324d4c2f385c91c361b042da816d16a5052e0c18d57029610d20c1cdf102974d4c0a54037a64e003434f937b0306510436e821100d600dc65b8e1d1c3203bc2f38df903fe0b9c2a8833b801a32dc1df806b28b20cec20c807b008e01149a48ccf14dd0b9e24282e683ff03bc1b7854d03fd00de27283010d42177c3908b45006e179c21c47218d3e154438445df877e121417385258e12343c2f485e506de385a108c6dd03065104323800d0c9e1a842e48211196e38746e38e1b1c32019407785b50bce177c3604211a6f6139436e818328824dec1ec932709164ce423d83010422191c32785c90d4208546f185e7273637141b78b08842b1a841728d411a9600dc292421186021a8410a8b450bce08446f1421586024d1c99f82111bc6375410a8d6c84234cfc10882e51a8234cc6a28d4b006e16d4071941c8e37003465782e5194d1b769bd86dc8dd7011403d4183a6f6060c6ab8d5105ca34c20c1d37b0dba060c03583bf090e4d4c31582bd0dd603bc06a808b0e363874a2c8e1f11a233c238dc6a10602230c46688bb263210dc67d4183849e052c0c18e1d1b8e386c7118d3f09ce149c126861918bd060e0a5830103064c643848cfa830738840c147098a4e4c641728dd88dd700346578ca705ca32da36ec1491bcd1afe0c68d0a8bbf2d4c0b58a7d0a9b4d2403b448b86021a7c350848b0bce2d6436185de8917191c32785c91c86397429386be85cf122c1df847905ce4b8c72442e788c20f641738e231bb239746c48e511a1e018410ac0e327da0852173c52705ce15342f292e08917122c24686dd1c3a392472783010d864d9236ec6dd1c46397418085e70bbd1b76323864f0b92149c17386bf0d82179c70c46bf8d420c042f28e6116851a560068cc700ce01da2a6c5571af1138618084df8a4e3882224c00d1956038c66141699bee193c3238deb0b9205a4a18407f809601fa1ecc3d9055a0aac6e343d98dba379a1bdc5271c1d0cee70f8d790aae388a19cc80b0e35052e244824e815712242ab8d60801b0cec00640378672352a006c00d0eda00dc02e86a10156052c6ab93a71c3202340c393930056041468f814f06f6021c15785e71c3a496c2248e1b08c211dc24086eb1c3e388c1f881cf25d50dee0a5854d056e379a0a5c0ab006e0dec0a593e705720f649b684de82970dec00680370d42052c270809124b611246ad802b030d13860a580ab06f600dc27083d9056e4bb434a84e525da00343b685e70291138600680371ab6137c0358d0682970dec01b869f0aa2191c055864f077e1724973837b001a00dc02e869f086a052c2178091089200ac1b98381259235646b28d6126b60fac23986c3079625243ca881f0e1a02dc06c86eb267a33520a5c6470156193c1df85c906f600343b680370d3e052c27092ed07b20adc0a486950bce4d7c7248d430d861c2234ad2ed08891386323864f077e172400680370d3e357c6b28d511ac2137c07b86c30b6a023c15b894701a9052e05583bf268e003421a92e706f61db401b805d01c2138497683d9056e05240c18087016e1c3440f879502961114273932889c303841df9347001a35946a88d5d0b6a01ba1ecc6ab0d521a841ec44df801a51021bdc00d0eda00dc069837b0d2a4f9c35f84e109be179c3918e3708f2391235fc0d3019a02ac9f386bf0d42031c01b81870052094432786470e230efc2df46bf801a1db401b8d5f1aca505c9c64695801a0dec38880d3018e02ac01b86a10d7e1c84976818700520a1c34a8723a4b6505c71d47219abe11e46ad471181a6031c006876d006e1a8423d87110902357c72281870bce00a41438dee8d7f191c055864f077e17241bd80d3001a00dc34f86bf282e395c6af8dd51ca216d497686c31a8a1c262738c728d7f02ac06980c7006e1a8435f92ed030e00a414386948d7f00343b68d651aa2337c9c64695801a1db40a484450bce13963078dd2888b352c21cc2e51bc50dee0558e2a8673179c69c41839bb20b946a341699bee16d46df41499b7e0b9469c40ab801a00dc35586a90d420af431586eb0156355c70f808d2612061c00e8105067200349d38d570d42023401b8187020a347c0a7939300ba11842418489090e38747118e1b06f21f7a055c62b057a003401b86ab0d521a84055844501560524006837b02d210e4006803700d20cbc713927f1ab603cc1688182887302ac0a48037049e01ac93f85e882d318ac1df824f0d7e05a21bdc08d0116024466a88d11ab905a60068069006e389c93f80f305a2060c6b093631a9902ae0a4862b001a1a7c35084390156357c1bd92ed02d2351221cc00d090e03340638d5b25da350449582e51b9d02ae00684890906052434f86a10156357472492ed1a8605a62738c65066e2ce2055c43927ce0034244843508c20334063862b0dd6))) (q (ReplayFast.packedGroup 6 0x18c34f81c301c602dc386881f0f2a0f2c2d280ab0c4904060ff80370202003413a8cb68677085c127c2c7263d07fe080803703fe09d49f3800d0d3e33341279215165507fe0808037001a07fc13a8cbe83ff00dc080833b03fe09d60348275002e4f1a21cc1d501a910d601683ba83ff0c04197862b03fe003465e843506f20cbc0068cbd0c56330c66583ef00c60c0415680f305724f9c99386410c9e1a7c35386a108720b549d28289195a167410693dd0e9a207c3ca83cb0b4a189424492190b9e2d0221cc00d06de32d221ac00d0c56330c07986a11946113c45d8b23243207642448e26867718ac01b810127ce00346588def0676011c024804526924b5c0258d191b2e339c6f4844f031e37d42c48a48867700349f38cb104eb03cc9964215817a03042a841018d3e151c08041ff88d6118c71d4183801a32c42248cc3197a332c156846300c60de40b4c3ef2685040601b93e7264e01a40068df1020232dc70e8de71af2388c077846d0a4e05a470c87770bce24b419d8e1b26021e94418870b016e036c97b8cf082d3388c71f8d78820300dc034800d020232fc10893c6820300dc080816901de0ae49f380690d561aa43278647030606dc10a83bf0b7e07fc128418381de01a497b4101806e18ac0c193e70c56040421f832f086a10e413a4101855a04046bb443f85721184235946488734f9c21c8e5109c237ba21cd3e701c635c42708d88886b018ca2d432f890e0cba13ac0790c5637c49f393270c82193c35386a1016e1c2c418874b0b3a10d47288def1b5a149c13a44358c9e1904353859d016e1c3440f87950e1620c43a5873127ce10d421c82b927ce01a46f98e5b286a09542d285bd1c7a0fbc1e544398d42149c21f82758602083413a8231168110d66d885571ad10f661618624850b0194024807a84f714a4901427981ce081a127c00d196248642f28cc682971c3c05b41498092489a080d3771be500de01b8d631aa20034654825b00f2353a01bc0371c4a371c0068cb704b6367c03cc04924bd00f6022925e806f01e46e9860f00f200f401b81d503c639240068cbf25c612349c04079820200f401b80cf0186193c32386a100f20524143802d049e04045954149806e052c0ec8079020200f405e80c90e362cac20c86eb0e361aac35486a1036e052418084450bce28840f3d3af199d052e3238079020200f41df8037019e030c32786a103ce052c143802d1656093e38d85c12425052e292814880f3040401e83bf006e02f406780c30d4207540f1814b02d2106403c824f002e01141438214849f02f4064807a842b1a8410a8301049e343c2f28a1f0d7e363a127c6a10a4e4b646c48d030bce063451042159bee339c6b893b91be505a600686ab0d52333490c8cc719561794658827b036e4ee4651414b806e078c0ea8101007a060c06880bd0192193c3238077003217041f04101806e18ac0808dd30c1e39140ea81e31b06155c7244101806e033c05e80c901860034350814b02020a14143801704f201dc6574101829600dc3158085037a02f4061800d07b205a40ec8215049e0c0421a8d37195e37546b6805f01fe011423180e3016e1c2c4188731020205ba21ac0bd0192003417292f7194d093e05e80c9001a4bdc65842158d561aa435081b702920c0412782e51baa35b410a8ce2849f1a846998d45042a33420b4c14b0c5600dc0f38169049e1c242f4424f83f60b3c6dd4169886a1c24172854c829700dc067862b017a032406186a103aa078c0b4828504f60a1c00b8077010a00346578ca3198e330c6558449195a0184158846d089e052a0b4c03703c618ac0ea824f02d20c040c1804509be078c05e8694849f078c31586a903aa1aac0db81690602137c3508d031b12394410ac18d089e28620c1c00d198e330c2ab8caa82d337bc6b885571be500f60428037037a034499f824f268e4b9c0b48e1d1b8e386470d93a306f216d40c18d3f01fe08542f38de70dd20a146cf803d001e1b7c418870b0f2602dc99d80db160108563238dc701a2093c70c8e1b0b6a003465b864f0b921aac35486a10d822d4c293816b1c4629f40ec93af0369060e6e380d1049e386470d85b50c8e193c2e486ab0d5204dc0ea94231af2149c36085e71bce1ba413d818d036e29b20b4c03702d2374c30780d1049e393c9af86470c9e172435586a90d3e07540f18e490d864d94643830102d637b453f827b036d05a601b80d1049e4cfc04280cf01861a840c1816903b2111410a8269050a0a0c1438289041609e46e78d371ada50bc6c9837901fe063401e80db001e10e404e427985ca4f2210ac6470c9e172435082151b9e36fc6ef83010bce1b820b4c03701a2093c05e80cf0192030c350848b04f205a40ff8286842b0b9410a83011a711536a0785e8830700dc068824f019e030c35081e304f2122c2a6816982d237ca0a5c03d26a100de01b800d0bbe32a201bc037001a177c65b403782961a8401b808f056e0a1c00f86a7030618bc36ec0f708f203522efc037011e1a8415b854d84220a1a274c49f2411060e3508037011e0adc143801f050a09ec1418289029602140e4818301de07fa0c1d347267e003465f818304f2139607b82e788f60352108c0ef042109e6323864f0b92003434f8caf199a32f490c84e9198d052e3508037011e) (q (ReplayFast.packedGroup 6 0xf22671c0570769337e0a3802b249533669ae874099ab1eb422e4cd1890a0cba667c2c92461333624283de99971c643814cc786fe3316242924a998748148f04cbf88b2027a65ec479249532ee16e8759196f1dfc1ad4cb5828632c6922800e995f11e424b4cad835a1ae2655c0eb035e4c5a654c37f0769329e01683b6994b196c35c4ca3896204925acd26704792d0e0f2854894fb29f41a64b3f8672003a595c37f065d2c3602793169613121c1bf83da960301249124a7d85921b52537c375079529b623c832e9493011498b4a218f061a9250fc6d30a9d286636982c906a9252691f8590925b039c9b3492b8fa614aa47ec0eb26cd2346352878306b9230e0d481ab0d71210e1c283830cb120fe16e883d85da20ee3b187569073011c91248378e9620d63e8855a9063040c9d78146905f03d424b482788ba207e3d8874a903b1c8c40dd28105b920661f18520815301340d180a882db020c0b648178d2e4d62409c0db26a101be235806e9023021c9ee480f81124c02406c46d2675202e04193e086a31a5c1a8480780a6495a402c6a124c91b7603586dc8fff0704a2647fd8106502a3fdc69d26e91fe634e938e801b003490c47f380a608f23f8c69725611fae203924c8fd31a84930407580ba01d22f7c6990bdd17c634c85f08bdb1a642f645eb8d3217aa297c69b0a5d14ae34d852a82df02140b740a181060282052c083014909de043827682e302140b84175810a05d21e6c06307990f2e03183ca813b020c04e443d811210f21e4c06307910f4603183d0879f018c1e74173810a05ca0a1c05f028510ee044843a813f020c04f40a38106028a220c08908811b1634b86c486071a7418145318d3614c2296c69b0a590c1e34e8306860b1a7418246c78d2e1b1a365c6970d951f8603393308fbf209c40b47cb904e1f2a3b3c8270ecd1f6e41387f08e6320dc3984739906e1ce2371c81f0dc51c6640f87188f4720bc9794785905e1e8a3c1c7850f051dd63c287748ec31e143b047498f0a1d22396c7850e591f463f587e88f9b1fac3ed47c38fd61f323dcc7eb0f851ec63f587b08f431fac3d0473d8fd61cf23d9c81110091ebe40887fa8f5b20443d7479f90221e7a3d2c8110fe51b9e42186e68f2b210c3ff477b90861fe2300c77b0c011e3e3bd880e8f131dec3fe47798ef61f423bbc77b0f711dae3bd878e8eab1f8440646df90621b7a3a6c8310f111a9641f86a48e9720f43524731906a1a92397c83b0d491c8e41c86a48c7b207431e4721903618f238dc8190c791b9e409863c8c03201c300400f8dce003a371c6e3001d1b7e36f800e888b06fc222470f80d24f1a386c69b27b51b2634b86c88e1719e434647098d3e1daa380c08f24f51bae0479274815f022c057459d8cba1672223c091088d094e034825284a301a4128425580d20952143c08f050d0a0604782808507023c14146db8d3e1b6a36bc69f0dad0c4635083108dab1a7c36a46d98d3e1b62268c65f09a10f6e03583da80fb019403e40a78116029a056c08b0159051e03381468b3719742cd45a38cba168a2cfc65d0b3d168632e85a089af197c26b44d38cbe134a267c65f099d135632f84d480f7019403d468f8cb61a3a348c65b0d210c5e350831686271a84189430f8d420c3a374c08d23d90606046818082ff02340bf4185811a06121eec06b07b90f7e03583de815710bc05541ff811e07fa370c00d26f11b0633c928c870f0e1c91d46bf8092486a35ec04b2445095e03482568d2b00346634641801a3312307c00d198517a60068cbe8bcb003465e45df801a32ea2a6c00d196114a60068cae8a4b003465544e1801a329a26fc00d1949122e0068cb688930034665414580ce0512222c08501fa062c0b7443f8eba0f864088754836707549bd41b183661adc0d8437b86f606340c58f5086f73e140c78fe68153022c07380a8865f01ac1f0424783b2153a0f3d24f0a9d060e3f08778815700dc9db80370d3e1a841a78247015600dc98d832f04e902ae0c1876d006e0aec34f86a106ae079498d930b0d561aa40db80ab06f6079c537437b806e1a7c350835703ca0dea055c00d243202aa0c1c037263609d40c1832f808a00dc15d869f0d420d5c061834f25be1af20c1c0372636355435586a9006e4c2c0db818326360aec34f86a106ae07941a783271bca0b3c1978a1f04de2832197c32f283e0634681432f8d3e38841378ae90a822b520c1c03705761a7c350835703ca4c6c1bd41018ef61eb2055c00d19561db435586a9036e328c0c68a6e80ef20bc3974037815601a401b808d0d4201dc0e9870080ef02ac01b8077001a32dc080806924b901de01b80ab00d24f1c01492c902ce1db40c18017017a01da0c1c0ab27ce00dc0068cbf1962060c2f38ccc830f00ac1dd4183801a32ac0e1808905724f9c034808d0d3e1a84197862b03061694312825101a200a40c341ff8d424f4a055c6a1006e023405581d3030e005400e80f3001a07fc03b8cb683ff1a8404681d3030e005400e92ed03fd09d60068cb483ff03cc03b871a815700dc055800d03fe32da055c037015607fe92f8101808e023435586a90d424f0205bc23523fd02ae976871a806f04046ae803727ce51041978d5b06f211ac1638d571aa60ab40068ca9264e18ac6af8d6307de02ac13a8d4c8157) (ReplayFast.packedGroup 6 0x22da984c6090dad40c60458013011e009412182a69e973d1c7a5830120614c062c692fb8f4a1d7297bc11b05bd4bce08a81b8a5bf479c27c88c0a07717e44664f6d9fb206347a14f579eae3d9c1728f6ca063022c04690311e953f763ac82dc9ed315a42c64887910e0be27a3c08f1ed23d1c0c6818f1fb93d1e7b4808b011e3d1c0c58f7aa067031406180910d3e0d5c01b486990d24e7490649018bf22402443c88706420dbc6a14fe1823e0b7c972888c9f6f17fc35248bd886e14aa446c5071113127425a4887818a009498f92e1111a221c4448023002604ac05c92250186046c42d887102d63f8445e8fb704024b7a7f0c0b90026489404690331d2a097481d4fb785ca09643fd48bd8116023475a8e6705ca064475c83671d65222600980b9244a21544448891027a224444980c70186152427d85392109221e011801302564b84047808d117a221c42a82df0eae1d8c7d788909113224c06380c30a2e2224448854900e604f429c8eac917b008c009812b018a009498f92e1117a4bdc42d48bd8046004c09580c5004a4c7c05c92e1018608040f78fe0911b22f4446811b024221a2446c855023e223245ecfb70046004c09592e1011e023443488bd05be1d5c3b189071f5f19d409e8faf05dd3ede011801302560314012931f01724894970808f011a4bcc443885505be1d5c3af87630f723edc7f092fb1cfa04f444852fb82a6057c7d782ef0c6a12d27f0cfdb1f620b941b28fe09f6f02e406182009f5f3edc1808faea53719d494d52f7811a21c416f816b0eae3ebc7e4937305ca0c12436c50710d94bce01180130256030c05c8201018a009498f82df0ebe1cac3dc8e1d10da141c0f781651fb609747f752ed8ad209bc21b85f0a5d712d4973c2df25cb1d843e24d438116008c009808d1a8606c2971c013004a08f2818d2df05ca3ebc81881911ead4b860618023028d4b7e045808d211a3f240c88f66a5b335b4153508f8f661dca7e5c72f0f4a162a7b4c08b011e02347b4908f03223f2a966c2a72517004c01282429b7f36fc2f646f18de21a127e7c69d0e61089e34e82269e97022c0468f4b1f9d3dfe33492cc9e973d2c7f0818f1efd424e94588469f9f3f3c84952d78de20bba966c2ef25631a1c378c6f1105949ee29e852ca4eb00cc03a93df0ff93dd60c8818b1ee949963ef8846a4c3141424e8de59bca1c8a6fbcdf709653f3e7e781911ed93d2e0c5818d1e95497680b90ab031e3e8a92bc2b924390a3e3ac8731051e0b8a926c6970bf2182c96642278bf209bc41993730605089611282270cb148ee8f084f90a7248c63ea92238fca157290ec21704a134f6235837907a234f4220521981e60dbc16a521581fe38fa8f6c08908da1e8a857c04d20f303a414d9366a0e703cc0eb80d4a07303cc81bc1d901a93f9e24383de9f0b0adc1404f4d856e4c42730cfa70076406a420c841104139762b485909cb7113c2258f4c9cb34e748f34d659aca0f2272bc2f30d213956019844f013d3946293843a9c9f101c1fe90789c9b014c0984e49838e03fc0b74e47a87a1242722c7d10e95328e0218ca29c87023c16080d48e2f100425880750e2e049271fc05f265538f607d818f038e05bca0481429c77083414593d69c6f11cc2d583ca9c6b076c08581469c63077418582c1069938ae31986c4854b0a94713c0e926cd1e0694087809c4b0dc40d386b89c4721142b688149c43112c2ad4d9d864e367270fc5670b19387624d84f1096905fe3e88848826b04140bf412f826a00540974e1b8fb6200a70cc6030d710ef632d83230c0a1ae21d9c3b300320ef270bc64f0d71384e1c083b49c1f4a34324859c9bff1d8416e4df78f721d2a6fac22905b917be2fc88330f2a17ba6f9c33105dd37c639787b30be137be329859d0b36015c1c183b49bdb1f942ad4deb875649ba6f4c53d0a5d379e3eb8de58f7e12d26f1c6630d0d377e2bc8577005d3766165943e9bab0c6c35c4dcf8c3e03526e5cd1d06b9371e41291e69b7f1ecc3974dbb864e0d726dbc6a50c621a1a6d8d39d0d0536b63d687d89b4f4e743434da38e1a367e6cb87d69b3b07a41b84d97904a1a1a298c49d0a61364e160830b2709363e044846f0f45362e04580e701a9362600a823c9b0b0dfc209924a99b307e466c809c9b07014498b4d7f80a6090a6bccd7f038e35e26bfcd7f206e073c8574d7f839a07240e890389af3072c0e490729aef4d743c942e783b203d41734d71832202726b6c65d048535a601c83eb0796359639f80749ac7005498b4d618b561842050c0dd007e11640504d5f80a24d9a6aec42300f9356e31486b89ab30da46abc0f3040d355607980cf040d354e35a862e9aa314cc35c4d4f87160e2432c4d4d810e0ab49874d4b90860ed26a4c36d0d71351e0ea82069a8b11e41ed4d43826214cc0db4d41854a4d9a69fc61d0da934e615d80f306d20b5269bc41b00f510fe21f82909a671a749074d31805204aa697c36b0d7134a601983fd08b2349603a8d23a7be027a68fc04d26cd346622c84909a2f00549124d15857a0b5221cc0670871344e079836903ae081a688c62d0d71343e15793449a17034c24b4d07809a4c5a67dc0e9009e33ea681c301039205ba3a0d3130e8207e267fc34101a9139615d81e509c933ee150936699e307946674ce786ea))))) (q (q (q (ReplayFast.packedGroup 6 0x418441a93df0d8213ec9d753eda7be137441a93e700d201ac8a6825d23994f9e035806700ca3cec75684dd1e514f8606480bb00ca07d41038ed2a7bf20d49ef806700d201948aa8ef520c2055c43553dfa51a19e49eec24d12314f6e33b854ea6ef3c2c0aa8e9e906b033406493770a9e20d28e7d0ef239e3a1c033806527af053474f51cf80ce43bc0328ec6a1df43bc0a981591f7143be7ef814f20814226754814d1d1940be00e8011026120d681780c9017620d48778206906b20d4817806521124dfc79b508980d2019c8e7908920c14f4e0a990d2a72f032405d91df840e0c8410051cf82a64e5a8a8c06700ca3ab48ef8ed2a113019c844502f906a4ddc06680c90176145c2a79151205e2cec8e7502f819203342a7801d002204c40338065205e3ab48efc14d1d2140be033902f02b23f02844c25d2111473e03380651da640bc8235151906a145c0649377019a153c805806b20ca477c8a8862b239d4f3e786906f029e40628efc0c9019a153c0338fcd123140be805814f003a0044098825d205d402e034806700ca00740088ef520c2053c098900aa2bb473c8ad914d0b5645728e7d1df239a16b48e751df8b5e16d48ef515180d601a48ed91c50b5e45429e4c06b230920d69bb84ef019a032444093c9279e1a3c326886b0a9e4f4c19388350fe14f4e8b9833710b20c64188837102ce07a42b087e510de1f5438653cfa6ee220406680cb019221741aa83310a9e45ca9e4d37711021a2c277866f279220d436253c980d601a430485c710ea182c43c53c786621fc49e0c35b10971e0c4254835906a21229ddc75905bd4ee642f81f511a93ef60a981591f794ede0fa88d6a1df033405d849721dd4ec609e88e6a1df004400f93cd21dd4ebe1268874a7571ae429983b4a74f01ac03483f704ba45229bbd37720cd4e5e0348065218f431c769825d21cd4dde9cb937705e54e8e1a193a18a921b629cdc06900ca3fbc7ed825d1d014e6608f92e726e94a16276928509654e5e87793938022007c9e682f2a1df01a40329393272e3b76877825d1db94e5e034806504b6097c778539380d2019479c915304b244729c8c6070b454e3e03580690c2e171a9c6c2591e714e160358069270315d42e2537f819a02ec24b537989364dd49429278a6ef18ac9b25375823e38729b2d2970cee4d8e1b2868ea5b31ac496c535fa44a005c98f40058df61e5c1f883c9000a01d2956d2ad06b94d6e0ed8146a6b30dd41f383c8a6a714cc267478f808a1e3a978c04b25e14d4600c8021004e00b48f284d2a69b121c1ed534781a20304103534387024e5299fc223263d184621e86110eaa1eaa0bac52702e94cf602a83b70776132c215478f81ca01ea3a8c2770ea21e3c308533b8762014c2d053398e5e1ecc2f553378f661f6299ac7950ead4cce18c8310a6634cc44b4811f14a94cc608d812113a94cb67fc8ffd09ba3eca995c8230fde162a994c67725194c9e35083190d714c9630b93198cf61b5298ac6650d054bb62ff845c94db10a4536842c896f011c90d439987324b7c25b863b0b224bec16f52df8f8a4b0e3b082e0a42b15a42c5519f8c6a4baa8b2c63b095e164268fc6b50d6606dc68f81b4a2c315d42cd50ad8b9a159c2fd858b08ba1ec43fa4e138b3a166c02b8e12a07714f42954faf874e0ebc0174187802a061a7afc33106b924e602880ae922b3b9c89583eb2259227e892912f0bce44e2436c2cf066b0cd443688cf113e40ec96f88230e62234e34c88cc9183185c317486d866a221c34780c7018a19e433b9237118223244698939119a1894305919e90d31f1c2764335866a221c048808f10da22e449a890310d2253a483c673115f15b49014883864e1c2633d870890db221c4418f5f1f5e42b434e88af120e22c44369161093a24528b0c08b011a3d243a581e90f7206c408a84b4a15b0c8406380c30116023c0468533036e1524856916506020da48b94faf910622447af8883110e031c061808d122a15247d750a38bee4bb27afc88711063d7c34750778ace480a7afc677124f245429e89269107221c441906712713d6e83b8f5f08963d6a83bc44f08a641da441c8871106419e33b868e9107221c97080c7018a030c1ab854f1105419633c868e9107023c04690ad22e60cdc1808883027a419a49cc5390a8224e2819c37926193f3609e906e9f5f05ac8564f9f804a4c7a7a4ce450ab92406902870c90d309bc21b91608e431c8442bc7b909650cd642b9033066a2404434491f846e0b72486c43723c1240634e890110aa483441187310bf22262480c69d0116023419085330372045494f8533064217cc96148698d3a21a4282890090d321a42fc890c92031a748f3882311621cc219ad2e1110e0cd442b455f8a921b6a19ac6690d3a02440458081011e0234458874b0e621f44411920d0d0e13e448f826f044e428c8328f9f22c20cd41998095031a4854231846d0abd22c62ff8900915b182419386d690af4b8442b88ac910b3f7c7e6818d1e91215e44392e11162215c299888502d64c5242bc8b1011a215c7d7888502d640d409e88aea62b221442b80c30172023410081ef21213ebe045808d064206e408a92bd241922b642b80230026023c04688ad0262047c16f87570ec63ebc4575311916e229a987c2df0ec220b434348b78bee) (q (ReplayFast.packedGroup 6 0x3b262ab8ec8a763064406d809ea05f1c6439948ff8076036c47f500b8ca6135241ac06500d63c14032806b07c64dfc79293b12015171e1f180cd0176125c2e3883500d60194964902f1e2d4b268148f2107ca3ce2817cf2507f63caa814c3ef27b5409629b80cd0192019c0328021003a13849ca92c909ce00344894835a04a100c1fe883507c601ac9bf91c6a04b20d42e3806b284640868d5840923613a3630191609d17139c435483587ee0fc41f585c707c6033405d84972375171e2e383e3019a02ec01080111d160ed4265902900ca0f8c0108011076a132c06680bb106a3a32159c2b302d93a2e0358065284640bc81090251d1550b60cc9316a05f40bc2e3542b84de478aa14c31d0301509e33386868b8f171ca119427282e01ac0328f250aa63c9aa13d41300d64e3aa12c3f307fe3c5a981c0cd019600849ca9303006d508e1f1937ea8430fc48c9541f880e4602a0bc06b00ca504c92c941707da3ce2a0ed41d235a102c8d8541d8802100c8e5541987d60fdc1fa91bea82f01ac03292591e79505606480bb1675164e97d8592a8270fd41fb83f123b1503e42093aca81b3cac1f38f20a6d34da416f53e187c64f829ffc01d0022197c09853ed815617a273bcf2f08a639da817c4cb205d4f86010801107694e3e9c784070812472a9c7d1c30816471a812c409204940a61f890288427084c37345c787c6033405d80651d92171c9c78e8d892e3a329c7c5c71d920f8c0358065271e4dfc79253db87d23c6a9cdc5750b394e3e1f180cd0176171c24b8ec905d601949c7939b1e694e3e0328ec907c60baca288f1b07d23ce2409c0851025363e6c786f48b8f171c76483e3019a02ec035938f27b6102c20193e105d601aca28937f23554f8624b91c2a7b70f8c175939b27b54e3e1f182eb07d60fdc1fa938f0a4246fa9c7c3f507ee171c76483e305d6033405d9451092e47622e3cec907c6033405d85c720530fdc24b90288b8f01ac034900504ba40922e1c5c70c92170a84bc3eb22f523fe0c888fe9f07008400893b9076d3dc67b89097031e3e0a7b8c19103163dc2764cec90812101c9c783e327b70bac035852123954ee632e8e18a76f198c3624ec985d63b249cdc50f09ee2482764c06b271e01947648f26a71f0bac03283ef07e20fb440c8f3ca0fb19ec9c74eb386f210ea73fc23505b939a67338e811cc6063473f4e679cce39a40c78eb29ccf06440c58e669d930f8c17585209997032405d82071da523fe04f8ccb024922867448f0490cf01ac0328f0507de3c3a41ac06b00ca3a4c1f78e8a85d7032447f80bb10ce081c9f6907d05d620d40a9814f1d92145c46a939b0996228417192238eb2412e3bf835e9d9320d443382eb029e054c06488ff0176081c00e801102624e6a50cc7bd244520d6175907d019223fc05d8867040e4fb40348067106a412412e903e906b01a4033801d00224ee40ac851702623f0c12e8fb485d70324066806700ca503483e80c911fe02ec433820727da13bc41a848d00d601a4032813d11ce235c9db8517084e4f8476a8ec51d9a0e449ed85af05ca0bac8258a191d9141f606488ff0176219c103883520fa4e449db813d272701ac03380651d5e0fbc752507d80d6019c20483f120fa054c86f539180d6019476a83ef1d994a161e18f2aa0c708bc477c5f91039219e41a900b10cd22861148235045e23bc9c888a090cf4fb42778835091a01ac032885f0a2e109c43588670722126c25987bb0fa6218c437890d10f123fe9f684ef106a123403580650042004447f9063250a217c28b842710d6219c1c8849b0cea12cc3dd83bb0c064e4c2ce88790aca1a64373528591fe402c41a506391fe1a3c33c93db10ea4f2403490632269473e301859aa2ef00e403a839f0e9a1bda805c48f10c53b4e0338065239d04ee2f986b8827304ec09c930c9d130fc41fe917691ff4fb406680c911fe145c744854920153a269f688ff0a2e01ac0328835091a109c1c892850d164ffc00e801102620194a078ed306ca0b947444ed3a81e053406680c900ca0dbc2a48ed2a81f0334064806700ca50362a48eaca7ff0074008813100ce09749ff8fc306de056482453ff803a004409893ff00d20194806814f1ded4ffe00e80110262019400f940d270a090c9ff814f04b23ffaa06c13d27b94a169f684ef0d1e198433c93db2792402c82590638b5e4672825c90b1232126c09e928491ff4fb441a904b20c6019c9d883f100ca0fbc75783e51e421a2c010801111fe4e141dc84cb27ff3a4c0a6836f1da923fe03293b107de01a41f88ef7091e093447f53b180d601a403280731dda3cac12d93931db5418e41a80650d1e4f6c9e483f107de3cfa825c06700ca4ec403493ff20b2418c74d825f2726412aa05c6070d714ffe03380650022007c12688f10cf24e144778243046a415c12e8e98a7db20d4246806b00ce01949ff93ed08564a3442f93db11ce04f48425409823e12ea9f6d3ff106a4fb403580651e760fc48e44d6986ea35a29ffc835091a01ac032842b27bd4ff697d82dc943328642e353f5a0a63b7c0a990baa7db4f6c9465061a0be054c8624835a0c24f6c41a928ca7bf4f7c27d851111cd4f7e42f84f710d54f6e06680c927b5418641a806927be4f9c830915504ba47729d7c74d07394186034806727da) (ReplayFast.packedGroup 6 0x117c1459412a5874b0c35255318e5e1ecca94552fa73654b69ec85c2aa4317d4a905431805a0064a18552b81a6030416a55298ada182c2f5552781ee0b52a92caf9046e0b82610cc210bfa17ec5604c2195d617fc6105523846e504aa90c5f90bee2af2a18c38f070250c2a8fc1f111a1547627c8c38aa374b0c3fb5519824214148cf53158b964c528cfd19f261d545e33185050d32369aa8ac4f118211d6e198875aaa2717dc2fa8c22a53b182494e52bba5761a0aa88c477090618baa60c6632981490e1c092432729543e11a8e1ea15b123c8565165a2ca12caa86c64d0fd1542e23b9394aa13172c34255078ebe1d843dc86a50c7212e241ac5fb106952962fb94a49433150450c8e1c9bcb126c6f25505873617ec6fb55038a823d22a80c425009610aaa25d44b0db153fe24f9202a9fb0cc462354fb83a6075c18954f9893a126c62e5289a512528aa7bc65d1ba953d611a94f38d3215a42fa94f1a47e1632a77c6990ad217d499c54ed89f23182a75c16b147537563508dd4a8ff51fc51554e98a1e144c4db54e781a20d52a72c1f112d9538e2a08c5ca9c31f949604d978cc6365aa6fc31f1949372e1948dcaa9bb0ee447c48f5877223d246ac3b911a923ce1dc88f2a9b7199ca1a4ded8faa37b2a6cd1e118e1535e01580190261535608a82dea9a7126c3ef54d1823e0b7a9f2d3e50d0d533e27c8c34a99b0bf46cc54cb8cde0cc436352a1a5420c0aa64c69d253d531e3dc87f49b3f198c2828d9f29455236a468846a98b076c0858180a98715b494454c18a0a369a975c4ef25d552fe11483910b411d6e3ad82dea90f1a5ca4354bd9942322434b94b4a88f511c40154bb8c7637c2a5cc575295d52de0f88194a96b4814a5154b38a724de2a58d31f0b8552be33c85bea95b1d5c16e54ab849a0bc2a54c53d0a8230caa53c121023e25c2a3ac50728e952962b68df0a947127481d52238242488a92cc6771a7d1fae92c87ea92bb048408f895ca943015c121522383e2488c16f549fa44a109aa4ec53d191102de2ea80b69a3b0d7c68e86848fc715843e987e2a9374a043eb54998032090aa4bc63f0d71525618392a105b921064208686a9271f7c40185f0a92308642d0548f8a0613c45eb4dcb9b96479aa46c8252759522e3ef8802a913074c06a54878e62208c9d654858b5e4b22a41c4f118e937c634c8df0a903140c2828beaa8ff07bc4d2547d82424b7c25d547b882e170aa3cc6770db151de281850509e22f62a3ac50309e226caa39c4f913a14f469e886c6a8e31a642fa85691be151be34b86631b4d51b69ce8688a8d7199c6d3546985ea382aa33c49b120d50d627c8da69a9b07c4722461188de18420e4c1c91a9920d62e58834a5b31ab496c400581c20012856c397215935862398d6080df0384037541d8caa50d2a09c5f528254e3e246938e999f022c667535f85724d7a814c3f720515066a0c941c82eb072c0ba4cbf81ba32fa839c2bb20e535c601d8d709a5303746944811855a2042407c46b101d2036031880c901700cc40554658442094a841c4632105518e0ef8180a76300ec9d84e5d8bea3972a30c3310fe135060758d408ffb03643fe47e986321fa2a2ec6a1030a00ac98380d1272a077401b50258192019403585e5019a1a7c81285510d294dfe0ef937e916f17fc45b48d38d3a234aa2dc1df0dd132ae0268caaa8b30a040169394a8af122416180d4a8ab12146c254518e760b7aa27c4f10965513634e872ea89719341875449846e0a4aa23c8250d09511610b931ea88719b436254418c964a32a1fc5cf046217f470f543d85720952a1dc5cf046217f4a1cc2631c3e1fbc3a2543780520054121543586220c5c18d8700a86719542e243cd86ea0f32a11c48903ca287aa0bc0530265504e1cd8e5ca71f0fc48105259a71e49629f0d255052e20123f5d38f1e721fac79e5393978e048451d538fa8264e3a9bfc111258d333e03280e5199d4cae211878e9493039452453038cb2210c96ac57d005d4b2633192d50d89420e1bb844b08753e0e1ab835506324952375c21f0dd53b261178235141d3a2e30282d492170fe422c803f08ca0dd427d93590f261d34283839c90cf021407f81c72619162e2fd858a906b19942b3932b0d09206628284f91209171e2fd91fe8773019c03283b9106a0f8c06680bb0b8e206424b8ea890330ee49c945c780ce0fc41fb942321050ee62e383b9029e20621dcc3b9106a0f8c032937f2591147e24e84b287733b241f1941710ce20d42e380cd017601949f08819029e3a2c1dc851f092e3b3a28fc4c707c63e0a1dcc02100220ee448593850d16147a745c06526061492485c06900ca3a2c48585af26fe3bc2485c11f12153a2e032937f1e71206641a8e8b1032505a9f0d41707c614842e3814d106a3a2e74582eaa7231b148f986869d933b2441a941710ce4f8426383e327224c0c7c1d3971f054e461f893909c8b39142b15431847a168266cc19101b63362a17c2eb10f9505e41a83e326fe505aa0ac2750d71219ea0a80652846219c7845415906a0fdc1f883e3019a02ec24b9196a74f073c2738142906b20d403593a707c6033405d91870812125c8c053a7a82a4e9a810d02107fa100c8e353a7906a4e9c034806b2186097486f53a79d92508c41a806b274e471a9edc32d281d))) (q (ReplayFast.packedGroup 6 0x1c8c397928107c20b84149809325e5444e34d92b8a15b1cc48254f8f83e251440ca4a1989e22862661c5750b3d31ee2a092c08f331d643e446318fae17263e592788b8f0e04223438f8f961f5a1c6d29f0c624c3a125d36d090611dc6cf844707020e3c1b98019005a4db424184770182034c92d9113085e14ec9b3824505023084125943118f60e34a57949f2afa1a6c6618c0f18d231bc8568bd6871b30846448af7192a30b4650869b046e1e6429e8f8f2235092e88984470a763084016936d01a60e3c015848301a2496c1258091085e50c418c8c7b071a060494185c9064e46f46458ae518fa30646418663046e159c2e585c6a37b1a6c41987d323c231dc8de95258a7a205a1c6c4470a7630841c0838d0a66135408a95250d2e4a7aac1caf90bfa325aac0c6051ba94bee97d8e1eaaff13e42878bd6aaf717f45665575893e14aa879d0f304ba3b8292cc23724b1538e29e94e2aae70cc4364475b823607b43ad556fa3c231e2ab6cb9d06623232ab3c53d28c1498633786ea82cb01cc0b246eb8662205a2e4d5650c9a172493086eb058a0c4aab2d25506220b0414051138496444ca88936d088e0e041c6847709060b3cab286b30c5d5596a90869909aa557608a929eaab3123c2ad553d84d237c2a99c1672a530c9c1894d1d83e23472a18d52b26d946ae20283ff07e646aa92cc723189f4a043ed82e1189e164287bc055076d02de33180b69857198c3328c2aa1db546c72e4c4f8722045426a40b78ad202da125c44721ee092c29dc6032861092e29d824b180643dc56785ff18861a6c6258acd846e2072125c24b0a764db42238477090600b400c951722260b3c122925b26da111c1c08483071e52bc069802d04a2030423b8019293e0b3ca8b8bff24b210bc6278acd21da31242eb8bc8a1db1a64a984c4f989e301c5698bcf18aa0e5c11b824d21d92b3634c95292a623124aad8accaa53313caad8ad2aa2f180c3174bff8bee17d45ff424ba22654441255491a9220a02a88c603088e0b3ca1854478c9a1712629c5f52add092e889824b0a76496c217936d088e034c241802d005600641c782cf0502511c62d8c4d29de182ca588c52a88f19a424182cf01824d9c06880d3063210bca8886b3288e4984326830f24aa0c9c0c095170eb20b7c08a83690375545e3b282ed0492170aa23c2cf2a421a64a2394c18e464a04a5ac22f05b93e3e22c8f8ea88f2b2c56994471599522e29e91fea8b31bb434254478cc617d42e594472a514bd68f08c3aa5130cc465d5241893e30ea8ffd52925ea4c528dec6650cce31ba29dc53b0496444e9b690f72a55442e24d8c62a1ef4db4241941b1b3f18143174d618c065562125c34304961b6a63dc31906861b6ca2584830c3e516257ad23f242914eeaac860526da034c223802d05020064301824507020e3c1b9848308ee03042f9925b085e14eca578af518f6367c34b91bd07361e6457890ad293e2ac23ccc2372226442c88690f724820fbc1578e371ac21d563aa8798a37b1a5ca5a8c189b3f1a5ca5a8c7c98f7322c64b8c2f2af61a6c24e839b084a13bc6fb4af5aab2111c1c7936d0906496c29d94af0c0a0064301838108ee03042f9842f15ea1a6463d8569293e367caa991bd093a19bc94451bd95c642b45554d9fa916367c5db955b0b9a305a6cfc699296931ee34c956d293e31ec24e91bd17ce0e542818df695eb181430185f30d32111c1c7936d0906496ca578381003211dc060842f2a7a54cc24e949f15ea554c404c907185514eeaac86030c0a17cc217853b2ae655d4a60453b885e55642f986050c0614ec6cf9517101247fca515261a63e17226cfd55d1b3e559a29dc42f24c21a6417f957f2a6614ecab255338d322ba4a998c1caaff371c64c5261a4c25592abecc7d1832320c8568be0aaf7325c6178c9d215a2fdaabcc11f096952462bc9490aaef1b1494e855aa9831a5c5728c7d191217f4a6055739842322c64b8ca1185e1a6c24e85052ae555d66cf94bcaae70e6c6fb5571a63e1712a45cabb237a2afa57acab515ea42b456251bd893a1a642b6866b291654a263dcbdd237a31eaab6cc15183e14f4335956d108a4c52ab7c569046a1632ab6c56d093a1a6440a556b82ce09a492a55698cca369a98ac60b0cd61b128dec60b072a123c8de52b9893a37da8ffc5f50d324812404d56915cd184e40a92b8846308c48ff453b8a0a17d424e869929de51c43918833055e20943df87d3262a12d42958531023214ec29f861302de4c4c4045567aa42559c573955d2ad3554c60d55678a0a51baab2cc9915f6554c61855638bea51ba8cfc11f233d54f66408c25093a482429c8c6caa4b322c64b8af92a4a1a6ca9e556183e21d6aaafc16706254986090869924c217e494f52618d322bbc57485f524c1557634c8aed18fe17e4a5a555b846e53ca053c0e7014d5566a88936caaaf1a6440e535f81de4d7aaaad2e70975554e34c95328afb15f438755518a821b12aa7c4ef2651553633986e6aa9707d472255498caa2012aa3c56504521672aa2d2e71c39487e079921f05a954eea9d874aaa87047c4af5541846e54fe9f891e6aa7b17f491e553b8f724dd2a9cc65b264d371e39185051b8d54de33b86d4a673182499c5535a7fa1642a84c6652a1154ce1cd85f70e961c8ca3887b10fb6) (q (ReplayFast.packedGroup 6 0x188c0b3870d0d4a1d84a5a8ab882df38640b7958f2bf624bc2ff8adb29662602497cc0f2966272a0b7c6a1063a0464ac486031286386499484ef233e310c5cd892f12624b3c0b78c611c6a067c4f7813d023e3434a9d52cf983257ac5f0877f0fca123c2ad853728f24936193835aa33f386418e869b0e461d2c31187bf0f9a059c3868e239872072c4f24defa07614f493d8437262a30024a1c1191c320c7430189430cf24e14746939b00ae2d641d395b92bae56da5acc0571bde4bb411e4943863a250c8de8e191c461d2c31187cd02ce2d646db8c87188e519c6324db78e1a304cafb8c3c96b31d2c3e68731108a2d646db919f1732519c5c5519f8662532c364860b18bd388e8de959d2b1e57ec2fb85f90a7a12743378a97157e388ca304e2180ae371e96783b49b6f2b246208b7f29fa49325acd03b24f614f421b946116d9250e70c831d0c0646f45ac87310e96188c42287cd02ce250c645870d18ed250e4a1927b173655cc6304b59a37a5674ac795fb2b1a127429e866f28c221143ac88152a8e0b724a1cc432ace2e12454c66b17a92236014802d09552016aef86032a92167402b8b588c47577c301859d0452207229fc2170b8914c639888450d8912961a195a887271a5c34c8ca08397047c446416fabde552416b82d91f5d048e30e84930c5d04660e5959102323864622812309e2318a091cc892b5e442c6fb890707223a346424119ab5e56443a587b1100a127408c9483024610dc904855308ba12c4ae14123ab221c8c94094b515850466402849d2b5e56443a587cd0f72444c25a81150232048c2988b3f02de2b0c21b91e115b905bead795910e961f3424e83910e464a0418e818905fe241c45491f7072648240b380850a6e14fc252816f0c9a1ccc4a1938522c21acc36a86d9036a06e431086230696362a4a1c943297d22a64548c28967f56bcac88723250252d457b4531900a56bcac8874b106647c43e6831d167e14c4aff8437294655ba59fd1132b5e1d2c3e88ca1185a52f429e8e20900b3864ad795910e961f3462b8c05086e4bd20e5c1cb2b1e201428294bb2b1e2b94455cdb70ec252d2454c5752af9201670c958f2bce530456445738a1a467a0e5cdc70395129618e8804894714dc36c428b8c064e6a0e5c69b1c320c740c495fb2c0a5824b0584372c1a144c34d872325020bfc14588ab115219a416e929f0082072c31d84a3094a37c4092820d167d072e34d872325020b74020874b0f9a480c2b981ca851710dcb06869b0e464a0441987950e961f343d882dd04520a2c1c8859f0aca1924aef85eb02ce182429785370da9583634d8e58ac1757ecb055609ac0a3864afd869b2c1a10dcb0494c115a5583634d960ba9822b3ab04c31d2075581e3868c38ac0b3864b01d5fb0d3657f6a608ab68ae307d41af41cb8d3648243ef91f7039615c407e95fcac03127421b8503072a123c259845d0f5a1f02a5fc6e3045a0b72a5dc6991cb1371e282869b1b8e17cc33494be9b8f1a6c6e346ef8cd21bba22fc6030b450a2e21b845d08be154c14594bb0a5557fe6168c31207619bc29e827b0bc61b12a5fc49d0d0e208c3ac87bd102a0b7428f8565297d1bbe377851eabfb05bc39a800ea4e749cc34355fbabf617fc2fb8aceabf7300c2fc8ab6900b577c40295650b42005c359892cabf31274296492d836a24b40dc4531a4f614c46188437194157de24e91f6abeb005c01683b4abd71ef4398869b0c721a64af584b2abe718742a455f1872a2fca31acda70c6a37daaf7d5df100a16728dec699237957b66ff8db6ab1f563c2fb85f9157549ee24e927aabd31744af455eb98320e545f055e98bb22f22af3c69b0d32310aaf2c50f179d578e28989dcabc319a417655df8caa15e4ab255dd8a1e2d7aaedc49b1bed5766046801b2b8943968ec90e50aae4772aebc02909564bb2aead5b5061d51dea3b95bb13b613ec61d55d38a824de2ae8d24b0b85527e33b83432b424a5c24485490186527aae7c48f2b2d57369b695cb8902120ca9b55c98a42133aae3d367037557161888313011e56d2ae1d5af253d5706046808f062556fe244922aab7b27c427d8c62ab77144c27c850f136556e605c80c3040e350aadbc31d2b6a00bc0bd9564ab6b0b5c16c802eab530c4c188808f0c9a56a2a86d50d2b4156ce1a18370ab63279421b89c284f306d413c81b8ab5f1a6c34c8c88ab5b14e490455ab8d361a645cd4db7905a36daa4fc1df293d56a61a195a7a5060c4c16186d6ab4b034c2a455a3861e1c0432c55a186861b62acfc43720754bb632e86a105ae15e432c481f903e4bb2aced59d0bee17e4562559d95f217fc617559b8d3620cc3e987230f9614e48f0849f086e49e44e7559989f2143c5ed55978a7237b48f05595a3de31daac9c5112a955646ac885f70bf22b0aac8caf70bfe30b2aafc2692abd3866299831d0cba1a8470c518fa31e45f42298fa4ab1f2b942ff8c18ab1b2a842ff8b76a5e71264979558b8a822e2aac4c6031949561e0b38310ab0b192c25f928ca7834f0436354438a86510aabecdf50b3d55262cd95490b4554a62e285c129ab121c925549f819e0794941503b8d3220cc3e9872f0f6614f46f4903b02ce18ec31a85f1102e09a4a945431822a4c3a979d4d509a94ae610e823ca37b1a5c34d8c8a8127) (ReplayFast.packedGroup 6 0x1e863d087f48dd7046441395a3073246f418e890d0dd62a6ca718af89537309464b95c318d91bae6408c5d29c619b4375490d97462e9c5b9959f172d209e08c8399104e568c8de8a9b16b2243429e8af98e622114a30490da37a20cc3e9926115f2243456f5261a37a2b325acd5a3153646f4ad186a50ec22d64ac44b7b90661f4c336827b0e192a6e8de831d16f62a6c566959f15412a6e5bb8b6f0ad219b4a7f48278232568c1cc91bd104e2a6cad18e2b9c56498254dd1bd159a2ba2413d1bd173e2dc45cd8a9b046e523c398872f108a1e9498a941317322dfc413870b16c548c627d923123c138ae5ac949e975f1c34a9986c896f72dec5ca8b9f2b862eba365c53d0e621b2c4228e2a8d9714f43988833108a1f4c3ca86cb24f617b4193955eaa6b047c9614093846e024a951d2a305b9527e29e854113bd523e29e958aa66f182c54f51f78ad217b257ac69915e9387e34d869915c9386634d869918f936ee07681ba96bb4abc3c082de95831d6439445b7849a16da4d9d297091251e23d8c4810a9112ee99b85ea87330c74a4f81192b460e6425d8aeb29821a6c63e44bb873212ec08c86990f62568c4d98ac1091e564c4f58699091e564c3a587cd086e47844f04ac1ab4647da4d9c6992b462dcc3a587cd172e10dc8f08b8c8f63568ca608aac8c6f173470f439989760464ad183990f6226cc5ae8ac10c6e30641cb8ae5046e54d25aecb9b13671a6c4d98ac18e464a04560848f2b26247c4c04ac1923e2b024d9cacd15411ec670c852f8d362f821ccc39909760464ad186990a5e1ec45ae89b3091e0e5c39195930fb6397411b897a96bb1a6439192810fb62d74413c3971cba08dc54d47b1823212ec1cc852f0d32568c3919281123e2aaa297c6992b4614bc3d889b3091e0e5c21b882693671a6439192812b121cc43bf851103ea3d244a1c5371b7651e23d8c52f0d32568c41987230fa64a044a1843723c253bc30495370a6e1a64aa78f4903ea26ca297d5a30a5e1a64ad1874b0e461ec49408b5d091e0e5ca38c43708b92d7648f8a968a5f15a434c831d16be2d7454a8533046e1c8c2978657189d0e6625d8398a3ef530455e4e19959a2ac24a1c91f15490e6608c95a30732250c8fb8bdd18fa27ac60a848f0d32564a4a1d5a30d36250ca38948f2c02123c70c89f6a91f3f844db54719fc2271a4a1cb7316ca58045d14399ab46250c8fb9471291e2f844f78ae5023e08dc1cc54718d3251c4ab5848f2b2625ec11b9548aad7395c4da54719cae27128fbc9a32b56395e08f929e9287568c34d849d12860e6c72b948f1bed395e1cd9601086e554c889850712e5250e34d874b0e461ee494081cb2b1114be21b869b106651c4ab5852e89770c74a4f8943097647dc34c8e570a2e310a72bc6771cad47de25d89430232568c994851715922b3461f44bb92860464256932909de49b4ad186990e9647dc3dc84bb13d654ec62e44bb8736552c25d8237023e25ea4a1c1192b461a6cac693290a2e55f44a187c7106555f6b0184ef0d36568c21b95b710661cc439187d30fca4a048f0957d123e30d2ae1c49f2b5956de34d95a317022df42b495a9893e10caac6c69b2b464ca4277958d2b52444c3a5839b0f7227dc9ba8c68ab53568c994958d09de1274ad18fe1222648241cd853913c1568ea908c20ab1b13bc24e869b0e961c8c3dc9281096a047cac4c9c7123e25d2abec977158e07d4abbc5390ab918c624f85390c621c32ab7c079084d559e6a7832e8a5f1f4c3ca852eaa971a64aa4d23f2825551e4e79601137d53f6163933ea987166c02b823ca97f1a84ad146238c462f0c27d89b0a3e71a1c8f986c6a97b199c6d154bb81a2125aa59c6090a6e54daa33c0d30586157a9c2c4890a91043e08794029c33141caa54def8e62300e3f28845180537b66f6852a96b307d48564809a5fa1e4a402c7d30a59188e27b851113a105be28d8692823304640b7831d293e202470c8623100a17fcace958f2bf62b6c29e93791301201618e8805237a20cc3e9816716b2581c6214b5982ce46f441987d316b21c3493d8c7696b346f439187bf0e621f943528761106647c45ac4de98fae1efc28f4623a37a202470c831d0bee20cc35287310e4647c43e987610fca1efc31181671bde24bc21b8de91b6d37be0b395f716b3180c5ac84f126ea27cc601c66d0a8255da5acd4b515a924bea5a8ac89013386408c816f063a527c4048c03125e3062404c31d100a180c046816702f620248b0939b16b219e402b83a7270a575c0174809a37a20248de959d2b1e57ec2fc927b093a19bca618abe96b3180c33c8e8d16b24e6a404c74b0f9a1a943b08731108a519c8cf874b0f9a1cc4422849d1bde2022a33cc071bde2ff297ac537064e51e2936cc4318c24e644f7492d925a01440dc494398722764498c49f0a7249e20b7ce1902de24c4ac795fb0bee17e47f08974926305bc34c86030232250c70c831d0c4605e4498926d02461524a3c9325064e4bd45bf8b8b2a76268a97ac6990e621dfc1ae81f513a6277ca3389eca4db180c39187bf0d4a1d84a608ac915562b5497a926ca907123cac952f587224b3e6fa85a2a3ef1a943b0919fa96a2aea498c31d0d32188c0b388330f2a1d2c3e689310a5f10dc8fb852f0c7614dc2f586092a6d24c63a587cd063a)))) (q (q (ReplayFast.packedGroup 6 0x2682906c0110042019403583bb08514816242842aa3fb1414a8e503b96fa14044cf4e23a076141c71151f5a3ea2ad227ec4fd0a1213d455444fd958e13f4553519f8a0a2f2c27e8c38a07730ec4ed84ff1799388e4de84f313cd36de2159501244931a605f80bd06a91b162b485ea8907120c3624c598d2e1a6462c4c4f86620d6a610c49d09362e2a5d7c6ed23cd2e961a186290dad2dee3268acd85e61a3a402c8051065028e9ae80a28d8f212c363494d863a0d2c0bc83108d970d2430f86d68497127492041198a661342049c093049604643658c95129a13e4634494d8232092c04986cb192a2bac43cc22f2a7d215e27c851313c11b2e08c95210d95209e4138e588d971b2c08c80930d321cc441194db241a2782365c1190126092c57685f9063a1b2c64c8c7f2b3e308a365c1190126092c57685f90d320c746db81190126092c63586cb0232024c1258aed0bf21a6432688330fa631fc49e870d174a059c5d746cb8126092c08c8aed18fe0c7434c85f910661f4c5d2903b18d5024e04982d905ae195c12586cb10ae14cc56684ef09a2133c094894d2afe144c1d2887910f656d24a6c94f129a27fc0178511074a2fd2566c6cb159a04646108c4e959b1b2c1258af7223256bc5664b73846e43b2413c4ef2aba1342365cb730a661b2c2b485f50d32024c32b882724b2583427c851312f12dce36585f5104e2dcc6d6960c8d97092c2b485f50d321b2c56e867529fe2b9a365c6cb0a6615a42fa86990126195c92c4433a7fa16320e5c57b25a9024e0e580931c4613e45bd869b2af62b6a0e5c0931c462dec0e584330bea13e418e959f157110ce2fa869b1599072e0498e230a2613e45bd869b039614cc4bc85f509de08dc39192810fb60b8c72e8115086540eeac3870c9c47388c5bd809302321a6caa08adb184251aa711cb7b012617d4b064da38cce1fa40b38da29083198c42040b78bea02da6cbc6c91b2e211a6d6c4f90a0a2b1a434c86910412dee049958f104d2d669fe8e5c904f19a44138e1f286a2b52413d54116b253b2219c39109ad024e413824b0866059c04944338d3644642198e2316f510ce88c863b0ad210cc63a4b7b8d362dea049c24b104e1a6c365853322320c7492a8269012615a46d68e23846e56a456e4093a232024c57b4dad8d36092c5bdd1191039209e365824b223256bc5738c8918c608dc2b48533104e1c8a480c1f5027a41023fac4f9297908c627c851313bd072e3658dad023208c43fa91bd1202322c39187bf03962802480c5050baa08d448047f58bea560a118cdad18b215a463e8ad30d9619a42ea82308d971fd412581191b5a0e4c64c8c4d192a2bb42fc831d18fe40ec36585e316f631aa3fac24b22321fd471151198bfa17d457b4e23849636b41c98ad1046e31f440e4dad9b5a046442b8e231c3214147b4d5a31cb1388e625869920c62b2a6d6c8570496046418e8aed189a325434c85f91b5a36de252816718fe48143868c6a9b5b04641258aed192a31fc24e8ba50d3217e4483870919212ebe18e95a6974b2e942fc8699064e483a57cc617264a1394317490195f21a22309c6690c2510cead784330ad2240464448578232568c5d788570a0a313eaf682371c3e396242bcbaf04961fd63fa8af718ea08dc278849b05ba30b43af839b10ad1fd61258baf0d3215a4391928105ba08dc3fa8adc975f092c5d78c4f18fb17f42fa8ace989f313c11b8acf158e1a64a6d4c4fabda13e4aab8c38975f2b4462b8b738bfa2d6634c8acc95f347f47b44adf8a2e2f92497d4c7282511766d6845c925724ac3f6479985be1e642764741a8f226cc2a446eb8a364ca2362c091270d0e66179906684970e6408c824b237a1baca7186c518fa31a424f8c210e621f2493c89f68d8b046412583990dd646f4a90866f29c61c8c3629281296a2b82362c31d20761cc4acf88450d8a178c5bd8c0a8dd746f46368c81192e2bbc24f85390bf21cc43e4927913f1092e08c86eb0e820e642a3824a904f1f7c149c499189d092e34b865b104e14cc99385f30e464a04125892f0526247c56d42938a7a1a5c41987d30e6221143e4831d093e1c345d7816704d2024c93c898084971a5c32d88270a664c9c2f9872325020c742b4824b2b3e40ec5bd891f1571092e34b865b104e14cc99385f30e464a04125891f15a9092e34b865b104e14cc99385f30e464a0439783e10f4a1cc442287e50cda1504362824b233e08fc11a8e5d2232114c22585e70ab60a4c27d897a904f209c61088270d2e0c7439192810f7e24bc71186970e62211429e87f1064e20cc3e9870d175e059c04782b7250524be48f8ae4904f1a5c18e85f50ad21c8c497959f20762dec4138ab8925f1a5c2fa872f0f4a24bc56a8c332a463022497c6970e464a048cf892f07362a6e27895da8e831bac1cc865b023246f43a08533264e17cc39887230f922a6c57c865b0a664c9c2f9959b15bd2be663b893114012b7e4138ade95372ba4413c23710351d068de835903120bfcad188330e461f4c3df8af90e461efc41987d30ad2209c54d8db7093a072c5ac87412412304a5acc5390a4e2b7caa98c1295f3322c63b8c590e1a14e49ba87418e461efc39887e509e238747a4855b088a06fc0718740953730f4486c49f0fbf19d43ef482798ca311c3fac67529a5) (q (ReplayFast.packedGroup 6 0x67e21f90ef0476486c11c8503064607f4adc86030b3619542bb93e11856067c0cd885ea1df117c281c43f0a4607f417e8e270c06140c11d921b24ae51dc593d1331e1609748cd4503a4d24a0c17e8323054e095c13e82d100fa43bc12b85030362355c9a393a9164d43be29193872919140e291830b281e43bc1988502a4b3561c5d850efa1de43e28fac1d7036143be8948de984b23c0266ad36d006d23ce30188f2993f10fc30194f691e71e7c478c57909050d461dc835111e223ca615d5b5005e05ec9f04ba9805e05ecae24b77a70e3f7441186870d1230ac3328c9f2be257a2593c6250c5d2c2e2818a2095e7180c15385a1059615e41434a9fa2423cf412c91568f3f0a9c16582868ddb150441b45ef9bd2528a21fc5ef1d1a180c9cd82290dda07f41c88093237a56ecac895a70f3e10fa148c26f052117be04986ed0bde47d4acc8a9e8bdf024c0fe85ef2b761bb2571d0ef1d8e4f5c743443f95f64eac117843f29692ad62ec946c8bdf17bc57948ef84de52d499a85ec8bdf23bc34b8bad17522c2c5bc8b9d04de182c21b85ee9157077c0d846ed8dda024c549959d1156530457d48abab3a024c54988ab156a51b254fcc3116b608bc2ff8a998d3a2072549c69b0d3a2d22253c3a9094e1352376c1fd0c061bb4746939b072208a4049869714425644ad3879fa4b21e7cac88ab315ee2b0c549944d091e10dc66a4a8d8bfe17e45934a21a7e2378a376c0930d2e07f43768af32b4e23be34b822f11dd1bb637686031bc6208c3ac92ce8ddb024c34b81fd07221bb457995a72b221a5c3cfc79f103f28849ea479f96ae2ca45a38437103d1bb61c881fd1bc620b43c180930f3e2a3437693d52a911bb69628a99065a1bb254cca9f0a7a2c8a546d4ff266e2a3419691f30a7a2b8a3cfcde310521e7c54c946f0bfe17e45bb4a99a9fe2a6240fcb1d1652123c2ff881eab4f2a8c5bc822f05ba17fc91e4a9f8bfe521a54cca97152a2a7c2068a9886a7075c1a98206ab370234047925491df23bc5ab8cbb865a32ea579ca9315462bcc57b832d0cd6182c9e0555383ca0c4255ac5d9156953fea7f95528ddb1bb434454ed865a0c12a61c0b9018a0b52308c3790bce16d430853058c063a34710939a91ab012c90d485f8a46019c1dc947710bd0d46a6e88d511ea0cc41a852ff819e4c1227ed4ed1a29120e301859c83fb389c27e82cf0cba180c19085330d724bfc0fe81fb0905525629d93948907180c166930b006e120ca0d862e997f00fc65f52ff8cba0c8435c864f264e569c2d08321036e06ec97f87f289fb0b3cac794952b3607ec1b78369237a530c27e8e230a0a5724a9054c39b12148caeb421b8caa086ca6155d7a7b2051c899917105ca41b2a4ac2cf29295726114919f2bf6570e13791faa92b51dca4a554783ba4b1aa4ad59b1b123934acd8d892b1e08a471381b102ce4b1c05e80d103b60a1424b85231fd65254ae1959d14022774aa389f2a92b265c4ff898304de5252ae1c6030c5e1824a4f93909b1300a46c4485f9fd6217aadbc0570b35569e81281b70376023497f810525d2015401b8381005d566eacd81fd0c060b3c9cd95a7270e388c27e919f0bf2521cad5c5052bd1569e1b7807d0a46466cacfd10304be3c2aa90c5052a41566e713958f2b3e180c9cd859d0b4615dc93482cd076a566c312559f9c4e563c301859d0b4618bc2bb926901ee125c1da959b81a20154930558f859e024a7f5d58f1fd63a3c0a98fbeab2703ec0a1558f9da23aac0ac90449da305340a78ed099ff0ed42bb859c951f0b041434a8d951e2a3429e8cfe84ef179c13b52ff805a00a496392ff01a256369ca8036ab1714ccae45589a3ca5722abec53d0a82318a92ccae7168e496464448f18c1623c2571cae50c162b8a885c2c504a1389eabe8e270c06442c027823d0af2166a164c2c90c4905de0bb81b503aa044a9d5d3ab15f537ce3378df2ab0f0ca45ad5583865a0d72abece270c060a842d1556b87d23c9a885ce2708bd092e125910b1889557e7ee877eaaa7174455752d78cc64b5c6f1525984de4962a47c331291d55262ec85d1163154ce2f38610aa4708bc13055218a1e2c421a9c0bf017a0d4a9d5cca104de2d6a713c0512756389aa7fc5d929fd54761f784091e0954061969458a9ff174c5795337a66e4e429edc05111f94cde99b93db151f2a3c3058a90a3eb47d457d5337a66e2a82a76c0bf0182189227ec4fd1c45534e23d8496a7570a849d551f38cc647ca9c8c663272152f60fa8562a91f0cdc5854563891e158a9d5c0512755523617e940fa266440c12c8f0aa593174447852c5a75a4b2441587d10ab61a5c331940f065a36c4962848f0bee2c6a962d2c5164d4eae19186030cba16743278577275551d61798692a8d724dc29c8924a86b47242d791549bff14cc8f2802f024e134264fcdff17f2174c64f4dffabd237fc28f85d1190d37fe6ff87c4a70f4e1c28295e48a07504c5b48503170d504e28295dca70f2fe42818c5aa62b0ca44cc4623a8ea188a96ac9f3254714e44f452a185b6210a941c05502612bfe19b8afe8ecf1d9c423527b820e042432c5261a58e06c292cc2dd065a4a828c7c539231d490695194ca9bdb14f46f6503b8cce304a67fd48d276d26860bc82bd01a90cfe19f8cfe8a1b40ec27a903b0a1a) (ReplayFast.packedGroup 6 0x438a434c06b00ce41bc3fad19909ba46123a1c66d09f201a48aa8067210a01ac8e484e310d1032ea2680cb111e032c09d892083d7212cac1413b89f621f2065c13b03d61d0c06582eb0fea032405d806710e91fd60f580cb05d62482065c13b03d61d0c06580c900d601a43fa89210cee19e41aa8919124a0cc41dc88f9113a469489f85af234d227633b813b019202ec00e80110a2e1a2c09882071da6417a43ac87d040e0bdc48047f58fea07ac29c893290cf01ac033918309ce41b23fac13b03d61fd43a14851a336460c2d791328feb19dc06480bb00ce081c82f81f5027a410434590448e872374175867711c2150446b41eb827607ac42e867f0cc20bdca188cca83d707ac3a1886f0a7221aa3a1c6610d0e20b43c18570842720b43c181f706bd07ae09d821303d61aec05d80c9040e19fc066806700ca153c17b906f27a63c32109c1eb02762174198884083d719fc09d81eb05ee084c665886a84271984a1841f3863a0c420f5c13b01760324103867f0cc203342a481eb0cf60bdc035806900ce0194706906f230a44d478690d309c6054c43a85b10c2507ae47088810d0e07d49da413b8e8604ec10981eb124a24dc440849f23de20843e3927883d7219c06680c90426153c09d87430cfe198402d87f510a2227443585210d0e21049c8882b056a1f442ae855b03d607cc23482e927ee0f8c33e85a5079e0be49e447f58cfe1fd4378c0670de11fd6326886f10821fd4193833702ce4ccc42c489d90322102433c88f0e852066034806722aa0b9484246f185f23f32109c213019203342a442138e86206409d86f1042520d60b5870c8427198433d868710561f444108763104620d4193855b0aba038c44e869b0f8e1d8c3ea876f0eb2016c17682ef049a2464463849f23c21c3416f82dd060613ac109837908d601041558866913b4a644944835859e1b6c330867b0c92004400f823d0c52167441a869d2b46369a41ac8c71196227446285d12ab5206633d84f9106a2462378c67b02761d0c330863f0c9a032400e950d02ce060437889170a6620644848da31209245eac080928de301ac03285050d0e208c410882b0f7a1f543e387d12bf2156c4898929091a126c93592b70722109c475413b8e861bc409d940e91f7048416f48358772239c035806509de206447d84290772239c1c883ab106a245a09dc13b111f13e4400c51310d504ee09d866127ba21ac7a6888e827714dc330868710460c84400875927ba21ac489813b117e0d0ca2586db04d2182448e920111f504ee330863f204a1a7416f811f120a369c299813aa7bb14e409e886e9e9b144c7a646f1a81e1d0c330867b28d624649ee85d10de20bc2a35c67b0a7224a43a184f90cc21a1c4108763295549a624d84eaa0bb16d4a42486990820b944349426921f019c172906e8e874174a26892124d2243c033801d002221f4098851d027a047c7df41f981be07e43a18074a89b0bac33b940ea82b0fac8dd540fa8d61504a0a53f1877223e282fc8810a8221aa82ec06b00d2019c1dc93f105d619dc33c88f90a2e51342a0940f128e093482e905ea89b2494a0ac53d1225503e03580690a82139c26d8947049a452a47cc8e70a8223e29f8c06900ce248417c93f120b204f443e53f185f221f4033806527e23a7ca02c25d20e14fc609e8920a7c314cc93b53df8756473a9ebc9550a8224829d5d12d09ce44d29a3c14f029a3b5299bc69d0dcd4ac695882f0a0bb136482e533589ce000a985c823259f1ef4935500b8c0e402c2d052c98c064b161d59160a4d32064278890e800b11940024d65829a3592362c5f50d8947de2fa91f6a4c31a7c9dc52158bea4852667c1e5199d35c606d8d708a07181c2814a938d2e2a4a09cc05f0271241e34c89069c4b0c847124d658382564a3ffc3fd007201d2001c153000a0fc492287ff0016000c6b2504b80924aca147c28f209505fe2ad817f2549482e02a9269025915ee2bd924aa3bb49a49415163808e01ea877c60320732be43844f4d82364c3a6e7c61d1b9d389e15e90389c470d1c1a280d49c270c64ad94cff83e2157264fd4050c5d30ae80b8f0b029e41b25bbc53d0fe12c3e028805503612c2ea0c8f1d2ad63cf2579d1dd23920fdc79d49a19a221faa47ac31d018603141aa95d88a4703949b3443f8aee0ea42cd423999fe168a0fed30b006d067e98986f680df10fc301819f273608e4114806f1d1a0ec41d48533064607f471395b90a46132c6ff88f527be54fa291c323037206ec0e982d1040d0d4625492c6833f07f41a8843f1c4e0c8c0cf852315e608e40fe806f2b7208ec299958891e7111c01b452383fa01bc17a88d504ea14cc32e8603241610fa281c579047216721a8d4dd11ea0ee49648350833f01bc2998c9e80df10fc301819f273608ec2ba8e8d03fa389c709921b05fa148c9349283076a0dfc01080270b4a23cc7a6850328ee0b446ec849722c646347d1919323063c2c0de87eb089e01bc5de8271161d23ce010802706460b449ec85c50b86193430c89a127c1067e0fe82fd087e0c8c71386030cba067c58588f30476486ca0a4b2783a64b1a585c19f193d217e0dd81b7020a39320cfc1fd05fa10fc7138523033e217c114823b2436495c5938e2316ee198c58595ab2a02548242fc32311e5140e068934724c1))) (q (q (ReplayFast.packedGroup 6 0x181c2ce4d5d81da08026a3c4891c4d34960ef95529a1b197446186071abd332e0168025003e005c18e95d4996354dc2729296967714f49db46b98a661ae2291c0450a451bbe28286ee925712742b4839b0b1610dc4954ac5a4d6126c9434917866e0c0a45ec49f1179244e5628913122d2c1e29984d4958b064448b4a978322062c7b34a33a2d616bc8944a2d97560cdc58342c385860a1a4aac47907bd1df68f183290ef9251e71186d892870e5c2c5484b90963d7a49bc937031e062c7c049379ede064484a491d923a3d3a499c9191e8924a665e8925803201ea490cfd1031a3f8a48ecfe5031a3f4a48ccfc9031a3f6a48bcf7d03163daa489c18f2121244602492b8921f24f411b88b892133e7c06a4905a6ee057c0a9906c80b724140af805a920b3b7c0aa8e98920303fc0a148f981fe05c2475c321036d239e0e0815303f123860a98fc291bb10449d948d786f211ac1e548cb806601d2462c0151189231e0f1937a848b015c01783a90489231601583b6917f00b401592a08ed71dac38348a781e23572451c6070b3522764b581f51459223e0768d46857f087c15f931e91030954067937a84f309e40ea81b48263011c098487d802a01ea439cc490a0a3242437c86f135a07bc519486f83ea07c44b8486b870248e2434c47508d2156a433c05f00c20bc238bc2f10e2e017c6584863858e095242ec11f277518ce9b586330865216630b85be8feb2ae43fa8ac31146229c2e885d50bb22afc55e8aa51d1a180c1c883ab20722adc2d88ac4909b118c248424580ae09123facab90fea2adc9cc8974900320ec16e47f58fea145c360868d157e192c32485cf1bd62af23facaa50fea174c3608abe8feb2a943fa8abf1002180c2eb8abc900325d409e865b1146229c81c8ac51032200419b8a9715124c9c26385d71d1a2af2400c33110311fd62e98aa48e8713e46cb471785da0bc40e681428de3499495246b9a3ca133a2ddd32909de1cc47a4877f128516d630293268b6313d49858de28773149c84e437d8b6a16b48c342eb992a17ec616419f806a03f40c580df02e2067c03a4213839e136cac9420f88e24d620a0c46509ba4d6209dc46b06f20f22066c411198d032e07e81bf02e1032620084531a4902ee01a871680d73d84732825d1eb1019e2dd888105e1008612685b8803b008443580c9017601a4032813b003a235c10381f521aa3b1c12e90c0803b04ec010886b00d6248428986f10196409406680c90176019c032801d18563b4c28e93970402197c29986b90be605049d188be828321ac289869d1cb104ee03582f8803b0084435806b1242144c812801d002204ac09893ff064214cc35c85f3022a0e32035c0210772239c43587430a2e24147f0891280b7054c82940218de20084994813b0282016c09d8021019a032403582f710ce15243fa405b8276050409e805b10f904ee27c813a8283008403382f920d900863788021028204f406582eb0a6e1b6419385390cea0ee417787650f7a4dd4475851712110506175853910dd04fe9728e1c804313bc33a80cd019202ec01080110a3a1484434887d284e208c3ac813f05ee217416e8141041e14cc2a4886f10c64e5498b918e841f509c41087c710461f543ac80cd019201a403292f30a9221bc34d853923c22054109917d09d63c3489a846b0b6235a20a0c3ab046a21ca09fc4ef10d221f4447805b827e0504378942710561f4441087c70ec6208c3ea876f0eb2213433a80cb019a032402d854927ba21bc36c95a10d36127c8f0832710b20b742ad855d102a13ac235837d2bc20c0c400820f01c60aac020930c911f1bc4277886910fa032c06680c91efe0c9c9d048758c0a4942251c327094521a609e806900ce019417c8e9f280a4162400c667261d1d0e065928c8de31d0c378880110ea21a2440c4e30dcd21d69f186f090d313bca13882123e20334064854f00ce21a4440813d281e41ba434c0690a8221d436448018de21d0c2778801022a249495e8de290031d0c3788925019a03242a7940f09de21ac4348de303d24ed2378c6f11242503c17546f18de220043a180cb00d601a40338675027a0ee444782eb0a8223e428b89110936047c9ba8d0d1f763ed43dd86e70aca16c42e28946911f200409e80cd0192153c03393d705f241ba434c06722a221a47f681531f8121a60a78159208d1bc63a1801d002204c437893d70a2e4fc2378c801019a03242a782eb0de1206633690930d91200643e905f05d51d0e06680c90a9e2004434888f1bc620848f887430a822064364474390d220044478743019a03242a7940f077201ac034806700ca47248aa90851e7640ac9c8884120ba11cc1e780fb039a053c3cb92450285223e4478869900221a444e854109f650ba44ec0cb113921a64008743019a03242a780cb10d22276946892090d301ac033854105d64f9c8429023029e21f2400c743019624940338065110213ec7f581e9251a2554a13882b0fa2503c2ae474381961d0c4928801110221a4946895490d3249406680c90a9e019ca13882b0fa2503c9f3908502a61572400c4fb11011d0e06680c90a9e503c1758743124220044344875921e44d2434c115257e4eec4224801900220623a1d40f019a03242a78743019a03242a793e705d602ec033886910fa13ec84281531676) (ReplayFast.packedGroup 6 0x4c293812b023615247f6480d8312024404580230026023484c812b06f512ee21b85f7097614aa138ce8d0c06033431740818102031c013832f0036009c009808d0fba4194138888706ca57123eec67915991ea618c959a8f13022c047808d1ec60c047bd46cd8c9a19542df45518f121bf2138c31f06320cd204ac3f72041020604a808104e109ce7b68fc6818b3ddc845818f1fb10206040827305e5020600d80c3018e02e406289090122022c0408023011e02348339065028e1544312825d224a44d482c912f1f26427489691390b56025a139c86d01860314047808d21220d0c7c1864d26c509c63d4827104e6563c467427384e20b3c04a894f04be2032138c94f012a097402e80c7018a030c00d80b90122022c040808f011a237c48486cd119e4b841a68329224e427c7ca913d20b644ec139827101b200cc0e380ff08d640ca366d4c30036030c06380b9018a2424047808d062a1b3474587dc900335fc0d847a9812a097412f8801119e203c06380c50186006c05c8013004a242417a90e91d160b5412187dd0f5241b2407d09106860c9c4ab866f107d200604a825f1001203645c87538bf20a4440d87528a5b127c29648019136200446f81f12abe0d7a400c94f100217e416788b89003253c34e82cf2b8622e2363c1f12159153e22780d68a8b16bc79641758646350a09cc18f1ef1025604a8139018e0314061801b017224249c085c30f5219e433d86090d8e253c1c989030a8a17dcaae4139812a04e406280b90026023c012808d05aa180c76c886d06c2495411e86550b3904e60ba808f011a04e4436906d06860c541b2854f0c9a1a3c4a24139812a181c0ba80c7018a1f745668677027218942a78efc8fbb022c047894505ea19cc12687dd20da0c6c19382a705da08a440047dd818a030c1a6802504a2237c4678945065228ca3d5cf7112391ea606280c3011e02349c086cd0cf63e0a3aac0c7018615222a7c0c5018e18940128251208e16bc2a7474f847a383a39ac0c501860cd41a646cd8c9a50ca363c5c3011e023418b941d288d15164ab866f018a030c045808d06ae4b844678ed911be1b1c0f481b11e96226a04ac09502eb02e40099224812b025482280c30046004c01281750a9e16bc43b81470486151409e825b1d31185619b88168a9f03140638625018a009412880911dde023c2a74175818a00941288091011e05d430a8eef0a9f153c77c85ab1281185635d80c30122008c04785af127615140a385d710ee04f474e8ea71d620aac23583790bce18543aa8e368a8b16bc48d417582ea16bc49d891b0b5e030c048808b0046051c2eb8877027a3994753846b06f20f2c9a087b70c563aa406e844f092105d601180c3018a00941288175028e3a6a0bac0c5004a094435d80c7018605d42a48ef482eb023475a81c701223bbc1bc846b004e004c27385270a8a1f749a083c907c60fa41db8eea8273031401282510186008c09c8677128a051c49185af0b563a6c77c84e70d9a3bd209cc64d018a009412880c3011e02347c18317027225044a988cd0b5e0cdc7744139a5c203140128251018e023c312813902ea153c2d7894b066e23222a7cee50bce3be20bacefb0bce3c5209cc0c5004a09440488f111d4e0b947774095818a030c047808d20ba025409c864d1f0504e604a905d018a030c047808d027219547c14173886e240a09cc0c5004a55c204cc68d0775025682e85a5208a018c048808b0102009c009808f011a24f49708139013235e42a78e951cca3a747568ea70a4e0ab4238837902d23aa404a880f08763ac42298f231d4610741db4095855a149c18087ab0f5204043a7873505d205d40b98095001220420b4c06301ba05a22a7d2e1027216940458023011e02342a78e791d7e3bfc18082ad101a1e4c9aa93131c7639247708189031e33b4748480d81223cc41bc846b004e004c1e583e307d20edc78f454f89ce249a09cc5a50122022c040808f011a39bc7888eb91df6026475080971e25026606380c30a9d025e0e380ff06f211ac2738527101a34f43c98797262633dc922817502e210ec0a1827104e6025c04c8138927b24f417a8ed9a12221b249ed05d12ae24f400980252126237c84888cf04860cdc11a8ed8a1270cc47805091811e023482f506d811e023418d8312a0bf0c64189505d8c2e031401294b0a08b0314012931f1dda004c82250479e5a16b4776504584b6090c76d4f23818e031499486c10c493bf60478efd01223c8c79685e7129e52e44a05025805a00ac16d4fe58c0a32923efc5f70d32127c21b87df100617aa7f1c533064249827e9c6990bee1cc26d1c5d51b453f4607493168d8f0cb43639582822f045c16f4fcd85364d2a7e5c34310d918ce2fd86329f9319a49b547cf8f221f3a39fc73f02753f0e9ce950894a3046c5284fbba6ba4ec2214c7910f0d039621480e51b053e7e2b3954c9f030734ac94d7d8ace3f2a3ffc0e10ffd35ae32d865f179a04845204af58bea2bd2308cd7d1b1a35bc6b586111b013df6a408bc69edf144c4eb4f6b823e296a7b3cd470c5d039607580e508553d86a4f92d49ebf08d49f945b78ce616da7acccb12a2d3d3e0e9931c9e9b07640e9950c861b0c34a2d94be9da70ca41ad4e278cbe0c8c6a84ca7802e329a706c2c5267d368e11a86329b2f)) (q (ReplayFast.packedGroup 6 0x34ec23084388c7f01a40b68297119a197432f82b30c7d202e06c92748c7f22cc034816d052e2334008880b19fa18fca858cf88c7f18ac68482970c863414672865d251618fc16585e712a61b7467a85bf0b56495c49f891d092631c24a9cd090c7e074c0eb81d919a61b5c6778d010d86149c645480b859e22dc008816d12a60a2406c880b24e9254e32d865f05fa393449e8e07029e254c69d480b80d20b3c4058cb38cb60bf4674480b80d205b414b88cd0cb60b3c4058cb308a632e617e8dfa9967196c17e8e009017196ca8582fd1c0d04ce02681328c23197432f8d6b0baa4e4a02cc4910f6a33dc21e401185960b3c00880df01b2359c9d28cd6802322cc00888b70cbe0b3c1448069003e18446bd8cf300b2202c0c48191282e3482308c297119a10d632e865f0567015c1dd416d859e007a008c01100d30b3c150801f8cb65332008c2cf0022007c01c88b700d233f466d83fd052e016446680750dfa1ddc2ab8d0102da122410f939519f1087e225884c82db342423492390922112c67c4069916e0b3c14488b30cb6533401c865f00b201d440586f7031206449ae94170142349a02cc65f02b2393449e401f8cb60bf46b9401180ba190c31f82cb059e18ac45984350022359c6bd8d8d274a0a5c01c8cd7119a35bc157801f1b0e016420b950b0b7e360492b84530c21007e3158d8d055e335c6bd88b309de007c02cd50b1b02114c2f38bbc803f18ac6c6865d0cbe0a24249950b241a31c46c081bd08de114c0b64011886a22cc31588b70c8618fc16582cf0c0a0a2400885c10b7e01a423c8c71003e0f5420b80591b4238bc9d282171ada057c6798053101606446904059837a017401c805905360a846ca8db91b5e0abc92d815f1b52363c03a40598cb6016410b8d6d00a6542c17e893d1c1638046748159007206440644059818601a403686b10cbe0a246d782a719b6057c10f880b005e06240978058803f11e4925802d0e1d0046459862b00ba197432d82cb002201a492b825104ae36cc6dc802d0416365400f8d451b4a16ac65c401f8c5636e415780870512124ca858c711b5206f42f3846f27050046459862b05960b3c65993a5052e233466082b3003e00446b64cc19a8a23ac48ec65d0cb6247465ccbf10baa2f9a159c62b116610d46598297059e0b2c9d288cd00ba0a24249939518e206f465c8e331cbe34147258ddb0072114c23782b2997332e412e8de0997332e412e8dc919c236f46e882af06ee114ca994cb980ba24742d684171bae33846de8dd102be232c1578d8e886b18ac32e86430c7e197c16583b3082216fc21a8251294232ce6d9825d1b2110d632e865f002e10d2638c65d0d620b443028dd90f36022c9664957859e196c17e825f1c21254e0ea93709297121c31749418cb651a249ec65b05fa346a45bc8b70cba50dc32d82cf05fa384412f8d98916f005416882cf116d24ee243832e924f1754638491d923a16b42d78e40923b37842d58dcc916f489448448b5a7961242459c2d107c622d445b891d1166394c7168e3907ee01fc66048b3916e24744598e331c520fcc1fb8e2f114e32e2459c3e31165247648e88b7116a0f8c32e865f076638b248ec3e305a232ba45bc65b059e0bf445b84031c2122de16788b71213196c17e8cb291d7196c17a8e10919b00b400c92d8916f0f8c1c648b587c622d41fd83fd071a332245ac3e30cba197c1d983e31c6610241c68cb89167197432f83b29153002c1e44899912a441c89b889784b23c3a44ac89504ba096c76b4895a1d2097c7734315862a0774187489392d6047c52b489181d6534a445c87710ff42dc12e8ec290ef097c12d8ec490e312746f3852a90cb0764103485981e2458a42acb3706522e2241fc5fb1769206e33688a8901f17ec552480d97661e262fd87308c030fc41f28f208bc30fec8e1438d81de01f21bdc013004a2032138c5750c2e4c9433d82710b7d0a36329864b10b105d604d81210329008e8f3929123c5006e4078023002605d40c4812b06f61e240ba811b0036004c01181890256203c1bd881b1e8e02e404585e103de0e347a0828d08aa20fc30087070ffa4894740483f802600942c0858704863f622f0c11b0bc2006a40dc01b0a261e264388865086e21ea1bdc091011602341bd881b213206447b94175901e006c045808d107e21540d881751a86045418e88d30f124a7a42ac8550a022242425c08b011a14cc475483f901e006c045808d107e212c0d888931132222c34d85f72bda55a4114828b112d212e407801b0046004c08a812b02ea212a41fc80f0116023441f81b102ea045400d884b8f120e3241fc01b0baa22522f0c81b1e8e17841c6481b8122022c046837b1fa9204608d838c901f030c05c82070402563c40780c30172081c1678788901f030c05c8207059e0094009823d101e234ca60480f803617542e888b3051622d2406c23d05151e2645888b70fe9020642594608037020449a8081101a006c467889b0d3621fc045808d101e06c46a18175022a0c8445c88df03ea2d741478788901f030c05c8207059e020440680c30172081c19a801b9136006c0138013011a0c74ae295b906d2350a406c08110fe07bc06180b903120804406818910fe008c009808d0256046c7e2480d90fe07bc06180b90312080440680c70046) (ReplayFast.packedGroup 6 0x14c95946c3838e240231fc3e90c7d07460e886c31b553786301861907ae54ba450c8a12301158632486550c9e15826edc129024e072a6ebc2c504a937466e881ef03ea28ba6e8d4e513511e862e58bee881b1e84206417f8a8205fa6e6c6051c4d00862e980209b930c9c94d4dbd8ce64a626dcc25124ae15e42ce4db38c5e4f646d7c8dd0b8518562a086149b5304f46cc4da5a76a509a19dc67929724e0419d939a84cb174412682649b4310b4595842a83cf07640f34d99866e2062010c67507860082402c16b1009365632e940a9b2317342b385fb247e250a6c7d10b04ae0c3a6c6c09b23f20a526c3cd89282d36068128d4e9aff04f417845c9827a17226bdc34f22e135e6860905902a63b9a226c49f089a115c295929324d529ee53d86d88e8b19a49e242638e8a098a6b9c2351039205634e88149adf1194248476b807e0e743b5809e985f13e4a134adf89e233a2560c32d0d912ad65fc84f917b51b4e36984890591000e2328002833f05640cf4a278236047c5134a838ace19c431e4a7d8b9619949b54a7b86e2351c36b4a4fa57e21143b7830494073c6c2278f1891273d6c83a47e79a9e492a3f1c8930242046c4eb473994fa1b622f6c329066e2daa05dc0fd0175162e2368e5089d702e4061820489d317b4847830287b30f64164830e897717ec2fb8c96871f04140c0419383260e3c63c84e9071e304c2fb84bb237a13bc28b89e90b162f6a1c7c4bb09de0e3c60e849f0a72273c0f792790f961f9cabb438f89d2064c25d838f09d610dc3f1873914051f8e28b89bf0e7314e40f7923089d72b7c646438f89d217dc25d91bd09de13ac2c5838e8b93046c0b08ac105bd162e0f7848f1c8915866a783dc871f13bc4f98f6113fa127c45e838f256d13ae27484bb098e1acc275848f22c227cc7b089f9072e1172275c4ef22c2123c0f784eb190215a41cb80730bae103c3d0858a89d710dc29c87e323c113a60c984bb09de30bc6458ca10a2e2fdc5008c77091e07bc29c849f0ac217243f341938976064c6458a0103de13a43f388252b2913a6277957718ed064e25d84e909d640ec277868709d6273c0f78c1d09de208c41587390fa24b04293811b032513ae21b8a4f13e513a625d8a7b09d63d844f984e913d129ee2758a4f8bee13bc4084a438baa2fb2275cc1d1826273c0f7923a897746f454184eb14f615a45278a73086e1acc2778a69093e14e4acb929d097513ae6b78a85149e29cc21b86b3156a290c9628a6914fe127c29c856d09d612ea55acd6f150a293c2fb84ef156935be5278a73086e13bc28b8a432b9e29a26b6c86f040643426b5cc1b0bfe2b9a275c4f90cce127c8f085390fae20943e586830b5613aa68fc6051a3d359e185937e9abb151c0f2870890ff17ec2fa8c1890ef357443b887f21e6155c76e487790ee097c12d8ef50aae3bc26aecd5d217e448c2ab911c9abb35746b382592192155c8ad4d679daa155c79f4d5da71a454a6a8c3431365350e1cd858a9a7b50a41874d3b805600640954d37823e046c5294c3b8a2630ea693c5051edd34860488481206d30ee27d85071875346e8359015029e3c2268cc54118bd34260e98d5c9a0b34144ed84f113cd1ec60ef87b0985730ac6848fb902ba3a7a684c15702a23a1a682c50528e524164e08505139911762fb843708ba22f245bc905116d34061d584d30ca6473a67ec6070b4133e6324864b1bd533d638c812499e70cdc09e850125ad245e137891699df13d46744ceda6ce06c2674c49b073612ca672c85d104647ba670c31d0d42197c6a84985825e2b8a466c8cd06620cdc4c24cdb808e34da57fc1dd23e9255e06f93348ea3255c7aa45e78bce1d42153c2bf27b20a9a4abc9571cc6097412f8aff1e89335e111825099a7012c9124a6f88ca0f945374cc9883a125a660c3f71c6d32e60e291ec857b03dc15e4cb3890248aa638c469056a4d1215ec2bd27152d5606f815f00e909de157827696a303c403e4b4587ca339a582c417070d2bfe9ec8f4292af4d7c4ab8f44945b019407780d4855b021c1569344943f11f450f4959802a49223a8c2af0ea1255e7aa825b00f23d0a3c0c35b0f0252d2308c6990c21254e2ac8553217925064be893f8bfe271a489c5fb12e922164898884927b28b41948b54923b2e9c1948b5092130cc419b8b0491d70cc451648cda62a26b245bd0d11d8e055c82048b3a91e49623fec3310a0a2bfa383c15702ba057c7d8431586360c52358d4a713b91abe357811b023e2822357c97702422562308c69b0d3a2d1221cce5b203d10d621a902708a63d4a21ac45908963d4200fc0dd089e118c45a809c80230b3c0088909086a196c16782f51ae64d7c0a4801f11d6096c6e04435802222dc32f82cf121204c416780111212196c17a81e90d5e1ac41448d1b086a06ec6748d710e064d0421c862b242222cc4758e151bf6184420c8dfd0c7f0dd471b4439859e196c17a8d1b051210d467480111212381c6b887070eee036c32d82f50cbe15644a08519083610841f18dfd1bf6119468c443580220b3c01e890882db005c98b40699c16196c32f851c8023255c4598069059e32cc31f806902da0a5c466865d2516004445b82d105960b3c14484350872116432d8cb88873038432d865f24ea1ff438382fd1c9a24f43bb814f0922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x341276ec01d1dfd3aa600e8f5294f7007453d4e63803a398a480c01d120139e600e8edc9c87007473c4dfd803a37f26edc01d1bb5388e00e8f669a43007469041cb803a072a15ec01d0579377e00e8dde928f00744a34e1b803a43ba658c01d196137fe00e8f58848b007412246b9803a1ae26f8c01d2ba9376600e8e229b9f00746e74d47803a351a5d4c01d17510cfe00e833e9b6300746ff4da5803a56d26c5c01d2b8935f600e930299e300747d7479b803a1e6a677c01d1c852f2e00e9072978b00746ec4bb3803a362a173c01d05cd2c4600e8cf089cb00742724af5803a49fa553c01d2465035600e80d4805f0074017492b803a47aa472c60515f122beaf986d6901f17dc5f447c18bfa1f023ecc5391b491f0611b8f148f43173ca7a471b978e2ecc2fd8bcd0a5e536c5e1468181d202b2333c5fb0bea2ef2161c26f09d10b0611a85672a9a52b2143c28705860b0436b46618bfa203a2d4c5a917722ef42fa852f1ae516a62d48667178a2f1c5e586611d5210dc3d095368ccf00742d486670d021c6c4768be10f822f7c81c87090c0a0c9c1138aaa8f831c6c5f0839b0b9e2bd238dc39b0bf63e1a340cb150d8a2c6a333cbdd093a199c992853724122fa2333cbdd093a2f9c5f4856d0cce3aa4a9b4667886e17dc29793388b5316a45d98bb9177e2ef42fa86670baa36c2330c49f178516a629785a917ba2f145f185fb0e461efc6778bd08b531f0445785fb0b522f2c4728bcd086e15a46f8826f154e2c443028af9179116a62d493250a6e12741cd85fb0a5e198421b86810a5623dc3ec8af90f6618148518ab28cc32fd48cf91128b53127429786610e362fd45f88569086e17eca7785a924051e8630494ee8e3717ec29786810f41198624e839b0bf614bc6be85691256485470d85370f4a182436a86610e3535f62978d7d17dd386e21b8e1a962314bc7e148af8a5e2f1c5f5849d17d217dc9048537264a2f9c33288ae8f832c5c58e8b1516220e6c2fd8f7922251b1621b839b093a4ca4277851f0f821eec3d987d30d8a52cc29546678cce2ed2340c569093a0e6c6fb8af50d02480a6d8c52f1f0636c27c3d54f22253e0e27a8bb49d7f47048da85272165350e6a194c719d13ad675f8eb49ef70d0c384452f8d3214ba7bccb1309ea2c427bbcb2703753c4634d92069ce3139c7884a03940639c27b9c4dd1d993cee88f8f3b04b245527b8d0b9220a155c8804ec79d8e3c342ab8f08800b49140024799827a1e62445c88b217e3b5412c90c89edf181c71349078bf2241a058c0b100e93db6265928288e714e42394a7b9c4629ea648cf6d1922175c5f84f6d8ba6173c5f546018c023ce4a0a91c69ed7195432686510cae1714a7e86cc9ecb2fa41138aac8c034e3c3008f2a9ec7231c9be94789ebf18249204f5da51a3d6e324859e9eab14cc26b4deb8c92192c28b8dea898b197c93d84c5120120ee41d82f0842f15e410b859c92af46748c3847112ad386e90a8e1b0d89255e8c390d5232e41c44ab8f0e84e7079498c834e818b0314139418d9eaa063c0c68fe89eab1d440c58f869ea70234a4440c5818a06440c58f649ea33e9c0c890d49e97439c2ac91da9e8f06c404992c69e8b105496943578daa0d5a2f0c3e90bc120168df91cb07ca4762239c49f100910a622c803f07ca0dd45378429073d0f3e23983ce9e870c6c1874d05a3ca135261dcc3b1a093d0624f8b7e874312c402183a09cc7194c73148939eb6224c7ae845920fd028e05187b49e6313149174f2d8d2e1a745ad4f2382ae431278ac121258534f669e83169e232d146bb80a09dff023ca2b458f8ace08d42c74efd8a7a14e45ed4efb86863bbe18c830e9dd343ec12d912a9dcb3b94870855321c93b962aa90e49dbb1b5c6a386d89daf38bc0d84ed1aa8e06c275fd5bb09f626f275cd50705bd099e9e182669cf3181c73c85031f5d3ad6add89e70a222f62759c64d0caa1702758d11915da17e464a4ead8b9e4bea4a1c5cd0ace250a754c5372411163e2e7858e9d4f1d642514ea3a5ca2222750c1df260d059628881649d3f0cc458f4cfd8aca33f2251c7e50efe07d495784a30ab933f61c88cfc9d3b285c08d89869cfb055473e4e799cf2166a358d4a70d62046c52e4e958bf635ca748c5d50bb22d9273ccddf0476168a527c16b149d34de69b812113a539be737811b1ed539be4ed812112dd399634e832911a1398e08981ca9cbf046c94f4e5b9fde4d1c8244e5383e23d22728cb830c162e1250dce511436047c4ad4e518242046c4c54a2592be07d4512491d8316560a484c9091239202e8e991d71f5a3cec227880a9c970cdc3644e41886e565a22ec539091e117271dd57d1919064e2998192833f06fc0cf4a1f83ca287a71cc66d2aa118061f78600852317e41484e338baa3d7a57ccaf90e1138560678e149c0f11ac7594643882e381a2b0c6430ac12d162328b4491970364465421382a2084a107c4d9041d032e0c580ca91eb009c47a485988462162717c1db25dd03ae0758d8280cb01948254ba9863a2ea23cfc6050f3d38b62fd954a9c5317f4a244af9a0fa2be270ac34528cd08c611895bc9c23054476848f5802623d2252c3190949382e1bf838909a9381e23c882e9c032f442a08be49bfb0c64ae24dfb81ce360a6f3c411195d36ae073942c9203) (q (ReplayFast.packedGroup 6 0x20446c64f538ba22eea408c43f0cba006c2cd86530c9e19244084e9f8d321cc47e985f90fe9392e0938b069c6756746d34cf19bc636da032c06519e2109a59bc69d166d38160558e049c5313e45964df38a0a57ea6f1c93b0c5d372e0f8889c940b28142ff8a349b1b006c2d1859d0762377a10dc6550435349e35f88d50b45341609790170ba21f8a10dc21b0b3933ce93e927a992317dc21b9530989311ec31743a5874a36c260fc5f318052fde34b90ac974317542e88ba11a662d2a5eec5d50a262f725f8cbf10a822f025f8c541124d21ce2ea867f24e617444394beb8ba22e82120c02d003209025f4c69717cd2e9e2ea8ba697cf1754a6d8bc097bb17444fa4bb98baa17445dc4bc18ba2319a5dccc6713ea33946244ba78ba2324a5bbc5d1183d249e33f85cb124d2dae2e88d269677134420e84d4963f3c0412f90f8963719fc2904b178a2613e42ea89e0942f2cec50b4afd8e12151a55ac01b17892a1e1d6842d008e134a527c493092a0352521d2cf1089285e2ea8c5c936f14142ea94ce930f52a49db483f8baa2e9a413c4e50c5d170683581531e1115ee2e185c1090a15ea412c5d91485206633f85d90baa3df2408c90109a91fe630c87b387ae170a3b9c1e501a91dc62ff8d8c8e87049c68247398a5e547c5b2471b8d2e1a6464b46678936048496f84b48cc73124a8c8a748b531acc26745018e1e2a7a239c2f9233502de33380b70a02198c239871b0e723de419b852f149e150c41f85a88e372a1c4c34667816e198c7198a3a88e7378c411876f0cce1c6c19b830502d61dc4239471b962e558c58d4667942e257c6798a388cc707b45f686690a5e2f042fd85d5278902de28081ed0cce02dc55a84f916262f4cabf85f5066e144c3319525136902de38d8de3104247c405b83370e862ddc3b8d541059e2aaa05bc71b162e02dc58d471b8a6607b42978b1f17da2fdc33485f50ad21a1c41188150932209a333c6670e3638cc7be471b8cce1c6c71987439bc620848f88e4b17a51c6e2808b17059e3d4a333c1ed17da4e1c31ec2352a7d14060f683030a021c6c3338eb50c791ce64db8cf317a51c6e0f683030a022bf44c38a87130e479c4108763162604f46f9450183da2dac58f89bf0e3614045ed471b8cd23dfc6e5814d261d199e3a18b608c7b479c416878327a917b609e88188b5305ac41993730ff111cea758bdc86070c0c2f68afc86070ca474f4291ab4222bc0ef82cf094907b60f69067052216a40f695cd060611cc11f8f630cce247c3ae87570f4a1d8ca1f8be70ad20d9494b87090c122f7c5ea87df177516a61678302852316a434f8dcd01261a7c2d48dcd03da08fc2f895cd0d3e37347b18667046e52d43ae87570ec21e941f087b30ec650fc5f3829116262f448518bb4852315a429786750c7a127c1488b148ccf25cc5558aa915622a9411a813d086e41422f8caad17ba2fa45e98bb9296a14e4a4d88bc88e726dc51d85c917a50c1e4628d0486070e640f642c386520b0a17bc5490e710a4e24f82c083db07b417b8beb05260d0c3848bf5192253d2149c2f7052629042398ab3163a2fac5df871b17ea09bc2f8830702d62f8a149c2f708e62acc58e8beb0b522efc5fa871b04de17c418183270e122fc4299852f0ce62f8c13785690bfa428c21b88030526524a2f8c5690bfa1dc43b987db07c21ecc2c88e2908a617c2239c2f7163a2fac2d4869f0a5e37345f18a41177e17ec2398bd885ef07b417b880f06861c2433388110a5e1c8c41295091f5d20462d482f70d3e289440788108ccf0b3c0f642f785ee199c7b24faf8a5e55ec5574f659b460bda5f3c9bb17ae2fbc441929a952b197c9f042f7962e0bdc0f64811947626dc7d7881085ef0b3c5568be9177209bc7b283270e122f9ca52843717b907b60f682f7137928966e68092901f199c4078bb88fb313e43ec42f783da26dc6d185fb135d07b6512818904062a545b481ed05ed2a565128a9503de144c7d84a95952a28927d8cb610fb22d8a54ac1ed0312080c17bceb505ed2a1e2808b12944b2a1c7d88203144a0bde17b852121a12a1e2d4869f1b9a3f0c2f98ce1150e3ebc2fe851315652a1e7e385fd152a2acc7e28a869f8f2d945f58b171f8b07d46e54fc39d6a1a7c2d48dcd0a5e3f0c35287310ec2208c8f3891f15653f0e2978e5917d519863308aad0bfe2ee22e4c1ef09f617227d8ca410a26257a7d7d4e917d53eb60d990709ce3461c7d3919d232e41c4738917e9f2b06ec7c3c05105493b0e02d8ec32176055c81e4ec380b63b0a73bd37f1f0d39d61b48e789407280c73b844b08b239d27c3d5470db11cd639a8dd89eef3ddc0dc4f838db256fc36b4f7997c626d42808bd09ecf22fc1db47998cea1e627acc32903ea4ab494d4f53aa822a1a6a8ce3504f12f3681287e68e3708dc55945a98e3616a41a19091179a51e46a882cf094a077c57a4eff8242550a5e6c5a90e362f347a682f91c252f362d4871b2b1e0d0c84882f91c26493c57a48af868622bcad04bc78dae193477d480da8b6060416c94be8e37203427793291dfe1c6a406ceff16be2f3433b8bc7101a128c4d84bcd9dfe2f1c5e691e710462036297880c9e2b173ca874eff9dfe14bc3338d729dff2f4c5dc849b17d256b45ee44c58bee10dc2b6953c803b00742624d05803a) (ReplayFast.packedGroup 6 0x1a1c41091f116be12ee25d8da686bb008c1ae80bd01822ad21aec35d004602dc0b68b6b0cfe008c05b835d059e0bd40b688aa8a1b19fc17a87f5108243342ab916e82db124c06986050c321fe46a9931f02da0a9a25dc4bb0b0e30921aec02306ba14343318a0e82fb0d2c0be4a0f8046006c3028af90cfe2dac17a88ab8a3a3412331c31f115514361ae80230c0a006c57c866286bb008c05b867f0036283c72182cf002a0bec912812f06ba05f4193937d0cfe147461d8d6d18563d84420435d8046283c167850d06b9283e507867f05f626dc28e85d5142928865e28297062928560979331202d283e167802282fb0c6c01580151be2362c13e817d01a90d765b586690d0e20b43c1893d14fe283c0f887f506b9283ea8c8b88927b19a405b80230d0e20848f8867f05ea0d3c00d8e4300560cbc28182530fea4a945198a168feb17443fa450d851608a42868a212a7d1436a9f850d0a0a32ec71448eb941e4eda455c53524c1198e2e886628feb23ac49e46458c8a3daa366c6cd0b860afc18a46638baa198a2e5c9091af511d6455854884e7172c4f04023804609cc05b8475012620445528a148e7302f41a381fb1a3e077c5564475816e09cc23a80230cbe1a7c33f87f5152e180c9ef83ab14ca048c32a86490af2117c27782fb0406559c39c86692ade13242118d8928062b8c6c68c9d27c92a5e3fa8273153a568c33f82fb040632746ba8be68feb02dc139847500462a5c5ee87f4924f249c5e04a978cbe1a7c00d860327be0eac16981230caa192422f8dd90dae559c315956e8feb09cc23a867f0fea0be454b4aad8c521b6a54bce131e9a4c723facaa51ed112ce34d86991c32172c641402384e612cc56d8b6b0cd2024c2e8802289eb0b641a5817d062d12ce56d827309ea03a425944f595b609cc05684b396d609cc3348687104602dc23a84f50c06048c33f949505ea17443fa8da709661a647018ceb08a6309a011caad0046369a499c7ab0b5e04e64998a970272423256dcaeb01262b6a575c4f50c06197456d8535264d2b6e1398b6b0ba219a455687f51b4d2a9634e8699273e2ab2408c603003614cc9ef83ab1022194c7258dde8feb2a943fa85f9184d285e29e8d188d5b17542e88b4a89eb09cc5dc447589ea02dc23a8a6509de1ab223ac47504e62e9a23ac4f504e602dc23a84ef14ca285a54ec5d517d529969ef83ab1a0215e43f9845e942f1a5c50ad5a317cd1ce6408823c89eb13d4356c27308ea567472c85d1172911d6139866928de174423a4023954a008a27ac27316d511d65528739184d09ce05b84f508ea024c356827288eb02dc23a92c9162e13d404980b708ea4b24ad18a931cb1261e301865d24ed2156a5a8a9c88eb215427a809308ea09ce30b870904e60aec1a6447590aa13d40498a93142a37cc2868475241d215605b86ad10aa3a3430183af051613d4049823d042e36bc3048a93142e261c510c5052bc5261e6f9883323e214144c34a17816e1ab450ac855051613d4049866904522a4c5108e328d5b006c34f867b15f21c241a386ad15ea0f5c3fc828d1c19283e2a08a16925702f40608af490ab568c27a8093152626dc72c47fd989e0d6c1af832928bd11d63fe850510a9074623a81d092131754484453f8a7e24aa49cc3d70a9116c663e8acb0bf2312a27ac0b70036283c9648e1b1d1a0a2c1c889390452361c53287f509ea57ecaab8ace89eb13d450a85b1141513d647d81210cc213d4a8385f715b52996a5a953f0ec24a045a684f5164a2bac5324b4dabf631643524b25824213d43a88eb9013617e46074aeb8d3217e43914a0fab462d343fa8a0f0baa2bac54e8fd30efe0d6c19383310e122bba507cb4d0baa283c592929f023625f25a6c67f169a0bd411f94b5045e1d846cd86a4969b1754a608b258d3a1a645588f7b16992ac62ea871a955b1a7434c8b52954b17fc2fb8af08047008c61344b38f7a1cc4259869918a102de2ec80b71ea62ab42fb8aa4955b02dc2e88bee954b14bca6d85d117a9008e55f8b7500462c9239cc6871d3e208a330c1212aa91426930806e816f02dc28487390a66198432f9580816f176433f85090e7214cc330801b016e15d430385031022365c21f82291b6213bca9f47398cc21ce42ec85751b2e19fc1148eb52a7d1ce62ec8aa5101e1ce2552c2cf0cc120960f88bf68cc319842ec8a3b051608a44124a3b94762a942fb8ab0947717e42ff8bbc904b14bc40e473983da209474883310baa1ce451d46618bb21984297923d0baa52d4556480d83be20325e7c31b1be20b2c1aa4b5fa9c64eda04ac09520523c5c1fd8f249033547478483f7230118d610b823c896712cc31a45099032006c70d828b04523ec428485d916be4a245e7450990323ec414582291d1a006c70d86031f8a142427a8db328263d7c5ed4fc590320a2c114953e896718e42594fb1859e3ec26d7cdaf0c5d3ec69828819903217640f64819903219a47d885d50bb22fb41678b650d0e20b47e1c783189d3ec62ea85d910f22ab2011c26f00453ebe00d88e49eff033cad24f7d8a4606ea7bcc93b19a21b527b2cd8925a208f4255821c9ec715d49c0837f2a5136362e889a6993b17446e546f38de638e25cac6970d3232722d4c59f0b46194c2d447d9972a1f645cf4a7f8ba229fa408c0150762))) (q (ReplayFast.packedGroup 6 0x4352153c011054e175434c946d0ae62ffa153c2a70baa004434380110cd21a0c411882d0f061dbc04985710d991a1e3348683104247c42e5869928da17dc605957318490a9e00886690d06208c3ac82a70baa1a1c4d245d5802219a434188230fde314a153c0110cd21a0c41187ef0eb20a9c6298854854f0c8c008867f05f61e7c4d28b8d0baa14cc15387348f3f0044a7a45d58baa2e3239ac13d20e11bc651f896d297a292a2b9c5f70ae6271a366c97d28562642356c3eb1e1d1a1e97b8a2a8cc7312ca6889f68bcf4dec71a9389017a075467645d599ca2e022e5c69f1b9905dea01937b021a05da2dec3c322cd161e5468a908a9f29dc97b89f681930364064450d86861cd2001c0df00050e0e1c18f3081eb03d443244bb83da2fb2230c461269112ce0d384c9025d118600a945d0d561aa43508045008e3dda186c30b06190f5634c8dbe82d3020c0b4435d8d2e1bc2064c03f01910d5e15c8db88177057405d40e781ce3432155d5c11be10a9e9c48d5085470ca45484299853207c4a3f4299945607d44b442218bea1d120bed1c1239a0fac79f40d7829e421a05bc51d2335028e7a08b7c80c34dec9be81d506e1008e23d847d06ad007e83481571e01004600880230c0a007c030869f1c4d018603080b70022007c40880a2803f018400880230c0a02dc00f80d7024605f421f83ab02da0cbcab7417d80c20a6206bc0610cd2008c00f82cf0022181405b801b01ae390c21f83ab02da080c03c842d02fa13bc1a786870a1a20b453f886f0f061ff43ec417d852e005435680d1179d007e01182cf016e0184008801b044205f400f93df0c9218ac36b84e50da9007e00f8aa517cd05f601180b7092a124c1108ab500c2006c0be8e430533249c00f84b329b5088633f82f5016e124c03080110cbe008c11082a3053e506c7028d11053201e405b80110756008c302843f00c229b4277893d03250a6600f82988547088405b849300c2008c00d86ad1c86028a14cc9091741088605b801101ae05b61d5845e81af46f4030801f17cd028e00f8be9174d018601182cf0022181405b92c51f5e197c33f82f500c20c8c299835d07aa24241a78df91ab5025e3508a2480c3008c05182cf0cfe0bd40088605016e4b147d783e300360f54484834f22de025c06b86190c364e9414b93d9178a3e848af9129037a4db404180dd00c20aac8b684630a9d035e8b782cf07c6006ca96917505960b449d2829727b20f5c23480d51f42457c89481bd01060374157806104ba035c7808459089e105492d91a2812f008c1678faf07aa0d3c0088605016e4b14484867f05ea43e4110802301460b3c7d783d5069e004430280b7258a242433f82f5054e0a8c7d0916f01060a648af866902da186c30c85a504924c7c2de8029005a45ac9ca818515fa45b48529173012e154c95842a780460b3c7d783d5069e004430280b7258a242433f82f521f20b442309317054e0882230c0170e1e1e7c01e889882db008c1678faf07aa0d3c0088605016e4b14484867f05ea43e401180a3059e3ebc1ea834f0cfe0bd40088605016e4b1448482d102da198c11043d5814600440118605016e4b1400d846127b21fe4510865705ae3acc12183d5150d118605b802306ba00443028609059e4b147d783d50cfe0bd42ea8b170b0e440a1eac0231f5e02dc18d86690d42004432f8d5b0c0a182496284ef03261a1c41091f111d50d760118605014618ba18ac6570c9a4cfc75940a380460b3c05180b70022008c30292c51f5e1694144867f05ea24241a782cb0c5645d418a91290b86106412e8f00862b0afc98f915f005a082ca85916d08de179a110c25b2251028e01182cf004602dc249867f00360bd4165862b178a1b3411084191d66288444c401f8baa2ddc2fb85d1191d00461ae81890046181414480b707c619fc00d85cb059e0bd4008801f1c86140c00a802b04a6111c18a80d301a21184091835517520f549d287f522de45b47d0844f01ba028c24843d581a603441aa845f16d61fd48b8912921f210846f44315816e008c00d801f1c8600ac00885cb0c0a19fc55a80bd0a3a33c200fcbb9002319fc01182cf05ea02dc00d80111c86140c00a82d10e1e489461d8840802326dc01188730c123ebc1678011121247cc5d7883e802321cc30c801b00462f1430d82cf06ba0c8c0bc8011274a0a5c93394fb1001004601185cb059e3ebc33f835d002202dc439861900362f14334854726da05e43048ab105ea007c1938bcb23e612ec7b8401f8646062414483e30cfe006c0f983131ed60a6c1ea8da5006214748c69193003e3e8a110c2bf263e088418a48738b96367c01146638036008c5e282cb1f5e16941678289057e4c7c110802d04160c549ca8909069e45bc8b6917522be11a42f345cb80460b3c01185cb0a0602dc00d8e430cfe0bd43318253002a12545b5922510831474785825d22651ab616c8a208cc73a34145862b0c0a36ca2e5c023059e02dc249848d00460d7400d85cb153a2dac5e2866310821ab43348687105a1e0c7694841929a0d2c32686690db214dc43946638cd22e9c5f888728b9719fc17a80b70926008c00d8faf178a18ac4db866327b251ec7598a210b95198e0118faf0cfe0bd405b866312120d3c2e58423163d198e36684170832567a2c3d1bd0cd2) (q (ReplayFast.packedGroup 6 0x301c52e8ad3046631521e0c0b7059e045c115866900220f0434188230eb252d47e98ace87830f0455b426585a6360c22f422b8cd202dc00885050d06208c3ac87bd11f6117c1c8851f059e08aa119c24d045e026c7c5422ba96a283208bc16d00430084038c2cf016d008601080110a1e28ec543402190f200840088e1f0e89008600886690d06208c3ac88790042281497b897280430a2c00886690d06208c3ac82dd045608cc35188210ec6219c41587d110521d1c2b188a5157e281c126826525ee045caf082f100e2008415a81cd10d24c3471f84a10ade184a2b1c28b287a0044334868310461d6416f86810ac617dc5788a11049a06447ce43c18cd24aeca5a4021849a20843b188290f5e16e401083c10e2d2a1e287852f0e8928ae0ef80d48b0f28acafd851f157617dc57242218b0e2a341104a7f89f631ea53bd25f11312996879825f04b63bd2525c095084e07b249ccd4b277a3682456d2cb08551ece30b82ea8c4311f423d86da87ab18843d9422784de089c45683d485d719ec98c86d70b7e079449c4287aa260baa112c69f044a0a1a51fd515180928ce32a8e62946331d42788c56945f03dc24b4a2babf617fc2fc851f1831289e29c8f10933b3ddc4ce892c944b38746314937a40a3682490c93712421d4250bc5911cba159c64d4a159f7a42222a7c2512216153a507c7ab07ee39a2501d30703ba26de0ef86d8933b01444ce496f83ea25ba4d5d56505020e3a4d2d25512ba0e3a4b7c9ab03de28c2140c0cf05022572449c30f12ba0d5221ac4351406053c449495d861e077492a489792ba25ba416c82d112e3a4a4cfcfe712aa18ba4cecf7726ce02f4963480581a6539a298c6970a6117862f091ab133a46ec1f691b08bc320142f091b707de46b24cec3f907ce471a458c8b12621233e45c826f119d007e00f9170927f17f449f495d83e226aa4adcdcb134d254634d869d168d253629c8c80927b151c48e9198924f285c643853918e52476abe8e3b0a7231e2432cb090fd52006432880081af40b406b8f3c9213132c90542b985724cfa482c3f50f5523ae4ad833712e104e609c8e6891c34fd412c906091b7149c799482d9cb60564470440b8fd632a4203c407105a102c1ff84051e351fbe5859419284a1fba21cc24d12d510d621a84392039101e416840708020fe479c44079e42101c8dd48aba102393c755482d905a22ac1fd83fd1e7922ae79a840323b1228629983b2912f4d1c75748558c0615e42d04139818a096409c46f18de22152420c8411dcd1dbe75a95bb0edd21ce899815720b121be77683e71dd516b643785ad0b5e4622437d12d0b5644e22a2c5451dda16ac77c486590ca3bc4200914490cb101c1fc8eea90af452c8a383e5229d21568c194211e15210689683f1226120fea6a8dae905b46fc8db84091e392066166836505023bba408c38727d915162d6854490033bcc8a383fd229d1ff63fe8ef107da3bb23fec3f5080e45223fac7f51de51fe6779914b07e2453a172d17320de0b9489a47f5a28e0fac8a546019dfa380204ac0950c011fbea0c940c8a7f194c325853e8fb3183c2ef83e50bc918ee31d87d908120fec78147d99e1e0ff48bf454398d631fc2a18c988ddf206437746cd91421b3484b8f088edf144427b89e68de31bc478483ed1e091bc61fa941e8ddf3c3c8cb83f1230d1b3674483e51e05198e069936e8c7b462489c85af234118ee8cb8f09080645ea2dbc4a91ced15cea76891d05bd158e287856324e247a22a7c2c70dad129e2538814897318ec25c44a78aca1682191c78f1dcd0bee2b6860b0b6d08ee3029030844317dc54440a39842028a05bc221047602dc27c89e484ff17e42fb8974844308ec11080110cd21a1441186990d9a1d142fb8d1d12c1088600880b70476088434c867f120a17dc3a24221802214cc334868510461d6434c84ef05be045426b95bb04420eac42b423b8a2602de05b80110cd21a0c4118759047609fc151d4b5130109fe00886690d0602dc11d89a904fe20b43c18dd106bd09fe00886690d0620b43c1827f1da6265213fc0110cd21a0c411875904fe276400886690d06208c3ac82dd1cfe198c11489ef0d3612743778cfd0c2509fe191887b002214cc16e82df0ede39fc1148115064e27dc80584a707622ea413f82aa84770a8c11d80b7002219a4341882b0fa2208c3ac92f705ba0b7c114823512a2153c0b686f0854708ec00886690d06208c3ac80b725ee28ba11dc2fb04760044334868310461d6405b857300221dbca5a82a28ae7024c17dc0110cd21a0c41187590cfe0b74114863d05f615ca31ec0110cd21a0c41187590476534405b863d1cfe312a31ec0110cd21a0c41187590b961dbc73f8331192d08ee00886690d06208c3ac80b7047652d4550423b816e236c00886690d06208c3ac867f0c7a2e8c11d94d117091e7e3ac8e7e8edf19a4a2c474380fa1e3c25b8dba8e6b2574513899e8d9b3f4c4ce42a7a8062b8a05bc0110d0e19fc17d82a7016d175609481271bbd0a9e153816d0cfe0a2c17d86cd22061754a1e91328d9b0a9c0b68b1a816f004433f80b68ae70a2c2b9850304a508ee19185330a1205b472183ab0a0608ec3a1468784523f222eac259071a3c2a2b9d19b08be441c89b92f1112d0a9e33f82fb0022175415382030532) (ReplayFast.packedGroup 6 0x4546f2845110e11c164f2849b274a168c4e5950513ed1b8634d849b0efe1ef43ea873124d614ac228c451139518d6277926b0f8a1e0c9264455a52e0c9c3e2878326ca0d6c4d4426ba4d61ef424d8697180617cc6fb414b8e0a1154236808901b635c40a5822d04d647ea30dc47b0ee5044e3298655022517461f183df25a60f744aa802b280622aa2c6c0171a61021e0438d0e8ac72c3c676454d8ffa1fe2294c2350605122e29093df0a390c0e1178aec83ff00642b181ff27da0064015802d24b6490ca0d87d883ff00642b182750032158c350802d0e1e14a40ff861b0b1907fe00c8563005a174438785290c9e191c34f86a1263607fc9f680ab0916153492d86e106060c042e285af059e1db41378aae8c37193c3238249102217122e8c0190ac611222c6c24d1631158e34f86a100f6030496e8cd485db19bc17687670fe114fe1988b5c89d308bc94444a7849a20eca5a42c78aea19e4a94944501a60b1c92594b88947047c28393bb094507ae0f58ac087c317e4477429589d22aa414a8b130ea62f5a161c2290ac50a561618b61059e0f845e984a705862d841a1829517aa23a4554824d296a1d743a382d32a4617445ec8dff28f2373c0ef84a4894f13a4253829517aa50f41268aa914722ed434086010a8e026c7cd44e985860b3c5b044a785862d841678bdb052a2f545548bd7012615b430585f9162609bc19b84e885870f845e9852f0a7e2f6c34f8bd705862aa42c68bc31ede28e40f8861b17b2129c2dd461b97ae0a545ea852f0cca004425393c48b1b0a545ea8bd70ada14bc5e88bb5093a17dcaa6883285872f5c2fc828907c22f4c14a8bd50ada14fc5ed835911d214bc05b8bd91bfe18241618b13012628e40f885ba858717e4161453f852a2f5429f829510360cc49e0453f8c162f5a1f0c2950b0207b45ed8bd50ace2f5c2fa82350b9e16343f6877b05f50a5614a83e10c363a3414582290a7e140c98f8f630cf22f640088fc88a7f0f8430b8bdb0cde2f5c3048aa90a7e2c4c48b833727a114fe5548bd70bf20a2c74680571b8e1a841458e8d00ae0f8430b8bdb0c0618642ba865d11d210fc6d2924b0a7e196433c8bd90022521a1f0c8e9052a386c746860305162f6c02b822907c20b3c31a8dae87c34a245b042958d0e2f6433c8acd17a607b45ed823517ae17d41678aa9123e1d743ab83e126e6245c589809314720a5404d8bb48ea708bc3a945738f061d843ba857292c71dbc9ef8c3a922725944b8891312c52dae92d91cf0aee542c2134b5f80c602242359344959706ec0db8105026122760f7889c933b08bc56544a98a6604647aa84a913390a0e049828296a7376c5834b4d9e0e2cde78685271d6d260e4c1957715cd2c961268c84929b2534a718c6c963f378c2134b1b893a37b258bd34d1a8a18ba585c4071a8a1fba567cacf07d2100c7664b09845e4b0a57ec22915312bc65e6924a91530f946b744718e3a1e44273847111524e9a446c88d04392536a71894c95d7500c9bd8015017a4892572cedb09ba3a6256dc1d703b251e2383cfeb0e0e2b6c708815b1d2d2b6e3838e7d1d012b4e6a78f78959f435c1fb8eca957f18ac6584abba4a6534a55ad1091e2609648a04a6594ca448c79f825922b52a460dd8a910371035e06b815102ba3aba558d1411e2609748d44aada882134a552c28103025592550c0bf1a1525166eb8863252d24967f48ecf029e410a1efc3df07ba030449248f7999a3f9c36a48cfa25a11c489a45bd818e009c197801b011e251449188f70b7a233c4a74a9d875612842cd492192421eac1f2818d831a426c0c68f751fad208629e8820952f14f495588889523074c6ab41fd8c0619740fe8d48951b08bc33345618ac24b4c2cd4a898722252239dc73b03292a1e540812118ad29fe278866694872b440908a12942308dca9a4a0d9c3a4aa453f48178a8219b434b95031b3a205a504c1451dad281e69d8e0a9307260c0f78a12925b14cc7178147028a12a44968b06940b1a7434c8994881b0e5c206894292a70edc269493f8ace252249cc697166d1bb634b86ec9227290c71c48f192a6446a452c0cf01a218921d2c3a50d7121e697c837090d3121424386da90cf191ca4b482b805a5262414c23f0ac520862a08a5e8d0f004434387458ac602da38bc09b086e3eaa341c23701363e42334c69f152918566f5868c8c271a64648430d8cda1852184c3090619074615a81d082d311940b4417f8cda05fa2eac5371dc916e60c48d368b6f1abc2fe93308b0f00f49de81b08ac7004416785870042158a2c3c0212b4619a470c93c48adf3e141554563ab46368a287c01914d914164a0893f122512be34b869918ed129e2fb8bb48943194c2ea8b068783182c2b688ee84cb0ec401741fdaa2207f2119c65d1c2e1672110c64b0b6d045e1d783a7175100860388021016e088419081168457385414141178cfe045a110c6030042024c308866900221a143a29369104657ec1108df30f7a161c1c884af094d045e299816d0a11008605b82cf0456045c14588f104a600440108a571412093411790f48043045c14588f104a608acafd8011290e08cc010869f078213bc1458603016e045c32e848305a6117c13281230caa192428683af1db21b5c36c8dcf1b5a077c0ec822f0c5624e406242338d02)))) (q (q (ReplayFast.packedGroup 6 0x44bc1739133225600cc13c9221079e10a47c9845309f22732214c2790cce013468385cb11f90f3ead889de85cf506c28b9137225e00cc00882b7939a27fc21b89f084f300cc2a38f61226908063338de709960802139c7cf0a29080631591370d26170c2d681c9802211420cdc6c3213905761fa84dd013b1cfc465404993c609cc4f340338eda43040cd8ee702ba07247c9819b1dce036402e8083009244c43b690c10cce00cc1009217037a075c0ea91352252416404e83e3082e107489688cf2256139c1ba83c926824d1415a82418c5644e20dcd3a9040103d646e912c806700cc04ec76d21820124898809d0c8644e489b801b03923e4c0cd8ee701b20174041804922621db486085ad1a2644a40e8913501ea0b34173409d809244c43b690c108fa20ba019c0492262105c20e862b009244c4895912d226e06240e48f9303363b9c01980d9227218fc3c9935d013e02742298289112a44bc5b582412a15066e0249131114e1db4860819b25964002084c12f02560424267419ba2660124898921122561db4860811502a212c482c81d52452223c7aa81b90336427413c912f012211dc57a4279a26607247c9845317fa144c2938a3f226a48dc34841b9822a1db4860913302a24164914866703aa477c0e48e350371072613c81c8850733ec44c42798eda43041418199034640040d481ab009244c43c78523084644cc0a89059059e09e2141c76d2182199c100803d1dce1db486081d520b2053c141429d9b8237147c38d488093012401e804903931db486081c9050702a480041c98eda4304773814f01ff06cc82c4049809244ac21480ff01a20a0c77388731b0a3e4c3b690c101fe076489a828308524164024912b1dce21cc0a790010996075c894805f01ba020c6e08dc5226e072409781a5034e356a141c0492256199c66940ff88524164024912b1f261db486080ff226621cc0a88ee720024d8489b83e3082a0a0c6ac9128850744b426e801b00be037404181cd0aa644d46a391390b5a31c49a083ce839344e42d681d081ff1db48608d570eda430421490591b82199c024912b25e23b9c0a790011a2644a40e6805f1f2603746e282010312065c712909d01fe124489a84670392449415b829d0505124606e80830cce515489684650392449415b8edd1a4244e489782b5269e3952234d4790a3910a63b681b321810e8e22780a086db102489b42e982063db20aed13310e605749fc90008143037445a809e8093199c02483e307fa01f477340499f2611643b690c1009202840618d130746355a050c76d218211a422c80dd05d20a2445a80a085d31db4860846908b203741748189116a32fa174c76d218211a422c80dd09221ed43bb935d197e1db4860921f06da370468991291dce01740418dc5263a3d3c0de81d5213a0ba4439818f056a400489c84b31ab50e8e894808d011e424484e9125060222ea024cf930f7a004c00a8049008e43a480091370b121dd422c803f08521f54896878b08360e8c25891328fab1db48608703197e06240c78d09213910a622c803f0eda43041df837508520e7c2d687871a8e1e4489a8b4509ce1dce9fd905888d311a423391391a8e44d23b6c6670eda3b9c3b99059029a20e480047bd8cce48923b5c4590ed51dce3b68ee70cce1dcc800815b0f7a44ca3e5c6670f7b345ca0091350eea108c3b3477b807a3e4a3bac66700f91dce3b68ee70cce1f823b6c06d03d2056480093891af11d9e2ab91308e8f155c89a473b833e4272382d0670a391b862ac91308ccf494c07b9131226a155c07990c08c6b3b9c896859187ee44da2aec403226d14ae0e281c3226a287c894424f842e093a161c2c305b914267ff8e9304b2403225cc89d12b5115605b8bad06522d5a228cc850d3630a464d85f7086e20cc3e994d8878f14cc54e8508878b046c97b81ef0e750b86170951b0ebe16443dc84b886b73bfc51b811b13610a8e432840684d708bc561405989de279402c8a0104d60d6c4d4426b8d2e0b3c4c094b503ef1d843ac8c1f0d49016613583910a2e27644f2849b09de07dc02c8617135227ec1678671130252d411786670eba1d5c4b687a5012650fc4ca89f7266e15948e7426b8a2e27644f284ef24d609ac3e28a010ec201644d482cf05450d6e02c8a0104d62794277835b091a0cc40bf426b8a2e27644f284ef04d50d6e02c8a010a2e27644f284ef078a545c1ad43c58722150433686091c72211442388490f7a1f2c3e88e1d24d233fc2ae8115077e25b40f48427078a1acc35a86051ef90f161c8956f0b460d6e4fb839b1395016643d805906b607dc30b861f0c3a0f144fb8603145a0f1c1c88427163e0e2c8e743c780b2145c4ec89e50c6a1d021e2c1f70c2e27ec28b89d913ca13bc4e5835f8ace173c6a141f78a2e276443d89e509de37fc22a81f713950d6e28b89d910f6279427784951396373c6ff845503ef33a44fb40598cee145c4ec89e515b601640f2834b264a265450289fb0cea0c9c24d863506b60e443bf8783102a2a0c2b291cf13ed016605e80cf13ca13bc38486d90a6e077c4f7869b03ee1b8402c41f78be6347c729896c80b31a6c4f289fb0ce20d6424d84ef07c60d7c0fb8dd108a249ac5628df70f761ef41e383c50fa61f94295855b089a0162228c69b13ca13bc1c887050362) (q (ReplayFast.packedGroup 6 0x4004258806303d200ec04180330cce370c07d84dd06e644d40ec838126b20f3405a85ad2b2632d476e871f0e4e44943a68779041a0e8453e8514870312c401d87930e9a0e7422d92a686e7084c923820e835b44cc8988cb303590db62aa913281b33b9c06c80a1a26644bc05081ae869b000c80081d503b61cec86040a18006400477380350066199c23b849707c601d437a8791088644cc895820f048d01260058103001600cc46586f50f2218ac89c8443225e0124896841106fe11e4ae8854a80930de4660400ba26203740019001007600cc0249133014244ac1fc84b1197e1dac381800b19e9028602491332262000c800803b069a44bc22784630142101489b434da4b6012489991310006400401d912d07da1194050844f225e0e0491c9131035a44ca04fc46506d90126024913101ba000c800803b069a44b420d8387225e113c04f86ff0f0a0dcc35e94550e8e43021b9c41b070e44bc89880332256420c1b991350a72270a1b9cccd090a35742a4434da262000c800803b08ca0d34895836d88b20f94050434d8092199c210807e809344c40019001007600cc7738d2922560d3446580490dea113c897836d225a1054019855708e203fc860436d88260e1a1a6d13106da3b9a05dc003200242740c78ee701b200cc8958d29017644c48998b05225a24541ba88cb226e1bd43c88cc10481052e3338caf29a64eaa007c1c10006400407d805f032200ec04480330cce370c6b2871f248a4d7497e93b1024a114c256912b0096107c1da94d306e644d40a5800e84f311dc333834d04f23b9a1a6d12d069a1bd43c883c9225644dc31f8240879311dc3338cc8869b037c0019001006a44b4019859100e909e62118496848f496c8964209841e202465141a38d7e120a0cec41b00f9066e20d8cde826700444ed412d87fe44da01cc03916a9040e9088ee68193071c03b87a31c920aa419982ff069a44a2054c6f9009b504489b4049919603646914003a26e000c024804d1f26067489580a907c600cc92d912d06ea09e489988591dce232c37a87911c6e0902026c3d7009a000a024c0490cce066c08187e1019204b4029889881930674895866703361f847738039225e02a41f18033031203247c988cb01b2114c69140c983360324899912f000602a420b912d08d644dc33387e11dce067489580330346430406f83c91ad103260648f930092066c099800301923e4c026c04d1a8232ac6e08dc5195904ce0818132819344dc333804903361f840ce80a91dce44ac897837707c600cc06480d908a606248bb858921d2014c104419ba0b244bc0cd82792265066e00180a907c600cc42c84171dce44b4123809d02763e4c3cb8899248a066c9ab4247800602a420b912d08d6216477391370112067489583e30092139c89a847b0852062419590c10e0a091a195c47b007244b400d805f0066199c06f81c111ce50446b486f50b5a01dc3d18a1f055244a406a832b03be392484e4429800602a420b912d10b244dc1f182e90dea1e4446b83c98c5616b213cc4ef009209e2174cee70066232c44c93571f25067600180a900921074174419b833a066a174d13304f31a4c61d4003800644cc13c80a92262156445690c08507122406a4279a262000c8998559218209e489a8049090a091c9108c3a82871e4438e83c90016050a13cc003040344cc0d7c553226106b62a99134800b3b9c01986f904f1000e8988667000a10a41eb8033000644ac02486671b8a06246948f93035a06740d782010a39000e860800305d24162001c0a9082644b42108ee70092000c273851d226a419c2a3427991960a0c7c94005a26202a41f180490066199c13c912b00aa10842098ee7225a115c90b812d041244d407c905909ce00149d34457a2623b9c070912d006606240d18f9311961bd437b935d1caa44bc174905908e21056435913484f309e49658ee684f3012409780330312068c13c43d7809204ba13ccd291f25080668f8ca4828b32bc48a40a98152012431191328153146c024c201226202a4899804905ce44b2024c0a92266080489883ed009212cc14a4049a26e006c0549133040244c433384570756138c20a827900920f5c2ac8553218244d40ec820723be091c33d8a7a809344dc89980331b4224dc02480d1226a051426d905884f3488413c44e3a26e02a48998033225a12cc349801113cd12ce26c84dd226a501c82c4457a26644c421282e78ab2154c8609263226902a605482e6885320e477340a98152132c89584ef040244c401986670a2e270c4f3845908ae3e4c0268d0726ce172ca3789e88153132c8958201226212b401982e707c612cc89683750152138c773803908521ffa271c667107102a6265912b096644b433384590896115c7c980a9009a341c8608189033a427427192251dcd138e0df80330ffe1bd403b8557226a501c82c84e31e2223e2259c517099644ac89b84b30896496c89744b3806600444e642e7899644ac1009131095a00cc33382e7225a336c1c38ee7225e0ff401c84918ffe112c1bb842885cf132c89584c9040244c41f282e688534ebc37b42e78066199c6e289af0a4211647c9804d1a0e0ef49b342018cce080489582e7195e125ca69847d226a10a442c89150c0254dc2904429a26a44b489983e709b20a52173c2012836) (ReplayFast.packedGroup 6 0x1e0028083225e000c8008527033e040a002c083225e44d4003846b08c644b48988005019a44aa002d135000a020c897800708d644b4231913108de44e401c9133000640040248ee7006a2d5437b874d09620ddc1ce845308623e4c0cf808b213a077c15e4049a26a0014041912f000e11ac896846322621064663912b0092078c65e802b028d01260019001226612c4041912f0066416407d878f01c63e4a01cd13307c6331c096912a800f001c89c800522661564315913080130fcc89b4007800a44d4333800707c601dc07f4007809244a415a81c3000a44cc041912f0112000c80080071dce017401a80df26462d52003c0072256001489991350cce1564898847b083e125a003c04922520ad40e180052266020c8978089000640040198391096200e4773800900be001c0319059225a038c7c980870216112c52491311eaa1064471410b810644bc1bb80032002010c019839d0f1a0ce409281890316531484e40e388a623fa004c083225e02240029133009244a40e182b500723b9c00190010012021c7c980db08a602d67dd93ea810f0f8c3c74009810644bc04480052266012489481c3056a00e477391350012038c06d91311f2644dc04387870f2218fc89684191121021e041912f06ee000c80083a10b1233ec8744009810644bc04481c3056a00e4773837700064004258804300664d149f587190f164d541ce84531f260114524852303120a24651800920f209dc892403980ba100406f9323007101260029133226a020c89780032002199c0f280b508f633bc89280492256010c258837702163b9c02e840101be00e437b86f90e9a0e742298f9301162c4489c8087037e070484e81ad20b1042e0019001000a44cc024912b096244d4041912f0066199c0859139199e2c447c9808d08a623fc0d4c0fd2139042e0019001009244ac021913503ca199c05a847b19de44940f48083225e0abc272808d011642740d888851f26213c2298812809302d408180b5000a44cc02483f501e901260019001226a02d40858f930322012489b410b8116139205ac0050dc244ca03bd13307c60fe41f6912b198e44b2002d135016a001403b810b035204cc420410ba26a001433394d280ef44d4002866729a600cc0019001226a06bc773803501be01d437a80770df2042c041912f016a44b42358063011206a47c98051041e41640e087a30402077c0f2909d22520ccc222420fa26a042c0d48f9300a202d48968033000640040d78ee7006a037c03a86f50df2078c10081bf1c6a4272100c08b010644bc23580630112199c3d182a901aa122489c808720f244920d7c10b000a199c03f41a9800640040c8800a8283036c06f83231f25042e333810b08f6001424b410b810644bc05a912d06f20014895810b0f6a44c4071821e82671e3c7c9410b800640040218083225e199c05d80ffa9a644c205dc74d08960e7c2c081ed0a8d001605d83e3010644bc05a912d06f211ac0318003200200cc333841d084244c4773913701c600d403a801b000a1bd43998791079616b4588912903860ab48928edd03be078c84e9059031611143be88e681770f8c041912f016a44b423580630112000c80080330cce44ac05d847b08463b9c89b80df1ad2504400d85ad0dea14ac3d182a901aa077c0f1909d20b2062c19540bb816a44ac041912f2262112c07183e3225a44dc05d909d03be22a43db934114de4e142d640bb810644bc89880e3000640046e180bb031606fc07e844b00860de403180890f6e1ed49a0878b0dc64c4c09d8a6f073e15ac0b8849f0ce2161490140bb810644bc22588a8816b07a4041912f0066199ca2a912b016a44c407180bb07c6106c77387ff01bb1bf43bb821e81773334832848524960e2400c8667000602d4a2a8519160e152498b81df1f26221400540b5890a1c4a042c03310a5020e04190c1010a44c49b684810e8d02863e59058810b020c86080a1160a09e2041c0a101063e4c0428477105e108c89b8cfb11290216898824701fe119405d80330b8e44ac05a8ee70ffe1bd438e86f901c2017433393a7226a1ec4690909d055202140e393448177000c80080f901f61dca05ac77b0107000c05085c72002020c84e818f0016229c05d40838b8e44ac0019001006602d482c80fb196644d404180dd225a233c9d384e70e4e4fdc67383e9226d037658280a08107028405a9059196644d40e78003200203ec02f80830b8e44ac01986672262002c06e81890216119c896847f070e3aa41f1841b05524c8c174410b87ca119406cd3a709ce1c9c9fb8ce6816b042c9fd40a1a4b602d47c980a1008a199c98b86e5226a44cc8968003200204cc84e80fd00660624104912b088606ba050c6e5226a02d47c99133085e37046e28ee70142036406f91312182496c67d912d07ea05040d581a91a21050626c8003200200cc0758745225612c4139820e826702d47c98667026644d40a081891ac6518a0a0d41b226244cc099913509024d0c8958003200200cc100905901f6328c38a87910282091a100c133226a06b608594008267506c10040d99dce038405040b58006400405a90c10322506c00540b5885e02d406c8cb3226902d692d87752266000c800803307c606b42468443225644dc25880b520b248a43498f55026502d689683750006))) (q (ReplayFast.packedGroup 6 0x14860866720b2002400084e709ba44d48999217031200f47c988a70015000600480010006400482c80fb010644bc896837908d6018c00290c10112012409d80390e3e33dc9ae8e07087a010489a8527213a01140c481991f2600ec05286df0512082c1368f852249011600290c103a60f8c4ac8180808344b4041912f06f211ac82c800100920f4401c871f2626169400480052182199c0ec80411dba449402f804d0da644a4022909d03023a8400a802b06320aaa022c0052182000c8008033060238f47c98045059e029a02fc005218207643338edd224a000c80080fb0312017c84e8d03284644a202fc005218202346a34041a25a020c897837908d64164000804907a200e438f8cf7087a15b47038725030604ec1f180090cce370c89c889f0c1a16cc2ee860b050a43a4020827b2139013600290c103b2199c102404180c6020c89780890006400407d837900821b7c1058005218207641f18667009a44a40e6805f040a000c800804126ba0014860818903323e4c11680a480bf0d6419e82ff10fa2c9a026c30b151d00e6041912f225a4164000804902760f8c1bc846b0012000c80080fb00c6001486080890066199c9d386c31f0244d484e9129050a43a40208039087a1e9c371820d224a0da471840398cce023458880831b8200e2024c003200203ec041912f06f211ac01986671b821e4c3cb8cf7248a10f49d386c31f0244d484e9129011a2c4401cc89f1ace364c18586d10449002682c912d010644bc001900100663b9c01a80090c6a00e409d40099dce000482c912d09ce44d42c88003200200d4041912f225a11ac0198009226203847238074801f1ffc07080dc8013001491690c08003000c800905901f6020c897912d08d600148608033000244c4004912b08a63e4c007891501b248b489a40398f2e4fdc92286fd0162564a007c003200203ec041912f08d600148608033008a29246d592350312427489981c707ce137465181430e29002682c8001226244b4333800f1f2600e4773841f29a644d40e78005218200e477386bd226613740019001010644bc01995930e4e4fdc004813a8073020c8978033007205748994039810644bc019841d0296164404e400fa0b200048988005218237046e280eb00a2001e6a088c28003000c80080fb010644bc896837900c6001486080890066199c227844b1f2644ac0288dfb1abe36ac0c481ab213a071c00380e11dce1af414d82a12266449487484dd0002083465a4007838e000c80080fb225a00148608083225e001c38f932f26262d7c0b882a90a4e44d40ec8bb3091244e4157829b2249001e0e3848d0006400407d8083225e44b42358063000a430404480332b264e9c26e91352266076435e8ee7108200d403a829d01921bd2002c0050ece00140e28083225e000c8008033000e44ac021800f009a00e41f18423082e3b9c89680df00ea1be45af4039809a003c003912b000a020c89780032002012401c805f1f26036c22993b10e061bfc9ae8539265e32e403b8d6500ba44b482c8ee708f2076c0cd405f809a001c042912d00be4cac48a405f801e000c80080072256010c00281c5010644bc019814116be4d0437c805e807300e40078083225e001c895837700064004021800508da07140198085225a05045af807726821be467b843b072a017e03a813b00be3b9a042c667195d01de0078083225e001423681c50112018c0a093ea809300e4041912f000e44ac1bb80050006400484e852701961cdc080858b08a60e547c9819f064500e60019001000e44ac0218005010644bc0198049213a03f40c5852700720492024d3a9001e001c8958083225e001423681c5011200cc02480771f2602140438ee700ba02a49a2408780ee04ca042c0df064501de00780072256020c897800508da071404480032002036c0c88453010a02d2024c08d000e000c0248077160e025c1a84049800e199c7738145009101de003912b010644bc019878f1f26114c4e0404da26615540024039a05e032a007c0050cce003c01c8ee7009a017c494912c80bf001426c84e7014244ca026c419084644b426c9132807302cc15480072256020c897800508da00cc01c8077009a017c896404d87c6000c8008667082e11e489991370426006c82c804d01a901de003912b000a199c03b8caf225901de01980b3010644bc23683bf00bf35a431585ad226d0136041912f03b60ee41a6400f8166001c895800f1dce01342ae8294809b000c80080072256010c041912f000a11b401983e300ea1bd43c88ce7225a105c1b6400f801e41640019001009a03e407e935b213901360269125055e0902026c00f20b20aa4003912b000a020c8978003200200cc047862b22720ad489481e10dba44b4026820922664cac7c98453226e4ec46bb863e809b000c800818903223f347c9400f810644bc003912b000640040028d6500723b9c0078f930f1e000c80080fb010644bc236803307c6106406c912c8073491437d80b3000e44ac019804c800f001c9088ee7226e0fdc07a4007800e4274046803903b6040c024c083225e00142368003200200cc333805d006a037c03a86f50f221e1465c82a901aa11f423c9139225a0de409d88d70a7218342204039800a000c800803320b24844773803501be01d437a847101e9) (q (ReplayFast.packedGroup 6 0x5764c4815d033506a64c8815d13321a5c74a898882bb26540d4815d132506a64c6885b0352386c4c841a98ad21a640d48677035a1b040d584ef13121e246a187e51316556434680ba82bb06a433b898f131a06bc4c8898902ba1b1405d868d131506be4c7856d131a06a442d8dff0c121f7c4c441ad835206b40d789910c2a02ec0df85d3132506fe0d7899110b6262470d819b9332066c4ca41af835e175c05d41af835206b438585cf132506b64c681ad132226544c481af132615b40d4885b033626646ff86090fbe263a0d7c98910b6386c0cd8998835b262c2e78993131a06a436084ef09362814a828988835714dc2a09325133106a63438996833b159c73f82350b9e4c020cdc98f0d0e265c2fb853d086e47fc4c986c11d1a13bc1c885ef1316185405d845d131906662c08235047e445a05dc9bb033214bc0cd8609033a18140d481ed022626fc2fa860b13721b04167862f09de266c24681ab0c9e35344af8e27136a02ec58d89b08357066c304819d0c0a06640d481ed137e182c4dc862f05a232bca5741a9833618240cc88611bfe545c4df860b13723a3446e94b88337066c0f689bf0352266c08985f50a5e1cc442294ca83530b3c0cec1a912e5066e14a819d12e6066c4df85f90a5e1bca0d4c5f9033f14bca60419d859e06643ee819b137e26e44da8613135d066e4308e1b137215b429789af0bee20cc3ca80bb0bd504262ba8108833326f40088861033626fc0f68e1b137219940cc8684833700449d6819990463f4c4d741838cf21a2c2b086ee82ef126ca2740f9959e03e201ac0350b3505ce0fa81ea82e33a8c16f40638f52018a0aec5cd0819008e0688022821b0434a01414b901a3a820a2c06d11c1050e1f1840a828317dca38402381a6008a04fc0b9125500fe01f809e82770d744228583259d04ce1a7812d83fe23ca092c2cf05e5044e2f88113059e2d92089c80f09760cc4297920e82173a34145833b06fe0b1a084c6791ec6167a081c603153a01ba080c22f04ce52d207fc3970bf6175c11a85931cfd03f636086031d1a0cec209837f058e4e6a07dc11f25be502207cd0df21b20fac76a40f5846a31fa073c2371531038628b80f9012e25442e587310e461f2494080e701ea24c407040e781ce2b7207ac517012e038463180f5168e3d645ce40f98a2e038407c8c630b9229c207cc51701c203e407e84ef01f503f6167896e81f71a6c39192810e621f9497b957714cd03e628b80e101f625bc07c8a7115ce2e7408d9451296e56bc14740f98a2e038407d896f09de1a6c39887231e921f94940853901ce03e207dc51701c213bc07e84a52b5e059c39888330e461f943e9928101f203ec38680e681fb145c27789510e621c8c3e487e501f24a0428b80e101f624c407340fba5ee29c207cc98315b903d628b8c63126a038406f80970b960c843348c7f168e2b9c39c8237125a3224115826f027a08fc82640e781c2145c49192f7123e299c06f8c6a81c71a5c6f740e18a2e1a1c07089e713e20adc24f8a2681c31a1c28b89ff0bee273206fc6031539036e7f180da81bb0c8404984a881b7036c277932907561dba06dc4ef09ae133c08486530c064cea06cc0b31ec903362b986a481970cfc05b40c99d9a053475240bb936a26ec21b89ae816b2a045388437149902ceadb859c8163061444240a984b639b2053cf911f3a096473d40a5aa4e18ba050c53b2471027658e8bf5156602462b683e081132a644644087803622e444d894f12061c5c49a4085864a4ee2041c5770b41001617a800480ef08647c24075846a08bc577400f846a003a031c33f1ddd017e2949106800b0004002845080bb4e240878176809b0934000404980f2180c8e7956f07162c7a022c44d02fd010ea9592ff0f350106329859709a900e68fe8a30806b19245664033a75a208c3ac82c2805f3c8c762400f845e25f2005cc350a0e2782004c01b01220bd405b9191126a05cc4a740078baa3d2c872400586fa18f2001c0c303be044c0174001800a430400780072256000401c84112262020c897844f1f2637ec6e2837f00a200cc0058ee707c6000c800803501c201d437b92fd031236ac84e80fd024a12b4004400f8066002c773803907c6000c80080350002001c89584112262038403a86fd0eee020c426912e800f003c899803907c6000c800800b1dce00d400290c1010644bc0198dc11b8a12c42489131226e097c87480410dee232c1748f93009e001a020c0032002003c89984b10066002c7738083225e0ddc01c803507c644dc12f90e9000a4304333874d25fa0e742298f93161a06240cc81a91945003e01c83e300163b9c0008083225e00cc20b84132262003c8954039807244c404280008073020c897803922560ddc001900100163b9c01a803301c20ff43ff844b22ee1bd437b85810f0a02ec0f690831dfa44d201cc00106fe492ca6a92d30002237489891390002121489a800b1dce03842d2805d000a4304041912f011200e40e8912880730da49928804801700e4899800b22620b9c00040398002199c0ce400b914e4844000841908f20014860800b20b2075466f400b80064004899912b0962020c89783770086000420c8667226e0ffc3c78f9308a60e743c3871d0426534c89a4001800a43040d980008013039c1dd4001a25a) (ReplayFast.packedGroup 6 0x91c0e98139022a13340958d2f020e04142f9831115264a7a09cc22d0d2609041b781db075a3f44005821326521b0430a836b06ca091c0d482570272059c7b0839104da1f5c133875d0f4a14b44f5858f13d909b69408267a96a39fc167897c84af25a44b8896712d61a5c14942479c6a4e240868311027206bc55a824711d506be2a081ae848f13ec79d41db8d82090411693290426076c3498365025a196c69d84cd21ee34bc2ca848283b7002c0c781da84831b04a1e422d85a6334a115c55511e1089600781ef1d91087e09e9052842748dc946420f825e1f8c107821327322f22109c07309fe3a3a107c7e3017627244eb839509e65552054cf731d2d029e05380a91cd609747c540a984be02a2106cb011eb9082e8159085029a438a0f2cec90b92003a0edc00b0d260dbc79d8f61124e180438383c300e604dc2e88f2683a71a5432084db09c106e632d869f0cee2b4a0caca990335063e27b84fb0175051609e81451d55057ea209352817f500c16780150bcd016e6e7929680ab04f47df400b8d820154005802f859e08fa005c055031e002c0dc81d3017e04540178a63181a319c16f82350ebe1cf416782d315b220e404d805b032900be05f93bd049a1a4c00580bf0b1a094c0c7805503a606e40af836f005d057e0af8ef302aa3a6a0afc15f06de05120afc15702be0dbc81f40bf8d260dbc005818f00aa074c0dc81db14c6319c08d8235017d07862e7943883b7002c0c7805503a606e4383806d03b6046c1268a6128760b3c50541dba87a09347ed900902aa3ed20e9c96513c6270c4f085cf059e1a0c4bc41b9a6fa38d49c494030366231c5758029002a00aca3c82531bfa04e450e8a6314c229a41268235066e43aa02ad28d0c92120c34981b91b12500c114805500161854097932900f20dbc3838965138625e425787708373015494686470016185418f85351b2906a61b78706831f002c0c780511fa1063e01e8055001629b400c8fd082a308d41178abc81ef08d44e340c58ea208fc07b8ff11ffa3fec0628ff71ff2242c21c40f79d92093448c40db84ae51946eb8f4281af19cc25340bf9fb23ff40aa8fb280ab0a540f280d70ce6093405f81a901b601541ef92d303c1015606b81e50ce6093405f81a901b60a5402a81db096e2d4410540db864e251412b946513d23bbc19b819a80ab035c00580bf05be1d743d787a503ca19cc12681a9052a174c1c8858f13c201544a289e905f6279202ac8d5052a455c02a8e8507ea401202ac3271a7604bc266805501b604ac4f48105066e37f40cd40bf83ca035c126800b12ca0a5408a812113a205440dc820f017e084c075943d1f3206440c790c52142074c07b41b987ba4b4c9a840bf80160a5406b8965022a04844e8815103ca093405f820f03720832107c1f30529083614a8965022a04844e88151041e0834075821383b62a8412a420f92ca045409089d1297603da106c115120a399a07bc1810dd200a400a802b09a2254c35982cf0e9d02fe05f825501ee15320a8c8d50f1e01f41ef8b5109a602f407686e91241035e14a81e50ba601cc106824d01ae235403e83df15d62d4405f80ed04aa215c0ad8151207d035e08a820f04a600a4a0180d6841f3bcc0ad81511d8a06cc74d420d852a01cc0f285d300160e34106858d04a6093477b420d80e6174c749420ba00e40241fc900283cb0a540058a6313c6059697b811b0ebe1cac0f7816481bf166411f400b8d82002c4f18c0d03ca4a34324867705a631cc06f8c37023e08046338603239e0e9c2838c5f19e2123454b4201846a17ec1cd82e081bf4a34323864b0d82002c48d8dcd0a66037c2678c67037e0e445ac8c6e83cb002c3608c0d13c60a541c681e500e60804299898701fe319a100c295181a278c61b811f0a160e5474791dd1e3906fe11a81be83e71fac9698406833308fc6c48cf91c99050eae08886813f20ac1598a6c80170b3c2d28143251a19dc169809f246e1acca1e864900162bac2d28b0119a6489441c8483003233c490981990c5645720ccc94d0b9e08d40cc91211ffe415c1b991108017050c2d282d30016357c2879366801716940a1809f0d6614cc169869306ca0dbc9468677095e50f4324864d0416120c4458201001638d40f9820c8403003c282881c8017016c1008235001508369c48ed684174a3491b85a5287a19dc324823f1b124b44726859b28063d1c67887070a9622947b0915c813f050c94686470b4a0c8443383bd0126027c104862d1b6d0826349928d0c8e0ef41908867013e082400c83d3244a18b46d0420986420cbc068836f1a3e4b1c00a81052b8d050e104820b0412006490d85a5005a009c14a92d312aa1ae40a1420b8032486c0f282950642196c4d08019243614cc3f783b3070a0b3c968848284130e342d2829503ca0f7410485330d66082c7078ce31615082e2d2829503ca0f7410488a10fdd082619089870e860ef43f783b321ee03720f2c3210d261aa40ff812d03ca111c3a1805d06ce17a49df83ce840305141268ef283cb1aa43a1864083c3255440041db8fea21bc20083f52285074608f81cf827a31546cc8b30839b048408f8964838f281c92541c5979639e20e0c1ff2b1906fe1178ad6835f14e4539402f805e40fa0d6c397129106ae27b86ec835320f416f419b8352))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee6318c452732029a06cc2d30c06048c28680ad03763e0c06c861515ce29c460d9591014e08c404d80e103de3e2206cc1bb036a180c02a865d0d3e14d406c8565037a34bc83341bd88a229c46318b47188a092c3388121266e1eec51240d98c06197434f80d9090506ee324867709064f7c5388c63045229fc62241b58c06197499380930a6a0a4432493de829719744768be31c3619dc6ff8bdf0c120b3c5f08aab01222c541a18319012612940a595a080cb12ac32e888d00c906662dc819514be4e644b3419593a6294c2e48c32821730244e2939917f9036e0ca8c8d0352042c5f281990c2a32043608c8701b62ba448f875d0f4a50fa06dc195191a042c5f281990c2a320460e85fb03521b046438567251a191c0058b9f1b9a29cc0f88e651692036c11a85cf049a3774a7841a9832a32340858be50a2e066663289f32732311a0cacc65185e208c60e8fd31915042e0858c8d0bb2065464082350c6630720cac10b191a17640cc868910461d646fa810b00423232085c1950c060f8c0ca810b035106566408195035106ce12685d30f3e08d413141a98352320411a81a91902321c16e875d0f4a250c60e41a993e601cc1f186031a4e321c2e983e318ca1584942419993e613fc6324195991617d48de8195188e3194a9d89f2832b1b0428b8be5031b175ca7a4187846a325209fc13f05c505e623d8a2a82bf0c841a08179036a06dc857905e828b180c3348102814f27344f889ff0d3617dc21b874b0f9a47844f3409d85fa04bc101809d014d050e48e915d08a104e65df8be30fbe2fd208cc4f11805040645b8100820f29340f88b78816b221405a8a41149a123c8c541018de202ea07bca151249039617a80c5809a1142054c6cd15c602ea053ce6f1fbd02764b78896810b1a7c29a80848113094490e885480af027422840558aea1eca028c8d30036008411493c50cca0222009c1d90505002e3608013071a02a43498013007a002c02b805109f62bac169883900aa031435986b5014e173c3f1836f0375029e06286b50d6617cc00980a726520b4c005805700a213ec01e82cf15d620e402a8cd326621c6c0dd809303d20824212848d1c89031600980a701524ca41699225002e094c00c800b00a213ec6788419018a173c2a3894d2869031634980130016014427d8aeb10724ca42a3892706de082a053c0130c06029a054c00b00a213ec0098aeb027a421a053ce0f05a62c02028c01300da4ca41698051059e1414007806b013e09340f0409f93fa018c4bf406b93f225f4031c69729810146669820c804f472c8a5825d1e4d004e02b80130c064a3470786490166473c01395f52799009e009928d0c92473c1c886031c1e08a4326932900ae002c34983a705a633c4013805105ba1d7c3ac87b924d6300c4ee40518026180c707928d0076074c1678198804f00ec33f84fb004d00eea0182cf1b11009e24991cf0a960b4c30180b3287a16041b7836b06ca33ec167814300764fbc031819b09260f8c1ac862b15ea06f4018802700d602a4465855100a101ae86f84dd2091014612e85db218616ac865403b80d613747d48f9704ba39ca013c03b004d00c601887532a8a25da018d54513b1009e0c88cd903f21d4c080854513f5004e02b800b0d260d6406283b3030e500c941809f002600b4013837f04a610ac0e9836f059a0b3c007888b27b6041c99680a700760392009c69300ae03141d9800b013e061c941940306b20eec00b80130062014412982cf014e074c1b782cd001e222c08380e511ba334411540e587c610ac9968a4f032206f40fc8ae4818b00bc349800b018a039408c89551542095409c80570c460b3c1b780f71616087c05d41398d26015ca6b87ef035202ea08cc693018a039402b928d0c9a29b401694d703a60dac1b282cf1f0a1414007830f0329041e2808edf04ba43c2072d40326f600ac53693a8818b015c005842d01ca38d49c49403036602fc167840700520054015820f015e0d6c12983dd0189039621680570016101c167823f0c4602ec0898235043d015e02b80e502bd03de00784fb0289039602b958502324ef402b928d0cf2191c29983210cb603dc0728d1103e503de07b80570a660c8494686470cb6344207bc0570a664a3433c842b012e0822072c69300ae0394946864909060c84299805d0176044c1b782351d85039602b853306420394a2084cf0b32219c94640e580ae08fc94686471b99015e07b807901ee041c02b821300164a3499486470cf2495c09c81db286e08fc41583b728060a241f181d31ec2095c07288dd24b62cac06080d1249e360c0c090c7031a156440540e58d26002c946867924ae50dca0181d32652095c7b080570486086441583b7047e1934072902306de0d948638f43031606440c28f5683b7041cac280f7251a191c09c84d10d6619e49948213001618542b082cf1b12500c0e98f61017613dc57941d383521a4a09cc58d100e13343f9859929bd041e07b928d155a192c324926f100d03de109800b2652041c09c8f61155a34ec9de81d30b5208d47b080f7093e27aa0e9d11f221e3b8420080bb0d8229b207bc0f7046a27ac90489f68273041c55693bd020e16a409c800b27123b0c16781e482730dbc3494107a6521a4c109800b0cb608b41b5836f06ca09040ed83ad1fa2) (q (ReplayFast.packedGroup 6 0xa54a3b8519004e0224297801108a22acc2d785a70b5608bc0334089809e012c045801d0111021602b801d07c61baca3b851905f202148cd40899c422a7a042c0110ba61142027c0570c06168c968859b0c923de4025801d02ba180c2d192e30b3636246ef804f0cba194c324808901aa01dc10d801d015202d404280a10db234f40ef83168143180c2cd8649003a02a406a865d0b46194c04492e31b12377c02780b5010a1b2c1a580a1149e28ba050c6030b464b8c054859b0c92007406a865d0ca602246c48ddf009e02d404286cb00ae029430492d11ef21594114804b084e028414a40b5812602d457f82f6816b1b647c184748153180c2d192e30b3636246ef804f0cba194c324808900ee086c77d8e7501523d1c0d88ed1136d02a605a86030b464b8c2cd86491cea015c9688f791b121974329808901aa012c00e8535145e49841b0836b0db2500405440b58c06168c2cd864901aa4b440258057163e1254286862b0dad0286050852f049a019e33882dd0eba1d5c3d7876300cd028651e8bc924462d9a025c6030096166c32480a08097012c92f40af8d3e362403240a18d3e19742d1859b0ca62442045c603042e015c1294083803a147202bc37b1c3501461d48082803b0284301843f01aa007496283ab02da3de4ab780218c561b5c5a186d4803b0074045860301420354517862f0c2e182405780210a4212dc1514021852a14bc51d94db00ae114200ec60301420354517862f0c2e10fc057869f19c2008409481270a42486c0f98a3b00a2377c241801d0b35008609c8603010e00840d8408799f603a46af85a280430284057860301aa10fc9ca8a2f02720404043808b078e338492581a11c5e0884010820d11aa562a045c60301420354517862f0c2e02bc21f9395249604e4080868100421144043860900ae180c21f80a101aa4e545178681004218bc9f480b50dde280c35f81a3145a168c2bc870109ea0992010c02100221afc3779187232e406c7d38e61232211947a883a2810f022c34380868273180c05080d5145e18bc30b80af0006071445884eb19c2014602885bc8203000c05782fc81ab18746248d3e810f02340d88086815f000c1cc40ad87ee0fa478f40a1800602dc32486030092167202bc29517ea15b409c40498cf619dc011c2f524ae0312001c0490756000c32481a30c06000c324859d0cf6084c90e86690092193403b8efb075619dc1d880af047a362434380230c5e182402b848b03e5008e33481852752051c2c686690a420be43b780011856497421c400380060d0c301821f0426000c1a382d301aa373c011862e800701241d5821f1c364b4c30180ad01420ea41d8869f0cba1b5c36c861d157615240f188d5044e120c2bc8003099a132c6978100843f0234252886c815b39d405c80c70a1a3e0a050c3ab0ca656142618383097e49840d180a106c63e0a050c10f0ede0be48cd80110419022602982268093087c30e860304265244115886d00920d1c57a4049843e18ac7468089009205b2044c2131d1a02243018669045a1b6492980ad043e18742a481e301423e0ca48822b10da280c34f865d1fce08c422f8d8925a2166c04a8653120202ec21a882d146a24cc5dd42318c060a142d1422d8c0619242cd422b9df61934148421f8c06084ca48821f06862f1a113c69f2571087e8e786490daa1b5c1a383350426180c929861b154d084e06780d3068a187c2af420f985a2b0c1378b28841b2b8c053420ba2fe1ab48c342098bf6304209dc3370cde126c2a086c909e204ec18640d981b20e620ecc5fd046e10ca06cc1d90d76001c1f186770b0208fc11a80d90bae082406180bd01a2251c66683e3157e445c88e838d07e23b8a02dc50d1db2016a06cc6bb01b21c22104c6bb01b21d020fcc1ef03e2268a0f2c1dd03be51e20f0c677264a185c2bd41d9859e0e620aec3e30a361fba06cc007046a4ff494a887f0c6e03641cb8c1681b3397431b8c8280ab01cc2eb840f0f3e1e72003c0db0d0e01540f680a30be6001c33b868d01b231744f59399187d036633b868d24da08d434c86770d1a4a34277906702ba0d9438480d882bb1a640ec8b8b16fe07945b8400798fe18145738237183632240f086b31912181457385f301c2057411b85692b5e001c30e84930daa1214544842482bb192c26784d1072204545b940078be603840ae860515ce08dc64485692b5e1acc2a480070daa192c54484ce800f4c9422889350c4e373c6d080ed0b9e001a0aec15d03d3357499241e5925e2b7a0f0ce2d1889028e06d868700aa07b4051893518fe2be40ae41db8d8e2e720aec451191217d411a85cf1e2a1fdc3a48b2504c1028e33b868d01460a44308886d15f249b406cc0d902ba30fc3d08c4082bb126c9cc89ed058227aa06ccc5d0f42317a051c6770d1a057405185f5172e27ac2518c3e814719dc346815d0d324a3427781d90d3219dc346928d09de23645c58b7116fe028c5cb8af919d215a406c8b9883b316ec39181f50f7e277c4f589c519d2274a06cd54d0f75015606c80550a5e2f8c5b18be1136a07d42dd85f7176d06ee2fc822682bb2e6c62184a313dd015602a943d02970e6407240d982960b3c06c8fe3036a06ec33b928d03a6057402c875312f5074e0e9939915aa2ce43a98c6083a72b246218753165d) (ReplayFast.packedGroup 6 0x21da032c071006a03f4a1e86150016019c00980791b1239340328d3906ca2b8c02c827f0002093404f406580e2124c01a80fd0c2a019c6c48e4d018e4b4403c9517090e1aa4a1e800b002601943458095279e013449340959ec20b92038c035015a180c04a807100ce004c05d821b1a4e002c166865d01fa146c14a943d027a03fc3008d2f152a2ac426484c70326168ca48833700763bbc74e8fc0815b180c01a809500ce004c0388d27059a419412a8899009a00ec0258bf30a820b9204ac00b06c20d94347816f0c92219c263859a80e3025401a86031a4e002c16982cd00ce01c4347906502de09d412a88990c92060c54a8087000236242cd84972752242421c8181249e2212038c60300ce01c405680fd162d02b601a865d0c06349c04a80ff1a5e019c0058013067650f428d84c71ec202d40be4095806a02b41b28094815b180c01a80e91a4e002c07f8a9501fa267c16980670d1e1bbc32484970906166c9278d890165025607480350016019c3018d2701fe2a5404380fd133e086c16680130cba486469784c9098e168ca48809500763bbc9d4882d260e283c05780ad019503fe13a931b025903a601a80e58a36002a05ac0ad016900d6301803501ca019ca9582f30d26107451740e58fba019ca8b801309f9032e794907b02a64372062c6030b46107464f40b39eda0a9a057c1af104229a2044c00b28e901c600c92d1087e08e2033c0670c920b3c56640678c0e167414f807100ce14d430382cf00ce0224002926102663292044cacd0146219a038c607059e01c44338acc80e3228c26382cf28e9019e00286070b3a02cc4518503059e01e4adc8067087e18540428db11ede14cca2985470d2a137c6a884471ec2138401b814d06a61492033c6070b3a0b3c45180790a060bcc83390650d2605bc2a38253083a104c0009517054222946ab8a0912ae097476340499276105ca8b4023859e001417a80b70092008c1a788b3123a45ca011c2cf00924c9401182cf05ea02dc281828b04a60312024c54704e2140c1298026804702dc0114005800a00242a3400580120c6c1678607000a1674451804900ce01c47b1864d01120dfc92580d3052e224a044c31b2b36170c30c8a2080e3001402480670c0e167418d82cf0ac202dc0388089087e02bc14b8b7b061d02d68a6825d1e5102be17a851928ee214422840898636181c059859d052e0aaa038c2cf0092002440282c918d2201424b951680cf140c12986070166228c18d850326420afc18782ab06fe1912024c607000a02cc451859d06360e9c02492db057e0aaa024c049000a4f7c0444049800a228c02480671bc219e43608d850b89019e303831b11460e9c05982cf001223d46d28e4302f6495413e8503022e378403380bd01960bd44b1848b1279019e16783548093001445183a70c0e02cc2ce800906360b3c02488f51c8636940bd829724a9012600288a3074e4f7c30380b300120c6c28182cf00e2201419782cb06aa030c6d28067009101c645183a727be181c059831b0d421974ae08d8b1c86369403381110cfa1962002c6550aea001416786490d4219743298f4304fa335c0388acd059e0392002c009059e201400240a38c2a14d2002c6550aea1924350865d2ace0012024c3d92b3602f40658d8f028500162ba8009063619541ec959b0c920b3c30382d106ae032c566800480130c6c30380090caa1924acd80d500921b641a58bc480930c6c05140098c0e0b3c05b859d015e012406a834b178a0e6400440af8c0e167416582cf015e012436c40af86365704303859d24a602a414b8312815305e40ef8aa6814b1b5c41386d4804f0b3c01340a39a4a1522050c4f702fd022632e85352b0102162e5801c8107012c04180b708a1020e6378c0d0bee1a640418c67010a30dc30a8295009602245c74085981a021463785f71cae278a044d48313c5020e0528c730d3e028c0418a631b9a317c0508c36810730342fd80a518e61a1c228867700962e3c044868d010502960258b8f06621a5c60685fb241d028e0258b8f13c6028c3bf85708147028c3cf8c668147278c0258b8f15b2004c63985710d2e1e0c7db8c0c81433f844f1404b859e022c0258c7318de1a5c8318ad881171a1c228404b81160a540258c6701fe3032045c00b0a2e30dc4f1811f09de05c462f4089986e02240458c730cee128c4f1408b82425582044d51908a1020e04180858d36317a041c72f0f5a317c14a8c0d091e0e5c0a08c6e80cf0c6c35085351fc9016e02d839900cd016e5c4808501062e0c5c28b891ca219ac02d8530810b15045be40838fba019e05b8b8680b717dc5b640578cea04f43b187c725364bd4276404f85be1e643ab85370ec6372436c404ba0ce049400940318ada241c0dd849d168d004e00980570116009e05b814a8027013c1c886030436015c00e869f0d76197404280270cee419c94681b90dd6035442184ef083a0b4c1d7850d08d24fa4317936700b63b6429b81df002634bc30481b5014602bc29a81b1022a120c2b2804b0062019c5968b330fbe2c82033c06718721d4c5634067893e1e62018c19b00622742025d2e70a3d009e04180670c06048c02780571656012c045801d1b42022400884511876009c2d585af0c564562044cc3b08e5019e00e80850096022c02b86030ac2))) (q (ReplayFast.packedGroup 6 0x150c038414580520c1a0a1ceb106062a620a0d17d22f2149c8534139890e0472099c035047d04b675d85271e31040e5c88103171a2dbc34c8e94820700d405bc0b717250216042810280d301a4679412780d23d9a092c0691b01048e0348ad2823b01a4578411780d20ae2089c0690629044603487e6821701a46ad410180d222fa07fc069061103f60348e0c81eb01a42da40f380d23752074c0691af9036e0348d2e81b301a411140c580d24cfa057c0691a2102b60348842814301a410e408180d2196202ac6751afd00ce63585c914f100c611a899c805f028c31d820b08f2071a008c7a90669001e0088035005e00cc5cb8033005e268c00380a300e6004417981b320ca2e62017c031005e01a400880d9015a0c84003800b0a3614cc02e80a3006a21d4062874300e62b8411f813d045e3a62017c055010200bc008800b01b6001c051848f01420c9c28d80ad025a2a542f981aa810303140084055805e001c051848f0062004400584ef072e0152018c02f0022002c2778007014600c44f580d9046a3d847ee87e52ab1013e36680a2805f00bc008800b000e146a017c0ad012e004459189c5181236a406d80d9006a3052003c031002202040058517009e0f8c003802f13be30cc08f8201181100be2a086bb0a8e004400584ef005e574c24d86972a0a2712017c0ad13a604f405f8235005e4152040c3e3000e1aec2a38033002202b45c58541134613ec6d4813d26f22c0c02d831d0a66145c02e9084809f0f8c003803300222e5c62e800b0a2e27acae98c3e80771a5c7154033806200ec34b8033009e00cc0fa803b0a820202027cc5d06624abc07e877e807700c401d80330022036c06c80ad18ba3d6404b8b408077004406d80d9006619dc0038c3f023e142c62e94f9009d00ce008803b006613a44bd403385122714034897b015e02b44f780330bee14ccac0819b065a34ca057c03b002100ce00880330077036c06c80e880670cc40198cb70d2e1cc44e285f713dd00ce19880110a7e4abc08f877f0eb200d473f8c3e806300d4008c011016e00c2008c0310076036c0088032806303cc01180ad012635ac5a3803108a22bf4145403195ce2d1c6b5803101b60f046444031815a24d40578b9d028a31145738067006102be5a38ae706521e02056c0f5015e00d405686bb01b219dc0038a6b13d6144475392f6815b03d406d80ad12ce0cc42f68a5e815b02b40fc80db01ea1d6c7b0808081eb02b44d180ad015e00d45cb80d901b61a5c5cd85f51452046c11a92c2815f02b405780f5173902be07f80f514e202bc5a380ad2b5e32240028ae70bf2076a07fc0f52b5e31fc6448a71015a17d4a8f83272ada1aec384800708a2364460d40af815e08a407a8a99191217dc60d40f5815a02da057c74501ea03fc54c80af18fd03d63a280f501ff29c417f828b08a203fc06d8c890ada06f4011801c81ff07c40f58c6281fb1e2460440af8bf6306a018c031191102b634380af015a03ce63f8c891cfe4a0434c85f50e45032e4418450815f1a1c03480ad059e2b9c3018d6b015e14d49938951298102be1678ae71ad600741c994c0815b02b4057800b0352036406580e9806a27aa065c00b035203642e4803514d502b605680a314be05944ef40af8d2e02bc065811b006a29ac74a8a46819702b4051803513d606344f740af815a028c0578541001613bc16f875f0fa255644e240af815a028c00584ef027a0b7c3af872b00e6058a056c00b07c6145c003812f03321aec2a38195015a02bc00584ef0d2e15046f28d2d0be614d4a6f40af8016145c0ca83e3000e1a5c2778a5f13be0f1472f866108b6042a056c00b0a2e0f8c00384ef015a02bc0cc9545032902be52f8c3313be2174a7040ad8d761a5ca5480af1ec202b456a87c1018b00d462e40bb8032497a059c21104a501a60598068816b16bc0e4406980d2196c32f8c3a8167196c17c40b181e60812056c11d141902ae2fe8a108147028c01a81130a5e203c6b940a38d0e028c16780aa8147028c0f68bf917c62da429e93c68157028c0898ab30bfa067a051c52f00462acca6085ff177d02561c68ee280cf019c01d80b6810f31d4543954480cf019c33b805e80cf19dc0338c4d0cee308c33b8c6b093631fc29c8c7f00e3482464a40678cee19ec228806500ce126c0ce85fb1809019e33b867b08a208240ce406585821a8c0ce405f8046004a02cc0590cee2b6c457405990da19dc73a404b847e017a01dc2cf002600ea024c6d909121b5a01dc2cf105100d603380130a8e00d4024803b00c9012601a860300e203f4a1e8067010e1854024953903fa0164097806500f236240258095000202c421c40958c0619746978d6127d9012e024804a80cb01c401a800b0c06168c20e809480b30c8442f8232809700d4301953900e203f4a1e861500ce004c025805903a255140e7404b806a03f4a1e804b00b3180c32e804d049a34bc6b080ab1ba5012603880a300ca00d40338071001603f400980c525c62bd496880490c2a362472682290c0650f404382cd012607ec0d88625193e059c24691bd09de01640e9809f2bf602b4a548836815b18c461e409f823e4b7c444405980b2066c7b0875322ba25fa032c0710926019404ac0670c0600d403884830c921a3c16692190016168c21080fd287a) (q (ReplayFast.packedGroup 6 0xc9c1a18007134a131405b402180e21874010402580e2004c33b8067003a0364012801300ce192c35993bd09a1009600493e90c5e1874516802506324bfa012c0130d9e1824012800900ce007433b82170066000c326807105020c3c016826923ee200c3ed804b0722089c110404b884a0592012c01300ce19343258009012601c47a2808d09a61acc35b89ab0c5e00b449d401380e2004c0128ba505e61a3c025808b010f173c01940258d96035404c94c325fe28b403880250cae021c04c80130732024204cc6cb06861294ad082d3212202a2048c23f05ea2262012c0710d3e048c0128f851df6004c11f80710a9e0e6411382f521fa441c05a8000808700b400b8099194d009601286cb00e2095400980432b4234fc36c834b145a0bcc047c23f1131010e00986cb004a0024049804306960d0c058952b145a00b4014801700e21a7c091814714964cf465383bb0d1a05fa021c0930dae023c35a8042811f00b400b830f01fe362a021c00900261b2c18c82d525fe03bc0128e23005a00a4038869f0246051c525933d012205fa010cda10546028a004c043063600241a580d10c56008436d864d1a49010e004834b0c561b6c31680c3014a193405e80cf02f20c5c3f48042811b192c267806680130024069861f0692157a004c009011e023455f8106811f0d0c3108af4811b0e640048a4f014601c40458003002600cc2e6822729e500260468009063608ea046c08f011a054ca9340d98036022c0018033035615b40ec405f85b615fc040405980be19dc34782f300be19dc038800b00b21a34051810b0d1d01a611f888b0a120894741825d1fe1016602f80e500be0164005869f20ce036405e81e5059e0d1c94b86290c56036c29a858700be19dc038869f00d2158c2138125163d01a633b803500e21a7c0348f6d29ae2c7a06cc05f20ce03f44368af481232a9c1698398810f1a7c06c854e80bf01c4045805f032a05ac02682f5059e0784a5a875d0eae1e943b1943f1b7a00cc193801d010e019c984809082d701c405cc86304aa375c7bf86da80bf017c0198235006617ec038808b1d5a39fc01940718cf6185c0389365159901c6384832700e207e400186990bee3f2c90781ec80e301c4384861711ca02e4169850d05d615f41ea40b98e124c9457c82bb24a63a2a038c0b91c36028c384832703d2001c34d81bd0be618140e28af500e205ac11380330ad206b40cc41c5a64a19ec30b869f090a15ec1468116837b1c2499280b909ca230205cc6170172031c24b862f0036031c05c87090c0a180c2868399000600cc10594f2837710dc00341b9891e028a0ccd20f03a505fe17a820c820f00140ba8005019700cc00186991ae502de08388d103a501161ac8003004600cc2fa856900061a643988845043e01140cf9461016d0116003800300731a64ad44003808a021c06581c5000605fc01c81c903e206e40f58005033100e6022803903760212022c175008900e601c8006808b000c06581c502fe081471540398072000c0bf80cb038a0cc43379524807305d40fe800302fe08240de80cb038a00140cc832d03b606e401c804482bb07c40ae40338d0e00ca025c68700950276343809c841f1a1c107420d8d0e0832053c687014d041e343810681c31a1c070422b8d0e290a113c6870a51088e343826a84431a1c50b421f8d0e247210ec6871e59085e3438eb084271a1c73742118d0e22ca105c687121d0826343949c840b1a1c1c941fd8d0e56420fcc687120507b634388de83c71a1c59e41e18d0e2b0a0efc6871821076e3438c2c83a71a1c5bc41d18d0e29320e7c687142507263438a80838b1a1c5d641bd8d0e315a0ddc687129d06e63438c74836b1a1c56841b38d0e2a8a0d7c68715f506ae34388b883531a1c5d841a38d0e30c20d0c68716b5067e3438c78833b1a1c62d41998d0e2d5a0cac687165106363438b34830f1a1c51141858d0e2a120c1c68715b905fe3438ca082fb1a1c53340e78d0e296a065c2cf010f1a1c59f40038d0e05ac0658bad010e0b3c00140878d0e039c0438c5682d71a1c0c3803301ce2a040ba817d16ae0b743ae87570f4a4dcc78a84510e120c9c182816b000d05f634380cb175a0d0c384819d08a105d6343828681971a1c0738a8102fa315c47d875f0e7a07c40658af702ea30b2065c687019505f6343817d019731d433a868718ea039c54080072b5e127c0118033050e547c83b80ca82fb1a1c57b801d0d0e00ccad7957a81cf1a1c0738bad02fa11540c1802302fd060e34380e7175a05f45ab82871a6505fe3c08af681cf0b3c34380e718ae1a1c053939918e9039e343959115ee05f45ab894f010a039c019417d8d0e30b400380932b5e002404b8033050e315c1cd849d007237da0bdc2bf04a6375c66541719b1215e402086b71549059e5a9808082cb028c9a6862b0bc1052e1d48603107d050ea6a95371299042e1f1839902160d94a3c410b873219dc47b8755157e00d434f836b26ca0e3408584c7149503f61b289b280e319dc34f81e10e124c9430b82c501fa044c1468485022100ce64a8007006631ac2a1814a8067029c0198143169e0a1c04980070d36062405380711cae31320a1c143014e001c7f085cb189905761478f8e82a70d0c82f414b893e4824611407194f2172c6118c6b093e) (ReplayFast.packedGroup 6 0x8740d0819f10661f4c41a800680430a2401080518012041c10e80331d2a068a025c19502e6029a020c013001206a40e980330d2e3a52010c009030a06bc0d1802102a61dc2010c009035e08dc01940138012004a00dc5472329004e0a9801b2982004a00dc2cf03f9004e00982cf003606bc0c180212592180c145818f04523f746014021859e00cc34b8e9503c1006e16780210026006c02092e31b12014c033812a80830084009816d0c0601441ee801b022a00240a9808b0096060c02081de809701c43b7804b0446148488a404b808206bc04e81b90ab64eec3f240418bfe2c2200dc01b25c6012a00dc0210012004c3018153003601dc1d583b10436120c2bc82d31f0a094c03d889910320102025c021002600240a9801b00ee0eac02583b11b1209149f780a500830084004815300360102052c319028901060098603087e010400340778026180c10d843f08be473c00392e300ee12840b880418006111c070854723aa042c8b4401b8116004c00d806701ba029422f91cf000e08a4329804109a6064c0fe80a701924b0a052c0130756029206ec0130036019c2c687f302da0292010c009040a0b3c10b808b006600842e7808a819b033c95a409d8a82060a009c01302820b3c04e8107019a03740c640cd819a047c05340cd80120274083821d01990276097809c819b050494f409d8282084c28e8c3b1a564a7a012c697093619b43734013804a027400981411f9e1dfc00480cd27aa0672066c1410d3a1d2c3dc8fcf0efe00240bb93d5033d0276012800902820274083821d03421cc442280e6804b00240d4869700b6004c0a08a9b0205004e01280cd0366016c00981d2819b002401281a90d2e0504a604025804a041c066818d0012067419681411a6503360048025020e050406680eb00270e6c009803281d708740d1881f0329033601281410012041c10e8391019a2072073d57303c50336114845f044d00960048141019a039c01280eb16121a5c08d818509e22a32075c009028203ac34b8731108a03f2012c009035e08ac0128a19030503f607e817d2ae6061208dc697033d039e0738141001220940ce40cd80120504002821d023606740c680cd01cd046e0048005043a050439187bf02ae046c70e81e282af0504a648009000a08740a0881f01d505060fe801302e903f6090815c81bb037454c40498a9201242a340f1832e020400340a9828202d45a64045808a02a406c8f08808b03f4787403981e24042002c007000a00cc00185690bea00e4022810281d703ac0ce41538d36001a0a5d0b523b6149c8e8414580520b5c933821912ba0602091cf2f0a4e3cda064c003019206eca45411b830e04840c64113a412000a085c437041d041e083809281f324340ef40818102462a03fc07f203503c674380d5202501fe07c901125a6404c05480d91d0e4054078807e81f30244046901512aa404a075c121030903a604a911d016e445a06ec22f0369032608d81d0815b3cfc46d8ec08137026c86d90e101523b3a04dc09b016e036476a409b9d9a02c486f4089816203640644087a0d605348674081a32a149c854403b8bca036430740278cf24e04a5c85750c8a093c35395850101007e00f803511ba009c01d80890a66021c00d809b0396376c59d81448137007c04386790c5616fa044d585003d009e00f80870cf21a3401380558012151a013c8dd2422009c00380550886003202ac01f0076021c33c83b70c8a02b2013c01f0076021c33c801b28ba009c00584bf0c8a23140744027800e009c9d488c50301009e9d4801f010e19e400485472422110c006803b024e007c04386790012151c94692110886003446e8203099613bcac280eb0076123400d937b146602042e282d90492009a01dc087075a23745508017263e0222013c18100aa009c4b689651c822582013c027148a040c534803b14c1015673480a90f55009e02a87690f8624c200fc10b02260eb49088009003e03ac06e8027042e08fc40e869719ba068c0c2809b035d009e167802681bb08d4019402785ea009c121870f1131009e17a8203004d007e043810b022610741d68411092a124c908800900360e94014864501ba0bd40539403185622dc1038d551d5206940eb83110422007a06ec41d24220b3c11f8227088603749c480a705f23b0c87f80f9000d044e08580990065042e04392c915420a2ca22814b011318ac2e140878112022c052808901160eac043403b8bf600ea044c08901ff029404c8083006a002464989f51b5217245a5809714e9022620e808881fb02dc8cb40f9832e4fe491680f9166e055c8cc8527215503e681a852720dd038629e8539033d028e1f280a281b30fbc05140d587d6028a05bc3f1014502d61fe80a28163102405140a987ee028a039c073014502962e980a28133175c051409187f6028a046c3e90145021620180a280e30f0c0514043806a010a037c1fb02bd019e01a808480b31944089404b801201ba013c0290b1a500c1064025839e07c40d940218066159c11394f08013002402c401d81f2028a009c035004500260048071287a009a004c01300ce19dc00e8217001203842904009801201c4012802103e6028a010c0130c96019c0048025004218bc35984d10cee024c6a980030d32007410b8071011619342158da110d2)))) (q (q (ReplayFast.packedGroup 6 0xb3c01a823f0022010409e8031209d009e0048011004e304c4e78041180d009e001801120ca00d434b80271382272428289c3138e126c7cf8832804f000c34b9065006a00440138c0b157202ac5fd40278022010409e8c0101ae2ada010d3950101004e35a86b70025007e00985f30022002430286b100c61aba009c0db001b004434f80070a8e003409780130d2a137c29e86b08027000c323868f263600dc05d8446801b1aa43558011001a00f423092271595003600186a90d56191c347805d000e1a7c2a380110d2a1384011836f0a4a053426f94d7088e00dc974800c80230b3c001800b0a2e009c55080030042002c28b80130076009c46e86450022235400f84490d1612fc06285c300920af2013c0030076002c010868b0026145c0138e3528064dec9be8029002a00ac6c480cf01a2070498f8dfd0212049a013c02106de000c004803b0026002c010868b0096000c28b88d5099612fc0138d8506fe515400380c701a6010c011882d013200d40a140438d2a01140628a64804f000c46a8027013608fc112804300a2026488b8ee3016e4472028c94100d5010e039882d01ee0224741403b859e000c005851700264b4c01088d50d1612fc02580430186012401d804506de026c01a80508093000c00585172751010e00180130016131c02195390c5a000c005851700260084263953901be0c6496988d50d1612fc0258d3506ca026c0248051844a03fc074404987520ec4976856e808b362405082448087000c02180350006004c005851700422354969868b0076040425f88c5194e017a021c0030026002c28b802111aa1a2c25f801f000a112402188c50089008616780330006004c0109211003e00d4001800b0a2e08fc00984cb009601fc7879107001e08940a78fad21a9008600180130016145c46a906525a60082009c0030016145c1c680030016145c02580130c9219e434582cf005e1acc2cd943d011d00be03b802e8027000c347836b00061a3c1b780030016012428b8053002611e451740138006002c0248517097a012c028811700a6007451780030016145c002804b08fa170c167813300ee0894009809480a7000c005851700f6015400180590016145c02580510222043408e84c9000e568402981930a7a027479f80b523810166001800b0d66145c4a5807a80a703dc01180708093000c025800b0a2e0234029807b070e071c242800701a20124045838f09a9014e02980590006002c28b804b00a2034c927847908fa007403785c3000a03d403b823f044a004c77140538006002c28b804b00a2329431680030016012c04280d1011a145c02484d5026a01ec1c384850116001a024c0030016012c92780d10d1e145c00384c10dd2014c1b2804880a7000c04583872b96019c02980f700450216001800b0a2e0164042408da712043c26a406f800609540628653295d0166001800b0a2e28ba028c69f000e51740ff80a70a8e542c006404b8006002c28b83210a66012c028868b0e860164068806f27520216053811d00f7019c03d80af237501ee0548085011a3c92033c0670162024406c8f1680cf019c79080a31e550166001800b0a2e14cc19080510e861a2c025807b1096029404b80ad00b202bc05180b51e5502be8e380d51e710166001800b0a2e012c028868b0a660c843a1807b1096029402c40ad9e4246ec05b80592361025e00180a500f6212c00585170a660c8402887430d16012c04b80a90162036402c8f1681533c6c12e825f228a4f6488640978006002c28b804b0a660c840288743014a01ec425868b010a02340488f2500b3025c1c380a70272049408e8cc507ba034c003808b00b20d440b340a78892177c048860e814b000c00585170a660c843a1804b014a07fc22485df197a02342f240a58a660c84057403b80761122045c08b013a0294053808502463af2053d1b30a4e42c2052c0b1012204b204ec09d0162024478f409d9e6e02148dc408b815a3afc05a814a80f70dbc028407781fe000a033c0b5016e46c2028c0030a66012c347864b09aa04a4190886700a207ec1b881dd054a06da028c0030642419c028958f10f1014600180510a66012c347864b09aa419c005851726c2019a038d1b923b6021479b4067800e151c03340518a660c8402880ae80cf000c28b804f070e065c05480f080a7014c78f8f3701463ca2029c053016a02dc8d74053a37203548e24051800614cc190800b0a2e1d0c13a404b800614cc190804b0cd23294a9c800b0a2e1d0c224801f00760e1c6c28663006d012e001804b0016132c299832106de3e52022c10100bd008602280211e09012e001800b0a2e4194969853306421a9c3a1804b015e00860228021230d012e7878f05003e0112020c0030cea04f400584ef023e2174394876502c236741774033a0ca000a011c53d2545008605891808027445c06a9110800b00d4001c00300460012001c0130042074c00980210366040c2ff80090352000c0034021800e07f401040038d3620cc3e991f10e4600240709443000655d2010c0090d361a940108fc3033d008600480e1093e1a6c41987d323e21c8c0048f110006510c08981a280071a6c00188bd0bc603e2002c021008200240198013019617ec10b81df000a012a010c009034600cc2fd8051030a004c01081af000a) (q (ReplayFast.packedGroup 5 0x1a5c0139544803f0024008800f13ba29742e48c3c801b0e44006801e8027003c0e6400d8006006415f801300160034345836527b2045ca1e84990cae330c187804300060044007800b09de0024167804105ba1d7c3dc84b52af2529c0909331143604ec4b24041846a08bc0204049801e00443588075027d010e0088009059e24e401885b11039007e00180110032003c097800b09de0dbc0218009006a0b3c03485b7003e1ac402286b301c5010e001801906de0044007812f001200d416780690b6e1abc03194a6805300a4001403b847e0044007812f1b6a3ffc013d3312af61aba012c003001e002c27780310cc23b22007c003006a003c1678025023e009cad1929e804b000c00882cf006a16c4018800901262a4c54c94c11515003e001803500120094008800f13aa27742fd869729820b3c4bb400f800600d40048025001613bc01d875d0ebe1d643d287b9001e1814003851f073627e408c89e0801f000c00584ef001e141403582010736459201dc003006a099a012c03b004a00eca5a82cf12e900960018009139e1a5c01a80111382271c00584ef0eae1d644e18c03004a17cc30285692982260201dc2cf000e000c01a8151001613bc34d809f000600d400885b12bf900c60088030804f000c31c92eb00150066019802700220064015c7e300a2013200cc0430006009c008812f009e404c00580330092006401d8009026e139c80c821503ce3f7c4c2842116020b3c01582251fe5010e001800b004e0044097804900a20004021803b093613bc25a87c50e5a3ee40b180612806096418f8d891fe50146019943c809f000c0058033004e004409780490032106c743901b04ba012ea1e80008093000c01d8043093600cc013800b09de12d43e28761287a000447d843880870044004804313ba009c01d812f0a82406406680330022275c12a804c808700ec0138011025e002402190190a82172452e4043802200cc013812f001203340f382551fbe07bc021403b859e000c01d80110092009c0978ac7045e04cc7f940498076009c022c01114a2274201dc027039a000c0138011025e00d4167823f037e3fca00cc03b11aa229c03e921b20224054060801901460f6c80940438066009c008804d14ad01064be939915ad00ee0398e86806f0f6c027402b80063d6c347402980220392013c00320ca00d40048321001613bc05f82cf004e00a4282802b0076010401b881713f901060018011001613bc40b89dc8077000c01a8009001613bc40b89f8806f000c00584ef06bd00ae008897913a227a404189e10d2e08dc1cd893e8053000c832943d0052013404140298006) (ReplayFast.packedGroup 4 0x80a00dc00b1359006600589a6802f002c5d540138016040a008c00320ce001c00880230035004600980111e11004e00990cf002e464c0aa815b20d620c480a40178006005c009851720ce00640439015008e04c4a6b9225020a030410a8021000d0066001800b002e145c01e8013219e20c471a9015036207d439a4017802612dc90d807d202a005405e8147010d004e00580ed0292489488080171aaa465c98f825b000100460058e0900da004486782031aaa002c001928f1aae0ef40ea81a71a35004603681590b824e2480a400f8d26000a006c2f30017000c005801109de003c006803500260064a3e82dd003e1d843ac86970d4a17cc6018c35008a43b461c40198022003c00c8a59000600440078019006a2954009800d16b100660018013006a00240068011001e002c00c868b09de03ec4b2896912e2244c24d86750d2e1504304872100ca2b142b2871112d5004e001800d006a0b3c012400d800600d4167800d00620b740018013001a007c34b800b09de07da009c003059e00d400680310076007c34b8011186a2b1c2c294c0801b000c1678035003200349af807906ca0dbc014800b0836229c01e8011001e04bc0138013037e1d447fa8ffb1fe23fe401d8fd903860ac42d7837502d1009e00182cf006a0024008800f0092))) (q (q (ReplayFast.packedGroup 3 0xf4978818901660e34077800108360074317803b0512151c7388ee904b643f401f8f8c803b1acc35a80408017003c0058027071a0074002802b05a208fa00ec033001e002c013801d09961324017401d800a0024019800b001e009c00f8ae300a2000421c802b045220ac11f83dd0c0a00840798007098e2c340118547007200740c88fa48043066c01480210ff6403c0c590cc8057014444c400b800a00cc00f812f00563f7c00580350b9e406a001c0570005002e00584b88087419c001404180162a4201dc00b1a2900d60058298806305bc001402980162332013c51700050096005805a8043002c1a7401f8016) (ReplayFast.packedGroup 2 0x6c00c80b90099000e33a849b027a4dd442e87bb0eca000c178824d002d00260048043001e0004013801101064e6462a4009801200444fe40078a7a001a008c24d009500060058001000a09d4008823f1b9a00c2008c001000a226412a825301a62a840168ca7006d00069de800b00f2002400788a70022)) (q (ReplayFast.packedGroup 1 0x220453b40018066002c0078001004e001c0048013004a4de400c8003009a093435d817b00520bb2004c007278e0022003c0070011000e00784ef0006) (ReplayFast.packedGroup 0 0x680050002500ca1b80150066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40474 : (runProg 6 (evenMask 217) (s40474,get4 s40474 0) p40474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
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
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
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
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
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
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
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
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h46 h48 h64 h76 h84 h88 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s40474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R Z7097 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4900 u76 76) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1833,(R Z5712 u102 102),Z1833,Z1833⟩,⟨(R Z2795 u56 56),(R Z6546 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z194,(R Z4046 u76 76),Z7283,Z194⟩,⟨(R Z1072 u117 117),(R Z5052 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5827 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3079,Z6733,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4540 u102 102) u117 117),(R Z7526 u28 28),(R u1 Z405 1)⟩,⟨Z1461,(R Z5512 u107 107),Z1461,Z1461⟩,⟨Z2252,Z6090,Z2252,Z2252⟩,⟨Z3373,(R Z6839 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4780 u76 76) u117 117),(R Z7749 u28 28),(R Z647 u109 109)⟩,⟨(R u65 Z1692 65),Z5611,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6326,Z2560,Z2560⟩,⟨Z3616,Z6938,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,Z7153,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4975 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,(R (R Z5739 u102 102) u117 117),Z1859,Z1859⟩,⟨Z2868,Z6588,Z2868,Z2868⟩⟩,⟨⟨Z270,Z4206,Z7328,Z270⟩,⟨(R u88 Z1114 88),(R Z5243 u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u57 Z2097 57),(R Z5871 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6755,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4614 u107 107),(R Z7562 u116 116),(R u26 Z459 26)⟩,⟨(R u126 Z1542 126),(R Z5532 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6138,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3425,(R Z6861 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z686,(R (R Z4829 u76 76) u107 107),(R (R Z7768 u28 28) u116 116),Z686⟩,⟨Z1736,Z5638,Z1736,Z1736⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3658,(R Z6992 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7192 u28 28),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),Z5000,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,(R Z5763 u109 109),Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6650,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4388 u107 107),(R Z7413 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5264 u102 102) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6010,Z2166,Z2166⟩,⟨Z3230,(R Z6777 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u27 Z512 27),(R Z4696 u117 117),Z7602,(R u27 Z512 27)⟩,⟨Z1582,(R Z5560 u109 109),Z1582,Z1582⟩,⟨(R u48 Z2407 48),Z6208,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3470,Z6886,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4849 u76 76) u102 102),(R Z7815 u116 116),(R u7 Z710 7)⟩,⟨Z1768,(R Z5662 u102 102),Z1768,Z1768⟩,⟨(R Z2661 u116 116),(R Z6410 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3712,Z7050,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4004 u76 76),Z7224,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z5023 u107 107),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z1977,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1977,Z1977⟩,⟨Z3018,(R Z6712 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),Z4466,(R Z7481 u116 116),(R u7 Z341 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5286 u109 109),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2202,Z6050,Z2202,Z2202⟩,⟨Z3320,Z6803,Z3320,Z3320⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4740 u76 76) u102 102),(R Z7646 u28 28),(R Z569 u28 28)⟩,⟨(R u88 Z1634 88),(R Z5589 u107 107),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6284,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3570,(R Z6915 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4870 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R (R Z5683 u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2729,Z6446,Z2729,Z2729⟩,⟨Z3756,Z7073,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,Z7103,(R u1 Z15 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4927,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1837,(R (R (R Z5717 u102 102) u107 107) u109 109),Z1837,Z1837⟩,⟨Z2825,(R Z6552 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4076,(R Z7290 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5224 u102 102),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6739,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4558 u109 109),Z7536,(R u65 Z422 65)⟩,⟨Z1481,(R Z5517 u117 117),Z1481,Z1481⟩,⟨Z2256,Z6098,Z2256,Z2256⟩,⟨Z3382,(R Z6843 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R Z4815 u76 76) u102 102),(R Z7753 u28 28),Z652⟩,⟨(R u65 Z1700 65),Z5616,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6340,Z2576,Z2576⟩,⟨Z3633,Z6942,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z7165 u116 116),(R u65 Z31 65)⟩,⟨Z864,(R Z4983 u109 109),Z864,Z864⟩,⟨(R Z1868 u116 116),(R Z5745 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 (R u88 Z2908 88) 120),Z6602,(R u120 (R u88 Z2908 88) 120),(R u120 (R u88 Z2908 88) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4213,(R Z7357 u28 28),(R Z295 u102 102)⟩,⟨Z1129,(R Z5249 u107 107),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5968,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6759,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,(R Z4630 u109 109),(R Z7588 u28 28),Z484⟩,⟨(R u27 Z1554 27),(R Z5540 u102 102),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2313,Z6152,Z2313,Z2313⟩,⟨Z3433,Z6866,Z3433,Z3433⟩⟩,⟨⟨Z692,(R (R Z4834 u76 76) u117 117),(R Z7794 u116 116),Z692⟩,⟨Z1746,Z5645,Z1746,Z1746⟩,⟨Z2618,Z6378,Z2618,Z2618⟩,⟨Z3666,(R Z7020 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R Z7200 u116 116),(R u65 Z64 65)⟩,⟨Z917,(R Z5006 u102 102),Z917,Z917⟩,⟨(R (R Z1923 u109 109) u117 117),Z5774,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4404,(R Z7421 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5269 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2175,(R Z6022 u116 116),Z2175,Z2175⟩,⟨(R Z3234 u64 64),Z6784,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4707,Z7613,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1594,(R Z5565 u109 109),Z1594,Z1594⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z6228 u116 116),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3515,(R Z6891 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4854 u76 76) u102 102),Z7827,(R u7 Z719 7)⟩,⟨Z1787,Z5667,Z1787,Z1787⟩,⟨Z2665,Z6418,Z2665,Z2665⟩,⟨Z3718,Z7055,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4012 u76 76),(R Z7248 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z5028 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6716,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4480 u107 107),(R Z7491 u28 28),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u27 Z1360 27),(R Z5291 u109 109),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2208,(R Z6062 u28 28),Z2208,Z2208⟩,⟨Z3325,Z6809,Z3325,Z3325⟩⟩,⟨⟨Z606,(R Z4745 u76 76),(R Z7685 u116 116),Z606⟩,⟨(R u88 Z1640 88),Z5596,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u57 Z2512 57),Z6296,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3578,Z6920,Z3578,Z3578⟩⟩,⟨⟨Z758,(R (R Z4875 u76 76) u107 107),Z758,Z758⟩,⟨Z1821,(R Z5694 u117 117),Z1821,Z1821⟩,⟨Z2738,Z6464,Z2738,Z2738⟩,⟨Z3762,Z7077,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7129 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4933 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,(R (R Z5723 u102 102) u107 107),Z1845,Z1845⟩,⟨(R Z2848 u56 56),(R (R Z6562 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4088 u107 107),(R Z7297 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5231 u117 117),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2053 u56 56),Z5855,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3120 u128 128),Z6745,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4586,(R Z7544 u116 116),(R u65 Z431 65)⟩,⟨Z1496,Z5522,Z1496,Z1496⟩,⟨(R u48 Z2260 48),Z6108,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3388,Z6850,Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4820 u76 76),(R (R Z7757 u28 28) u116 116),Z663⟩,⟨Z1712,(R (R Z5621 u107 107) u117 117),Z1712,Z1712⟩,⟨(R Z2585 u58 58),Z6350,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3642,(R Z6957 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7173,Z35⟩,⟨(R u20 Z877 20),Z4989,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1873,(R Z5752 u102 102),Z1873,Z1873⟩,⟨(R u57 Z2938 57),Z6620,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4224 u109 109),Z7372,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5254 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z5984,Z2151,Z2151⟩,⟨(R u126 Z3206 126),Z6763,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4636 u109 109) u117 117),(R Z7592 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u27 Z1560 27),Z5546,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2320 u46 46),Z6172,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3443,Z6871,Z3443,Z3443⟩⟩,⟨⟨Z699,(R Z4839 u76 76),(R Z7801 u116 116),Z699⟩,⟨Z1758,Z5652,Z1758,Z1758⟩,⟨Z2629,Z6392,Z2629,Z2629⟩,⟨Z3677,Z7038,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u107 107),Z7209,(R u65 Z68 65)⟩,⟨(R Z966 u84 84),(R Z5012 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,(R Z5779 u117 117),Z1930,Z1930⟩,⟨(R u121 Z2960 121),Z6680,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4418,(R Z7449 u28 28),(R u71 Z331 71)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5275,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2185,Z6036,Z2185,Z2185⟩,⟨Z3256,Z6789,Z3256,Z3256⟩⟩,⟨⟨Z550,(R Z4718 u117 117),Z7624,Z550⟩,⟨(R Z1602 u91 91),Z5576,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6244,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3525,Z6895,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4859 u76 76) u107 107),(R Z7835 u116 116),(R u7 Z725 7)⟩,⟨Z1791,(R (R Z5672 u107 107) u109 109),Z1791,Z1791⟩,⟨(R u20 Z2675 20),Z6426,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3732,Z7060,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4020 u76 76) u109 109),(R (R Z7255 u28 28) u116 116),(R u20 Z160 20)⟩,⟨Z1038,(R Z5034 u109 109),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z5809 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6723,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4494,Z7497,(R u71 Z367 71)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R Z5303 u117 117),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R u48 Z2243 48),Z6068,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩,⟨⟨Z621,(R Z4750 u76 76),(R Z7737 u28 28),Z621⟩,⟨(R Z1655 u128 128),(R (R Z5600 u102 102) u109 109),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2524 57),Z6304,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,Z6925,Z3593,Z3593⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z4881 u76 76) u109 109),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨Z2744,Z6480,Z2744,Z2744⟩,⟨Z3778,Z7082,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R Z7134 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4968 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1851,Z1851⟩,⟨(R u120 Z2857 120),Z6572,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z265,(R Z4108 u117 117),Z7301,Z265⟩,⟨(R u88 Z1104 88),(R Z5238 u107 107),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6750,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4602 u107 107),Z7554,(R u26 Z450 26)⟩,⟨(R u126 Z1530 126),Z5527,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6124,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3415,Z6857,Z3415,Z3415⟩⟩,⟨⟨Z680,(R Z4825 u76 76),(R Z7763 u28 28),Z680⟩,⟨Z1726,(R Z5627 u109 109),Z1726,Z1726⟩,⟨Z2605,(R Z6362 u28 28),Z2605,Z2605⟩,⟨Z3649,Z6967,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7185,(R u1 Z39 1)⟩,⟨Z897,(R Z4993 u107 107),Z897,Z897⟩,⟨Z1888,(R (R Z5757 u107 107) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6634,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R Z7401 u28 28),(R u71 Z318 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5259 u102 102) u107 107),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5998,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6770,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u27 Z496 27),(R Z4648 u109 109),(R Z7596 u28 28),(R u27 Z496 27)⟩,⟨Z1568,(R (R Z5551 u107 107) u109 109),Z1568,Z1568⟩,⟨(R u48 Z2402 48),Z6188,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,(R Z6876 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z703,(R Z4844 u76 76),Z7809,Z703⟩,⟨Z1762,(R Z5657 u102 102),Z1762,Z1762⟩,⟨Z2638,Z6398,Z2638,Z2638⟩,⟨Z3696,(R Z7043 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R Z3994 u76 76),(R Z7217 u28 28),Z87⟩,⟨(R u20 Z973 20),(R Z5017 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,(R Z5785 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z6692,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4440 u109 109),(R Z7466 u116 116),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5280 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6044,Z2194,Z2194⟩,⟨(R Z3260 u128 128),Z6797,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z557,(R Z4734 u76 76),Z7629,Z557⟩,⟨Z1606,(R Z5583 u117 117),Z1606,Z1606⟩,⟨(R u48 Z2472 48),Z6264,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3564,Z6904,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4864 u76 76) u117 117),(R Z7844 u116 116),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),(R Z5678 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2686 20),Z6440,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3738,Z7068,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4034 u76 76) u117 117),Z7268,(R Z189 u76 76)⟩,⟨Z1047,Z5045,Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R Z5816 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),Z6728,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,Z4510,(R Z7522 u28 28),Z387⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5309 u117 117),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2248 48),Z6078,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3353,Z6817,Z3353,Z3353⟩⟩,⟨⟨Z628,(R (R Z4775 u76 76) u107 107),(R Z7742 u28 28),Z628⟩,⟨(R u1 Z1672 1),(R Z5606 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6316,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z6933,Z3611,Z3611⟩⟩,⟨⟨Z779,(R Z4893 u76 76),Z779,Z779⟩,⟨Z1829,Z5707,Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z6536 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,Z7088,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7099,(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z4903 u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1834,(R (R Z5713 u102 102) u117 117),Z1834,Z1834⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6547 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4048 u76 76),(R Z7285 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5053 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5828 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6734,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4548 u102 102),(R Z7527 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1469 u25 25) u30 30),(R Z5513 u109 109),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R u48 Z2253 48),Z6092,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,(R Z6840 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z649 u109 109),(R Z4782 u76 76),(R Z7750 u28 28),(R Z649 u109 109)⟩,⟨(R u65 Z1694 65),Z5612,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2566,Z6328,Z2566,Z2566⟩,⟨Z3619,Z6939,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,Z7155,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4977,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1862,(R Z5741 u102 102),Z1862,Z1862⟩,⟨Z2869,Z6592,Z2869,Z2869⟩⟩,⟨⟨Z271,(R Z4210 u102 102),(R Z7333 u28 28),Z271⟩,⟨(R u88 Z1116 88),Z5245,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u57 Z2100 57),Z5956,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3181 62),Z6756,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4616 u107 107),(R Z7564 u116 116),(R u26 Z460 26)⟩,⟨(R u126 Z1546 126),(R (R Z5534 u102 102) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6144,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3427,Z6863,Z3427,Z3427⟩⟩,⟨⟨Z689,(R (R Z4830 u76 76) u109 109),Z7770,Z689⟩,⟨Z1738,(R Z5639 u117 117),Z1738,Z1738⟩,⟨(R Z2612 u116 116),Z6372,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3661,(R Z6997 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7197,(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5001,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5764 u109 109) u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2951 121),Z6652,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4392 u109 109),Z7416,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5266 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2167,Z6012,Z2167,Z2167⟩,⟨Z3231,Z6779,Z3231,Z3231⟩⟩,⟨⟨Z515,Z4701,Z7605,Z515⟩,⟨Z1583,(R Z5561 u109 109),Z1583,Z1583⟩,⟨Z2413,Z6212,Z2413,Z2413⟩,⟨Z3471,Z6887,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4850 u76 76) u102 102) u107 107),Z7823,(R u7 Z713 7)⟩,⟨Z1773,(R Z5663 u107 107),Z1773,Z1773⟩,⟨(R Z2662 u116 116),(R Z6411 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3713,(R Z7051 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4006 u76 76) u102 102),(R Z7225 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5024 u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1981 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z6713,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4473,Z7483,(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5287 u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨Z3321,(R Z6804 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z570 u28 28),(R Z4741 u76 76),(R Z7648 u28 28),(R Z570 u28 28)⟩,⟨Z1635,(R Z5590 u109 109),Z1635,Z1635⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6288 u116 116),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3572,Z6917,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4871 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z5685 u109 109),Z1818,Z1818⟩,⟨Z2731,Z6448,Z2731,Z2731⟩,⟨Z3758,Z7074,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7104,(R u1 Z16 1)⟩,⟨Z811,(R Z4928 u107 107),Z811,Z811⟩,⟨Z1838,(R (R Z5719 u102 102) u107 107),Z1838,Z1838⟩,⟨Z2836,(R Z6554 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4080 u102 102),Z7293,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5225,Z1082,Z1082⟩,⟨Z2024,(R (R Z5834 u109 109) u117 117),Z2024,Z2024⟩,⟨Z3107,Z6741,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z424 65),Z4570,Z7539,(R u65 Z424 65)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨Z2257,Z6100,Z2257,Z2257⟩,⟨Z3384,(R Z6844 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4816 u76 76),(R Z7754 u28 28),Z653⟩,⟨(R u65 Z1701 65),(R (R Z5617 u107 107) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u58 58),(R Z6344 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3635,Z6946,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7167,(R u65 Z32 65)⟩,⟨(R u26 (R u20 Z866 20) 26),Z4985,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1869 u116 116),(R Z5746 u102 102),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 (R u88 Z2914 88) 120),Z6604,(R u120 (R u88 Z2914 88) 120),(R u120 (R u88 Z2914 88) 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4215,(R Z7358 u28 28),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5250 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5972,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3199 126),Z6760,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4632 u109 109),(R Z7589 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1555,(R Z5541 u102 102),Z1555,Z1555⟩,⟨(R Z2316 u46 46),Z6155,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3437,(R Z6867 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z693,(R Z4836 u76 76),Z7798,Z693⟩,⟨Z1752,Z5646,Z1752,Z1752⟩,⟨Z2619,Z6380,Z2619,Z2619⟩,⟨Z3668,(R Z7025 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7202,(R u65 Z65 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R (R Z5008 u102 102) u117 117),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1925,(R Z5775 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z6666 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4406 u117 117),Z7422,(R u71 Z328 71)⟩,⟨(R u120 (R u88 Z1212 88) 120),Z5271,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2177,(R Z6024 u116 116),Z2177,Z2177⟩,⟨(R Z3235 u64 64),Z6785,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4708,Z7614,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1595,Z5572,Z1595,Z1595⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6232,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4855 u76 76) u102 102) u117 117),(R Z7828 u116 116),(R u7 Z720 7)⟩,⟨Z1788,(R Z5668 u117 117),Z1788,Z1788⟩,⟨Z2668,Z6420,Z2668,Z2668⟩,⟨Z3719,Z7056,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7252 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1024,(R Z5030 u109 109),Z1024,Z1024⟩,⟨(R u7 Z1990 7),(R Z5805 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),Z6717,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4482 u109 109),Z7492,(R u71 Z364 71)⟩,⟨(R u27 Z1361 27),(R Z5299 u117 117),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2210,(R Z6063 u28 28),Z2210,Z2210⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z4746 u76 76),(R Z7734 u28 28),Z609⟩,⟨(R u88 Z1643 88),Z5597,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u57 Z2516 57),Z6298,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,(R Z6922 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u48 Z765 48),(R (R Z4877 u76 76) u109 109),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨Z2740,Z6468,Z2740,Z2740⟩,⟨Z3763,Z7078,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7130 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4935,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1846,(R (R Z5724 u102 102) u107 107),Z1846,Z1846⟩,⟨(R Z2850 u56 56),(R (R Z6564 u28 28) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z247,(R Z4092 u109 109),Z7298,Z247⟩,⟨(R Z1101 u30 30),Z5233,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2062 120),Z5856,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6746 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4590 u107 107) u109 109),Z7545,Z436⟩,⟨Z1497,(R Z5523 u107 107),Z1497,Z1497⟩,⟨(R u48 Z2261 48),Z6112,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3390,Z6853,Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4821 u76 76),(R Z7759 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1717,(R Z5623 u107 107),Z1717,Z1717⟩,⟨(R Z2586 u58 58),Z6352,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3644,(R Z6961 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7175,(R u1 Z36 1)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4990,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1876,(R (R Z5753 u107 107) u109 109),Z1876,Z1876⟩,⟨(R u57 Z2939 57),(R Z6622 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4232,(R Z7375 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5256,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5990 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6764,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4642 u109 109),(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨(R u27 Z1564 27),(R Z5547 u117 117),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u126 Z2393 126),Z6176,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z6872 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z700,(R (R Z4840 u76 76) u107 107),Z7803,Z700⟩,⟨(R Z1759 u102 102),(R Z5653 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2630,(R Z6394 u116 116),Z2630,Z2630⟩,⟨Z3689,Z7039,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3973 u76 76),Z7211,(R u65 Z69 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5013 u109 109),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z6682 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4420,(R Z7450 u28 28),(R u71 Z332 71)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5276,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2186,Z6038,Z2186,Z2186⟩,⟨Z3257,Z6790,Z3257,Z3257⟩⟩,⟨⟨Z551,(R Z4720 u117 117),(R Z7625 u116 116),Z551⟩,⟨Z1603,(R Z5577 u117 117),Z1603,Z1603⟩,⟨(R u48 Z2459 48),Z6248,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3530,Z6896,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4860 u76 76) u109 109),Z7837,(R u71 Z733 71)⟩,⟨Z1792,(R Z5674 u107 107),Z1792,Z1792⟩,⟨(R u20 Z2676 20),Z6428,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3733,Z7061,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4026 u76 76),Z7262,(R u20 Z161 20)⟩,⟨Z1041,(R Z5035 u109 109),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R Z5810 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6724,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4498 u117 117),Z7498,(R u88 (R u71 Z368 71) 88)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5305,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2244,Z6070,Z2244,Z2244⟩,⟨Z3341,Z6814,Z3341,Z3341⟩⟩,⟨⟨Z623,(R Z4772 u76 76),(R Z7738 u28 28),Z623⟩,⟨Z1659,(R Z5602 u102 102),Z1659,Z1659⟩,⟨(R u57 Z2525 57),(R Z6310 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3594,Z6926,Z3594,Z3594⟩⟩,⟨⟨(R u48 Z776 48),(R (R Z4882 u76 76) u109 109),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨Z2772,Z6484,Z2772,Z2772⟩,⟨Z3780,(R Z7085 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R (R Z7135 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4969,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1853,(R (R Z5730 u102 102) u109 109),Z1853,Z1853⟩,⟨(R u120 Z2858 120),Z6576,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z267,Z4116,Z7302,Z267⟩,⟨(R u88 Z1105 88),(R Z5239 u109 109),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u57 Z2086 57),(R Z5864 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6751,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4604 u107 107),Z7558,(R u26 Z452 26)⟩,⟨(R u126 Z1535 126),(R Z5528 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6130 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3417,Z6858,Z3417,Z3417⟩⟩,⟨⟨Z682,(R Z4826 u76 76),(R (R Z7764 u28 28) u116 116),Z682⟩,⟨Z1729,(R (R Z5628 u109 109) u117 117),Z1729,Z1729⟩,⟨(R Z2607 u116 116),(R Z6363 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,Z6968,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z7186 u116 116),(R u1 Z40 1)⟩,⟨Z909,Z4996,Z909,Z909⟩,⟨Z1893,(R Z5759 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6636,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4380 u102 102),Z7407,(R u71 Z319 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5260 u102 102) u109 109),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6000,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3211,Z6771,Z3211,Z3211⟩⟩,⟨⟨(R u27 Z499 27),Z4676,Z7598,(R u27 Z499 27)⟩,⟨(R u27 Z1571 27),(R (R Z5555 u107 107) u117 117),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u48 Z2403 48),(R Z6194 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,Z6878,Z3454,Z3454⟩⟩,⟨⟨Z704,(R (R Z4845 u76 76) u117 117),(R Z7810 u116 116),Z704⟩,⟨(R Z1763 u102 102),(R Z5658 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2639,Z6400,Z2639,Z2639⟩,⟨Z3707,Z7046,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z3996 u76 76),Z7218,Z88⟩,⟨(R u20 Z974 20),Z5019,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1943,Z5788,Z1943,Z1943⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6704 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4456 u117 117),Z7469,(R u7 Z336 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5281 u107 107) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2196,Z6046,Z2196,Z2196⟩,⟨(R Z3261 u128 128),Z6799,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z559,(R Z4737 u76 76),(R Z7630 u116 116),Z559⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5586,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6268,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3566,Z6909,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R Z4866 u76 76),(R Z7846 u116 116),(R u71 Z742 71)⟩,⟨Z1814,(R Z5679 u107 107),Z1814,Z1814⟩,⟨(R Z2687 u56 56),(R Z6442 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3739,Z7069,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4036 u76 76) u117 117),Z7275,(R Z190 u84 84)⟩,⟨Z1049,Z5046,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5823 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3055 121),(R Z6729 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4518 u102 102) u107 107),(R Z7523 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5312,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u48 Z2249 48),Z6080,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3355,Z6820,Z3355,Z3355⟩⟩,⟨⟨Z631,(R (R Z4776 u76 76) u109 109),(R Z7743 u28 28),Z631⟩,⟨(R u1 Z1677 1),(R Z5607 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2547 121),Z6318,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6934,Z3613,Z3613⟩⟩,⟨⟨Z787,(R (R Z4894 u76 76) u117 117),Z787,Z787⟩,⟨Z1830,(R (R Z5708 u102 102) u107 107),Z1830,Z1830⟩,⟨(R u62 Z2789 62),(R Z6538 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3789,Z7090,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,Z7100,(R u1 Z7 1)⟩,⟨(R Z808 u112 112),Z4925,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1835,(R Z5715 u102 102),Z1835,Z1835⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6548 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,Z7287,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u117 117),Z5056,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2021 71),(R Z5830 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6735,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u107 107),(R Z7528 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5515,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u48 Z2254 48),(R Z6094 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3376,(R Z6841 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z650 u109 109),(R Z4813 u76 76),(R Z7751 u28 28),(R Z650 u109 109)⟩,⟨(R u65 Z1695 65),(R Z5613 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,Z6332,Z2572,Z2572⟩,⟨Z3620,Z6940,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R Z7156 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4979,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1865 u116 116),(R Z5742 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2877 u117 117),(R Z6596 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z272,(R Z4211 u102 102),(R Z7353 u28 28),Z272⟩,⟨(R u88 Z1118 88),(R Z5247 u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u57 Z2102 57),Z5960,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6757,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z462,(R Z4618 u107 107),(R Z7568 u28 28),Z462⟩,⟨(R Z1547 u90 90),(R Z5537 u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2308,Z6148,Z2308,Z2308⟩,⟨Z3428,Z6864,Z3428,Z3428⟩⟩,⟨⟨Z690,(R Z4832 u76 76),Z7778,Z690⟩,⟨Z1740,Z5641,Z1740,Z1740⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3663,(R Z6998 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7198,(R u65 Z62 65)⟩,⟨(R Z915 u90 90),(R (R Z5003 u102 102) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5766 u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6656,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4398,Z7419,(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R Z5267 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6016,Z2171,Z2171⟩,⟨(R Z3232 u64 64),Z6780,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4704,Z7607,(R (R Z540 u76 76) u91 91)⟩,⟨Z1588,(R (R Z5562 u109 109) u117 117),Z1588,Z1588⟩,⟨Z2427,Z6216,Z2427,Z2427⟩,⟨Z3509,Z6888,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4851 u76 76) u102 102) u109 109),Z7824,(R u7 Z714 7)⟩,⟨Z1779,(R Z5664 u109 109),Z1779,Z1779⟩,⟨(R Z2663 u116 116),(R Z6412 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3715,Z7053,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4008 u76 76) u102 102),(R Z7228 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R (R Z5025 u107 107) u117 117),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u7 Z1984 7),(R (R Z5795 u107 107) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),Z6714,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4476,(R Z7484 u116 116),(R u71 Z361 71)⟩,⟨(R u27 Z1358 27),(R (R Z5288 u109 109) u117 117),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2206,Z6054,Z2206,Z2206⟩,⟨Z3322,Z6806,Z3322,Z3322⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4742 u76 76) u107 107),(R Z7649 u28 28),(R Z572 u28 28)⟩,⟨(R u88 Z1637 88),Z5592,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2507,Z6292,Z2507,Z2507⟩,⟨Z3574,Z6918,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z5686 u109 109),Z1819,Z1819⟩,⟨Z2732,(R Z6456 u28 28),Z2732,Z2732⟩,⟨Z3759,Z7075,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7105 u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4929 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1839,(R (R Z5720 u102 102) u107 107),Z1839,Z1839⟩,⟨Z2838,(R Z6559 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4084,Z7294,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R Z5227 u109 109),Z1086,Z1086⟩,⟨Z2030,(R Z5837 u109 109),Z2030,Z2030⟩,⟨(R (R Z3118 u116 116) u128 128),Z6743,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4576 u117 117),Z7541,(R u65 Z427 65)⟩,⟨Z1490,Z5520,Z1490,Z1490⟩,⟨Z2258,Z6103,Z2258,Z2258⟩,⟨Z3385,(R Z6845 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R Z4817 u76 76) u107 107),(R Z7755 u28 28),Z654⟩,⟨(R u65 Z1703 65),(R Z5619 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u58 58),Z6346,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3637,(R Z6949 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R Z7168 u116 116),(R u65 Z33 65)⟩,⟨(R u26 Z869 26),Z4986,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1870 u116 116),(R (R Z5748 u102 102) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 (R u88 Z2920 88) 120),Z6610,(R u120 (R u88 Z2920 88) 120),(R u120 (R u88 Z2920 88) 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4216,(R Z7359 u28 28),(R Z297 u102 102)⟩,⟨(R u7 Z1143 7),Z5252,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6761,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4633 u109 109) u117 117),(R Z7590 u28 28),(R Z488 u76 76)⟩,⟨Z1557,(R Z5542 u107 107),Z1557,Z1557⟩,⟨(R Z2318 u46 46),Z6160,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3439,Z6868,Z3439,Z3439⟩⟩,⟨⟨Z695,(R Z4837 u76 76),Z7799,Z695⟩,⟨Z1753,(R Z5648 u117 117),Z1753,Z1753⟩,⟨Z2620,Z6384,Z2620,Z2620⟩,⟨Z3670,Z7031,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),Z7203,(R u65 Z66 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z5010 u102 102),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1927,Z5777,Z1927,Z1927⟩,⟨(R u121 Z2957 121),(R Z6668 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4408 u117 117),(R Z7444 u28 28),(R u71 Z329 71)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z5272,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2180,Z6028,Z2180,Z2180⟩,⟨Z3254,Z6786,Z3254,Z3254⟩⟩,⟨⟨Z547,(R Z4714 u117 117),Z7615,Z547⟩,⟨(R Z1600 u91 91),(R Z5573 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6236,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4857 u76 76) u102 102),(R Z7830 u116 116),(R u7 Z722 7)⟩,⟨Z1789,Z5670,Z1789,Z1789⟩,⟨Z2669,Z6422,Z2669,Z2669⟩,⟨Z3722,(R Z7058 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u76 76) u107 107),(R Z7253 u28 28),Z141⟩,⟨Z1030,(R Z5031 u109 109),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R Z5806 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z6718,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4484 u109 109),Z7493,(R u71 Z365 71)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5301,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2212,(R Z6064 u28 28),Z2212,Z2212⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩,⟨⟨Z615,(R (R Z4747 u76 76) u117 117),(R Z7735 u28 28),Z615⟩,⟨(R u88 Z1646 88),(R Z5598 u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u57 Z2518 57),Z6300,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6923,Z3589,Z3589⟩⟩,⟨⟨Z770,(R (R Z4878 u76 76) u109 109),Z770,Z770⟩,⟨Z1823,Z5697,Z1823,Z1823⟩,⟨Z2741,Z6472,Z2741,Z2741⟩,⟨Z3775,Z7079,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z7132 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),Z4936,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1848,(R (R Z5726 u102 102) u109 109),Z1848,Z1848⟩,⟨Z2851,(R Z6566 u28 28),Z2851,Z2851⟩⟩,⟨⟨Z261,Z4100,Z7299,Z261⟩,⟨(R (R Z1102 u24 24) u30 30),Z5235,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u120 Z2075 120),(R Z5858 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3124,Z6748,Z3124,Z3124⟩⟩,⟨⟨Z440,(R (R Z4592 u107 107) u109 109),Z7548,Z440⟩,⟨Z1498,(R Z5524 u109 109),Z1498,Z1498⟩,⟨Z2266,Z6116,Z2266,Z2266⟩,⟨Z3412,Z6855,Z3412,Z3412⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4822 u76 76) u117 117),(R Z7760 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,(R Z5624 u107 107),Z1723,Z1723⟩,⟨Z2592,Z6354,Z2592,Z2592⟩,⟨Z3645,Z6962,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7178 u28 28),(R u1 Z37 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4991 u102 102),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1877,(R Z5755 u107 107),Z1877,Z1877⟩,⟨(R u57 Z2940 57),Z6628,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4236,(R Z7390 u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5257,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5992 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z6766,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4644 u109 109),(R Z7594 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u27 Z1565 27),Z5549,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),Z6180,(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3446,Z6874,Z3446,Z3446⟩⟩,⟨⟨Z701,(R (R Z4841 u76 76) u109 109),(R Z7806 u116 116),Z701⟩,⟨(R Z1760 u102 102),(R (R Z5654 u102 102) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2632,(R Z6395 u116 116),Z2632,Z2632⟩,⟨Z3690,Z7040,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3976 u76 76),Z7212,(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5015,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1934,Z5782,Z1934,Z1934⟩,⟨(R u121 Z2962 121),(R Z6684 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4422,(R (R Z7451 u28 28) u116 116),(R u71 Z333 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5277 u107 107) u109 109),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2187,Z6040,Z2187,Z2187⟩,⟨(R Z3258 u128 128),(R Z6791 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z553,Z4730,Z7627,Z553⟩,⟨(R Z1604 u91 91),Z5580,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u48 Z2461 48),(R Z6256 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3531,(R Z6899 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z736 71),(R Z4862 u76 76),(R Z7840 u116 116),(R u71 Z736 71)⟩,⟨Z1794,(R Z5675 u107 107),Z1794,Z1794⟩,⟨(R u20 Z2681 20),Z6432,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,Z7062,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,(R Z4030 u76 76),Z7266,Z163⟩,⟨Z1044,Z5042,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6725,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4506,(R Z7499 u116 116),(R u71 Z369 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5306,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2245,Z6074,Z2245,Z2245⟩,⟨Z3351,Z6815,Z3351,Z3351⟩⟩,⟨⟨Z625,(R (R Z4773 u76 76) u102 102),(R Z7740 u28 28),Z625⟩,⟨(R u1 Z1663 1),(R Z5603 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6311 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z6927,Z3596,Z3596⟩⟩,⟨⟨(R u48 Z777 48),(R Z4889 u76 76),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1827,(R Z5703 u117 117),Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R Z6488 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,Z7086,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,Z7146,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4970 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1855,(R (R Z5731 u102 102) u109 109),Z1855,Z1855⟩,⟨(R u120 Z2859 120),Z6580,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z268,Z4198,(R Z7322 u28 28),Z268⟩,⟨(R u88 Z1106 88),Z5241,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u57 Z2089 57),(R Z5865 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6752,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z453,(R (R Z4606 u107 107) u117 117),(R Z7559 u116 116),Z453⟩,⟨(R u126 Z1536 126),Z5530,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6132 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3422,Z6859,Z3422,Z3422⟩⟩,⟨⟨Z683,(R (R Z4827 u76 76) u102 102),(R (R Z7766 u28 28) u116 116),Z683⟩,⟨Z1734,(R Z5630 u109 109),Z1734,Z1734⟩,⟨(R Z2608 u116 116),(R Z6364 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3653,(R Z6969 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7188,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4997,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R Z5760 u107 107),Z1894,Z1894⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),Z6644,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z4384,Z7408,(R u71 Z320 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5262 u102 102),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2163,Z6004,Z2163,Z2163⟩,⟨Z3228,Z6774,Z3228,Z3228⟩⟩,⟨⟨(R u27 Z503 27),Z4688,Z7599,(R u27 Z503 27)⟩,⟨Z1577,(R Z5557 u107 107),Z1577,Z1577⟩,⟨(R u48 Z2404 48),(R Z6196 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R Z6879 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4847 u76 76),Z7811,Z705⟩,⟨(R Z1764 u102 102),(R (R Z5659 u102 102) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2658,Z6402,Z2658,Z2658⟩,⟨Z3708,Z7048,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3998 u76 76),Z7220,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z980 20),Z5020,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1945 u46 46),(R (R Z5790 u107 107) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4462,Z7471,(R u7 Z338 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5283 u107 107),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6047,Z2198,Z2198⟩,⟨Z3318,Z6801,Z3318,Z3318⟩⟩,⟨⟨Z561,(R Z4738 u76 76),Z7631,Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5587 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6272,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3568,Z6911,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R Z4867 u76 76),(R Z7849 u116 116),(R u71 Z745 71)⟩,⟨(R Z1815 u107 107),(R Z5681 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2722,(R Z6443 u116 116),Z2722,Z2722⟩,⟨Z3753,Z7070,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4042 u76 76),(R Z7276 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1051,(R Z5047 u117 117),Z1051,Z1051⟩,⟨(R u71 Z2013 71),(R (R Z5824 u109 109) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6731,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4524 u102 102) u109 109),(R Z7524 u28 28),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5509,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2250,Z6082,Z2250,Z2250⟩,⟨Z3359,Z6822,Z3359,Z3359⟩⟩,⟨⟨Z637,(R Z4778 u76 76),(R Z7745 u28 28),Z637⟩,⟨(R u1 Z1678 1),(R Z5608 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2548 121),Z6322,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z6936 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z798,(R Z4897 u76 76),Z798,Z798⟩,⟨Z1831,(R (R Z5709 u102 102) u109 109),Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R Z6542 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3800,Z7091,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,Z7102,(R u1 Z9 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4926 u102 102),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1836,(R Z5716 u102 102),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R Z6550 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4068,(R Z7288 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u117 117),Z5223,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2022 71),(R Z5831 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6738 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4556 u107 107),(R (R Z7529 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1472 u25 25) u30 30),Z5516,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨(R u48 Z2255 48),(R Z6096 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R Z6842 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z651 u109 109),(R Z4814 u76 76),(R (R Z7752 u28 28) u116 116),(R Z651 u109 109)⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z6334,Z2573,Z2573⟩,⟨Z3632,Z6941,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z7158,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4981,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u116 116),(R (R Z5743 u102 102) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2907 120),Z6600,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z294,(R Z4212 u102 102),(R Z7354 u28 28),Z294⟩,⟨Z1127,Z5248,Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z5964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6758,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z473,(R Z4620 u107 107),Z7569,Z473⟩,⟨Z1553,(R (R Z5538 u102 102) u117 117),Z1553,Z1553⟩,⟨Z2310,Z6150,Z2310,Z2310⟩,⟨Z3430,Z6865,Z3430,Z3430⟩⟩,⟨⟨Z691,(R Z4833 u76 76),(R Z7792 u116 116),Z691⟩,⟨Z1741,Z5642,Z1741,Z1741⟩,⟨Z2616,Z6376,Z2616,Z2616⟩,⟨Z3665,(R (R Z6999 u28 28) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,Z7199,(R u65 Z63 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5004 u102 102) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5767 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6660,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4402,Z7420,(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5268 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z6020,Z2173,Z2173⟩,⟨(R Z3233 u64 64),(R Z6783 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4706,Z7608,(R (R Z541 u76 76) u107 107)⟩,⟨Z1589,(R Z5564 u109 109),Z1589,Z1589⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z6224,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3512,Z6889,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4853 u76 76) u102 102),(R Z7825 u116 116),(R u7 Z716 7)⟩,⟨Z1782,Z5666,Z1782,Z1782⟩,⟨(R Z2664 u116 116),Z6416,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3716,Z7054,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),Z7235,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5027 u107 107),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u7 Z1986 7),(R Z5802 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),Z6715,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u107 107),(R Z7486 u116 116),(R u71 Z362 71)⟩,⟨(R u27 Z1359 27),(R Z5290 u109 109),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨Z3323,(R Z6808 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R Z4743 u76 76) u109 109),(R Z7671 u116 116),Z599⟩,⟨Z1638,Z5593,Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z6294,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z6919,Z3575,Z3575⟩⟩,⟨⟨Z754,(R (R Z4874 u76 76) u107 107),Z754,Z754⟩,⟨Z1820,Z5693,Z1820,Z1820⟩,⟨Z2735,Z6460,Z2735,Z2735⟩,⟨Z3760,Z7076,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z7128 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z821 1),Z4931,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1844,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1844,Z1844⟩,⟨Z2839,(R Z6560 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4086 u107 107),Z7295,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,Z5230,Z1095,Z1095⟩,⟨(R u48 Z2041 48),(R Z5853 u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6744,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,Z7543,(R u65 Z428 65)⟩,⟨Z1495,(R Z5521 u102 102),Z1495,Z1495⟩,⟨(R u48 Z2259 48),Z6104,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3386,(R (R Z6846 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4818 u76 76) u109 109),(R Z7756 u28 28),Z657⟩,⟨(R u65 Z1704 65),(R Z5620 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u58 58),Z6348,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3641,Z6956,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7170 u116 116),(R u65 Z34 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4987 u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1871,(R (R Z5749 u102 102) u117 117),Z1871,Z1871⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6614,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4220 u107 107),Z7367,(R Z298 u102 102)⟩,⟨(R u7 Z1145 7),Z5253,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z5980,Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R Z6762 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4634 u109 109) u117 117),(R Z7591 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u27 Z1558 27),(R Z5543 u109 109),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2319 u46 46),Z6168,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3441,Z6869,Z3441,Z3441⟩⟩,⟨⟨Z696,(R (R Z4838 u76 76) u102 102),Z7800,Z696⟩,⟨Z1754,(R Z5649 u117 117),Z1754,Z1754⟩,⟨Z2623,Z6386,Z2623,Z2623⟩,⟨Z3675,Z7037,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3898,(R Z7205 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5011 u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1928,Z5778,Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4416,(R Z7448 u28 28),(R u71 Z330 71)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5273 u117 117),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2183,Z6032,Z2183,Z2183⟩,⟨Z3255,Z6788,Z3255,Z3255⟩⟩,⟨⟨Z548,(R Z4716 u117 117),Z7623,Z548⟩,⟨(R Z1601 u91 91),Z5575,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6240,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3524,Z6894,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4858 u76 76) u102 102),Z7831,(R u7 Z723 7)⟩,⟨Z1790,Z5671,Z1790,Z1790⟩,⟨(R u20 Z2670 20),Z6424,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3725,Z7059,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4018 u76 76) u109 109),(R Z7254 u28 28),(R u20 Z158 20)⟩,⟨Z1032,(R (R Z5032 u109 109) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6722,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4490,Z7496,(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5302,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩,⟨⟨Z620,(R Z4749 u76 76),(R Z7736 u28 28),Z620⟩,⟨(R u88 Z1649 88),(R (R Z5599 u102 102) u107 107),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u57 Z2521 57),Z6302,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z6924,Z3591,Z3591⟩⟩,⟨⟨(R u48 Z771 48),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1824,(R Z5698 u117 117),Z1824,Z1824⟩,⟨Z2743,Z6476,Z2743,Z2743⟩,⟨Z3776,(R Z7080 u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7133 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4967,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R (R Z5727 u102 102) u109 109),Z1849,Z1849⟩,⟨(R u120 Z2856 120),(R Z6568 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z262,Z4104,Z7300,Z262⟩,⟨(R u88 Z1103 88),(R Z5236 u102 102),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5859 u117 117),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6749,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4598 u107 107),(R Z7550 u116 116),(R u26 Z446 26)⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨Z2282,Z6120,Z2282,Z2282⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩,⟨⟨Z679,(R Z4824 u76 76),(R (R Z7761 u28 28) u116 116),Z679⟩,⟨Z1724,(R Z5626 u109 109),Z1724,Z1724⟩,⟨Z2596,Z6356,Z2596,Z2596⟩,⟨Z3647,Z6964,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7179,(R u1 Z38 1)⟩,⟨(R u26 Z882 26),Z4992,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1879,(R Z5756 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2942 57),Z6632,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u117 117),Z7398,(R u7 Z317 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5258 u102 102),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2160 u58 58),Z5996,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3209 126),(R Z6769 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,(R Z4646 u109 109),(R (R Z7595 u28 28) u116 116),Z493⟩,⟨(R u27 Z1566 27),Z5550,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3449,Z6875,Z3449,Z3449⟩⟩,⟨⟨Z702,(R Z4843 u76 76),Z7808,Z702⟩,⟨(R Z1761 u102 102),(R (R Z5655 u102 102) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2635,(R Z6396 u116 116),Z2635,Z2635⟩,⟨Z3691,Z7041,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R Z7213 u116 116),(R u65 Z71 65)⟩,⟨(R Z969 u91 91),Z5016,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1936,(R Z5784 u117 117),Z1936,Z1936⟩,⟨(R u121 Z2963 121),Z6688,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4434 u107 107),Z7461,Z334⟩,⟨(R u121 Z1279 121),(R Z5279 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2188,Z6042,Z2188,Z2188⟩,⟨(R Z3259 u128 128),(R Z6796 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z555,Z4732,(R Z7628 u116 116),Z555⟩,⟨(R Z1605 u91 91),(R Z5582 u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u48 Z2463 48),Z6260,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3563,Z6901,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R Z4863 u76 76),Z7843,(R u71 Z739 71)⟩,⟨Z1797,(R (R Z5676 u107 107) u117 117),Z1797,Z1797⟩,⟨(R u20 Z2682 20),Z6434,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3737,Z7063,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4032 u76 76),Z7267,(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R Z5043 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R (R Z5813 u107 107) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),Z6726,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4508,Z7504,(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5308 u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u48 Z2247 48),Z6076,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R Z6816 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z626,(R Z4774 u76 76),(R Z7741 u28 28),Z626⟩,⟨(R u1 Z1666 1),(R (R Z5604 u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R Z6312 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6932,Z3610,Z3610⟩⟩,⟨⟨(R u48 Z778 48),(R (R Z4890 u76 76) u117 117),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1828,(R Z5704 u117 117),Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z6492,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,Z7087,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,Z7147,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4971 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,(R Z5738 u102 102),Z1857,Z1857⟩,⟨(R u120 Z2860 120),Z6584,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z269,Z4200,Z7323,Z269⟩,⟨(R u88 Z1113 88),Z5242,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u57 Z2095 57),Z5868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4608 u107 107) u117 117),Z7561,(R u26 Z456 26)⟩,⟨(R u126 Z1541 126),Z5531,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6136,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩,⟨⟨Z685,(R Z4828 u76 76),(R Z7767 u28 28),Z685⟩,⟨Z1735,(R Z5631 u109 109),Z1735,Z1735⟩,⟨(R Z2610 u116 116),Z6368,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3656,(R Z6972 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7189,(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4998 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1895,(R Z5762 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2949 121),(R Z6648 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4386 u107 107),(R Z7409 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5263 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z6008,Z2164,Z2164⟩,⟨Z3229,Z6776,Z3229,Z3229⟩⟩,⟨⟨(R u27 Z509 27),(R Z4694 u117 117),Z7601,(R u27 Z509 27)⟩,⟨Z1581,(R Z5558 u107 107),Z1581,Z1581⟩,⟨(R u48 Z2405 48),Z6200,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3469,(R Z6881 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),(R Z4848 u76 76),(R Z7813 u116 116),(R u7 Z707 7)⟩,⟨Z1765,(R Z5661 u102 102),Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z6404,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3710,Z7049,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4002 u76 76),Z7223,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z5021 u107 107) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1949 u46 46),(R (R Z5791 u107 107) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6710 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4464,(R Z7472 u116 116),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5284 u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2200,Z6048,Z2200,Z2200⟩,⟨Z3319,Z6802,Z3319,Z3319⟩⟩,⟨⟨Z564,(R Z4739 u76 76),(R Z7643 u28 28),Z564⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5588,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6276,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3569,Z6912,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4868 u76 76) u107 107) u109 109),(R Z7852 u116 116),(R u71 Z746 71)⟩,⟨(R Z1816 u107 107),(R Z5682 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2723,(R Z6444 u116 116),Z2723,Z2723⟩,⟨Z3754,(R Z7072 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4044 u76 76),Z7278,(R (R Z193 u76 76) u84 84)⟩,⟨Z1054,Z5050,Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R Z5826 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6732,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4534 u102 102),(R Z7525 u28 28),(R u1 Z398 1)⟩,⟨Z1447,Z5511,Z1447,Z1447⟩,⟨Z2251,Z6084,Z2251,Z2251⟩,⟨Z3372,Z6826,Z3372,Z3372⟩⟩,⟨⟨Z646,(R Z4779 u76 76),(R (R Z7746 u28 28) u116 116),Z646⟩,⟨(R u65 Z1689 65),(R Z5609 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),Z6324,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z6937,Z3615,Z3615⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4899 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1832,(R Z5711 u102 102),Z1832,Z1832⟩,⟨(R u62 Z2792 62),(R Z6544 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,(R Z7093 u116 116),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40474 ok40474)
