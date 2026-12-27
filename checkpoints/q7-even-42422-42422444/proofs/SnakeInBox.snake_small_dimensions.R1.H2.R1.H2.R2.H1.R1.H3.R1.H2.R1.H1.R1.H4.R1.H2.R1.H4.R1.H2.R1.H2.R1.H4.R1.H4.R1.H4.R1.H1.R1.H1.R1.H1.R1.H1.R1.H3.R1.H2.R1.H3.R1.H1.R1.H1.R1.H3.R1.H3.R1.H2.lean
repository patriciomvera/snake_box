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
private def s36378 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1026906486276390940) (lf 7305658338692754096160) (lf 286725)) (node (lf 12013854883) (lf 1116987273641361452) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 138000521404464) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 1130534363252768862) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 1008906378532012043) (lf 972878686393663536) (lf 1155211)) (node (lf 11068532857727317475340) (lf 1026937269984591924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1843407) (lf 1103500665357533196) (lf 1843407) (lf 1843407)) (node (lf 208915397509228) (lf 6272640657369000624136) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 46732801122309) (lf 119855827861590) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 109963645616186) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930377) (lf 138002265882650) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162411) (lf 747674506507796492) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 85769020932124) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 116555346788436) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1130500274902138922) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 7969876226739257507860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335435) (lf 837764098019508268) (lf 7305703376888051138596) (lf 1335435)) (node (lf 125355399856260) (lf 8412616112101741101100) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 1103473177297993736) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 5903624711100845686792) (lf 2023669) (lf 2023669))) (node (node (lf 139271) (lf 981886982677020730) (lf 1071965575314260038) (lf 139271)) (node (lf 8707709976289488437388) (lf 15033172020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981901281160872082) (lf 134702523645972) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3252619) (lf 828759097586614280) (lf 3252619) (lf 3252619))) (node (node (lf 10671546515) (lf 119853881704455) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 126456320278586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967399051466) (lf 1103490771094913056) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3473717) (lf 7453205258689818394636) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 837755299711893532) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 136353669906516) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 1103489672657010736) (lf 7449927719) (lf 7449927719)) (node (lf 3309929) (lf 7305658333195195957270) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 1116987273641295883) (lf 7969786164642314584102) (lf 4630814725)) (node (lf 401447) (lf 981879283881033772) (lf 401447) (lf 401447)) (node (lf 981897982089117834) (lf 1130514566271811592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991349) (lf 7305586267904576503816) (lf 991349) (lf 991349))) (node (node (lf 927828394321723526) (lf 12886040640) (lf 8781650087062056714310) (lf 927828394321723526)) (node (lf 4362477585) (lf 7379562420672666271798) (lf 4362477585) (lf 4362477585)) (node (lf 9002984002601856041108) (lf 1103473178237517846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 8191210127429340741640) (lf 3244301) (lf 3244301))) (node (node (lf 14563942549) (lf 1117018061242564708) (lf 14563942549) (lf 14563942549)) (node (lf 1126004373065261234) (lf 12885770304) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123160269373646) (lf 138001058660388) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440961) (lf 7010555458514021908492) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293661) (lf 954848890023739420) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778593349) (lf 16643981398) (lf 6778593349) (lf 6778593349)) (node (lf 8121016393) (lf 134705074077790) (lf 8121016393) (lf 8121016393)) (node (lf 3375481) (lf 765699900402040858) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 125351036878859) (lf 8191246172719034187814) (lf 581639)) (node (lf 102815948431523) (lf 981884780365135924) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 738667312957390860) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 6125039683181291503624) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 13422362635) (lf 1319057) (lf 1319057)) (node (lf 12550824083) (lf 9150593966940080570422) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 5903624713299868942348) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 16644104312) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148511) (lf 119860189937736) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304993) (lf 1130500274633703462) (lf 15101304993) (lf 15101304993)) (node (lf 3342667) (lf 6125039689778361270292) (lf 3342667) (lf 3342667))) (node (node (lf 106113677893777) (lf 8486529180390187106332) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276696404100) (lf 126458870415456) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133265261609002) (lf 1103512763743715396) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 85771235328007) (lf 792726996127137818) (lf 85771235328007) (lf 85771235328007))))) (node (node (node (node (lf 548899) (lf 85771235967004) (lf 828753601907441700) (lf 548899)) (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1103458883646619656) (lf 5973286983) (lf 5973286983)) (node (lf 15973843120) (lf 5903588682303826657288) (lf 15973843120) (lf 15973843120))) (node (node (lf 24740957921293) (lf 1035927979182309430) (lf 882809992917844030) (lf 24740957921293)) (node (lf 95119232770189) (lf 119852807929908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 1103512759985618956) (lf 1843345) (lf 1843345)) (node (lf 2007277) (lf 7231871349203642138632) (lf 2007277) (lf 2007277))) (node (node (lf 14295408787) (lf 123154631229526) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 102261695627322) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454554312) (lf 138004682096666) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3309867) (lf 855760899175301132) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682637) (lf 7379517370382741323804) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421873) (lf 119860995244116) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693637) (lf 1103489672254357546) (lf 7315693637) (lf 7315693637)) (node (lf 3539291) (lf 747680004065935382) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597603) (lf 954857688331354156) (lf 882806693040783396) (lf 1597603)) (node (lf 6912663591) (lf 954857684774584364) (lf 6912663591) (lf 6912663591)) (node (lf 14564270217) (lf 1103478674856214536) (lf 14564270217) (lf 14564270217)) (node (lf 2007219) (lf 7231790284410349322248) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 102263641948218) (lf 7969876249829001691198) (lf 647199)) (node (lf 7449485359) (lf 15435874356) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623812) (lf 1103489670777962516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3318163) (lf 7453277314084833198088) (lf 3318163) (lf 3318163))) (node (node (lf 10805764245) (lf 14630469643) (lf 10805764245) (lf 10805764245)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 1103500666699710496) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 7010501415318493364236) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 8043645193033766928412) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1026943867054456918) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 1103500667773452336) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506539) (lf 7453250300183650320406) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221568645) (lf 100064886702132) (lf 891813892429758502) (lf 13221568645)) (node (lf 303113) (lf 1008900881645305900) (lf 303113) (lf 303113)) (node (lf 981897982089117834) (lf 1130525561388253192) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 8781325793804024987656) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 109960223178824) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 9150485880549023481910) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 1130500273559961622) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7969876220142187741192) (lf 3244303) (lf 3244303))) (node (node (lf 12416458889) (lf 126452897759334) (lf 12416458889) (lf 12416458889)) (node (lf 12953559227) (lf 8412670170690432434248) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 1130511269615927332) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178821) (lf 675621309711040532) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919820304) (lf 1008892084881113116) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853827) (lf 125358956118106) (lf 117111478853827) (lf 117111478853827)) (node (lf 991333) (lf 1130511271360757822) (lf 991333) (lf 991333)) (node (lf 3506553) (lf 891800691847462938) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 9329000500) (lf 8781650069469870669862) (lf 1630343)) (node (lf 837764100167843978) (lf 12214255668) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695947) (lf 1103475376589717516) (lf 1695947) (lf 1695947)) (node (lf 136905775325369) (lf 7305631303900850290696) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812111379) (lf 981901276328181844) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 125356540198966) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 137999715434522) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 6493920523659648335884) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 8486529204579442917448) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7231844334202947633172) (lf 3391829) (lf 3391829))) (node (node (lf 15100813457) (lf 1035913683316555804) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 1035953265735155812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893035) (lf 1130525565549002822) (lf 893035) (lf 893035)) (node (lf 85771235524636) (lf 104465953177626) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204357) (lf 10470088732) (lf 6494019616045590200356) (lf 1204357)) (node (lf 6778363941) (lf 100067101294636) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 1130485978969063432) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 7010393326728413020168) (lf 974899) (lf 974899))) (node (node (lf 3020136461) (lf 12214951990) (lf 1071961177267748926) (lf 3020136461)) (node (lf 130304007577741) (lf 7114244148) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 137998641610772) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 8191102041038283653128) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 136348770959446) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 981886980462428218) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 1130496975696117792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 972854491231764492) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489035404) (lf 8412535038512355262492) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115557171377) (lf 123159530176596) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 1130514568553513002) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408225) (lf 891795194289274902) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 8191264186018032074788) (lf 1409359877)) (node (lf 126455045701766) (lf 981879282807259180) (lf 126455045701766) (lf 126455045701766)) (node (lf 7181295691) (lf 1103486371437723656) (lf 7181295691) (lf 7181295691)) (node (lf 2023603) (lf 675614712641273864) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 12483354682) (lf 7969903271426765963326) (lf 1187975)) (node (lf 4228243495) (lf 7084387493895012302902) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 1103500665894404116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3383707) (lf 882806691161735176) (lf 3383707) (lf 3383707))) (node (node (lf 10805764233) (lf 1035951068658057312) (lf 10805764233) (lf 10805764233)) (node (lf 1531963) (lf 12885606464) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1103473179177041956) (lf 14832803997) (lf 14832803997)) (node (lf 3506491) (lf 6494001588452941152268) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 8043681221830785957916) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 15033172054) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 134702926594110) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309935) (lf 999900282413105174) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 109960491499572) (lf 1071957877524906022) (lf 11074183301)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315431437) (lf 1130484879725854732) (lf 7315431437) (lf 7315431437)) (node (lf 8121147495) (lf 792708304429334536) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 1026930675263766600) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 116560447045686) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1130507970141470742) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178773) (lf 8191246156226359771144) (lf 3178773) (lf 3178773))) (node (node (lf 828750302433935496) (lf 15435874315) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559197) (lf 116561655005256) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818520) (lf 1130514568150859812) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227975) (lf 101165002080276) (lf 3227975) (lf 3227975))) (node (node (lf 106113677910173) (lf 8265123215508996046876) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853765) (lf 1117012562409242714) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030211084363) (lf 1103500668712976446) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375485) (lf 792723697592205338) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13490004101) (lf 425995) (lf 7969786166841337839658) (lf 13490004101)) (node (lf 26941055131661) (lf 105560230330420) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 101164466003980) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 6125057697579801018376) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 1035944471588290644) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680279) (lf 12214681654) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900403601495457864) (lf 138000118136858) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 7305577262904345001996) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 774704904928591900) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 9150620998433449492552) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181459523) (lf 1130512369261789222) (lf 7181459523) (lf 7181459523)) (node (lf 3539285) (lf 8781370836397368541204) (lf 3539285) (lf 3539285))) (node (node (lf 2617548835) (lf 10469851164) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 15301689444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 892973) (lf 1130522267282505802) (lf 892973) (lf 892973)) (node (lf 900805696441352220) (lf 122058139484186) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1204359) (lf 94567328546860) (lf 7453250307880231714852) (lf 1204359)) (node (lf 125905692565637) (lf 105564659515436) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125765) (lf 1130491476527284232) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 7969624018563054534664) (lf 811091) (lf 811091))) (node (node (lf 702640716170477700) (lf 954865384912748602) (lf 999906881764573252) (lf 702640716170477700)) (node (lf 8707709976289488486564) (lf 1117012562409111604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 1103473178103300116) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 1008926172627337306) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 123157785346106) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350227) (lf 138001058627616) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309873) (lf 828750301761896460) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615890572) (lf 100066027552796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 9150621005030519259220) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9003074083391570215076) (lf 1130534359763107882) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162467) (lf 6272631657866327261206) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483134469) (lf 1035922481355735084) (lf 8191120071929467584550) (lf 2483134469)) (node (lf 3288653861) (lf 1116987273641639980) (lf 3288653861) (lf 3288653861)) (node (lf 58829979639883) (lf 891787500862357512) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 6272568599774962565128) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 981890281211904064) (lf 7969885260326791331908) (lf 1695883)) (node (lf 35737416622125) (lf 8486340043499488362550) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 1103469879702585366) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 999900281473581064) (lf 3260681) (lf 3260681))) (node (node (lf 14563860617) (lf 15033524320) (lf 14563860617) (lf 14563860617)) (node (lf 11585104751532957909018) (lf 123158187999296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 1103478676735262756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 828755799320117260) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 9150485866255372320796) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 15301640278) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 138001998348358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 8191246163922941165590) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 119852807651339) (lf 8191210143922015158310) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 11543593004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 182526178525196) (lf 1103469879031496716) (lf 182526178525196) (lf 182526178525196)) (node (lf 7986798647) (lf 909801896485797896) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 109960491778120) (lf 10805715081) (lf 10805715081)) (node (lf 12550856883) (lf 8486484158687564480566) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 8191327221019652587528) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429704) (lf 1106026) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356244535) (lf 109958277021768) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 1103512761596231716) (lf 15101321437) (lf 15101321437)) (node (lf 3195211) (lf 909808493555564564) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454623) (lf 119857237147676) (lf 123708011454623) (lf 123708011454623)) (node (lf 954873085387358340) (lf 1026943867457142880) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076801067) (lf 1103490773510832196) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473789) (lf 855775192826560538) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106507) (lf 954863182198259723) (lf 7969849217236121141290) (lf 106507)) (node (lf 26941055082509) (lf 1117002666804314164) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1103490769752735756) (lf 16040714439) (lf 16040714439)) (node (lf 1007707) (lf 7010501413119470108680) (lf 1007707) (lf 1007707))) (node (node (lf 945853788350218387) (lf 1117009265149542484) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11437512784544503578662) (lf 8043645209526441345082) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 134702925594650) (lf 15101272277) (lf 15101272277)) (node (lf 3277089) (lf 8781316788803793485836) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 900805692213329948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935550622) (lf 136352864600136) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 1130522264866586662) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 7969741118750436147220) (lf 3227993) (lf 3227993))) (node (node (lf 11476967587) (lf 94563771777068) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 16643981418) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 1130534361910591562) (lf 1957999) (lf 1957999)) (node (lf 85770967367708) (lf 6125057710773940551712) (lf 85770967367708) (lf 85770967367708)))))) (node (node (node (node (node (lf 548869) (lf 1035913685262712860) (lf 828755800662294560) (lf 548869)) (node (lf 15235080355) (lf 11543150636) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 138001460928574) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040902862) (lf 5460866824533992112136) (lf 16040902862) (lf 16040902862))) (node (node (lf 1400971) (lf 1008906381418037302) (lf 8781505959779352690736) (lf 1400971)) (node (lf 11068532859376786243596) (lf 116555346772020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1843401) (lf 972854493581082636) (lf 1843401) (lf 1843401)) (node (lf 2056429) (lf 6494001586253917896712) (lf 2056429) (lf 2056429))) (node (node (lf 10182836931262867980292) (lf 119856096297046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 9150539925943575281722) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 138003205521434) (lf 15101272265) (lf 15101272265)) (node (lf 3195179) (lf 765688905285713932) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638229) (lf 1116978477548339228) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926223028256) (lf 1117009263874195540) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693667) (lf 134702523826218) (lf 7315693667) (lf 7315693667)) (node (lf 3440987) (lf 7969885233938512265236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597579) (lf 864785690750451723) (lf 7453277329477995986980) (lf 1597579)) (node (lf 1026915284114751620) (lf 900814490588217388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1130494775062216712) (lf 14564270277) (lf 14564270277)) (node (lf 2056437) (lf 6124985639985762959368) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 1026922978950807610) (lf 972888582535184458) (lf 253969)) (node (lf 3288719403) (lf 125351439925300) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 138001058529300) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 7010555456314998652936) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 119856096428122) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1116994970223198266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241098) (lf 1130512368859136032) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3506485) (lf 7969714092754625363980) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 9150422815860589019164) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 119853881704534) (lf 4765294659) (lf 4765294659)) (node (lf 6912794663) (lf 1103490772168654896) (lf 6912794663) (lf 6912794663)) (node (lf 3359083) (lf 7969741119849947774998) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 8191147093527231856678) (lf 9463472261)) (node (lf 319497) (lf 9150566939844758159404) (lf 319497) (lf 319497)) (node (lf 113263322349706) (lf 1103500665089097736) (lf 113263322349706) (lf 113263322349706)) (node (lf 958565) (lf 7453160220494521352200) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 954873077803057159) (lf 8191327257303536304202) (lf 1187857)) (node (lf 11215908654132681342992) (lf 105565330604086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 1130494776001740822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 8781505937789120135176) (lf 3260685) (lf 3260685))) (node (node (lf 12416360585) (lf 15301640199) (lf 12416360585) (lf 12416360585)) (node (lf 1126004373065261226) (lf 136352327729216) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1008928926708908190) (lf 1103486373316771876) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506497) (lf 7969786150348663422988) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293649) (lf 9150539909450900865052) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 8412724223781565628506) (lf 55531042054213) (lf 55531042054213)) (node (lf 991335) (lf 138003608961118) (lf 991335) (lf 991335)) (node (lf 3408249) (lf 101165807435802) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 125353654517812) (lf 7969903258232626429990) (lf 1122439)) (node (lf 837764100167843978) (lf 1008906378532012084) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989319) (lf 1130493675819008012) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 6272613635771236352008) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1450129) (lf 13422911560) (lf 1450129) (lf 1450129)) (node (lf 837769598262853778) (lf 123157516910646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 134700912082970) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 6051198665889813790732) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 16643981323) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 8486511190180933402696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101272225) (lf 101166210785318) (lf 15101272225) (lf 15101272225)) (node (lf 3457357) (lf 6272613642368306118676) (lf 3457357) (lf 3457357))) (node (node (lf 123705863938193) (lf 1026906484061798428) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 1117015860944126048) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 1130514570432561222) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 116557292929035) (lf 101166478606362) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478555529244) (lf 7010510435711887654948) (lf 77978150488493595035746308)) (node (lf 3557072931) (lf 8412535047308448284716) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964745) (lf 1130480481410842632) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 6124949611188743929864) (lf 1007735) (lf 1007735))) (node (node (lf 3020038157) (lf 100064887128118) (lf 891817192172601406) (lf 3020038157)) (node (lf 103915728511141) (lf 123151745466420) (lf 103915728511141) (lf 103915728511141)) (node (lf 123159128375440) (lf 1130534357749841932) (lf 123159128375440) (lf 123159128375440)) (node (lf 2007261) (lf 7305658325498614562824) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670547) (lf 125353654517846) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 1116994970223034426) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1103472079396962336) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 882782497342177292) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 7822239228152575868956) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389105) (lf 8412724220483030745172) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693605) (lf 1130511270018580522) (lf 7315693605) (lf 7315693605)) (node (lf 3211615) (lf 792716001010728982) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7158066364012550996100) (lf 94563771711499) (lf 891813892295540772) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 954857686116761644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 1130500272620437512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056439) (lf 7305577260705321746440) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 102263910383674) (lf 7969885257028256448574) (lf 647215)) (node (lf 3154468903) (lf 136347495776308) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623764) (lf 1130512368053829652) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3350935) (lf 7969786148149640167432) (lf 3350935) (lf 3350935))) (node (node (lf 10134659209) (lf 14630871130) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 954868681233039424) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1103503965234642976) (lf 14832853149) (lf 14832853149)) (node (lf 3359035) (lf 7453223273088327909388) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 8486367050803601473564) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1035951066443415638) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 1103503966308384816) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539307) (lf 7305703369191469744150) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 105557411659787) (lf 909828290939273254) (lf 10000375941)) (node (lf 401417) (lf 9150593961442522431532) (lf 401417) (lf 401417)) (node (lf 7315480645) (lf 1103512759717183496) (lf 7315480645) (lf 7315480645)) (node (lf 2007269) (lf 720650709317664776) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 981894679258415176) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 109963377180726) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 134702523662358) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 8191237149027105013768) (lf 3260687) (lf 3260687))) (node (node (lf 14563942537) (lf 126453166194790) (lf 14563942537) (lf 14563942537)) (node (lf 12685107373) (lf 8486457146985404858440) (lf 12685107373) (lf 12685107373)) (node (lf 122610177917086) (lf 1103490771363348516) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195205) (lf 738671705165348884) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516225552) (lf 85769021210652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571876035) (lf 1035947768177016922) (lf 125907571876035) (lf 125907571876035)) (node (lf 827465) (lf 1103490773108179006) (lf 827465) (lf 827465)) (node (lf 3539321) (lf 909815090625380378) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 136347495333899) (lf 828759099868315690) (lf 1122313)) (node (lf 102266058326154) (lf 102260353220660) (lf 102266058326154) (lf 102266058326154)) (node (lf 1695943) (lf 1130496974353940492) (lf 1695943) (lf 1695943)) (node (lf 136905708437720) (lf 7453205256490795139080) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461588500) (lf 1035927976967716918) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426865737) (lf 137999849668634) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 828743704692031500) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897477251082) (lf 8043555121041219354652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405495) (lf 1026930673317609544) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 7305631310497920057364) (lf 3424597) (lf 3424597))) (node (node (lf 15101075617) (lf 9150620974244193681436) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 1103512763877933126) (lf 7315742765) (lf 7315742765)) (node (lf 819740903416971292) (lf 107764488110106) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335429) (lf 10469212171) (lf 828755800930730020) (lf 1335429)) (node (lf 6778429477) (lf 7084387488397454164012) (lf 6778429477) (lf 6778429477)) (node (lf 4899512329) (lf 134699301421064) (lf 4899512329) (lf 4899512329)) (node (lf 1007715) (lf 7231754255613330292744) (lf 1007715) (lf 1007715))) (node (node (lf 80999653353768227677749252) (lf 900822184887795723) (lf 891820490707484740) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 136347495612468) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 1130491477332590612) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 8781397851398063046664) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670533) (lf 1106006) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 1103478676466827296) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3506477) (lf 6051252709085342334988) (lf 3506477) (lf 3506477))) (node (node (lf 990895282853224596) (lf 8486322014807327686684) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 106115557171361) (lf 8486529211176512684116) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008066820260036) (lf 1103500667370799146) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440993) (lf 972859988789903382) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 1008900883859898412) (lf 828755801064947750) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1008900880974135340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107521091) (lf 1130507969201946632) (lf 6107521091) (lf 6107521091)) (node (lf 2056419) (lf 5903633718300100444168) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 12482723851) (lf 8191327250706466537534) (lf 1302673)) (node (lf 7449468967) (lf 837769592020877366) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1130525562193559572) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 891813890416492552) (lf 3178761) (lf 3178761))) (node (node (lf 12416458903) (lf 123154631311456) (lf 12416458903) (lf 12416458903)) (node (lf 34638576115739) (lf 119859653066816) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008927827197329564) (lf 1130494776941264932) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522875) (lf 828753600296828940) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 8412616103305648078876) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 1035953265466703958) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 138001461477438) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342703) (lf 7305766419586253045782) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221666949) (lf 116553870114827) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 58827831877675) (lf 125355869110316) (lf 58827831877675) (lf 58827831877675)) (node (lf 182526178574404) (lf 1130485979237498892) (lf 182526178574404) (lf 182526178574404)) (node (lf 8121147479) (lf 101164196773896) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 1026930672914726923) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 981884780365398070) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1130511268676403222) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 8781541966586139164680) (lf 3195157) (lf 3195157))) (node (node (lf 972865490509791368) (lf 15436177510) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12684992669) (lf 1008916274136924232) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315872) (lf 1103500666968145956) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 855765297221812244) (lf 3260743) (lf 3260743))) (node (node (lf 123705863954589) (lf 8486484144393913319452) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571875973) (lf 14630600794) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030211084331) (lf 1130522266477199422) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391869) (lf 891802890870751258) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490069641) (lf 1138740) (lf 855785095679164458) (lf 13490069641)) (node (lf 24741897609229) (lf 1116998268757737524) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 138001058463756) (lf 14966972619) (lf 14966972619)) (node (lf 136905573990584) (lf 6272631650169745866760) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161191059) (lf 1035944471856726100) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498056) (lf 138000520839194) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178785) (lf 7453151215494289850380) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 9150359765465805717532) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327646) (lf 126457259802696) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181459491) (lf 1103492970520854566) (lf 7181459491) (lf 7181459491)) (node (lf 3424599) (lf 6494001592850987663380) (lf 3424599) (lf 3424599))) (node (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 136354743648356) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941733) (lf 1103503968053215306) (lf 1941733) (lf 1941733)) (node (lf 900805696709787676) (lf 972881979022753818) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1335431) (lf 819749693805658123) (lf 7969759141945038684196) (lf 1335431)) (node (lf 94569074278532) (lf 7822320301741961707564) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514274869385) (lf 1103472077786349576) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 8190984947447971807240) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 102260353220619) (lf 909835988728627270) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 14630469684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7453250292487068925960) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 1026940571136852058) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 8486529196882861523002) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 1103486373048336416) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375413) (lf 7010483400919983849484) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 126458065109076) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1099008066820014244) (lf 134702523875376) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424613) (lf 6493992586751244533782) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 1035922481624170540) (lf 828759099599880230) (lf 4630618117)) (node (lf 2617548809) (lf 11543429164) (lf 2617548809) (lf 2617548809)) (node (lf 58829979607107) (lf 1103490769484300296) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 6493929528659879837704) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 8781541999571487998020) (lf 1302663)) (node (lf 4362477615) (lf 837769593363054646) (lf 4362477615) (lf 4362477615)) (node (lf 121510330671253) (lf 1130491477466808342) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 7231979435594699227144) (lf 3326217) (lf 3326217))) (node (node (lf 14564139159) (lf 125351439925259) (lf 14564139159) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 125357211287616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913153249393756454942) (lf 1130500274499485732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 7010528436916257636364) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 109961632350236) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 1117019159478976598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121016421) (lf 134703731900490) (lf 8121016421) (lf 8121016421)) (node (lf 3424627) (lf 8781541974282720559126) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 119856096297012) (lf 8781505954281794551846) (lf 73735)) (node (lf 90068884478223274941366282) (lf 136350985551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 720652914447876108) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 972852292208508936) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1103500666028621846) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 8781623031379431981064) (lf 3227927) (lf 3227927))) (node (node (lf 972878685320413320) (lf 868363) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244527) (lf 1117002666804428872) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321433) (lf 1130534359360454692) (lf 15101321433) (lf 15101321433)) (node (lf 3244363) (lf 972858889278275604) (lf 3244363) (lf 3244363))) (node (node (lf 10805813393) (lf 8412724189696705167388) (lf 10805813393) (lf 10805813393)) (node (lf 1026930679425286276) (lf 9150612004428334268512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 1130514570298343492) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506557) (lf 891803990382395418) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 954863185889493046) (lf 855785096081817648) (lf 221195)) (node (lf 59926403915789) (lf 13422362676) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 1130512367516958732) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 7305649318299359805448) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 14228185172) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 864793390150582330) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 138001460477978) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293473) (lf 675616911664529420) (lf 3293473) (lf 3293473))) (node (node (lf 1279039888305635340) (lf 954848888547082268) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015844192414) (lf 1008922871206690900) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 7305703368091958116372) (lf 3277145) (lf 3277145))) (node (node (lf 12013838499) (lf 981879282806980652) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 137998776573974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503516619794991923246) (lf 1130525566756962392) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235803164) (lf 6272631663363885400096) (lf 85771235803164) (lf 85771235803164)))))) (node (node (node (node (node (lf 286739) (lf 1035913685531148316) (lf 6272640672762163413028) (lf 286739)) (node (lf 12013887651) (lf 7379517379178834346028) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 138002266234954) (lf 4899528773) (lf 4899528773)) (node (lf 1958065) (lf 5534653800828964536328) (lf 1958065) (lf 1958065))) (node (node (lf 1663115) (lf 1026920779927552054) (lf 7969885249331675054128) (lf 1663115)) (node (lf 97318390292645) (lf 1117009263874179124) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101141137) (lf 1103503963892465676) (lf 15101141137) (lf 15101141137)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413))) (node (node (lf 10182981046450943836164) (lf 123154362794070) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091735) (lf 116560715481146) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 122053643190298) (lf 16711950553) (lf 16711950553)) (node (lf 3244331) (lf 792710503452590092) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682645) (lf 10469408796) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926222913568) (lf 14227783764) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806341) (lf 138001058709546) (lf 6778806341) (lf 6778806341)) (node (lf 3473755) (lf 8191246162823429537812) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 7969786163542802956324) (lf 1335443)) (node (lf 125355869642884) (lf 9150485875051465343020) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495625) (lf 1103475376321282056) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 6493920521460625080328) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 1035930178205564986) (lf 999917876880851032) (lf 385041)) (node (lf 3288719399) (lf 1117018059967332404) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1103486372243030036) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 7231916385199915925512) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 1117012563684425818) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 12483117114) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1103492970118201376) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522869) (lf 6272631652368769122316) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1117012562409111638) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1130512369932877872) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 8191102048734865047574) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000343173) (lf 11543085067) (lf 855785095410728998) (lf 10000343173)) (node (lf 3288637449) (lf 119858310889516) (lf 3288637449) (lf 3288637449)) (node (lf 119860593516682) (lf 1130522262853320712) (lf 119860593516682) (lf 119860593516682)) (node (lf 958549) (lf 7969669054559328321544) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 954873081225707592) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 8265042165009354391606) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834291348) (lf 1130496975025029142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 7305793433487435923464) (lf 3162383) (lf 3162383))) (node (node (lf 14563844233) (lf 15301927012) (lf 14563844233) (lf 14563844233)) (node (lf 1126003273486450858) (lf 954873077937373256) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123160269373598) (lf 1130507971080994852) (lf 123160269373598) (lf 123160269373598)) (node (lf 3522881) (lf 972878683977744396) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 116558702215196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778691653) (lf 1008926170412744794) (lf 6778691653) (lf 6778691653)) (node (lf 843849) (lf 134706147819630) (lf 843849) (lf 843849)) (node (lf 3424633) (lf 855771894291628058) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 126453166161972) (lf 8781559997477323096102) (lf 1237127)) (node (lf 94569476931722) (lf 1026920777309929524) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1103473177566429196) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 6493974564656153624584) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 116554004594699) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703204) (lf 8486529194683838267446) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882121) (lf 137999446966298) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 6124985642184786214924) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 16644137080) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732417495893935505438) (lf 9150593976835685220424) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1013431976714764448) (lf 134702523793446) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490125) (lf 828750302298767380) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 9150611967044938924060) (lf 123708011454621) (lf 123708011454621)) (node (lf 47834058006599) (lf 15033253984) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 1103500669249847366) (lf 1941613) (lf 1941613)) (node (lf 136348770959367) (lf 891809487940616218) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1106053) (lf 1116978477548142603) (lf 7305658340891777351716) (lf 1106053)) (node (lf 29140078338083) (lf 819749697295401004) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528713) (lf 1103463281693196296) (lf 4899528713) (lf 4899528713)) (node (lf 974947) (lf 6272523563778688778248) (lf 974947) (lf 974947))) (node (node (lf 1946263557) (lf 1116992772475125814) (lf 909831590682116158) (lf 1946263557)) (node (lf 97318390243469) (lf 125351037157428) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130485979774369812) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 7453232278088559411208) (lf 2007229) (lf 2007229))) (node (node (lf 10537312389) (lf 126452897726550) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 12482953274) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909905947) (lf 1130493677161185312) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375405) (lf 891789696731136012) (lf 3375405) (lf 3375405))) (node (node (lf 121506572181645) (lf 819740899860201500) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389089) (lf 8486511196778003169364) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 1130512369530224682) (lf 6778560549) (lf 6778560549)) (node (lf 3277151) (lf 101165136298006) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 94567328825388) (lf 972878685588357156) (lf 1089541)) (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 134702523547656) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 7969660047360073564168) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 8191246185913173721150) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 868404) (lf 4228243499) (lf 4228243499)) (node (lf 102762974708232082422267924) (lf 1103492969312894996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3416479) (lf 8191147077034557440008) (lf 3416479) (lf 3416479))) (node (node (lf 12416376981) (lf 1026943867054456839) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1130525562998865952) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 7969732107153134878732) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 864776897476165660) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 123152416637014) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1130525564072607792) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162479) (lf 7969786155846221561878) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074117765) (lf 109960223064116) (lf 972878685722574886) (lf 11074117765)) (node (lf 1400875) (lf 123156845821996) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 1130534357481406472) (lf 5033730061) (lf 5033730061)) (node (lf 2007253) (lf 738665108095582216) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 8486457137089800208438) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641470535) (lf 138001058545686) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 14564139169) (lf 1117019160754192486) (lf 14564139169) (lf 14564139169)) (node (lf 12685107357) (lf 954873079279550536) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 747678904554307604) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207516209168) (lf 1116978477548617756) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (node (lf 991305) (lf 1130512370872401982) (lf 991305) (lf 991305)) (node (lf 3187075) (lf 972865486348091418) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 136348770959412) (lf 7010555475006696325162) (lf 4899086345)) (node (lf 1417261) (lf 12482723892) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 1130500272888872972) (lf 1827023) (lf 1827023)) (node (lf 136905708437688) (lf 7969714090555602108424) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570256915) (lf 1026937272333533268) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 9150620988537844842550) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 93466340442138) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 7010429357724455305228) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 8264916049926136627228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 9150611991234194735176) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024067) (lf 1103489671985922086) (lf 6913024067) (lf 6913024067)) (node (lf 3473749) (lf 7453205263087864905748) (lf 3473749) (lf 3473749))) (node (node (lf 8265006124671624773776) (lf 126454307012636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821732469624815622) (lf 126459138850916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893029) (lf 1130534361642156102) (lf 893029) (lf 893029)) (node (lf 837755301926486044) (lf 108863999754266) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1597573) (lf 10470121500) (lf 7010528450110397169700) (lf 1597573)) (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 137997836304392) (lf 5973286921) (lf 5973286921)) (node (lf 1007699) (lf 7305541231908302716936) (lf 1007699) (lf 1007699))) (node (node (lf 95118293082253) (lf 900822189384204346) (lf 909834889216999492) (lf 95118293082253)) (node (lf 130303739076749) (lf 704564) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 1103472078591655956) (lf 6107586579) (lf 6107586579)) (node (lf 1126034063100707004) (lf 6494019600652427411464) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 954848892909928580) (lf 704523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 1008908578226700346) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002650) (lf 1130500274231050272) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522861) (lf 6125039685380314759180) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853224588) (lf 819740901202378780) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115288670369) (lf 9150611997831264501844) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260004) (lf 1130522265135022122) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490145) (lf 999881586956779542) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 1026915279751708683) (lf 7010528451209908797478) (lf 4630585349)) (node (lf 126456052375686) (lf 1035922479141011500) (lf 126456052375686) (lf 126456052375686)) (node (lf 7181262915) (lf 1103489669972656136) (lf 7181262915) (lf 7181262915)) (node (lf 2056403) (lf 6051207670890045292552) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 12483387450) (lf 8781623061066245931070) (lf 1695889)) (node (lf 7449600047) (lf 8043618185729653817398) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1130534358286712852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 909828288926007304) (lf 3211529) (lf 3211529))) (node (node (lf 14563942551) (lf 15033491552) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 8412724209487914467392) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103475378200330276) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 7305658327697637818380) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 8486403079600620503068) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 125351439925334) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 134703329247300) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 116557561364532) (lf 7453340380972290916390) (lf 13221798021)) (node (lf 58827831894059) (lf 126455380754476) (lf 58827831894059) (lf 58827831894059)) (node (lf 182526178574348) (lf 134699569856524) (lf 182526178574348) (lf 182526178574348)) (node (lf 8121147447) (lf 855758700152045576) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 1026930675532202056) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 1116992771199778870) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 1103490770423824406) (lf 65427317907479) (lf 65427317907479)) (node (lf 3227925) (lf 7969903241739952013320) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320429716) (lf 136347495776267) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864795044787617948) (lf 1026930672914841672) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 193520556818464) (lf 1103503965503078436) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293511) (lf 882786895388688404) (lf 3293511) (lf 3293511))) (node (node (lf 12953329823) (lf 981870487788011548) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182341) (lf 136354072559706) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930564976683) (lf 1130525565012131902) (lf 59930564976683) (lf 59930564976683)) (node (lf 3416479) (lf 765703198936973338) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900799099506311300) (lf 864791188308672523) (lf 909828291207708714) (lf 900799099506311300)) (node (lf 59926403964965) (lf 12885426228) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 1130507969470382092) (lf 16040714443) (lf 16040714443)) (node (lf 2056315) (lf 6493992579054663139336) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 116557561544788) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 7379562422871689527354) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 16443179034) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211553) (lf 7969660049559096819724) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583414) (lf 1117002666804592712) (lf 105565935583414) (lf 105565935583414)) (node (lf 106993846205060452603936802) (lf 1130514568285077542) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3490135) (lf 828753600833699860) (lf 3490135) (lf 3490135))) (node (node (lf 2886000675) (lf 819749693805723692) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 15435907174) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941677) (lf 1130525565817438282) (lf 1941677) (lf 1941677)) (node (lf 954848891969896476) (lf 999903577189629978) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1597575) (lf 819749699509993516) (lf 828759099465662500) (lf 1597575)) (node (lf 125355869642914) (lf 900814489246040108) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270279) (lf 1130493675550572552) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 5534689829625983565832) (lf 679987) (lf 679987))) (node (node (lf 774704907479523466) (lf 102263910219834) (lf 972886383511928902) (lf 774704907479523466)) (node (lf 8707709976289488486540) (lf 1026943867054456884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1130496974890811412) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 7969759126551875895304) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291965446) (lf 1035947770123173978) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 125356808634426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1130507970812559392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 7231844329804901122060) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 8043618171436002656284) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 1117009263874359380) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 138001058758704) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 828753600967917590) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 94565113888779) (lf 7010555472807673069606) (lf 2483200005)) (node (lf 319525) (lf 8265123224305089069100) (lf 319525) (lf 319525)) (node (lf 99740291233317385788735498) (lf 1130512367248523272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 7010438362724686807048) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 12886007872) (lf 8781560015069509140550) (lf 1695879)) (node (lf 4362477613) (lf 9150422830154240180278) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406084) (lf 1103472078725873686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 7305766411889671651336) (lf 3178765) (lf 3178765))) (node (node (lf 10805747849) (lf 125353654567012) (lf 10805747849) (lf 10805747849)) (node (lf 105015911276715) (lf 126456722931776) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913148743045081579550) (lf 134702523777060) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375425) (lf 7969759128750899150860) (lf 3375425) (lf 3375425))) (node (node (lf 999903581619609750) (lf 8265096193911231774748) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1613893) (lf 15435874390) (lf 1613893) (lf 1613893)) (node (lf 6913040457) (lf 138002266783818) (lf 6913040457) (lf 6913040457)) (node (lf 3506547) (lf 738678302235164698) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 123151745187851) (lf 7453376409769309945894) (lf 188423)) (node (lf 90068884532267570048622602) (lf 954863182198259764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1130491476795719692) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 999873890375385096) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 1117002668079775816) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1103503964563554326) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 5534689831825006821388) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397651) (lf 1138794) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244511) (lf 13422477384) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321377) (lf 1130496976098770982) (lf 15101321377) (lf 15101321377)) (node (lf 3260747) (lf 1071938082556821524) (lf 3260747) (lf 3260747))) (node (node (lf 12953329821) (lf 9150593952646429409308) (lf 12953329821) (lf 12953329821)) (node (lf 8412670170696942895236) (lf 125359358771296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 1103500669115629636) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539325) (lf 909818389160312858) (lf 3539325) (lf 3539325)))) (node (node (node (lf 352267) (lf 100064886964278) (lf 882806693846089776) (lf 352267)) (node (lf 11068262641749675245580) (lf 116554004594740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101190345) (lf 1103492968776024076) (lf 15101190345) (lf 15101190345)) (node (lf 2056411) (lf 7453223270889304653832) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122323) (lf 14227767307) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 9150449853951027707962) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 138001863180314) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 1026906483658752028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 1026937269984608340) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 7969786154746709934100) (lf 3342681) (lf 3342681))) (node (node (lf 15235063971) (lf 1008900880973856812) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 137999850315814) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1648378493627121710) (lf 1103512765085892696) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 981870490002604060) (lf 6494001599448057430048) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 548883) (lf 85769020735495) (lf 6494001601647080685604) (lf 548883)) (node (lf 15235113123) (lf 819749695953223724) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 138004682154094) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941681) (lf 630578716367486984) (lf 1941681) (lf 1941681))) (node (node (lf 1155085) (lf 1035927978913873974) (lf 7969903263730184568880) (lf 1155085)) (node (lf 97318390292621) (lf 14227767348) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646737) (lf 1130525561656688652) (lf 1646737) (lf 1646737)) (node (lf 2056381) (lf 7010510420318724866056) (lf 2056381) (lf 2056381))) (node (node (lf 10537312403) (lf 123151745466379) (lf 10537312403) (lf 10537312403)) (node (lf 135802505339063) (lf 981886979388653626) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 138003608223770) (lf 16711885001) (lf 16711885001)) (node (lf 3260715) (lf 101164465209356) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638221) (lf 6863008536317934354460) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421881) (lf 9150566961834990714964) (lf 106115691421881) (lf 106115691421881)) (node (lf 55531981545509) (lf 1130507971483648042) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490139) (lf 720658405899059222) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 954857684640038923) (lf 855785095276511268) (lf 1597587)) (node (lf 3691307043) (lf 109962706092076) (lf 3691307043) (lf 3691307043)) (node (lf 119310502109321) (lf 1130496974085505032) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007251) (lf 828743704423596040) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 102261695397895) (lf 7305793463174249873470) (lf 647185)) (node (lf 4228259887) (lf 15301640244) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130507970007253012) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 7305703361494888349704) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 14630838362) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 136351925076026) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1130514567882424352) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 828752500785184780) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 864776896133988380) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 14630469718) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 1130514568956166192) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457387) (lf 828755799991205910) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074084997) (lf 11543863340) (lf 882806693175001126) (lf 11074084997)) (node (lf 401445) (lf 8412724198492798189612) (lf 401445) (lf 401445)) (node (lf 119860392116362) (lf 1103503963624030216) (lf 119860392116362) (lf 119860392116362)) (node (lf 958517) (lf 8191029983444245594120) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 954873081494143048) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 8412616117599299239990) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 1103478675795738646) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7453367386077380771848) (lf 3211535) (lf 3211535))) (node (node (lf 14564139157) (lf 15301959780) (lf 14564139157) (lf 14564139157)) (node (lf 1126004372998078634) (lf 8265096218100487585864) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 981870486714236956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681115941660810297348) (lf 123159932829786) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121000009) (lf 138004682702958) (lf 8121000009) (lf 8121000009)) (node (lf 3449251) (lf 882793492458504218) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 7113965579) (lf 8191327237512327004198) (lf 1368199)) (node (lf 102266125508746) (lf 100062672109620) (lf 102266125508746) (lf 102266125508746)) (node (lf 7449862223) (lf 1130494775330652172) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 7231844327605877866504) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 116557561380948) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461703188) (lf 1026920777712959542) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 134701180551194) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 6272559594774731063308) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 7379472334386467536924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893667069982) (lf 123158724870216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 101166210834470) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 7010483405318030360596) (lf 3375445) (lf 3375445))) (node (node (lf 12953329809) (lf 125354795368476) (lf 12953329809) (lf 12953329809)) (node (lf 56630687899719) (lf 136354475212896) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742821) (lf 1103503967784779846) (lf 7315742821) (lf 7315742821)) (node (lf 774704907143184412) (lf 972874282441244698) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 8191102056431446442020) (lf 1138821)) (node (lf 3557138469) (lf 9150404810258172526636) (lf 3557138469) (lf 3557138469)) (node (lf 5973286981) (lf 1103464381204840456) (lf 5973286981) (lf 5973286981)) (node (lf 974931) (lf 6493884492663606050824) (lf 974931) (lf 974931))) (node (node (lf 3020005381) (lf 12214919222) (lf 999903583229689918) (lf 3020005381)) (node (lf 103915728511117) (lf 126450683002932) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 134700106727444) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 7969741112153366380552) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 9329000534) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841255) (lf 8486484160886587736122) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 1130494776672829472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440941) (lf 909804095509053452) (lf 3440941) (lf 3440941))) (node (node (lf 846764701413179532) (lf 8043600157037493141532) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691323553) (lf 9150593983432754987092) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076771388835266596) (lf 1103492970789290026) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3318163) (lf 855766396733440022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 981879286095626284) (lf 8781505953182282924068) (lf 872488965)) (node (lf 100066766635142) (lf 116559775957036) (lf 100066766635142) (lf 100066766635142)) (node (lf 6107553867) (lf 138001058430984) (lf 6107553867) (lf 6107553867)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 8781541996272953114686) (lf 1187979)) (node (lf 7449468971) (lf 16643981364) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 1130514567077117972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 855785093397463048) (lf 3514795) (lf 3514795))) (node (node (lf 14563860629) (lf 1026943867054456843) (lf 14563860629) (lf 14563860629)) (node (lf 136352328261814) (lf 105560230510656) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1130534359092019232) (lf 15101304989) (lf 15101304989)) (node (lf 3440955) (lf 6272640659568023879692) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 105563585773596) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1117015860944044118) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 1130534360165761072) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 972878684648833046) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 109955995041803) (lf 999900283486847014) (lf 13221601413)) (node (lf 25841543503907) (lf 1026915280154820652) (lf 25841543503907) (lf 25841543503907)) (node (lf 7315480589) (lf 1103463281961631756) (lf 7315480589) (lf 7315480589)) (node (lf 2023543) (lf 765686706262458376) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1008916274136809483) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 954863183674900534) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 1103486372377247766) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326223) (lf 7969885227341442498568) (lf 3326223) (lf 3326223))) (node (node (lf 14564139145) (lf 15436144742) (lf 14564139145) (lf 14564139145)) (node (lf 12953559213) (lf 9150539933640156676168) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 1103492970386636836) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 765693303332225044) (lf 3211591) (lf 3211591))) (node (node (lf 10805829789) (lf 10469687324) (lf 10805829789) (lf 10805829789)) (node (lf 125908377215173) (lf 126458467762266) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843396968520) (lf 1130514569895690302) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3219847) (lf 765702099425329178) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 1105972) (lf 7305703380186586021930) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1026926274868150324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 134702523580428) (lf 1958095) (lf 1958095)) (node (lf 1121531563521802424) (lf 8191075019440519381000) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 1026937272601968724) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 126456051843126) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691792317210438565960) (lf 134701583253530) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490077) (lf 7231790286609372577804) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 125357748158536) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913024035) (lf 1103490771497566246) (lf 6913024035) (lf 6913024035)) (node (lf 3490133) (lf 7969714097152671875092) (lf 3490133) (lf 3490133))) (node (node (lf 1335331) (lf 1116978477548781596) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1117018059967381604) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 1103500669518282826) (lf 7315693613) (lf 7315693613)) (node (lf 864776894657298443) (lf 118759604551706) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 1138823) (lf 94561490010123) (lf 7305676355290286866468) (lf 1138823)) (node (lf 125905692565667) (lf 837764095804915756) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 1103469878763061256) (lf 13490512069) (lf 13490512069)) (node (lf 1007667) (lf 7453115184498247565320) (lf 1007667) (lf 1007667))) (node (node (lf 6346382602072256233604) (lf 954865381221548043) (lf 972885284000301124) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 119853881704500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 1130493676355878932) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 7010528434717234380808) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1138774) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 9150593969139103825978) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 134702523744288) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178801) (lf 6272613637970259607564) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651824268) (lf 9150404801462079504412) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 869299194305118384) (lf 125358553464916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099004218327990436) (lf 1130525563669954602) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 1026915282369413164) (lf 7453250308979743342630) (lf 1409392645)) (node (lf 1035927981061849222) (lf 94565114232876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181393995) (lf 1130511267736879112) (lf 7181393995) (lf 7181393995)) (node (lf 2056371) (lf 6124994647185017716744) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 954868679756480523) (lf 7453376426261984362564) (lf 1302667)) (node (lf 1450033) (lf 8412553067204515938358) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 137998775828502) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 972878683709308936) (lf 3227913) (lf 3227913))) (node (node (lf 12416376969) (lf 15033171979) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909034) (lf 9150593972437638709312) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 1130496975964553252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 8191102043237306908684) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 900805694495195164) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 134703463465030) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359091) (lf 8191210135125922136086) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7231862348606289805445) (lf 5771788299) (lf 7969849215037097885734) (lf 7231862348606289805445)) (node (lf 58827831861283) (lf 1116987273641803820) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495254454881517580) (lf 137998104739852) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986798679) (lf 891787497707880456) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 1035937874518523976) (lf 1187981) (lf 1187981)) (node (lf 3959840787) (lf 12214517814) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 8191264170624869285896) (lf 3162391) (lf 3162391))) (node (node (lf 972878684649324680) (lf 136348770959466) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 1035937872303800392) (lf 1564735) (lf 1564735)) (node (lf 193520556769312) (lf 1130525563267301412) (lf 193520556769312) (lf 193520556769312)) (node (lf 3342663) (lf 891794094777647124) (lf 3342663) (lf 3342663))) (node (node (lf 15100813471) (lf 9150566931048665137180) (lf 15100813471) (lf 15100813471)) (node (lf 1026937276696404162) (lf 8486529217773582450784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076801099) (lf 1130534361105285182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441021) (lf 101166210138138) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138699) (lf 900819990092513334) (lf 7453340383171314171946) (lf 1138699)) (node (lf 59926403964941) (lf 1026930672914726964) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 1103489670241091596) (lf 14966972615) (lf 14966972615)) (node (lf 1007723) (lf 828752500516749320) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 864793388808405050) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930389) (lf 16845832218) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 8191020978444014092300) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 819740897712701468) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935583390) (lf 13422641224) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504023779) (lf 1103500667102363686) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 7305658332095684329492) (lf 3178841) (lf 3178841))) (node (node (lf 11208532131) (lf 954857684640104492) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 136354877866086) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676909) (lf 1103512764146368586) (lf 15906676909) (lf 15906676909)) (node (lf 954848892238331932) (lf 972886377069330458) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204363) (lf 837764092583575559) (lf 7010555471708161441828) (lf 1204363)) (node (lf 1026915284114751620) (lf 8043681230626878980140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 747672312786239496) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 666607513386516488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774704907278172292) (lf 981886982408585274) (lf 999907981276201030) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 1117015860944044084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1103478675661520916) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8191120055436793167880) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 1035947770391609434) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1035930175990972474) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967399051474) (lf 1103489671583268896) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3424565) (lf 7305631306099873546252) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 8486340029205837201436) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 14227947604) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7449927751) (lf 1130507971886301232) (lf 7449927751) (lf 7449927751)) (node (lf 3506533) (lf 7010510428015306260502) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 7305703377987562766374) (lf 4630683653)) (node (lf 3288653833) (lf 8486484153190006341676) (lf 3288653833) (lf 3288653833)) (node (lf 120410416439491) (lf 1103492968507588616) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 7231799291609604079624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 12885426187) (lf 8781623065464292442182) (lf 1695903)) (node (lf 35737416605713) (lf 102266795671606) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 1130493676490096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 7453340364479616499720) (lf 3195149) (lf 3195149))) (node (node (lf 12416458901) (lf 1117018059967332363) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029098) (lf 1116998268758081600) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195679) (lf 101166076616740) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408193) (lf 828759097855049740) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 8412670146501176623132) (lf 1318945) (lf 1318945)) (node (lf 5704851525) (lf 868438) (lf 5704851525) (lf 5704851525)) (node (lf 843877) (lf 134704671424600) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 747685501624123418) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 123154631229492) (lf 7969885243834116915238) (lf 319495)) (node (lf 90068884532267569981440010) (lf 100061329932340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1103472078054785036) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 6051252706886319079432) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 13422878792) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 8486511180285328752694) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 666609712409772044) (lf 3293463) (lf 3293463))) (node (node (lf 50029725442067) (lf 16643981319) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148527) (lf 9150566955237920948296) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305049) (lf 1103478676869480486) (lf 15101305049) (lf 15101305049)) (node (lf 3293515) (lf 6051252713483388846100) (lf 3293515) (lf 3293515))) (node (node (lf 15100813469) (lf 123155772080156) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 9150621011627589025888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609034) (lf 1130525565414785092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3383707) (lf 999890383049900058) (lf 3383707) (lf 3383707)))) (node (node (node (lf 614411) (lf 981884783653765174) (lf 891813893100847152) (lf 614411)) (node (lf 11068532859376786292772) (lf 1008922871206674484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695945) (lf 1130514566540247052) (lf 1695945) (lf 1695945)) (node (lf 2056379) (lf 8191093033839028895752) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 14228217940) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 105565599039546) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 138001997414426) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 738667307118837772) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 1035913683047710748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 1035944469373567060) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1130534359494672422) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 7305793440084505690132) (lf 3359067) (lf 3359067))) (node (node (lf 11476983971) (lf 94565113954348) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 138000118751274) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648378493358686254) (lf 1130534362850115672) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 1008892084880637963) (lf 828753601639006240) (lf 1008892084880637963) (lf 1008892084880637963)))))))
set_option maxRecDepth 524288 in
private def p36378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20406b809a92db352460e84071a991a8633f919a8d331a1c341867f12da1a6404086a1143e466414c919b83fe09aa8ccca1f22b2371a8cbc59d07e146363a686f2a2b319fc1c5830306e9287e3508d5b047a35fa352c6a50dba0462350c69912da0a241468d991b5e01f41518a1f033606ec0db81b31c0233846848d2f22d6017406780ad22b21a846bf4cb586fa0bb41ba46a1819e08fc6268dc7196a1a828bec081013132d60a481431a5e05c465a515980ce07dc8ac822e943f1a644b6828d1b5e45f46268a1f047e45646bf517f834a046250fca1f1a5e19fc8bf8374a2fb287c69781491b8d287e0df869912da0a34343867f06f60ddc193839e8d331a6405b917c8d33322c4b69193071e34bc06380790d0e1a1434c8d99231a45f405d81bb036e38046708d09032a05cc075805d22d6287c35080ad055635fc11782ed02321b6434e86e502ce09544f8517d92da464c33f917ca31b25b48c9867f231a45f68be8376a31b322c4b69193071e34bc68481730d3236643438683053e07dc6bf82ab00be00a40638a1f00f219f405f81bb036e11247008ce11bf245ac075850f231946563e786e48d33322c4b69193071e34bc0638a1f00f209b433f867d050a09ac6ad8029007234240b980930d7a1a64371919506ee02fc0dd81b7089238046708df901d6143c0b4519592da45f48c9c6870d0619fc14e82a1231f020c8c751918542463e0fc826a8e9b1f343a6518d82d202b4372918b8f9e1b1a1c7c1b30cfe0e3c1bb496d92da371a8c3c6f3038d1a86075805d0d4145be8b781730102322a6ffc6370c56019403383211bfd25b633f918312da36bc1c58377230b02cc16651838cfe06cc1c6837692db45ec6cc896d04de356c1388c8b009a02046979183189a461c0b78097230a459a8c3c05b019e287c151807d230e06ec0db8e0119c234248b5918981d602b4350c6c50d8e1b2434c869d0d421bcc37286db038e05a429b811aa30f19fc1bd9185860608fc6bf5183809a0204343868501a2025c8c0c143032545de36b87cd0d6545c63e786d292db45dc6e3838b1b5e45c44b6867f043a356c11c8d7f06060dea8bbd1710cfe0dda8b8d1770cfa20bc05981bb036e06cc7008ce122e237e48858ded09a628c28bfc38d1b8d45f61c58dc6a2f719fc8bcc08304cd45de33e80b7017e06ec7008d09044b143c112517582923132112c4451bf1087610e80130449287e0ce8d0892db287c6ff896ca2e71f3436251719a1234bc8b786870d0a19f4287896b032a064c025809aa2df05bc0b88173196a322c8b6c04b012d45ae33e846308be45a66f6910b1bf137fe33f80bb06f525b650f867f06ea0dec0dd81b312da31346e3838b1b5e08fc1228d7f22aa356a4b6cdc71a5e342470086870d0a053c0a18dff0aca32d40c9854f02e225b28b3c67f22cb02cc1bd515780ce45560fb822e946b019c0fb8230944b0e7c1bb4a1f944a1a0c33e86330c4616542c98a350846110450f9155144528d602a91650c6618ac2068ded0a8a45642d84a258d0618cc31586231bfe28d48ab85950b2619ac02a8a25082a45968738c4ca2c701a41d483faa2c300548afc0290435457602490e68fa31f4434051578d0619f4319862b0c46164c33583cb14ae290c421844722a928d68ab91591bfe18cc3158ce10b6219f451a84c9099638046f681bb22b711dc2a54a358b8628d28acc3031b8d455e1828dc6a2ab10dc6fc46b18cfe180c05f83768d5b0ce4395872d0d621ab438d872905ca08f417c512da25a1caa101c201040618fa8a9c649065a19b27d1c2291f45454627f914f8c920cb4337514d8c9213ec33546af8d5e1f228a5c64d0d291c763ea871ca29303840f651478cbe4516324832b0cd9450e32b83e709ad4506324832b0cdd44e6340855522721f4a0fec1fd005544fe39e87278fbe1c9a89ec507224544ee2a8876922731f543c8513783820e0a89ac1db225d44ce2a99131837e44be0878192a25b1f7c38d50fb85ce1c7e34090fb0e3d199e3208666a2570b4411482f88f771eec30f51298dda1dae3e3876a8eff1dfc3ef86eaa24f1d9c892c7df0efd448e324866aa24319fc1a0834305be099288fc7c70e3d0b2e16580c0a23b081c132511b86a21a5288cc5510f8a1f1c3c951178c96164c34784bca22b191426e848f0951444e008802707b144460fd81f92211443e884910d810607e4132510b810a11c41d88448868b19fc1a58344a21319fc1a25107869e1a52882c06907ed440e3a991018f5e1b7287fc0b9017a00aa87ec6810f3643ee3e387d683fb07ec0fe863ea1f301a423883f6a1ef11ec06046718cba19c287ac027022943ce05880bb03d919ce3248672a1e319fc59250ef80c6036c03a50ed8ac21a52875c5590d2943a6620850f18912c2633f8b08888302141d584408a8b11ac034841707520fe22a0c545017e1502873c06301ba109403a50e5836a15742368546a1c7018c235841f07f111062348440a1c311ac20f83f6a1bf1a041c087d30faa1cfa86ec679086e17a486dc5130d021dfc86cc7df0fa1098e0ff8262a1af19e42f890d584fe434e34087110f6a1f62868c679086e145a242c47d090a0302867c6390c5e08bc2da50cd8c82195433350cb8932126c01550c98c82199c30882e4a18f19e429b84930a25431627184e51589) (ReplayFast.packedGroup 6 0x1749048245047e1b5c6748ceb0f9a013418181f70e2e33ec10d82a706fe09b41614b2b81fe2caa91cc081247148ee34386850326255c4f78c93247303541468096a46f1f143a0522b99d608fc67946ad8d0e1ab40df86852456064c4f8867d17a632443118635155a03fc5cf84bf09f22f942a08bbf0a6e341a91ac54d0a811a9e384800b0f1e1a9a919c28d013548c634087c30faa1f4a356cce524563244356922b2436487c67b86850c4618d40ee89f1029a2ab425f80ff173d48be3d786caa45b13242a78baca4571ab41ab921b243e300c60a8a67196e256457886ad05e633ac8aa9229849233a2601c687027a050c1cc4a678d0e04b409483988d5f1abc3b746ad8d5a43c23c0c67f07160dd2356c6ad15e11cf62a784c90a6a15945d6472b8faa1e02356c2d50cea1cac5fc86410caa1ab4556472b8e562d041968cf68e57188c31986750d0619fc1be837518061cf416a83390e561f7c38d8aad05ca0824109859517e11cf633f837d06ea300c33a8a6705a60ce439587df0e361cf4172824707011f163e387c4a44f11b42a547698faa1da2912c64705a60b9a911c4491b9d48861358d86a4370df490d90f0a43f19fc90d8afaa43b33ac67d86370c5619fc65b832505e62aec90dcaf106b22d0290cc2d305c9485e6e784611bad48469048cb68da71b4c3e786b4a35f33c42ed8d0085830adc160869d242209046b442c1a4220adc34386370c5619fc160837b06ee0e7c8d783211ad208fc0988c2ea1d343a460a51af8cfe0b041bb837b24220c548d791b788de180a8d7c687056e0e7c2d68a19199a370c8d78a3a943319f487242c1a42245ec15b86870cfe02fc0cd81b7037606cc301919f073e46dc2d6837505da28646dc8dc308c60aec1608ccd19ee134c07591eea42b11bc06051f188c6117c8f851cb81a2472a908c24123061a1c342920d2422064c0868143048e092c6118c1d242707dc10d521192ea02cc05b9211028645b4909921502e6092c60c521584963052909c24b181545b605980b722d9484604e8c9399264844628817118ad48460bb81731921324e6498ce502ea3172906c67f241947a632391e8a41f19fc196832b06e948361bd832706ed47a616991e8a417476c65b819d1975482608c80eb01ce3242903c25b240b02b48c58702a40719f46c8910b1b1948060fa85a504551bfe3df86fea3ff03340648c0aa3fb08e411f8c1ca3f71bdc8fcc7bf0d6d47de33e8c41221630f28fac07b19d547ce33e846108ca47c66ba910b1ae147be02e80ad235a047a8f6c149184547ae0758ceaa3d30b948968338a3cf1f7c39551e5817e0dea8f1c67d23c3021422251df819e033460c51dd8102026a8edc19f034a33928ecc6830c11475e2648ba2a3ab19fc31b862b0366460c190837aa3a735d42d28de28d7f1f3c35f51d18cfa33ac68085a5221633fa86cc61f0d0243643db4097809a025a37ec6fd239f1f3c38151cd88ee46ca8e5c0810086025a8e4c6870d0a04c48e3c12b032547163438685008601140cb51bb88d246ea8e1c46108ca378a355c757015a1aac36751c18d9202b28dfc7bf0ea146f602f80611ae146ee04091b98cfa11128dbc6870cfe18dc3158321073e0dd28dac3a709a60fc28d9c67d0a9546a633e846108ca46966d3910b1b49466e2ed83a70a1e10f2512d10b1bd11a76512919322f61a6434e8d850d32289434e86870cfe01f48cd91a5073e0dd41bb82ed062a066c0dd91a8a34b466c34c8a250d3a464c33f81b306ee0dec18a8c73199a019c67b81a500ba0324138837d055e01f48d280e10182116c38c51af89a636e28d2c085107e176c6de519b8d32289434e8d9c992f021423480c08d3b464c8bd80670d0e1a1433f867d0606460c1bd822f016e02fc0cd81bb005207bc0fb81950892325c34e8d1519e631b469d8d811b5a369c0b9850f04e625aa34ec05d233e466c8d2869d04de09c463151a58552349c63f8d011bea033c0b984672311466e3438685032a19f46358d3719e234446c88d9704f205cc287896a992f06dc05b917b23363312512c067192e07dc8d286990d0e19fc512819b037606dc0d9839f06ea0bb48d746a58d4a02b28d8c7bf0db546be04086a1233e36748d4c2a9199a346467b805d01d6033c08c91a9235b1b6c3df86c88d4b1a943654a25944a325c0fb808100ce030411891ab8c6618ac23585ae8e3302b436682c30d531aa438c51a3a346341c0d68cb6a34706940d48cdea343176c66c519f80f601f46785199809a086a64bcc97233146763e686d6a33319fc1bd83032342010c8cf4c97a3321a1c34180810d420a6403386990d0a18cc31580b3033606ec0db81b3234601f41578c97045e08c4181919d008601d404b8193020e00ac1f985ae992f34ec65f8ce91a1a355c0678467231202040b78171012e012c64b518980ba46228b9c0ad22e61aca8d4cccd1b86017423380aca34f019c8d2c303045d468e033822f06063612374c7af0dd11a76157807d0cfa11842ed8a4104b61c0c34e86c7015a033c672850f1a594686343868301021a8414c867f06ee0dec1818a25073e077404b519f9a8246766ce8245185d466e014867d017e06ec0db8449199232fc65b8cd919be09bc2ed850f14814666343868301021a8414c9198944b1a1c33f80b301a628928ccc0131a93)) (q (ReplayFast.packedGroup 6 0x46c27081caa51b33ac6b58d5d066a1a1c1cd928b8cfe2bfa919d253051248ca92fd22118ce33ac065819b016e19fc8f983351aba09ac92981f9246735841228d32a44333ac03d82bb0196066c05b867f02e607148f986f9066a1ebc6ae86c304ce09b40178092a3e703ac03d928702cd00b60df80cb033602fc05d805b0d0e1a141798cfb23b601ec075802d02de064c0ca925f038a012c1cd86f70df2494c3df87af1b0e1a7c35b86db0d960aac08d80ad23e601bc005840107ca0e841fb8dcca3e702cc05b803324663512016c2f300590aee33f837d05760bb41ba91f305e6497c016c6d7037e045c0de867d005a15042a69220805b02cc05b802d005e026463a522199f6032c0cd805b00de1adc3df86f72516071a8edc0b70cfe07bc0fa92208daf06fc08b81bd0cfa100436b8dc90822374c2ad85408daf33ec07581bf022e06f4065819b017e02cc02d91db02361b5c3e686f32516071c2a6848aa51702cc05b928982e205cc6538a7118e9476e05f80bb0cfa15042ad8dd30996476c6e6525f8cfe0bb41ba82f319f603ac0df8117037a032c0cd80bf0176016c33e816f2512071c37b87bf0d6e1b6c92f811b080215042ad8dd3099610446e691db1b914a260df867f05da0dd408b81bd0cfa48d292fc6870d0a06fc0ca816f0cfe0bb41ba82f319f6045c0de85350196016c0378033047e497c93052878cfa1b943e786f5250b48d40e351f386fa19fc15d82ed06ea032c0df819b00b61a1c3428ceb1ad601ec07583591ad247cc0b7819302ce043c0a386e70dca2c146bc87bf0f9e1b6c37a811b09b6071a8f9cceb016602dc33f89a502e205cc64d8c6714e3012c04c42bb8196045c0cd805b14e2090c675807b247e1b5c36e87cd0f5e1af436591f3015a0aec1248d32857733ac03d837d019602cc15d8d6124720b34633826d250700bc94151f3817e19f431b86330c5647cc8f88d7f1af6180c0dd83251ad6499c90d84391aea442c2da528382e6024a940cd99248e356a93fc6031b5d29c61be81bf0d0e1a140ca927f14e201ec3438685037e065402d819b14e248fc11d823f0db61efc37380eb02de4a040b481670a1e497c69d8dad049a06ec925525fa4a61c5c6ab8d370376497c6a24a71847e08ec5385281837e4a02538ca7119e54a063438685032a08fc11d91b91aa21c5c6d351b9817e02dc8dc527f82de032c08b819b017e02dc02d867d19d601ec075923f0dba1b6c3d787bf0d961b9c0b3816924fe11146ba527f80f6066c31b862b0a1e35ec0dd83251ad6486c1ad8439015949f68dd8d90a4f70ab41518d9ea4f302fc22e84611bd2380493bc5ad0c0549d602d8035082601ba8f8c67d23e149ce2228de2a32f0ad46cc496d817e02dc02d806b0cfa354488584491a9a0e841d584d312da0fa211bc0bf017602dc33e8dcf221611246e680290742134c8cb8236a4e3092469b526f8b5a09246a6526d880e0faa935c59d046149a6233916aa4cf19f456d52659a4e442c69152639a22491c68652619b3e0bcc664525f81d6069403e833505e6059c91f91b10dcd497690d8afaa317002c056918b0d35463e36682590e131e3c3844d3b8cfe34ec8c78d80a4b70c143c05259a4b23422923c1f9248d496619a8d98a4af11246d3525583f20a723abc73b0ead494e040867f050e099a928c04d0512493e0fc821aa49b1b1c056524b9b020cd46cf524981061a8291bd237070931ce0b78173247231ca923c67f01060a14134524586060e6a8d3c1f7234d484e0289212a4870cd40b3524180b60314049806f23f21b0291fc0eb023148f619a8258a45f124c29b8514a45b14dc5ee5229a45e02b28d5c6012355324615e83848e5b1f54396470780b6032c0cf81c502321c068d886f68d5b1c1c64886ad0e023052356c6ad1657092c6794701828633da356c70719221ab431b862b0e02018c02280db00ea050c0a2813d0256340c6728cb7063e2cac1b7873d1a0e11f633e854108fa152a39ec6850e791c0660a87010e0e32440a38cf68e03340c20a8700a43b01a423591db87520fda595cd030d0a19fc1c78ce506ee06dc0dd8cb71a0e15949164a7199d21c5e06a828d05991c0602d870719221ab41768249048633dc6748ceb00a207dc1848303043632dc67d813f04da0a3414291db19ca315c678919f019600bc156806f0d661f3436b87010232001412d47078d5a0bb407d8cf7064e1c1c0998149029a32dc60a8d0300ba00c438b8cfb0356482436b87cd0d66092c67980df059a105403780c518ae0a34914471786060e3c915470799ee1ab467287070342482c1828cfa8e0f1c5c67986870d0a03ec0c98cf70d5a0c9c4f88c93247233a406a808105da29c467d8b2b061232dc35082cd00ba4824678919f04da1b7415681f30f5e1c1a595c6ad19ee0c9c675921d047604dc60a4a718e2e33cc343868501f6064c67b86ad064e27c4649923919d203541768303060a33ac65b82cd00be07c4904826d050e1b74678919f0f5e0aac383c70704b51c5e343868501f6064c67286ad19ee0c9c33a867f0e2e26044d689a106fe47a467d8239060633aa38bcce50d0e1a1407d81930d5a33dc19386230c6a324c0408717097e29c41bf8cfb060a054c02180d1013129c65958a708e2f03ec6498ce5019e1ab467b82ed0276053c65b920b182a) (q (ReplayFast.packedGroup 6 0xdf41b152b386fa0b32958c67d0cfe2c4c586850f09a63362957c02d24924ab635691af1a114aae2ed843ca54f00b49248cf10336016c95352a9805a49246888cf10336016c343868518d606540b992a51b2e4a9e0dc8cc5247e47cc1ac81c4a54b19f428789d8a547066c0d881b5198a365c269850f0a79465e1569196a4d71b243df8751074200a402d840724d60faa950c2ed045d4a7e94e83e3005a49240cd846508c6470c6848d990d3238048dd8dd7036a06e464583351a5e33840b991f2a53b1814664527fa3e237540d98d2ca4af45646e151a9a2b23332664c02d033602fc02d824b19e646a46cf81b703761a746648dad0c0649dc075859d1b4a103423184d30236440c1f751a9805a092c05f80b70cfa495c8d48daf24ee369422e84451b4d495e0169249049636046798335017e19f433f92571b4a442c6d392771b5e10ee2ed8b2480130ab419a8007001205b421d825ea4af00b4924919f04963604156819b00b602b436487bf0ea202fc05b867d081a49fc1f583a1074e495a93fc0bf0b3a167c93f5297805208ba948c4d3161949968f18de285ef118433e926508ce4a42178c2f705e2436226ac0eb0a1e175c2e8816d0a7a0ccc26a84cf21b14a4623281b514494a368858df498c7143c5e942378336318c05686c90f7e1d4433e8dcf046e442c1768dcd09a647ba911c02d2492361c8cf80bf016e016c33e803303e6002c12d83a10bb6488a8e1d1c31bda11746fc526d9baa06e4668522b8d8a02b2910d1bb1b9d284e1bf8335142545ae93d82a71b0d00b612192210c0a00b26efc0cd0c0a3452631c67d08be118c6e78225a2163732016c02d036e089417ac2f505660ad46b542f59afe0ac46eb4225a52e00b40d881b7251a02dc33f82f51afe34bc6eb8e01044a366413581f90476356a112cd0900f6066c02d916b015a1b1c3e787030dca02fc05980b70cfa0cd40fa825904da45bc112816a85eb4a5c01681b7251a19f417a8d7b1baa341c6318d97066a377c2308465144b28946fa4ddf98c6365c0fa8d0700f6066c05f80b700b619f405686c70d921f3c3df87030ea2097c2ed8df5221611246f483a1075616949368dde98c702dc33f826b03f208ec6ab42f5a52e00b40d881b70336016c343867d08ce318c1cd82f5245601ec05686c90f7e1d44948929f1a1e35ac6ba929d1ac14a7e11f823b1a754a761bf92838a1e2cca8e8c50f1b4d0bd663182f52455318e2339297033602fc05b805b0cfa318c3568ceb24c6467c67891af015a176c88584490d92474467f83a107561efc67e875124d9498e923823b19d1318e01681b105ea318c687823b24c5318e23392970336016c03d80ad0d921efc3a882f525221b2c3d7878d0d8a1f3435e802d036202dc33f929d253e318c2878d9104ce494c136928318fd318e01681b1033602fc05d86330c5614ec2a78c631b1a365420e85b107f9318e34386850cfa494c923819513b205cc11d8c62a53f1a1c342867d1aea35742879253032a319c0b989d8a53b119c94b819b00b601ec05686c90f7e1d4417a92910d961ebc3c686c70f9e1d6401681b70cfa18cc31586750cfe0f8c2dc929d17fa35ac6ba850f074e10f4589853d179e15ac2e8833309a2133486c529d88ce066c02d807b015a1b143e686bd016e19fc2d2929b04ce494c923826d04764a0c631529b8cfa36442878bcea52302fc05b805b0cfa19fc216844900520e841d5826b1b163574948920285eb119c94b819b00b601ec05686cb0f5e1cdc01681b7017e02dc33e844505e94a462d2926c85eb066c33e82f52522373a17ac67d0cea19fc19a8b1306d22c94287850d0bb2174c6ba8c0505df0bd417790d8a52b19f433f92951a394a662ed8b10a52f00b40d881b7251a19f433f80cb019a03146728d1d1a5a34bc68a8c5d24a646ec68892959a4e499e19a85db0a1e2c42016c02d24cd4a4e066860519914a46287928f8bb62f4a946c02d0372499e1218cc2a4cb19f4230846524c9497e19a8abea467176c6c351f5858e45ea8f8c1b5037634723dcc7d50f72187a016c243005947561368258812f1efc36d923e805b00b408b80bf016e19f431b862b0cfe33ac68791d5036a0c946b58d7b012e47ac2878d75221611246b8802909a609ac6ae8335161947ae33e867f24ce0d645894097805a343c0da8d7b23e2045c8ea8d6b19d601ec0cd80bf016e016c33e867f012e35741358267005209b42248d750a1e0aec1638d61019a0a9c38c42bb8cfa2cca04bc02d1a1e045c8ea8d6b19d619fc19a8aff022e00b468791d51ad60ab40da8d7b23e2074404b8d61072a35a204bcceb00f6066c05980b700b6033438c826d04e209bc63380971a6500b6016824324660aec17687811ad10aee91982bb005a090c0dd8d7b23e247ac8fa8ceb0196066c02d923f0e0e1b740b987af18ce1b2c92980ad1aba0abc3028d7ea467090c910c24b1ac1326e1d484b907b100b6121802c8e6b0b1c1cd402d805a06fc08b81bd0576066c02d8ceb1ad603ac91f92210e0e1b6c633816f02e21efc64d873522da48cc6ae82ad1af30cd41b1402d837e045c0de82bb0196066c02d802d19d635ac03d80eb1ad24884633925f02de05c464d916d04da48cc6ae82ad066a4a3491c8d33028e00cc0f98d7904b21c1438187bf0f9e1adc36d86f500de) (ReplayFast.packedGroup 6 0x467c0cd80bf00b619f405686c70f9e1b9438180ab221649dc35b8c0702ce0014075825f23423382603c36500021adc36287cd0de606ec0cd867d066a4a1468e46b78d921efc36d86c50f9a1bcc0dd802d2492361c9538d108157335c6c68dcd01d6490a000c001253a02ac17bc2f71a5d02ae016924901da25b4055815f02c205bc664919f017e02ec02d817102e6301c23091e3195e31fc6f1923922da3544136803303e6096438287bf0d3e1adc005806f074210041fb4c07885e329a538c7bf0d3d25b690184611b3100061b281bb005a49244b680010bbb465c95d400186ca06ec4b6816102de03b4664802d2492467c0cd80b3016e016c33e80ad0d8a1b1c36487cd0f9e1efc35986f30e061b6c6518c7b221600046978d270bb60974048826d013a3172000c15f02c205bc0dc81bb01da33240169249233e066c02d867d0cea05c40b98c8d14e248fc24982ed0a8215340e585dd0002174c2ec85db1b9e30141784001805a49248cf805b04be486c00086d700dd17761768675180e375c653921b0bba17541784c8d991a314c91c91d498f705bc691817102e632ac63d923922da46e46a64ca3805a49248cf819b00b602b436487bf0db61b143e686f301da33246c39203255248e4938496d82de03b4664802d017e180c93b8d2302e631ec91c926e86cb03b4664802d2492467c0cd805b0cfe08dc6668365037a328c34c82af015a1b1436487cd0f7e1bcc36d896d1966337c65a8d2c996725b4016924901da08dc1b281bd19461a641578cc9199a467c0cd867d0a1e32cc8858d2723123362659c0ed005a49248cf819b1a46462466b496d805a49248cf8cc901da33340cd805b046e0d940de8ca30d320abc05686c70f9e1c0c33e816f02c225b46598de892db05840b7802d2492467c66480ed199a066c02d823706ca06f46518699055e02b436487bf0ea21b1c3e787030cfa143c669910b1a4e33640b88173195e31fc91c916d04da25b2669c50f017e4992651ccc9005a06f48ac80ed017e49dc6dc4365805a33240768ccd249208dc8cf819b00b606dc36e8335055a02b465186c70f9e1b943818167000a0964136802d2492467c0cd805b015a1b2c3d78737199202cc9598364999b19f430292691bd249e49464ca382de00b492480ed046e06dc36e82ad066a467c0cd805b0cfa02b436386cb0f9e1ebc3818737253a328c6f48e01196734b4885817102e637d46598c870bb645b4136825c99471b7415683350cfa143c65383651946348c885929499471a1433f817103822c642b2813b025e328a653c67d22d11b7633e8dcd1baa442c2878dce846f480c2878d9681db00b4924919f0336016c94e929f01da342467892b5055e02b20aec5db1b9d03b633e823702ba19fc589823702ba466c076819b194e1b740dd91f123e6334236ec23723364a7c94e802d2492467c0cd805b037a1a6466680ad055e1b740758cc4999b329c11b8cd2994f08dc8cd929f253a057c65381bb0dba333211bd19b01da4a7401692490cfa06fc0d9927f1b0e375c11b8cd109a6373c2ed850f174505760ae919b01da4a7c94e802d2492467c0cd805b24d646a405692bd0cfa06f495c8698a353466c0768cc9005a49248cf819b0d8e1f3c372816901d646a4668526b82ba466c076929f253a00b4924919f0336016c0b2926b015a1b7495ec1bb2577361c1578dd68dbb00b4924819b017e02dc02d867d037a1a641578cc51b2e134c2878a711b221b7422487af07420eac3a983e9080e362a935c0ed033619f436287cd0de6334c94291f099a71b243df86db0d8a1f34379919b199200b40cd805b0cfe06f48ac8d1919a632d60e28cb5247d334e8cd929f005a02fc05d80b70cfa337c2878cd9089249ac1d58cd2a33703b494f929d005a49248cf819b00b6045c0db926d1b0e375c15780ad0d8e1f3c3ac82372336373a11bc02d2492467c94f819b00b603b494e8dd71b0e0abc05680bf017602dc33e844924d60eac6e4415d81da4a740169249233e016c33e816102ba4aec0df81b1036649fc6688d871bae134c1578ba30bb608da95dcca703764a746538699036e00b4924867d199a4ae615792b7998a365c911c4d3174d333665381b7199200b48ac929f2492467c0cd805b015a1b243df86db199a29c42698dc2994f05bc076929f253a33240169249233e066c02d8d871bae3474157817102e602b46538c750d8e48e48b687cf1a8a09b434d8703244525b60169249233e096412e81f31ab6355c2ed896ca56b4a7c94e802d017e02ec05b867d255e112493583ab19f93276688817119394a8e2e985d905e147566628c53197e45b48dcc1f323a929c602d811a86c702fc05980b70cfa111404c8c7f0a1e321a076c02d2492467c94f819b00b64a748cb80ad0d961ebc3c686c90f7e1b6c36387cf0eb21b9436287cd0de619f433a867f23724abc1b18d9917fe36441d392a31a224aa453892a71b2e143c21e8b1302d214f42eb85d1066603b426890d894e300b492480b3016e05bc0b88a7119390d8e94e91b9255e00b4924919f253e066c02d9197015a1b1c3e78703066a4ad412c826d06c54ad694e802d07c602ec0f786330c5616bc1184363a53a46e49578335005a49248cf929f0336016c8cb80ad0d961ebc39b83e3199202cc05d86330c5616bc11a82cd05da)))) (q (q (ReplayFast.packedGroup 6 0x3040718a128d9b2c1c2878df9194636441579269035201ec02d86cd015a032c0668d271b4e0e3c6e78335199311ac6f1867f2356167c59046cd960e143c6518d910d9a1e3c3d88df9055e49a42358de31bf2167c2ff4cb59bf218cc315867f1969328e2878ca2996b16e48e98b2084b3000433f8d7504b2373c65a837684b335d40fa82af180a06a403d8675066a096412f83690bd617641774ca38cfe020c6514cb5847e36f41c58da699471a841358d7503f208ec6a84b07960e18141258dac991b0e2c6e14c7b862a48fc6534b23819a03146364b1585960e2c6ff4b09871e369a583c50f08de478c302824b1b4d0fde33f808304d6006c1fb4a139b4e36441ab86870d0619fc07080d71a4e0e6c63f829d12db09c450943f78d0e1a0c33f808304ce09ac06081f907ed1b5e00e80c08d4f09bc16043f781ae0a82055c67f010609ac014867d08ea1122016c46f0c6618ac04186a1001316d4301400180020334062800919e6315c8dd8605255d002600080cd005a02fc33e867f001206cc0da80ab23c61a9c37283f70dae37546fa8e01066a4a6236bc6a70cfa19fc58983f7017e00b400080cd01561b9435391e3001206cc0d8867d066a33446eb8dcf0bb61b5c8eb8dd28daf00240d980bf01560fdc19a86d71b990fde05f802d01561a9c00481b50362492405d867d1b1a33146cb8ba70992365420e8b6107ee0ea42098d8a8dcb49dc3028da48d4f000406280bf0156478c00481b5036606c401692490cfe1b7411b86a7066a1b946fa896d1be21324586496d8156002405f91e30dca1b5c6f146e5815600240da802d0002033406280ed180e492411b81b30dba0cd40d886370c5619fc28785db1bd21b946fd8b0903aa075c57d8b152436138c18f832b16451b9605f86d7816610741b2c563091502ae00481b5036606c400080c5005a492433e867f06ca02ac35b8a6702b91b3e70084d319c1057633e8dd519a2375c63a84d3237605745d146b78cfa4ada055c009036a06c40d98001018a0334016924909aa1a9c35b83350dae1b3c28780ab1b591b5e36b91bb190d1b5e33f92908d9f4ac46fa40ab805a492400080c5001206d426a81b30d6e0cd40d886a701d60d94052919f074e143c7008c870bb602ac6ab923903a21c5a35bcdd518ea143c91046a7994e46ec62944d59b2e31ac287927c86cb00240da81b103660004066802d249219f433f929306ca18149258dad09a62c1a1b2c001019a00240da80c501db18146368dad23764742004c001019a032c0168d150012456468c40098002032c0628c5d2376349c01692491a22002469785db0cfa19fc68e80ed066a10cc58840ed8002032c0628c5d2376349c01692491a22002469785db019a3454052919f1a3a4a5419a8d2d037232ec07580ab1a1a07dc14691988157016c01981f30d4e097a004c0010196377a000c02d017e19f4076800119fe442c93b92ae800303b4664802d2492467c0cd80bf00b6000405581b1036606d46468ccd015a1b1c36587cf0f5e1b9438187590f1a1adc93b867d0d6e442c26a8365001203ac0b68335251e373a1b2cce106ca375a26ac67d0cea2ffc6c39203198a365c6cc84d517a51ade66b8d8d1b9a0d96075833502d902ae00080ed005a49248cf819b017e016c33e867f06ca06ec0dc8c8d253a1b3c055910b0d6e1b5c37287cf0d8e31ec05646d782d205ac075833519a11ade05f802d01da06ec6469249233e066c02d896d0d6e02b2367d29d06ca06ec00080bf0cfa19fc0b78ca30d9e1b5c8858c7b94ce485a36bd1e323851b3e0b78ca3253a02fc01680ed06ca06ec64681b900023324924919f033602cc02d867d015a1b1436387cd0f9e1acc37287030eb21b3c63d910b001203ac0b683351a3a373c36b92ab000601ba004ccd119b200249554c7b9b9a0cd463d4ca3a53a02fc01680ed06ca06ec646924912da328a1b2c02d24920d9494e80bf01da323434c82af199245646c24365a53a00b466480ed199a0004924919f0336016c056836522b21a646698cb50cfa442c0169249233e066c02d80ad0d8e1f3c3ac86c50f9a1acc0008d23255636f2691c0bf0176016c1d0800307ee10040374cd381da36e265ac02d249236121b2c6cb0f5e1e3436387cf0eb21b948cf819b017e02cc33e81bd06ca05ac0b480070a760cd46e68dd722164aac6e7453b8d961ebc3c68d8d1a22365c29d854d0a9e3654659c41d09150d960cd80b3016e05bc1b28caf25123472657c67d0cfe299e19a8b128d9f34bc6eb916f066a09b40b6800504b10d9633e8d11193a365c29d81c114ce2cca17bc6cf015900060768cc9005a49248cf819b017e02ec05b805b0cfa00040d881b3036a1b746468237199a02b436587af0e6e0bdc1b2910b180e329c19a8675195637d4602850d21e24a8c1b44cab866a19fc21d4ca799be143c66c4c079c02143c6534365a49208dc19a867d1bd2143c6f1836908920bb494b42f7805a02fc0768001036a02dc33e92771bd2143c939400181da00b40cd80bf0cfa0d940dd81b9000232346038cab0156442c93b9217066a32bc8f982f6995f33842308cd8815706e40dd80ed005a49248cf819b1a464a1c0554caba492363493b896c991b323415682af1b9a49dc6eb4c8da492361c6c69277232d301e0008365037206ec076802d2492) (ReplayFast.packedGroup 6 0x45b212cc46f2306348a0afc06d044a032c68c406d844a03340af86a104b201ec0af8225014e1a841fb8b150a1a000463d8067115214f406285d31b9e46b43ad87bf0ea2032c6eb815d074e375468e805b00da0fa409a84c71ba531ee58a82431ad52f2e6b5850d0cfa18cc31585b91b9a16945e54b15962a1a823c6c13306491a8611280cd0f1a2c8c6c080810d4245b23c6c00102be089406280cb18f634ec03392491a2246843c686b71b2e19f409a8ba7098e365269dc225018a090c878489f8cfa18cc31583e31bfd0fde11280cd0186057c000867d0cfe11bc30283f71646367c0408335113e0302587d1950e9d28fe1bf8af8944b09c450a42bba3d60aea383c37f05751b9633e8a2487ef0fdc6c04225849608940af80010cfa36e43728daf147e3694383846b07ee4a3c6c04a3f8d3a35846d786870cfa18cc31586830cfe0f8c2d285b917962c3c11d8d3b049a176c1298da7147e46ec14e46e59b7208942378d9d0dca45b61218d609b3b000423786030cfe0dec319862b07c616d41818d9c9b7308948ec822508de057c000867d0cfe0fdc9258b1297ff0cd41798ab48e0f19f48d244d182de026212cccaf1b3d08960af80010cfa0894033825908b6466a12cc225000209640d38db9071e28646394259844a492403382b702be000434386850cfa19fc12c8bff071e0ddc1bd837d05da0c5426886e50d321c1c07185d30182020449181950bb61ff4693817318fd1c1e0008d11198a038c07580c10e0e02040b98c6a89a301ec02d84cd09a20abc05686c90f7e1b6c23591d097ff0964112924900ce057c0008a678f1a4682454c50d01c6174c8dc478d899a32bc29ec46b1b991346237846b1bd913362358d8c84b3057c000867d099a1e3430286990a7a13442a582588f1b13340af846f0d3214f4268846d04b114f62668225000219fc1bd83152492057c03d805b198a174c1578cd9015a46b48b686c689a319f491144cd844a49240af807b0002016c26886050bba02b436387cf0eb214f48eb807b00b6089492486050bba1332268c225249201ec02d84d108de177405686c70f9e1d642378225249211b48ea44d1844a49240af807b0002016c23785dd015a1b1c3e7875909a214f66c3850d0ba646b46e744d180f6016c266c0ad02be19f433f8a670d961ebc3c682252492057c000867d0cea19fc4548bff0a7a174c5898bd309a213346c883330bae174486c51d78d8e1f3c3ac82252492000433e854b23ab057c03d8e011b2e17648d68df4a3a348fc66b51ad874e4aaa6a6c67d174d350633e867f162531ce0d381a91ba92c560af8cae844b00041128b150c0a1a6493484610ba6470c8e68df4962b31cc112867f00020ddc0af867d12562c52639c225071e31cc2368d4c9a33000433f837707160e3c68c4c7388de089434c867f00020ddc1c58d690002089433f837707160df41c7807b00b60acc05686c504761f3468c8d410de631cc0e24d4d83520674696422582be000433e8d4d01c646b422d8605242e247411251ad9a9a000433e91ad244e37528d6cd4d01c6057c000867d035246b4302850d123a3734034910b2373373c060867d010648cc491491d8a1a35ac33e86330c560f8c2d285b9123a247c06051ad9a9a35ac03d805b08d211ac2378dcf1b9a0bd428683a70b4a02b436487bf0ea210341f54d4d82be000433e8d4d01c6249c49580c0a353038c8b451a18cfa466e495919981c603028b7c17325493536237916f08d635328b7c15f0cfa18cc31583e30b7245bc6bf859f179d45be0af867d1be2057c33e867f14ce22a28b6c7cf0eb145a604180c0a2b30b240604d4d82be19f433f8d7116260cd46c6924704763532878cd5d24a6319a6ffc5b91be316945e74ddf98ea494c6c34cd3815a46b408d415f82be19f40008cd30a95375e33e90e51a3936e633f819d241634746c5c31506f5355e33e8449810a1122691cdff0181334e236815e999b0bcc651c5db1575323603380c098f719f48728d1124a63172004c6330c560022583c54b08ee11ec6f648a99b32020c3508d7f04764a02016c8a9005a3632454c3e308ba00b46c846d7854e0ac46b0425f88f6152a0afc5d902bd096612f86d682bf2c1c12c8e01000218cc315867f1bea057c06180cb019a03146968dad190e0e3c0408dd524a6365c2ed8335115203042358de90b5e30162cf8b1e961335ec70086330c5619fc6f485b90d9b169458f415f960e09646fa815f1baa1b3436bcd7b24ae1a72366c25904bf1b34000867f191a0dda0afcb0704b238040af92491956365a0afcb0704b23804230807b034e016c15a80ad0d8e1f3c3818d7b02be365c2ed833503ea097a0afc2591af62c1c700846100f6069c02d82b5015a057c366c23f1b59057e04186c70f9e1a6c36287cd0d7a096403d805b0cfe494c133826b190e09b40f7802f012610cc0af800a888b021423484448ba7021433e85d284b309642ecc46923c5174e23480e30dae1122286c6991bad0bbe2878d750cfe0cd459285d90ba6301428681a90cea1b2c3d7873705de0da22ffc78f0f6217fa12ccb070a1e37e42869269035201ec000805b0cfe328c6c882af0d9a284c6e7837b05da2c2405686c70d921b2c3e787bf0f5e1c0c36d873718f60962584c0cb019a2c246934a139b2219fc19a88b51162)) (q (ReplayFast.packedGroup 6 0xe4005869b0f9e1b1c3a780ad236a031c93f453d8c5635ac05f80090a1a37342d28001186618cc2dc86870d0a19fc5e58b1f0a1e05846ea89e91b6606d48c0447d9ad602fc004850d1b9a169431586330b721a1c342867d022e06c49368d1d0a1e2f2c2ed8d871bbe494c0b9819513a510ee3158225017e002431985b90c6e10ec6ba8df923a61b3405f80091bf2474c31586330b721a1c342867d036232d45e7833502c236444f69253032910ee11280bf001218ac31985b9237a01ec05b86870d0a18dc33f847d064a1b3c0da88a90a7a0934923925304ce09ac0ca826d03de1a844c98d711986343c8788d33074e03ac0b98039018e002c21d809293270bcc11e8cbe8d431a844c9859f1ae1264e2d086a18cfa19fc55c8ad902c2264a29ec62b0c6616e433f853d0d4235c46ae83350bb63012454c62b0c6616e434386850cfa19fc6bf8ce11bda0bcc2d18ab915b249640b09253032a264a367c6370c5611f41928225017e00240de86cf160e075415d447d8c56089405f80090d0e18dc0d881b908fa04dc18e83991b3a0aea366c32516291a8617986cd066a331229ec67f0a7a19ae19a8ca28a770004613833511510bbe29d8d96844b000433f8225010609ac00d82ef182a036c060866b07c6341a335c2ef0c0a34246758d0119f618dc319862b0b7233fc2d2866b064a32dc17986a08cd70bbc0008c15026e33da177c67f044a020c135801b15d60894126866b1bbe491c6a280391ad6017c30292170a1a373c03d82f50cfe020c13581ef1b9a0e9c2d282ef19a203ac0d2800b0d361f3c363874f015a46d40638c7a85df00041778c328cd719fc112808304d6006c3358aeb81c611ac06042ef844a020c33f82ef04d519ae33f8225010609ac00d8b090cd5227e24990dc8d4319f456c843715d519ae31b862b113e0c9430286330b7219ac6ba8cd91bf2474c350466b8cfe0894041826b0036181463f80db0c5618cc2dc8635113e18dc19280130d0a188c33e86750d9e2c1c03a90e7085212f46a0866b06662f4c5e78ba717aa2e24328856b0bd2190424790d88d9f18ac31985b90cfa1b3c6bf8d711af6143c2cf8ad88d9f19f46668ad915a616843678dec999b143c70085a115dd31fe584847c913f19fc112808304d6006c44f8b0981c629c623680c0913f181433f8225010609ac177847d8c5618cc2dc80010cfa308c6268c3d21d237c221dca710d810bbe012801b0c6e18ac09b831d024d0896319862b0cfe0bbc11292ad034e31cc6e78d6b1b0e14348e685db0b7237345e585a502c62c7a112c47d19f610ec112447d98e610ee8e68d3a85df000433e82ef0c0a4ab444f843b08fa30cc6e7850d01b6176c6d981491612152c36ec00118660f8c034867d0dba107c03a80450086471464989d4961311dc584447d8c6e18ac192867f066a11f46ba8cd905e62afa23ec33507c618dc31583250cfa19fc23e8c7f199a2c4459185db05e635fa666c3e308fa19f42a58b0698ff11dc5ffccaf160f143c65382f31af511f619a867d0cfe2ad455d850f0bb62c1c700443b913e1814956862b000218cc33f85b9087630cc6e78d6b1b9a143403180db0b4a176c5e58b1f0a1e05846ea89e9238a11f403a443b8c56181431985b9113e4ab431b82ef064a19fc19a843b1aea33646fc91d305e62ae221dc89f0c0a4ab421d891d88da46ca366c67f05e6335c6708b230d9922a6000867f184630446668c4c913f181495686370c560bbc192867d1b0e357466282f30a7a0f8c8ad82368dcb010c03a42378cfa08dc56d453d8c6618ac6c685b911522bba266c6370c560c94000867d0cfe308c6088c3321d22ffa177c4cd0c0a4ab46ff8131099a1814956916b123a47341f18dff0a7a19f41778dcf1a3a1b7428685db083e472444f89d502e631d2177d1cd07c64ab48cf8db9195635d469386e500be49a465782ef083e02b444f80c718fd36e68e683e3180e32ba48ecdff026218ac31985b91bfe036c34386850cfe36e46e78d6b1b9a143448e85a50bb62c7c0b091c713d136e619a8cb50cfa152c21dc3350cfe10ec6dc8e00a2db04dc6de516b8c0a13342368b0988d62c246e7833519692c268b58dd51c020cd42ed8b08a2d7143c6578bcb0bb614326ffc0010cfa18cc315867f184630cc6208c4d066a176c58890e9239a16e43668c3c9baf04dc6e14db9866a143c6a044cd8002309c09884cc8a7718cc3158d8d0b7222a494d44cd9b2218146cc84611aba017c0008c2701b633c429e919f0d0e1a1468884cd0a7602b40638c6b0102010c6d7d1c70131227e02180db00ca01d229dc67d0a9636642308001184e036c6ae8d970a1e227c29d44cd8c6618ac266846d08d622a46cb85b9253514f629e82ad055635aa29ec53d1b0d36966de8d9d8a1e370a69dc47b0011346602d8d190159348e22d845d24ee373268cc05b0d921efc36d92a1023131ee6eb8dd496570dfc0e24b2396463382036cda71b02176c6d74001800201b459545d3a4f645ac6c0400198f61814924806d0d5a000468485d3235d341e2358cfe98f700042e9860500da1ab46848ceb24c646ba591c5db19892c563508cd8915336642d28d5c8d430bcc577453d856235721fbc74d0d6508960d78d0682bf36449238d5080db000411280c301960334036815f1646345404082590d3a) (q (ReplayFast.packedGroup 6 0x45d2036c23700121b5c34386370c560e6c268806d1aea369c693805f06fe033c3838df503720c944548cd880db134405b868700120e6c11b867f08fa14d40dc806d04ce1c0c14482f11a1e345411c8d0c85e309b431b862b064a0aec28886d7034e01ec33a866b06fe033c90f8439103e175c2e8891d17fa330c1788ac2923b017c38c481f9afe08e46ad466b8c6e18ac19282bb0a22358460092611586437490d406d8c6e18ac192868707361b5c33f806d103e343c6888d2f19760bcc335481f8576069c03d837f019e487c21c8b2300ba02b436587af0e6e207c2ed8d5d11530bcc561481f834e35fc6cc82f31af101b633f806d2496497223ec68700120e6c000847d132630aa268c68700120e6c11b86d70cfa13446ba8da71a4e017c1bf80cf0e0e489c6fa47079a4e069c03d867d0cfe49a40568b3315fe1b140b087cd0de6071229dc33525151346004881f123a11f20e4c54d01a2010c26881c888fb1a1c004839b046e11f4454896d0e0e14ec6bd496d8d0e0e6c31b862b131e34b2383c0d100861a1c1cd87070d0e0e6c29d837f00c625b4319862b0b7237a42d28b3c8e0f380428787069153000433e8c1921d20dfc599447d8d0e0e6c342819508fa22a43438685032a11f4696850f254a08940a18c9291530dfc29d84cd190d11f60008c1908fa312240fc6870736000433e8c2b0a76489c6d6470381061a1c341867f2322099a29dc6370c56263a266c173135d10ee55d8c40846f002411b80830cfe09ac0fc801b002618cc315843b016602fc30184cd13a614ea266c02900360004319862b185643842da443b8d061a1c041867f04ce09ac0fc82a10036133421d853b800247f461144cd800230ac21dc0d1242908de00482371aea09046d34237846e02fc30180090c6e18cc315867f0a7606c40da83250e060cd426685b50296107c89181d503ae0aec2878b071bf62af48628ab285eb002457c843b05e914ee11b80bf0c0602cc05d80090d0e18dc319862b073614ec0dc8325103e1c0c19a88a90086274e2da896d883e01d2454c0010cfe308c6158c1918220dfc1798ab0903f1a1c004839b046e14ec0dc86850d0619fc14e81950e060cd440f82411a1e25b4633481f8c6e18ac192867f1ac2345493089d318d91c0e6c082411ab914ee3438009073614ec4548d7b0a1e1c0a11bc009000208dc620881f157705246de481f9b220cd46d386870736349c1bf928a846f002455d8b15103e08dc57dc67d21ca143c512c1491b85285e21b8afa942b1a1c0a48396903f19f48728009000213348748133044910ee19a80090dae069c03d86870cfa1a0c33f829d144a10ec13880c9142a207c50b850f087235ec05681f5231d2896000867d0cfe43a45128c0a85eb19f4872800118560bd46d64b158cfa439457ccd970a1e08940008149184d2aee00486870cfa19fc1cd8abb1aba35846878ad9866a0dfc57d843715f12aee237867d0a9622a204dc29901352ae60d3807b0cfa36046358d1102e603241bf81c9135a26a437c8439245128fe36580ac9153017c343800907361b5c0d3807b0cfe14ec36788a9066a264c381850f1a5a0dfc0678afb087202b436587af0e6e35e46eb8b068e071a1c1cd86370c561c0a4c9c6370c5636b44c7c50f0e07089438182ba9153021c343839b1b02344426a87068e0704dc19246cf8d0e1a14341867f053a065436783350e0622a42878d2d12da321a454c67d0cfe2be450a837f04e23172381c67d0cfe34546368dad02e6143c4ce46cf8cfa36046358d111b2e05cc1bf850f135114ee000867d0cfe309c6158c1921d20cd451f443b990e0bd628782378292089634386370c560c741cb82ba801319fc11280b70012340430292ad24a609ac62b801302bf000460a844d21ce33f2004c225016e0004319862b0cfe00240af8c330c0a08dc6c3826b005222a211bc15f0c0a485c28682f5044a35ac8ed8dcf000230cc004819b016602ec2ed843b046e47c420f86e500be0004619807b18ea031c05686c70f9e1c0c03a825b008e09cc6a2443b816606c40dc86dc846f06f40008c33029236ca0afc6370c5608dc6ba853b064a3364179843b02bd14ee11b800122da310211bc6050012089405b86870d0a18dc319862b0cfe1b3c1928237036a14ec929826b032a00a445480010cfa308c6088c1918160bcc0b98995086e263a29dc225046e06d431b862b0d9e0c943028009016602ec29d841f0dca264a55ac5db24b9264e31b862b064a14ec34386850cfe06544c98335156a176c90d89a115f6300c6494ab58cfe35fc6978c8b19c20bcc4e9c173130d264e6ae8c6b198a34441798173133108de31b862b0d9e0c94302800907c6089405b86330cfe08dc13580290d9a22a62d890e28d9b000433e8c23182243a41798ada846f08dc19a8bff0d9908de6ae8cc505e608da367c60500120f8c11280b70cfe06c40dc853d083e47243678013008609ac35046cf816602ec03a46a18d420cd4657867f0a1e301c6968c870bb605cc4d046cd8cfa19fc55d8ab50bb6301a350cc6b1a2245bc6cb453d80021a1c34290e9189230646578c2724a6065423ed16f1815057e11e815e887719fc92f400980f608940cd80bf237a00248e182f50876373c6b5850d1b9a476c1d385a508fa3344075853d0bb6361c6ef92471a8a) (ReplayFast.packedGroup 6 0x1a1c342809702be010c0a181930131057e33f800907160ddc05982cd0d5a06ec1c782b706ae1a1c342867d0cea1a0c0ca829f008e483c0a1923b192619044d689d505de0d8a04bc2ed005a002433f838b06ee06ec1c78001184643a404b80010e2e08f460e40978002306435686870d0a19f40ca8c0b02e62752016c2bb001219fc1c58377037602dc1c7925b241600b403f81c9248e494c8bd809704da004c26881432412324c36d87bf0dce13540af8c5689ab01fc075843702d113460008c15183243a460e8c0b01d600e40b980c7012605a435e847d8f9a1b8a0e4c67f00120e2c1bb838f039206ec23e84cd8bb6181450f447d8d0e1a1433e8cf11a22365c287814f028615946ca8193193a153c4e841c98002072215dc0090cfe0e2c1bb81bb24b619f465b8ca708fa0aec5e9447d8012496c33f838b06ee06ec65b8ca717f60e3c65d82b706ae1a1c342867d0cea494c0ca8c5302e626a4177c44f21bd0aee3028b2284cf01e406482790072024a11bc0e70231089621481548393309c30285db189902b601383de8137009c008842507b9025e33f826a80db0004617402d80ba017c6614009801249240168d01255a10ec67f845d074e025c0369249233e33ec67281a1087633fc0308cf1055a33cc06780ad0d921efc36d87510d8a1f34379837f0002305403386370c5607240fb809b045e08c418f859d039604e41f583f109c2340a0e4ccf3048e33a204dc43b19fe01840008c1500ce07dc1178143026e0bb49084097805a00249248605255900b604b8db3012e08940164097805a026c04b8149026218dc315831f057628646d24097805a026c04b8a14813700b41338008812f00b400486370c56181404b82670262052418f8dc7013608dc6de409b801200b492482670d0e026c34181c9053e010c06f808103ba02620e4c0df03920b32133d2490cfa4394133409b8292026a0e4c39501be019c31b862b02620c7c0ea822f046a00848d58c8c82bb06c406040a180520f7a04dc0670c6e18ac8aa8131063d025e004802d0002492461381491b0900b60049249233e025c0168dcf23b2367c68e80cf033a000461992490ba610ec6918dcd00c20e9c05686c90f7e1d4423786030b3a0fac202915d1b9100b6343809707360024924802d1b4e349c6c8837f0a7500b600480970d0e0e6c050802d03920cd4177815d0102028419a82ef01ba492434386230c661a0c873859301360bd60fb822085e3048c07c415da4921b3c033815c83930374343839b2492174c0338d811b3234441bf81c9083e1b9468886870d0a06542668c6a839349246c08d1106fe0bc46cb80cf08c2069c8cf867d1b1a018405686c50f9a1bcc17a80810392150217acd811a2201841bf82f11b2e1a1c342867d032a48d455c42f18cfa4a0a076c0b3016a152a016c009012e1a1c1cd80a1034e49242e9919f00ce10ec23780dd0c061674076802d066a0574177c67d0cfe011402191c51926267421b89a082bb037433e82ee805b3604688802d1b1a033c03083a7015a1b243df875107d6091c20082f11a6d03b623780dd0d0e0e6c92480670cfe1b3c0438081018206f409282bb0a1e13540768d2d066a0dfc50b40a1a492000433e867f184e30ac56c8c18812f002492480670002188c319862b0d06181404b8c331b9e361c28685db02ba37342d782310b3e004c0fb90e71a8a16546e4858d17d1025e30280092492019c00086230c6618ac341867f012e31046c88df9066a05746f185af0462167c00981f721ce35442ca8ddb0b1a2c6a04bc605012e0024033867d0c6618ac05080db02ba16bc118801305df0bd403a425d8b3e132c5d985c91775057606d841f00ea005487040a1a49200046268cab184d025e0049249233e000433e8c73012e30cc6e78d871a3a375406d845f0a1e181428685dd0bb6248436e8dcd235a1d643e786c7015a031c0ae81391ba6131c6a640978012492400080971882364419a86051bf2332450982ef1b79025e63980092492467c30291970a7a036c23e82cd04da17442eb8511014213447008d970bb60cd411b825d05da0c24382809719bd134692484d10baf370c2878caf1b09174622f84611c011446924919718e6467c33f84d11c02365c2ed8335114e481412e44d18a1e0aec18481bd195e492403386b714cd11f692480670d0e1a14319862b073211f40ca86a107c616bc193823488fb036c03386330c56010c03a8327083e16bc11a443b88f249da036ccf70002052460a400980da0024679824119d508960008149186501b60368009044a35aa1b3c06305e10bd6241854085e3011c03a42ef826e06f2112c2411b3d01b633e806d21ca089211bc67f066a2ad2112c06d044a000421d4225846e01b40048001044a289462442258c6e18ac28782250f1a0aea133c001184e43a4657423780da00240008687072e08dc0a48c40846f0024343839700da08dc00082ef23da099c178837d00be0bd40a4925123f90bd623082f10dae069c03d814923fe02b436587af0e6e0d9c17681330d990bc6000814918550bbe0048687072e0bbc0048687072e01b431b862b03620bc2177c23700da099c31b862b05de0bc619281490d990bbe03682f101a6020411b867d0cfe019406082ef1bfe0cd42ed8afb16210bbe23582ee85e30bd403642678002))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c19d4c7b80fe01f46354c75a462199a639c07b00f207040bd4c6d8f061f143334c6b8ad2178a633c4910a2d317603f84610f19315e04080d30181314e008821a989b0ea420c91049893013c8be4c4580a20882620cc45034a3102622cc451f1e06b47fa4c458356069c0d78f94979703845e54c418352069c7db4c3d836a0384538411f80ba134c3d19103023d1af601b805d018e30dc11b919d0d7930de0bb80929867192c1104c2f8a5e0662615c035080e0fac1fb806e9573024c55c81c6984f013c8ee4c2388da152260ec5310d2930661da83b30c7d30560c4917c98230ebc1ec4c0b899a09fa603c065036e0302602c3910d29300e02591dc980346748c34bff86ee0de41a68b1a82bb01940ae4bfd8c0e1a525fdc0df0916181c8764bcb8aba07b2591c00d22f92c7e025917c95f703540268afa96370b648844b1586a617d414f4b1186da0302583c1bb16112bee14691dc95f306ec87b4aeb87460fa256cc0ef024d2b0e02a83d8957706dc032921495731afc37a4ab588ee0ff2559c6d50d812ac61d4847722091f4e8fc86d523621f4c0374a6785a60cda512c7050ec6115a50fc053193528662359104942f1cfc1c04a158236284e880800a93a711ac245429583161a52149c29505261a524e8c0d7031a45f24d6d1e70fa126a61d483d89343192434a499382364674368498f89a6047a4b6c78d230d24862538104923b444410d48a98036086a453c33106e5207e026917c8d471a8c38d47df88d6057a14dc04322f90a5e14d8691052d1f7687e858e8fb7034c8ee47d9809a1f5e06b917c8fab0ea41ee47d3820a137408d47cf8d021d141c147cd830e062434a43af875e0eb431f47c7809a0a548ee47bf85f21ef6393871a8f771c443c385508f6f0384245432389220efc254431b863618c419147b580ce34623d9c1a923111ec602990f48e7b136439e47af80fa48f23d6c07f235909660d982588f4f018490047a388be46d23d0c079248108de0cf82368f3b01a4575479b8cf647a23ccc00121d11e5e028821a80df016c03745e38cee178a2f0c6770bc1177e33b85de8a2719e4289458f8c86163a0b3c07b02cd096e03e825a82d301ec0b4416d80f605b21f6c06107d90fae03083ea812701e404943e980c20fa21f8c06107e10fbe03083ee82d701ec0b5422b80be08aa08fc05d023d046e02e811a823b017408e411980ba0462174c64705d10b9e32382e685d7191c17544ad8c8a12b2258c645096112be32284ae8957191425542e58c8e0b9221ec07f08790cde33d83368a2f19e428b45158cf2145219dc67b06750ce633d83388953191425447958f8e1eea3b9c7c70ee51e3e3e3879a8e0f1f54383469f8f7e1a7a3bcc7bf0ef11b563df86d48aeb1f342ba478d8f9a48aa34bc7cd0d2d1d1e3e687ac8e8b1d1c3a247338e8e1cca392c7470e491c563a387148de31d1c37847878f2e1e523c0c7970f0d1dd63cb87748edf1e5c3b747658f2e1d92377c7970ddd1df63da87a68ec71ed43b1477b8f6a1e72351c7df0d451d863ef87a28e771cec3d947598e761df23a8c78f0f611d2e3c787a08e731ebc3bd46f98f5e1be234dc7cf0d351cde3e7874a8d031f7434047118fb61a02383c7d30d011c163ec86808e031f5c340461f8f7a187a351c7b70c3d15d63cc857480171a8c005469f8d3e002a34dc69b00151a5e34b800a8dcb03ac02e917e8dc714c489a44d5833a135236ec64724311b6e33c922e8daf020c88e46718c9219c2367c06921c1027e040809e8b2b192c2ca422f80ce08ba221c0850885111e04284468467019c119423180ce08c211ac067046909ae041826a84cb020c13242638106098a134c08304d10d0633f8340897f193425f451f8cfa147a290c67d0a41148e33e85228a3b19f428e43f980d20fe2093c065024d0276040809c8b27192c2c9459b8c96166a2cbc64b0b2d16663258598898b193426244c18c9a130225ec64d0979130e32684c280eb018c03a466d8c9219b2337c6490cdd0d1e33f8346868719fc1a1433f8cfe0cfa292c67d0a490fee03483fa87fb01a41fe402d885a00b2366c00123ed1b2e32e91228d930ec487c46c7808e43ba362c00118991ade0008c488d5b000462246a18002310233ac001187919ae0008c368c47000461545dd8002309a2ebc0011845174e0008c1c8ba3000460c453d8002304229dc001181514460008c148a1b000461944d580f603a40b8816689a30a04266c72107ff1ed43884191869e0a620c7c1910d26063a1b1c36302e605c477943639e4205d47b642ef834e0bbc38081c485df069c02f82f3247d0aee15382c282bf01a41ff4099836a152204bc78f0e7100b6004867f005a0dd48fa80970d5a002401687810cfa2f4c004867f06f606ec6ce4097801200b43c08cf7005a002404b87810cfe0dd46c282c70cfa35041298a44812f002433f837b03761e046ce402d801218dc315867f005a0c840db837723ea025c004862b0c6e00b4190838f0576057c3438685032a04ac04c42bb8c5618dc190800901b60204021838f0d0e1a146d741c98e761d820afc009005a13346c2409780da00b61768009071e01fc34386850cfe0e2c92d8377241606ec15d802d012e491c929917b032a09b426881430133324c4f8409785da00b433f800907160ddc05980b7071e) (ReplayFast.packedGroup 6 0x89c19a8869043639e2113c26d001e0084781408b99da0cb44b2826d1f52003c010808b072a05241138cef1e0a4384619839299df008411780831faa3f8411f8e4e844f37c40f5822699c708ec11c8e9490d309cc1378f4087270e4c34a800f004217cc10f4227871a0e54010822f1e52338c434822699c719ec3208f211092323e10787e18e3e1b72113c081010602447978efd05e63cea045cced065a25946f8826d1f52003c0108e73043643947a78cef10d200841178085010201dc0418c8f0be63bec7b1901119c6406479290051ff63e6415287eb0fc210c421a808b011e067c0758227231543967a78cef10d2008411780830716323c2f98f631ea7405467187ea9df73bec108893c90d3094c77d820f10d13bee4458f670caa43146fd866710d21f0c38e86dc99df3d3c67782531df53c0e782821b21c13bee1368081001e008464785f31012087c872893c99df3d3c1368081010633bc7818efb1f9e09e45fe8fe09e9f02040418391223a3d3c8738f05810209cc1378f049e9f0e1c1c88f2902c23d4c7a78f16a23b0e1c1c88f2904da003c010821b21c205846718f531e9f0cd46eb4f2984da003c010821b045e020404187eb0fd2083c8709015066a39e67948271203d39ce676832d12ca37c4010822f04da02bc0078e73070e0e4410d8f4f0fd61fa473c848300e93d3e739839119da0cb44b28df1223a3d3c7a9c26d001e008410d8391070e08bc7a98143218a21fc73c885aa23b09b40078021043645527b1c20f0422218a739cced065a25946f88fa9191e39cc40a8f4f9e2e094c4ae4f1781063d3c78b817302ea3d8a78bcf4f0102020c77381711e2d338e04080831e4a05cc7fd4c8f810a003c04180210d2a189c7008c330a464474647885b19c6248a88ec00f004230cc04187e91012338e10782531a69323e040816118aa323c0bb8ce29f5302dc042837b001139ce7a990c5028600841368797045e020473987eb10fe0584048911d1dfd39ce7a990c50286008413687971f5244d473951558102020c0b0809121c23c141378f02a26b3ea4010826d0f2e3d4c862838b010644d41298211202944d604088091ece439604882111dfd3ea6010826d0f2e050c7a990c501f6021404190e5071617cc48d8fa9127943961cd83570102439412988091ece0244870911d9e0208ec70350e585aa0cdc39886ef0be6200448d808302c205f487290e09ce7020c10890e11ece094c8088e73047e40127b3cf671011402e29781e5032937c61a8808103ba37c40c7819501f6043c2958de3244a1c9433d8641222d378e33d864110be215442d85f11bc539e6041820f21c2405419a900b1cf208fc80f5015a02a3e641799004a22f17c43405111886e144a87cc491095543d6255849110fd431604290778a5243127d4c253086e41dc7d482f3206d43c625590ef85ce43a63928770a1cf3c0c872c2791fc1438604080831dfe3f3c1388fd0a18b125c2914f8783ba06527a4c20f10d93bee0078021043526b64d682f31e923e1c0bb8efa99db02dc00f8126935b02047df8f4d02ee3c0219dc67b01060cec67689ac9feb30cc14f4fc18bea0a727a7c08101063c0c7e081771e9d3f163be85e09f770a7c7cac00f004208827b3c16112453c6e40c85eb10d1371e33d8dc69baf02046eacdd71baa3d9c0ba8f1a9baf375c7e24f6d81023f0c78381771ea13d4e00f800f02293c8e39983389e4317ac4454f0985a643ea700c01f001e193408a4dff91d213a448c4dfb91ea13a44994df983ba0e626fac87b09d2220a6f8c0810a5e37a60ef81949bc713a42488ddf996e1c026edcce90951375e7a981771e1137560b881731dd9374e0ba8f229b9f07fc1184dcda4ea45dc08c4dc98c8e1c74383827b05d5371e2f582530fa2479c19b4dc3840a081c31f4dbd9a920d4c8be4db980be07c434b40df81be0e541664db38b4a0fba6d7c0eb19a536b606a828723b9369e06f8da5836603026cfc1b5018136761428d9983f209a26cbc5690b1d36568b491089b230f141df88d09b1b19046c3d231219936167dd85a11f4136060d280eb02cd35fe3c38710924300fc49045fd8bb617f26bdc4411de535e629581969aeb129c27746d38822129c369806e9ae3039c0758ede8da71b4c0824d6b8bea4772669c05d19a5358602a802a9abb15f46adc6610c7d3546232859f07d5353605a8231002601d2148c29101aa47723a0d11f0e8135161b582d9067d3506583839e9a7714143394d37891e136c2554d338a0a14bc2b24d2f8a5a1a52696c52d0979349e32f866c9a47125c25e4d1d89ee339268cc6f102f934563c787a49a2317cc34a4d0f8c9234361a983e18bea1a521ebc3d7002a0f82683c05507c1340e0278cfd87560f6267dd1230c5a165267bc2d119e71c941724ce98ede1c42672c529092e12fa670c5e718f5337e27486668ec30f3c26245e38e0a1df42f143ad8c7216542c98055075a0f62386c7610e193366397911f2449335e26f8cbf095533460f28398999b14ac28f4cc98f221542662c3cf222d330e16782e6997f1dbc65dc7c90ccd32de3b584aa996b1f0c3334caf8af615e40154cab892e14720f1c34b0d29074e0f181d30181329e26c8ca3821e12fa64ec0ff02f9326e26f86669927137c63a4c8b8d02182c3334c878fa20b4c8f3833a98ff)) (q (ReplayFast.packedGroup 6 0x101426b4825904a171446448258b8a23344628551091e1e443c9871d0ed21dcc2549143077a21dc42682d105ca0824109820f11a220947b3c5f70b353d9603480671ec715dc2da4f5380d2018c759823f20fd3d4605e80b109153d3e3468ff49e930b647a0c34b06813cee1d1840307d13ce629884bc9e5f005400e80230052432c2604f29816a180a792c0e902ea05a2791c203045d0da6287816c835f06bc15a83689e430ee431f422b855608aa78dc1ff04c93c1607b81268e77034403a470b84b61c2c39d85fa9a8b11d41dc84428f0b1df43c2483986923512412c839228620923bfc77f02f53c0e33f83490d293bf62f884528fbf1f7c215460f8c1e18448784e79836645a2252c619094a163a739c6910d1e0654601cc030325375e2bb859299fb16542c9805519f937262f880910e0a1d8c22c48f987960f4c01540ad802202b2445c4f919c920ce027809e901f191c3f045439d0a411c203904886bf346413a43398e02447c172427789fe19ba13ac8b504ee09d44238869102a022c19c808b1256149c042883284eb09dc43482750116210c407809106be094c4ab435f8102020c79c427784ea022c04280830a86210c13b90c5124a0d7c4ab43378cb215ac86c427784ea150c421827712ae094c2f888f90c8a0b5433d808b1b92222c19b82b721a90cde30486910be60e5c4a08357078a15a419b858f0f1e1cba445c2530cf6022c05b860511160a04048880f06a20dec1cb4dc984ea3d244214c9b84f23ce2445c64521a5150e2a189169107021443ec52b0a41150e2a18351011602dc1bd8df8903b19743364543811602e405b881d0a8621f47f8892b02c2205243ec92b0a6e24e2424c021045d2076045866d06c302e405b80850c5e152429242778cf6022c042881d1e4209dc441836110fe431443d86450e221dbc43e888b1a6e14d4290852b0fd603fc424488b8cf63c8432287110ede020426d848f1a0a06fc25580fb031e1fac0b88f6c86c3020464d87eb06a20d844454d059afe154a445c88310fa14dc43d84910c8a43744454c9b82c2220c285881d1e4219ec05c80b70a8621f436d85370f023414388427784ea22340458c9b10d21fac0b082771039326e045808510fe149c419c5230c5e0cee282866e84eb09d4448433982c209de04080911e0d09d6676808b106609d46e486550676431464d8277123217c4862885b0c8219ec34087070e4a1f0c912866701f613640f5815484ef190404080830042058416a867b1fc63c1c7c682770d021ccc19c82f3045e3f5a64dd0c50ffa022c042808306be202219dc83304ea022c6e4881512ba23fc12985eb05aa0204041833b19363ce40b981eb2005326e2f586410cf61c1c3e18655193624226e4c869110637246eb461f8c3e37d63b784a89b9321a40428083218a2464499835f84a610dc83a4275906602041af82751b92378e1a883609b9320cc1af8275218a1ff4320867b04f61f4489288090ff61fa621b90c684f717ac40442759b9215346eb808b1b921954320867b0102020c3fb84e90fd2199c3e1871d0e0e1b7413d82751e71375e16a86410cf602041a881dd032a063c29580fb1bc60b9c39291169b931534320867b01023c843f583511b9237d443d87110ede07740ca818f0a5603ec87a4dc986a202041b0c5311f0d0d7e41986410cf637241af8f2110f61f44862912510fe058436d887c86bf33b404588330caa190433d8085010201dc04185f10e221c1c3c387c30cce138c48782d504a6371c7f18fa71e7241d41b0835f011205cc6d7845f0aa9372641986410cf6022c2748dc91bae195433387c30e0e17ac2f7893c9baf13a43208f210e0e1f0c333865310f937262748dd70ede128c0b7867b0102007c0078e7301fe0454255860f0cce3bac6e487c29ce713a4320867b1ce6190433d8f2111161a0412987150b8622242f985770b2a082404882809ce743343e18f1b0e0d375e320867b0f921c448668f209067022c40e8e731052375c3f386550cf6020400f800f1cf220cc40c811501fe07ac77dcf651ea205cc7754e798c8213a433387c3107e1c1a6ebc65506a221a441984e90cce1f0c3e487690f0e375c0df85569ce720740458ced01020084862882f045e39e4739881d19da02dc0b08f8d1fae0bcc1bd8fe89cf3431441782d50c8219ec29887e702c220fc7c68fd70d020bcc7914e738fce0d444d6408b811634644234e6385ce383639287cb0ccd375e0408195031e14ac07d90f9105d20fe2f4883e872b3c5c6eb8335072937ee0408083053a0a5c2fb8f949be31dec3904d19869e020404182c71f8133be16882e68117022c45a4ce3810214c44d6c10f032d21a61a8808120150e4e33b88aa844f3d7c0b98ee281170cb44b28ced1be2022c010826d001e086c1138021045e09b4041900507260904808439381063f3c010822f0716037c7a94227804208bc1368083041e089c1c9886904923a02434c081010608ec6718e391c1a0e2c06f8e971cc60bcc0b987ea872705240a18f170fd1089e041823d1fa9022e0458ced065a25946f88021045e09b412982270716037c33d8641111620241c9839501f617c40488d190d010e5604089ad1bad089e0458693016e089c1bd839a872719ec320888b1ece195429485271bf617c463a422784da02040078021071a) (q (ReplayFast.packedGroup 6 0x9b478f8e691152388473a8ed184764082454c00d115139a60588c05059938ae034806704863cd2591c54d0f8e200c06580691646071a70ac06910062c8e786899382de2c8a3e3c06900c619d4401806518763acc72080e71c561f1c76789931cd2067c08d91b10dee3f242af8ed1018e3852768c55f0a9a018c03480651c82067c61d8675038e05dc70ac3e11c293b1603e81f50d35264e03480630f8e053476747c780c601a4200801d001a1f1c25184a707b23b123e3c06300d2395c031806913263854058800d22fa018c03480651c82039c0d2811b0db245c44c98e1509b203ec0b78105007a39ec0a980b10f8e018c0348c3b0cea1f324c9c06300d2019472080e71cae06944c98ed09eef33941ec4ed1806e05d40824e2d8daa1b9a715cfc900c601a461d8675100603ec20080bd003a0034715855f09f20f641f08ec51c2a110c2268ecc9c5738ac031806502a538ae031806900ca39042ae85631da213247674e298c0a16ca401cf771c5a01a403188031f0a3aca401cf77100601a40318e29028e38aa74ac2a51d293dee2f988ed880223b2714ce2d1eee38a440149018a6a02f40328063003a19f429e8d5709a61e644804e9585563a527bcc06500c6101471f4e2980c610140a38e289eef104c2068e2d100601a484981471efd3d462f98dd69d1f019403181a3035a38ca716c8031c4f10047138fc8921b1c9417549058ac63d42401c8030802007400c800d1f9214bc29683d9121a045448249598ca6199a486c019001a04540348063121a38ac2088f7e921b102c2018e28920b01a40318e2d1f06101c7c0480390063ddc482890d1d1e3f242058f7912b208fc7be4f798a6a019c8028f789eef200c7478fc90a6a01a40338f7b200a3dda7bdc803120a3a3c7e4853500d23f8c8028f7a9fc708fc4864e8f921a24140338e8f1ea7413411f90809d1f01a4033840b1ea64122486c06900c640447e4880312b22432736c409081e3b124acc53520092436034806312b124160348063120a24344acce2b081238b2486c905081a01a420a8f82920b200c03489051cda3f8a482c53500d201940319069027e1594302890d1d9e390473484c90a9e2412486c06700d216cc032806308123914747895909a62432834c06900c6404675984091d6d400e209841521713aae2068de508223762736c535080204fc2b28f509007200c2069003100601a40338e6d0486417a736c4151005388615b823f1ce9200e7108fc92006404403280630aba05647e48e21200640442ae855920ea1004034806700c600740068e6d0812103c61d8e8b1cd23b141f083d91c2a3aac30285b31da61684087906910053aae031806900ce3a2c1208eaaa0d305cc72b4e6d817a156483a8063003a310c1f08e191cda3b24221844d1da939b603190750ab2100462183e11c32007400683db20ea156483f86910aba018c73680671d1e310c0348ecf0b4641a488383531cb605cc4018f650d961984197506980c641d42ac907f0d22310c05890c120d20b3475550c180ce018c1208e8ea0ff018c62180691d9e100434a8fe1080a3b221f0c0b1001a36f41f08d489d5701a40318eaaa0eb02f405d91b2a0d301a4031906921d60e44755cea708123aaa834c0631b22188a833c2731d29418600e800d0c9a192c1ee5011880201a40318ed91d723b442018ecb200a007400684bb07b1401609f8564a0073f2471080632006156c0a38eb88d4f1a9c2ee4d91817a019c031801d1aae00b601686a091db36441e088eca0073f247109003080e01a42ad9004a0073f24710855b200538367069224a00b051c84f5003880213e480181472131400e00e800d07b13e162028eb09c43388403180691c563e1405e80bb082a3e0c7fdc55b0a9138862068e209c4f007400684f907b138860318e2f00ca38747138ffb200638840a68e2d09961574482500380c638bc03281bf1ffb054c2ad8fc89ff715347e44ff58aee16527f8cc5d0d6516de38e82ea8b6716dc31685b29fc71054206909c9f9310047a84f1f80d2019c1219048964702c45914f0d9e1a3f240ba8f1e9e1b05dc0b88f0c9a23192c6884fe1803a00342f983da9f8302f400e84429b5f06946d74fa98f861c741724e4b84261b72704ce071c42380c0b98e1e9c0f381c70481751c95381e0bb81711c0d2ace55981049f4f0d344984fa58be6164a7c6c34f058e0e7a7c3c65f065219b27b6c5f70d293b6e24784a898570e8c6154e7580d2019c0318e8b1ccb4034122903e9c4b1a8c172466991e219a26f8cdf105c9256603480631db6169476746698cd23894033906712b2244a712c6691226389403280671f4a256612189589c4b244c265866912b2019c034824320c12566034806500c63b6472384cb1da123c605e80bb0a911e4e3c990610b3e41a23c9c5a30b424302334c4d90a0e13fc71286690656223c3c989130cb601a40338f650b6a159c47d886f128a2564322848f05a223c2712c0bb017a1524712866d0cba244c73283e7129d399628388de9c4b01a484f49318a56064a478c5e70cee436246bc6950a620f62468c2411ce9233673082411cc92326121824b1ff923161a4839a910f14ac34a48779c4a090c7b9484da1d24892412c23f047640723c9c82511ae24c4478890d110e123c32d85510f221e4c3b487730952) (ReplayFast.packedGroup 6 0x183466f50218aee40127bccf790955404667484aea00b19742d7500384262fc2800c56b0bc52d1627184ed168916de2db87c2870b03fc1c24ffd8922319c89384a89fc701541104385838233bc3a0838499af123c66b4fe1802a08827e6c6210d293f2627484b09c6b38d40ac4c7f98fe44b436e4fb981fe34da66bc0ff19ad3e1628f86270cfa078a66bc65319ad3e0e3b8872519dd3e0610c85989eff447c1734f7d8c82191454245e38cee178a213c155084e05427bdc0ff09623de687482ea9e9f2a045418f358c863b1278fc1ff04d53c4620e85b296b7139c27484db16b53b1633b85e71d893b462558ec78c3a0b9a643c67b190d3b162b485e29d4b13a426d8a9294d343345344e21865e36fa6dec677155936ce2718c749b2f07041f04ab9818e2ae26c5c6891e9d35fe06581c6823f06b408f46d78c761b5a6b5c5e71c4125be040896e9a671034801436983520da2684c0d71ad534060ef8d3299ff11946d94c37806e30da3d7c2ad0f5d1eb622e87ac84b3038412c47a7855e1e9a3d1c0610f451e8601787a099e314a46bf4ceb8bce365a60ac1b71b152f2e06b8dbc8b7306d45e540d381a6305211bc05d046d02ae03d867d00fe34048858cff00fa33c49248ceb01563424319862b0b71240605d806300d219d433e80bd1202152c35b483f8be220fa1c9c67b07251cee021873a93a3012c4e84e8f9cca20f48ee4e89a3c2110c24b83ab098539d68f08443076e147a41ec01304c91e963d2883d0bca19dc323807f00f22162735c469088539a6348868f1277147c31e9108907b179403f807900fa20f42f9893b042a0a04389876508a9399e03d807d18fd399605a8c7b84ca00a422145b98b4a16e44a84c6d821e130a41ec5f51079219e33c892890bb085414048598e0a1d8c22a485785b20c72429c65318da431a3d2c68f0bca01fc03c85f310ce218463d87a90eca1e0422b83c1109e399442e87a510b2431c42b47a58d1e179443385f310c231ec3d4876500fe01e422b83c1109e0f1442983bd0f4a1f1424b84bd09b213ec435895910ad399603d807f077a0f1442984f5097a123424b851710b13966012801104411b5e1a0834706961b5a71bc63b0b690fb61d183ec9c6b2b640ad4e2b81ae0272115c1f50455389e02881149c430f146cb4dd39c42374c7e64e198a5a12fa70bc6570ca62fda709c6610aee16ba703d109050a443a6c8ca77169203fc4d9496f80c6034487b429b81a20a6a4b4c96f078a25a210fc1f9043d35fe24b851e9a1b18fc1d78cd38afe00aa454c37b06f2200e1a491088ff3399411f8ed08feb14bc68643198b6616bc18c81268fc70054882477585a2436202cc7e300b21dd4206806500c6102472247e39f921dd4206806500c6016429e8775181e1f8c1b28e2b1c0a019403180590ac6156c7238e8f1c6615344018037018e05dc3fa826d15711fd6031805900ca019c71b88a9047a38d23f1c4011fc23de2303c491095101663fc8e2700b10f866bf855680b33f0402c43658abe1a5202cc7750ff238641f0860706ca053440180e700ce018c02c801b0fc639ac7468ec71d52067c1d1803f019e0a946c891950d7e1a6c76281f11d3639f43fa82691cb20cc40b88d808feb09b41448c371c2d1f8e1b287750ff2386430388030162003422e87e31b7a0f840a680e7080202f4058806700c6122c2ad84f90fea3a247528ecb054a134c733819f019e334a476c21b0b311fd607d80631c0e063c1df87f48fc70d943fc8e190c0e100405e80b109161f8c2af84f911da1a5403380631ef63a241208ea491db018c32588ed1869355e32686490a111f8e05d920d00110f8605e8063003a01fc1f08d570d410f867098401017a02c4031848b09f20f843f183bf1869384e03c8063080a384a715c0b1001a36f26c8c6d9249a0f9408d46079c321fe41b287750c0e200a405c38b06f1181e20080bd016238ac03184011cea181c0a68d91017a02c45fe880b0a0a122a405cd9100c639d4734806306a60a3c703880a9ceb101461a4e2b8abe122a710c17702e23c423fcc7f91c3310343ba47f98ff21dd42658912985f18bc89147f9900603ec032806302a61dd44018401017a02c424580b100c600342ae8ed909a6077c3fc8e5b02ea45f470c4b238d5a1a524c9c06d0d290d964c98401017a02c41b28063100603ec0328156920b06b43e3c4d302351dd63e38775080224123e3c80300ca1f1c03180fb02ad1f1e3ba87c7100601a45918c2f1c4210548424e21985e1f1c20a806900ce08fc82f4cbb9eee1102617c14d0ee92fee1e184dd21712c8e6178b2317f530be2008905080201a47f0900297f701a4031867501f6100405e80b1003a00340a6900309162fec1ec83db0ac212fc31c8595051622a2591c40100d241843e9c4131bb11dd63e387d300d2019c121900089af194c26b87751975264e40180fb00ca018c0a847d38fa6067c032806903463ee4401806301f63ff23e9c401017a02c424587c710062c8c37b8c2f1326032c018806900c619d403380651c423e846b780e70fa60f8482f4e2180d2018c33a80fb00ca08ec70a815307c3157c1f04e1580d2003400d8c331a9530be40180fb00ca018c7108c2f1c2a054c282880b8b9a202a710c7c71006032c01886f50d7e01a403186750d221a343498e2b186e)))) (q (q (ReplayFast.packedGroup 6 0x1cae29b872b218d47ce2f485f114ad47c6298810f09fa13128f6c5f1148147ae2f989a0896718bc2599122a3130dac8c451e9841e0b9263dc59318f6166a8f1c5b50b62476e23c9104a24306ec890485786ae215a6d9c6551b65215e32f82d9069a215a8ebc4ff238d475633c8bd2a3a7083c87f51b98caa1832734c6791cd105fe8dc817ea3a303fc30551cd8aee165a42bc33f1e36215a49dc83906d624ea8e4c65515e13dfe329860c8c173dfc30586171cc5471e08784c4a38b13fc8e1c32d0ce546f607d84ff19c946ee2fa81e2a373191c37686f1223e1a0430b82e6a33708548cd48578656215a8dac215232146ce13291089eff19047bf51af8c8231d28d2d1a5088946b63288653177946966788454a34314a428f519b8e02447c3c782e92336163a7bfc60d0e0218447bf519f842a29328cdc3bd01f6130a8cbc4fd097d34363308d0ca323191c67b518f8c6216d28c4c32710ad461e16c83469beb124c5c1479f9bea1e7a5d2c48f17491d463a887548b0b161486c510f878a2a027d4c5eb0e213b1e12691089cd312445404cb585a21ee465a4a2f8a6e2ee242cc24d053d115622a84448bc7188431285ae88ab178c5cf84550bea39a42f1885913892896323833890b328942f184550cee191c2f2842d145e024442c4a2f8bea28ba512ca870bc711542fa842d1cd23b1c4f885f30bea17945f88a2514b203fc2f14a259b7a2892763c42d0cee3b1c6618fa8a1df141c33950b9a1de12c27d4c4550be617d473489e71d8e11542f280910cee191421688589d8f11547638fa90bca42e2194c2d910720dac32f83291e360c7285cc6770c8a1c143bd82131ad53ea62f985f514a53e0e009822e9ee319dc6614ec79d8e11542fa8a029cd31a3c1028e689d8f10b422a85f30cee330c5534ddba1722e2a63dc63b221d2f167c18d3696b334dc59846198c3233ba5a9c61d077a3dc41744aa389be13ac5a94a818c8a376a4fbcbc5219925a61688fa90ccd24ee78d885691db0bac173861d0b1a12ba2f1c0911d8d1406280912288ab31ec49d8969138a25a45cf85e311da25a42f1842d13ee191c22a49f78bd219dc4fb8a810122190c42c44558cee17a43888765145e024422a496998f624ec5ac89f10bc623b42f18c7b12762d644b48677085a330c4f349698bd2191421689691545460e6f88d6aa1ff0b441724f21894e33aa661c3c50bd2191438887011d8a1d943c7845704e635aa49dc52b069a24ea5acc5e311da178c5ac8cc3149e03fc2168a5901222fc4763c645042a0f144f1845705d21d8c30b8704876f0edc790490d921a1a02661c42d1b7a23b45124b5996b231ec2f480ff0cee191434087251d8e1a4c66191089d8f147c1db8e6a9d1f137c2748ba89ceb08541754b598bc63b1c476ce6b005200544764aa38cee2d6241ec609087f038c1664205954620f47478f1b010a39d41a68195017e10fc87f851f032e4484102862f025204fc0ee832106f133de67b8680a2db11d4060516b86920b641b58340949f17b42f88a4e98f7178c2348c7aa26b02448698280944b19145124aa3804a0992512c9ff154617c41e28091144923b61dc83ab11d9424e2748f8581fe183a2f1c34b226a178c1a191090c760b7c16c90931f0a0de2849c0b3017e110c00a83ab22fa0a7c2c98220996f07043e7460f8c1e32da842c4df15153e1616382990fb20a727b8c2090b353b1e21686770c8a2a9c1e28ec68bc7178c1308f711f0a0a142ca83b91cd5400e07f860f0b6d3dc680180271cd53d767ae8f7102e63be2801c5770b2a164c10c9001875643fc2214f858c123d3e23486029d8f17b45acc7110eca114a4f1c7230e4a1dbc3408615095d178e126842d0bc62e5c79a8b9e8c1b191c63a45e39e9e191c1269135069619fc216860d1342149c2f184d90d96278c79a8bbf09b62f924f1c9e316b22ed426d8bd896b317a480049e397ae136c5d945e3849a178c79a89f11e6a191c07f83c50bda12c43b6876f0ef61c4430990030b1d178e5f8824d13ce19dc32380ff0bd2178a306cf4f0c8e093489a842d0c1a3cd44f18bf922da137c275848316b1278e79a89f101fe278c5fc4ce999d212c24f1c60f0cce1f0c38e8ec722d518367a79135085a18342938f848c1b278c323824d0c1a45b466bd09317b5278e5f78bb519ae278a306c24d0c1a03fc84286770c8e460a306c9db0bd218328c1c60f0bd231d28bfc3c51db5357633f82d91ab93d3e216824d22fe3d3a8c0c5c9154545fe3228aad1d8a2a9a8bac3b108e2110a8b7c4e3171545b627484df175a3b145d45085a10a2fe28b5c7690c8e12ac25480ff22b60f144f1515b8cee45562f48706a26b14ac7c2512d85a2124c86c512789be272288ec64b03c5445e1978150978b0b447d44ba3978a138c5d145b78b6e199a0f1c67f03c543d605f83789a2b345467550f18c82190c55250e780b2237a46dc05911b533263298db28e571cac66450e581ba01d2870c48f0f29430691b8666a173138c5be4c6b8bce31aa849c4db176d42163238ec517e542060e780c0a0ff19ec784c6471e1141d63b7879ea0d30ee41d58592840f081c0fc8594a0c3137c2758b589da30b443518cee996f199c3e1871d0ed23b4230cd0e90955178e2f187010c3232da66fc357226d183633b86471d8a1c1c2f189e50f86) (q (ReplayFast.packedGroup 6 0x24ba548cbc31be2138c4fc8a911be228c47128e658bce190c8e383bd1cca1d949144e25978637c40b38b409be32ab45188b35069a179c32191311529361e29889f913ea14dc86687c90f0e44ca5d1c643174647fc52f4ba38bce19e43218d869683138c7528a7c95a7138c2748a2894632cd45d891ed14622f0c8ea8ba709c63dfa518cb3517622a6a3b6cdf119d518365a0876d0f0a28c4271860c8edb1db42718ba315a619dc8da4d6ba41a1db25ecc643042a1c0448ec78f223e0bac17280fb0c3624742614bc382ce2f0c557867910fa2b745ec4cb5877a13125ecc5310c860d348848a5b049a1a0438a885d010e26b2555c1670c862aac8ff8a92978721f40b38bd51763125c5204b418ca619545694b358b9221f2534c6410bce1c143bd86810e4a1c1c3e18a692372298c508487d82ce0afc43e8bf2952f3c6c8c4487d82ce296c43e816715ba190c9198aaf042a1a0438a872503ba43fc579883906d60c9c126839d056e09fa43ec16714b6059c5fc8167152e2cd443e8bd4966b059c59f8b3514b52cfe31e8a40966b059c919864315ba1a0438a834d2212093459a8aab1f8a2cfa59ac16715ba2a5c9258aae95bb17bc2f38a56952f059c5d04a638c8617bc10a8e751e4218423b6c5ef0c861db4497c2150c211db654b876c925b195465a48578c86361c53144af99d6129c17543378cee33da194d0e9095d081683a8d6a82cf0afc19b820517b2291c33b85eb02ce0ca456e8a9d0f2b191c1688b8e82cf0cdc15f820517b2291c2f58677166a059c54e8647057a215c86f4167840a0cdc15f8a4717b217ac497892d02de0cc456e879517862a745d4867705a243ec249865b02cd1e561028337057e2b745a08b8b0a621e525a0c205066e0afc5238bd90bd619dc3228701223e474c54e4205866e08145f2487d8cee2d02351c2d11c4908161028337069a1a8c16c87e98c862f1c21b87e88d470cdc1028bc70d4629323f4cec71d891a8e2b486770c862b8c5d88aa1042a0b44249865b0d4643fa102c87d04091e5624b87da866f1fa419482bf0f2a475c8ea8bb917922fc45298aa715d2124c29b85eb0c8e0b4419b8bed0cba494c8a88b968f2b443c3f482bf23ae1e5429891b28f2b47543218329248e495c32187010fa244942b490e10f2a457c24890dd0a6e143c7b88a3aa4af2f4c5df8b9f0a6e494e383879109b615423cacb8515a2124c168865b0f2943865d38adb17120b4432d90e0a3af1fa443ec649069a2904317863d0682442443e866ca21f190c54a8aad221e2a6c904889ea21f2a5455685e71b7a29042468497150e136c88751b3a2a218bc3ed517f8426280a86bc4db22fd2d6e1968df89667083c15e90d68fd3081415f87e917922fc45dc8aa7092614dc32390dc8fd30afc1028b5b248e0d343f48b329f8b08548d947e98c8647543e891251f8a29643f48a3a9f8b190c8ea87050ef61f4489286810e4a1c547e28aad042a43fc57882d9221209348d9c2bd04fd3f1621b8f71218e2e1454a821521fe33ac56b83c10cbe45345ae4cc38cba4512599c64316652d6e15f9247040a2d6a259c53123ae12cc3ed4b5b8c8647545e98a451536085434087050e4a1dec87f8d6b19d62b6c5c483c10cbe45345b04b41886e330a599cb31166647fc5a0491d877a163a3edc10f09fe12fa102c52b069a2904317863d236644240098f1b0fb608145ad8549123a02d419591dd064204a40ca42058a5608142904a418a560d34666852316b6482a3c2c6790cee290223ac7050ad23f121dbc475076e11222efc7850bbd0ce610a8338a497085487e51ff892647fa923c5e9149d490e60c815ea1fb19dc32290fd1ad53ea62c980550435399633b8fa890fb14ac1b6838d1e0639cc05a8e650a9221f2920c0bf091548fe23991e0a47b45c43a7523ba24a145215fc34d057d44ee318915289cf0efc273913b0c0d48de28391c2a43f23e42c9515f8db6487c5c24c7b8b2a164c5bdc05522be0f6248ec37906810afe5bd85f318f6165402a891c85730afc15c8a3e9b6707dc2da4a839506297453e86771b6548d605a8548a46719dc5fc523188e6110a88ac3bf222948be1de8fa494c30b4487d45738ca6324a2b8c5f31fe9059e32386790e02447c87f803d05a21c443c087750ae619e486e879521a206a42b880e902cd1db66c38a6088a7124421b84e7077e12a422987630ed948ae2f9859aa45310dc229416782ce1ba40055223a232199a910c5f10bd228aa4ffc5e90be227fa3edc1930fb6065a90fc49121a1486e009802907b1485e1df8b729ab7192c2bb8d5aa3ab19dc8ea461199161c9417286170c2231d28f6c5e923d929262f485f114912d2e2e185cd169544862bd821a971f083c19c4b7b8c7615ec8d94b5b816e44825a2c01724092a8e5518b5b168a485a5b2d201067d2d1e00d80c095472d1c5518b64968f2dec5c784e5168d486688285b296cb2d9426e8baea42f2e0c2708b4ea42319543288aee8dc714c408786e3184e065a906ca9909c62a228e3c53109b2471a54bc6790cee2a5a905c4730a91482654d8537152948161a0834301064802901c0830685480616f82e1005543ee32390fa97a319e433b8bd0a3ff14dc86e51fd886e1caa645c7cb191547de1d58442a3eb17a42f88a58a3af14c48eb51318cf214c429b91311a09) (ReplayFast.packedGroup 6 0x283c54181669a0717cc1a0839b0c760b1c06a8c270b3131fe0fa81d30be6192c781916b0312063429883510cfe283c39d925122120d0c1b68a0905c2049a353c1e50a620d4489741f583a6192c2f9835103ea14c434a873b00da1a9c1c6912e950702545ef46a78c9617cc1a885310d2a19f4222800883eb074c1a885f303ea48ac02783d9005232d4163826b053109668bc86a683eb074c1a8873b0be6192c0fa852f141e09643198592941b176c12d425984b232d20fac1d306a21cec2f9864b03ea063434a806d028e2a8c35641f583a60d4439d8d03031207d4163839b1f1a0c9c506837a86471c743b483230dba31fc5418a8686472c1458983231601340e1a885f30c961a5433e806d088a00241c6819283eb01346a441d383a607d415f85f30b26166c31d82890689334e7a98eb691af18e429147a78c8e3df237ec10701f11b166698a5a8d63134c6d7469d964e0d6457941f59d1201346a481d31ea21cec2f9864b04da0d4c68188d70a5e283c319867d0b32111c144828d0d621a8400485dd0c461b141ba869d05460fec2ed82ed0bae19d40fa87a70dfa096a46bc09503a617cc46b859a9d4310147674e8983a648aa73ac52b093e3334712d2310a452e962768ba5170d340e2f9857903a6164a480c6311eca480246bc28d17bd1ece1b881cf024a06f20e9c04f0e7602042f9864b11ae3fd4712852f196a0d4c10b829304b224048d583cd0056074c085819284b3340c02780810be605bc325809505120a3414983d90c12240435080090bba188c1d4807f15762be412c851123be0a8c33a853d0d6e174422e87b29c4b32d446b85f31fea025410b8e250c02122a732c661191618fa712c48b08d616cc709822e9beb29ec4fb8aca9be31f243c385569b2b00c40374d878be20a0a6b5c5c316e531fe5438607153520961078c7e847308e473b882520112cce6698b43155e2f543238b3299e7125c5204ceb841e1b72669cbf904a62c9a664c641242231d2645c2db19151ac6358869491af235c65ac04f1a91329e0dc815894af048c0a942398472295a46bc8d7192711a48fb4bd98a82125c5ec4c8b85ba00aa636c46d0915235e46b828d012a0d4c2f9864b18da2f7a643cc872086092c7484c878482090c7564c6d941e1824358c6b100112f7e245846f0c112f662a08bc38a56148a5d8c3d90af216525d1c5e91649235e02788d688a717a42294239848a08e47424b81839e064a46bc3530be6192c2ca86330af2235a493c935124e14dc4894b4191f6136c4894b3f820e073c0c74b358a62432c015810b097d2b4e5698b790b8a2fda569cb4b15a6181c2e18bce95a71dc43b787250f924324555c5cd14f52a460928152951b073c0de4a83877e29ea534cb050dba2a1a531c647190d29665a18b3d0b822ca252bd03b104a3a82527c52f1341293607880f30c7d076e0ed9080945328a481d82431d41290e0ca8141032d139e2738a9a948314ac28e44e7954229ec543920909cd28f61148bde9477019405d8377063528ce3288bbc9453090450ec24b1d09286e3208c92941f14bc34a4a0d836e2826284815293f7120c4fd4a07940e13ac26f8a1c940f28a42728a1a93f741845a684e5170127e60598378925f18bc651492d890212246ca487d8cee2e7a42bccf30ee11fa628286ca8f1f48ec3e845018cba1402276c4911be9059e27682bf17ba0afc2768bf109da0afc3c781670cee13b415f878517711e3e2f58a528f0b1904664460d89c62a320b3c2bf09da059c5f944ed89da2f943c7863d166a14c465387850fd22cd429885690cee13b43c782d9059e18f43218a0f0c1a282451e892d092628ca3c2c7850fd3059c2768a9f149624bc59a47858bce19dc276878f05b2215a276c78f0c7a1fa42988ca70f1e13b43f4910f10fa27e416c82cf057e293c3218c8b0e4a0b9410a8785141927e629882d9059e18f4666852308e628ec07d91c91cc521f688787e90a6213b43c7863d02ce2b7452b923317b11fa63c782d909da1fa45078a5923aa17bc8da8af08fd313b443e82bf230118362b485e70cee27ea276ca410a62283c3f485690bce19dc3c782d9059e18f44fc860d13f6281c27184ed196927ee321919a93f3290450787e90f1e0b641a68a4313f627e42718d869487290450787e90f1e0b640b38d6b1cca2e8a520ca41141e1fa42f3878f05b20b3c3068a4315a6281a521c5e70cee0ce6321833894831fa42f386770f1e0b643218167168229a45414a0f967e1e3a497c78f0c7a24ba3f4c1670fd215a42f386770f1e0b643218a41141e28e432d8b3f225a290a520c7e90f1e18f443e892f859e08544974a3b8a623a22497c53105ca1c843bd8ceb077a31b23f4c78f0c7a059c5558a4115311e3e4978be50f1e2ec4497834d0fd128c62be8cd28f1f24bc5188be4895f179c33b8643042a1c0488f878f095d28c64978a3110fa179c33b864317222934380911f0f1e298a518caa1125f28c45e1892f09c62efa518cbc3125e13b42718a91146219e459a8531147632d61a68a1d0dc647c251dc5e709b2190c10a8701223e1e3c1758ceb01f632d2497ca3b152228c45e182bf125d28368dc8a0c925f19e44978a37149e3dfa497c6430bde24ba51dca9114622f0c2f386791476179c6f84a3b9efe28ea503c6791efe46e45034df18c86))) (q (ReplayFast.packedGroup 6 0x8a482f4e8989fa413270bc3cf1f4937b68248de989a6413a6a4c2d506b20be2691c5f5058e1822686c66103a618ec1924cf38be6334e1e78dd6991f16b4118473d837e1cf23edc5310fb525be0dd896e986f031c61b42078bee081a605c5291a452ffe32390f08677197c195833a8d3319f46f68699221600223bac6470ee91a9602e86a497b3067c5414bb1808e07f25bdc64519d12d1616280c09647014c1ec4ad389f2386252ccd331d423b22521c62f0c6203e24d6c34d010602dc5ff8b44932703448ee492f8af20f342c948db9762166a1c7c38f0011194631d862d063d16ae8ca86b488a716ac31f432388d2122a0e9c6610b69007600e8531125e0d4c0e989ac860f111c00442078af6085c2ca40b1840e09aa00ec3070aee17cc7a8892f1fea08641ec83a9003a008c1d69113042e0d4c05881d30c96114c1918de904d60a7436389930ca22a8c5214453860e15dc2f98f51125e3fd410c83d90752007401183ad2226085c1a980b103a6192c342852f08a631fc36386511c52455c6868e13062618040ed850902b1194619786611a1a0bfc2da44538a5e0d4c6ae845317be27e411785b50c620d02229c35322ae16d43188e06860f24bc1a981d30be60c1c14e82a103f22b4c5bd892f03a617cc1a98307053a373c3258bd90a122a8c52c4307925e0d4c0e9830716f6114c6f486c7125e0d4c2f98b2288a717cc32581e318150c1e18388db125e0d4c2f9864b2226194410c82170d8e28d46a4802d0d2a0c1c49783530be6192c3288a350d8e236c10b9113043235240168a0f0a56114a328c92f06a6074c2f9864b16f6078c328469d8d3a2d0a5bdc52f0a560c1c2294b238c9614245518b2294b3065c0ca8f53027a334a183c92f06a6074c1838de914b12d2e8f0800894b3074c4978353060e296432882170be6192c2848aa315a60a743638b2295a7367463f4a59860e24bc191c5f322390c1e497835304da074c2f9816f0a5e0c1c191850915463d14328821718fe1b1c75b85cd0f4119462f9829f16f6165222ac57b1e790c8e183852f0a56074c19184550a122a8c7a290a3089a425a22ad23f08a90c8e49783070a5e09b40e985f302de0c8c2bc83a90a122a8c7a2909d0b2a3a243638eb7081a1e82191c52f154617cc49781d306a60f6410c829f1b9e0124183852f0a123adc816823b20990c1e297852b125e0d4c0e9830714b2302c1048aa306461f0c333865115a6485c5a54c7f84d60a72605c5f3053e16645bdc57b04d5296649780b1065e0c1c29783530be6166c74482d91c0d28ce08382f0860f14bc295892f06a6074c2f983bd060e2a8c5bd802916660824569430794b202c4197852f125e0d4c0e985f30c960b6418383d904322a8c15082b71466302c3334a339c2e28ca605c7cb0e8a0e041ab8340860f0cbc16c868506a60ebc183834094b302c452c4b7b86a617cc1ec801304322cce135829e944f043c0ef818e925f2ccc7a88b7b079a17cc7fa80550aee289c767821b03ee136449791e296f73b14599cb330c9617cc63f8bd90162296c2f88c0a966731fc0ef8b3303a6043c0c74b339666289a13fc25304fd2cce5a584df09d6170c5ab4aab80ea054a513c5f315563fd47a88a2716f62ccc0588aab0aee3d442f98ff516f60f3402a821b03ee192c51391e30c9e2f648ea91f5235e302a63ac4f90ac92aae058864b0be6289c5ec91f5164a2aac605cb4314b62abc59386c5057a083c6058cea955731d455586411ee131d63208a550ca231d229dc623058214ea5ecc67f069a283a599c10f1115289e0588ec7144e3d4464981670be63fd41048bd9191e2ccc52d4c8fa3ea19043088aaa944f3b1c76785f319e6059c59291f5144e323c52d4a27a3ea289c7be84970986164c2cd8113224133ce0b38b251d8e33cc8fa8fa9191f2abc5938647191d3ea68fa8f7d19262f62592c67b0cee2c927bec64123aa31d43288aa91ee3083c3084cf3944e296a589c6790cf62c4a5eccbd919e53d0e04191089e573cac811827120313cf62f98594993741ac64d90129a9302146a44f2d83760d02521c68714861ab2513c5cd144d31fe63f85f31d11174e2e990711e8609cc81245d38ba609bc13c8f3c8ba73cb4138901a84b3188c00482590ba53d9661185209ea7065409f81969e4302bc1664ed58a921482762c5f31d893b3e298852f1d8f31fc2f98e891d8b3d445bd8ff49d5b02cc9204e8997be3ca43044de39e522f7a681c0550b2531fe058843e98a73ca416644e7816a0b32058c1d306a2402c0e98de301610b068bd82c104e21772058c1d3016207740fdc3510329043631d81fb1f5102c60ee8d0303a602c408683510be60b1c14e821704d5043668185f309ce043410d80290af60f642c944e783a6063a1b5c02518a502c61a881d302ce0b1c1cd818f01f6041c55181d306a217cc163829d067a0dac68182170432346429586850412192c2298bdf0c1202c4794802b1ea20ef41d7864f0cce139c3e1871d0ed20ba41688c7e9b5f418c76a823f210d35261d5802a9a07077468144539742114c5f34d0383a617cc2ca859b0af20f64029818e9507039c08d41f5858e0a820e9c1d30be6192c0fa8f0303122a0c7c682be98ff2b6c3038ad088a72fe45bc845317a92a0e0e9835103ea192c2f98f03031231fc681838b0cfe) (q (ReplayFast.packedGroup 6 0x102c82043e5837e37c4649852d096a148c29684b90aca06e491343918072099c83380928577067c7a242459be214b415d915d02e60e440df84b90aca09141c3888f1ca605cc4ac840b1fd9091629681bf0972193415d840122ba05cc288839107ca0e7c90e82450ef2395a122c7791fca091411f91a71fb50f961c48bfc87230aec8ae83911be212e42008173243a1de47f643918a5a06fc63a82bb080205dc0b9915d0ab60e4490e8f571c3e102c7ad4391837e193429682bb080245740b9851108da0e441cd8053069e1a442ad805906fa15344c783cd0ef239341b5859507ca15dc2a24e4d869e1a44045857b0b2a484c8828e571fca08fc7ed43e581ca03bc1f2408b869200ac193808a931f014c02c840107b600a401180270752263c12287798812103472d43e5818e01e43bc805d033e072c37b86f92362046c12284cb07ca3fcc7f382a7147d091672b8fd3048a3f923bcce311f26102c7c8439187222ff215dc2bb0d2206fc6f8817322ba1de4726839f025a38c41258f8a9c9b0aec34886830a5a19345fe47799be212e48ae837d0a9a128c3bc4ad9899613ba161c27105460b0a3bcc19f022e05cc0638e6303961bdc8fc87791d4213bc2658e57062f105c90e42bb8a5a031c8ae8173037e37c432685110d2a0df42a682bb1d421ae437c81cb033606840cf8e4d1fd214b425c856508da12d4326815915b20c4418b854b128a18fa726c387025a3e3a15dc52d018e45740b98df10c9a1444883869500a60df42a68ec70342072c37d86a905763b24728827104f2393c9278e4c9d9314443268ec89d9f0e9c22e83ea8577144415d8ec9980a394a15dc37d05763942763ce55070e394a750c02f00dd398e0638e5b1f2600bc0cf8ecf039537c60df915d0a5a13e40ad856502a612fc19381b91e09263e02a802b079a263a66fc0470442086c5a0c5f70b2529c60ff822e94772f5c5c984e917d5284e071878b883e01d23a8c3ab246117ee3a885fa832317d40c842fb85f61e2c02e8a1292b305cc7f745538a6e154a357c6af12b1263e02a82228f7b1ef487f496180aa478c4a7c22d0435251631c851f0a460ee4918478b85f20bec0d5811a8bcb19f42f245398a7205a48ca878a926b432c25e493183aa0dbc1ce4735869e1cd223ac64308e9249e2fa8f029227143c7eb48fb8bda2fba020c3a50082002a2d5c03101d205c406581690b5601ba478c1ad09922a0a46fc4631e7522f606e8063037629c2458c45d074e0fa2447c417156121be074819d02d120462a781a31afd1b4e01886d28fb706b44c747c188520374334c55b18d9179629589a0899f43a469b42398ca63832006c86f0f82133c0068669122608e40a6814709b224d44ac87c30ed21c7402c80bb00ce019444788df064e13f447d90931db620441de87db124e3e9c1bb88b1064a19ec36e863b0f0a082410985e48fb744644ac47c185da133c0068669122608e426c80590cca237c0a384fd029a0cbc49a89590f861da447d8d3701fe20443298351126224d449392228473136411c89590f861da402c8f7111bd08e63e0888f12b21f0c38e865300ce019403182d1117a43fc731820901f605440df90c1056e08e23e0c06700ca1f0451d46698cd225823e0c2d9064119a6006850721cd02f63a991010235003600684cf00ca018c0a981bf0f82244c49a84e31be22562006c4cf10de003433480bc8f83448c4b04669922619a407d893500ce01940878811224625843298e6312b20b3c16887cb111e1d14193832519be22f2334c93500d2019427189610cd204fc26484c70a9e3e5a05ec00d1226133c49a806500c602f4271896122a2043c8798158817b244c05e80bb0a923a843e0400d922621bc07d84cf126a01940318019001a2d0447d81151a6e1dc43b787690e4a1f243c887db02b206fc75085528fb7244c05e80bb0a924894458834d12b22584334914f0656249c1bc8ccd0c7a0d023e0c06900ca3ec485284cb213d133e3178945099e1f6c49a8b410f81133e26787c109b2019403190f302a62514334892711e218bc00c800d234204524a2c9350f8225144b047c18f82253c3348960929f244c4a787c112c13a860348065213a134c7d7494f8cbe1974447805911be141c4a7806700ca3a847d147c18f82249c43787c1126a3b1c2948ec9212623ea764c5351d913b1e76387c09d933b244084ec78c5e14d476347c18f8224d2764c62f1999328e1a6834092d314c465144cf926a3b24267894589c6244a267c4cf126a3b243e0c64f24451b6e0b086da8c1703fc67745878a62043c8cb44cf92261f0426789351d92138c493886f0c82193c316862f00b2256446f87c30e3a1da430588b10cf60b4c36e92250f72082407d8969102214ac7a988fb1db615cc1de85870bcb17942cc89449ea7130c1e789450bda1e12305cec9126a138c4ac87c30ed2016446f89270a6a21bc310862f199a20444b48d370c1623ec2f285291e0525a607d80ff1ea623ea3e0c86f126a3b24327891309c625643e087271efa0c9c44782d105f608f44b44f7d92263b2449a84e312b21f0c3b4805911be21bc0328faf1ee313f449a806500c623ec69b80fb01fe05440ee88109ea713f467242d585aa0be27a2c0cb038a3b3e8fd806e9d93258491b90e69d8f3f0428e4ea180d2019c26984c9129e) (ReplayFast.packedGroup 6 0x16d44bc85b505ee02220d5c089010a06ac292862f0c7218f42da82f79cfa19b44b241ab81121e8c04285270a4618bc31c863d0b6a39f4241866d1282172c46e40bd817202dc04280810046003c05e81ab1c0a390c75490c50a92113471f848307b906ae0d58088839305cc0e341ab817202dc042801f024e15242a583150a4e235c0e940bd8112021404180bd1c9e3a6c71c8e9f0a1e06aa05ec0bd011202dc00f81c9024e02141828eb4839302240d580b7003e10dc0938661060a19b44ab41ab816e007c09380850cc20c1418a81d30c7214943368924817b393472380bd055e0a8c72486051c7502f60428e43074e38c4231850f010238142ce8077035610f422680bd1cf638fa0d5c1a908c601843ad875d039246fc37482f707e23c9406384c71c3a38cc0a08e44817b19740428e4301023814011800f089a38fc1ed914d07bd02267268061010a020403b8023001e020c4b28cc319da02f470d8c41035638c47028e391c8e390c287846301121eb4724844d1c8238fc21183da81130ab428783350ebe1d740e487090dd20bdc1b4816b011200143d74e1b817202dc2a489178cba10d62ad91228357330c40e8ced017a06ac2ce8061010a020403b8083086a3b5c70d8e5d1d3e117419a82ad122e1d3c8df91952382360406381751cde04fc7174917810a3b5c1d3845d0046003c1f58401080a0f6c765443589a6245a05ec59d010a3afc72a84351c7a02f47604435810a3afc0408e110cba008c00787a30a0210d41ee844d1d751e8e05c80b70a9102f60d280eb09a602f43d14ec986be39460418e509d8f020c1a583429ca30d241a14b0f8f462c3c1b44e4d9ca239344b24ea9817202dc2a54e9d866a3af273ec0b701060c0c4544e4d8cba19b41958021045e3a2c0078e4c9cf7008c00783df086e43144924e639da616847454e51801e00841188e8b1c9b08f41108e7a9c8302e436586029c3f020c74c80851d9a3b4c2ed89572042252a6f8c34b2409379e2fb83d51f0136e685d840f217d352614391ca991f18a43468689010602047a1829d04e931d60fb8c8e983b05740ab4ba98c9219345514b8b84262e525bec21313cd27f654e821113f9291e8cf820f148d186e30d82e495bf192c3268b7d042629f2566c64b008e08840fc821d0d1a1a2439d86c705391dde3a68776954b192c3268b8b042629fa505c0a104410fde1fb88b093cb07942b249bf8c9619244df89e4940f19243268b4f14f203fc4dc49f58d16075c0dd85648fab01243ea49db8c9619343ea49d58c9219345668aed09d2120c56f49bf8c9619344df84e913b526de4d886491782192c27584e90b922ea42418b549363192432689b1170526ce20f873a9363192c32685c916f9267626584c91bcd264e3308324812b0254150498f8c9a0d4c60e498184c20d124bcc30f045d25c62fb859485ab08a416a496b80b625aa12cc6870d060a6412c496b80ba018472049358d1e1a440ca401b8052008400d8013069a2d92424c1f71889201e326867d0a521a523fcc4f909891fc6347869305391de629889348d53010c4c9426389264442122c6a9048a098a37dc53109851aa60bb82628d4705dc0b88f008b03422c2d190448aeb19641148d48896b11ac1fe44958c8a1c1a21ac4f7224510ce219905d0b3e4192219c5a30b4242f2218c43102ea05c478e44319e1605dc7e342c185823bc2133c2671dc90f965038842872328641c3c01500e90bbe77a8f5b02e63dba161cf5502e63da2160cf6b02e63d5a133cf4d02e63d82131cf1902e23c1a122c1751f85073610782111549023e0478a65041e282a047c213042227d2045c84901810166019806e80730f940df8df122ba021c64987f112f226c413180390012188c8c982c08073099c29689b10c9a1a5488381bf018e45741228df107ca0df42a681cd0dee1bd435f8c9309061fc44bc898f09721bcc8fc8f030072098c25a85230df61aa41c3877900b2484c1774059818e10c40df839d00b246c425c805306fa0424193832d05860f6c045858103de023a161c0c7005208bc3fc82c3072110c6049896b12e200bc21b8e7c811f021c2e98f2b237e01e4047843313aa26744eb8253086a10c427283f1202d10ce33c84370866201c4f78995130215d434f86410caa12543514387870e05623bcc59d018e06fc1be839d04060bbe17782c30ef208fc74e84091d311de61258e8085df0bbc81f840d1d05080e11a82310616080a1c8cfcf1f3240543724267936214b432691071e0645e2131c52d0972193413386ad081219d201ccf030072024c136827304c645e42ee8267980a0562131c039012609b4133807913661de41c88e511d523a9c13180eb074e36e4741477984e609b410480870ef2098c2e9840b20dd26c664981bf136237c24d9cfad1c76102c7d549b18a5a12e42b286910c9a11b43418bfd073606ec25a85230a95266e0178092931f37c425c84b512d125e6241921c92cf03ac08d47f18fe21724122848307ca06fc6f884b922ba259a3f8c2450906324c3f88df092cf0564087832d13711fc629684b500a603ec1de864d0212043c3f887f312f226cc1e6802b0be63c0c4cd8523244a26c43908763040e259c4db84371df92566075816885df031c1218ea31ca20bbc71d47f99f36407c7e882ef200d1de6750823b0ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214293855d0a4117560408d7889eb13d426f84e9121113d647384e311d50d8e2f4892284f709ec00b836309cb172448d436384f6216c49180170f5a0d8c48184e509c6232c27a891886c702040c787fd06c63c5c2ea867705de13e448c878512051eb600b86410102063c3fe89230ff623a22b9c5c1119509ee3de88730102063c00b85730f5a20243fb8081031e34643f3827b0cee190404191b90e0a1fac1ff8839064e1fb41698dc706ae0e7415b820f04fd1eb62b98d190be6431400b86411e2e0d8c3d688010cee17548dc87110e021dbc88f880501fe33a45a984aa900b020c414887b04a620e444c4801a18a005c7c288f48f5b15cc86280170c8220043d6883b11e9200668c800f004203fc36b88048ff703fc3d645738ae620023fbd0c50fee137c3fd4801802e02040c790c50c82200440280ff0c1e1eb441dc4df121d201600b85c311e5200600b85c3100915ce00b8081031e43143328641001e00842b88209100219dc10d883b0fee17a42b9483b8cee020478b83630f5a175407f82450fc20cbc05e88989003005c862880911ea424c801893309d6120c46c45738ae61fea3dec081031e005c3de90c5002e200441d80ff108520ee41d80169003005c400883b8b92218a400c80106c63c5c86280170baa20ec421c5c911dd1d864a389390a061d8241dc6770c821c44380876f223e20dc476890a906f123c26f84aa9003005c2e4893c8fcb10dc79a42ef9ba60bba3b0c0170b8e238a1b1c08501020d8c3b08fcb02ee3c3a3dec5c910011eb63b08f170172020433b85db0baa3d74380911f05d608242b886028ec3021404083631eb113d629684f50ec11e6e00b85c90b8620dc2b8883a8e1302040418b148dd313d470c46d7843615c22efc4370bd2177c2894017802e259221ac0b9016e021476a4017802e02e4011843502bd1aae011910488b3090c1258f72886b02e40118017220a0d8632e913c86bf020400f800f022a04fc0ca42f786923d0a113c6310c7616ba044c09108b1005e044801712c9022e1138f4a80ef3c4c7de81751ebd005e8a38017016e02e4057808b06be003c010837900ee3b1c166821b0a2901de03b8ea906c202e405b84350a9101de042807706c2148429380af017244f4245407786be005c05b80b9015e022c12186d706f2021404180771faa40dc81a850f114222e41ac887e80ef0d7c00b80b7017202bc04582430dae33b41bc8c4100b60214040807705ee3f747ed8f011f123f6422f840d018a134c15686ab11610bde676835f016e0de41218017017202bc045808505ee41547cf90530a1e134c48146d7816e0de4041903920b20bdc7ef435f9f0e0d7c05b8f870106394489d88a88a2b090c1258249200d0e562498514811302248a3896487130b647a14255817206ae3018608817b020c16c8344811b05d478a40898112023405c80b7002e02bc0458f630cba2592046c08d011202f4057800f0106008416685f31d920d7c1c491090193086c31d8594817b02240468255010602f41af8ec7068a0e2c0d586310cda253205ec0890bee023412a80b901920e5405e86030356387a1cac081224619b489e8147029a063c704879a84ab09542fb80af001e008403a8d190192141c89e8cfb0c5a095e8ae8cde81930204041888d129a0cbc4368659045203241688ec706960d5c14f82f904121ef212ac0af001e01d412a82cc819302dc1b980210466223445d88af129a0d642c0408d811a095c06442c19e1a0b0212bc0b7015e003c03a837904ab48dc4b240c98192023405b808306f222a40d5863122a62532064c08d004208bc05b80830ebe22a2046c089010a020403b8083072a1c2444287e5111a255c45d88430dae33b4457884706b2395474b8e111d7e3a8c71e825504ae032422e83a7034a03ac51f918b086e1ba404681688daf020c1a186d70d221eb2421c08912ae19dc45d888d010600844a6823311122244457834706863b1c436863b0d22210c2ca85eb041233da448c84706b2168c74348899872168c60f4885811202e444286030be618220d5c0b90c06008411981ab1cc522162f987f2908f020c74c8e9d1cad06ae2d181aa8fe715dc32e85b50f5b455c7fa479b900a17143f9470992ca1eb438480af0102020c4488359110a211c2fb8297053a21cc104836706a644f440a879b06c20584495488586b225740418253057a41b2384c8b501060d0c76386910e111eb61ca88c08e1302bc007802100ea141c10d8cfa872b02040418e5104ea17dc1a7829c81130224384839512c91d7e3188e368daf020c1a386d7231d0e5605c80b7002e02bc00f800f010601d4045913d0a0e48dc09386310cba19cc1bc8347028605241ca85bf12a50e56040818f110a20041ca88a28ebb3b8c2c68eee86c3021431783610eb7149c29147098112259432f80af001e01d42839140887b094c809408981120fc64a985bf128d0c564688e70835702e430181aa85ef0cd445a41ab804208cc0428e8d010606ac749859f129502f631880b7010622a44ae8ced004208cc05c80830c0602f40d585a312a506ae74085db1d2502f60108233010a3afc7218e8d08660bcc4444089816e020c04480bd0c62198445440bd83563aa405e80891c9a02dc04182f70c7622a48a28085124a255c48884d3086e3b5a17bc0890042) (ReplayFast.packedGroup 6 0x32c88086b909ca3a848be8c5e80b3092402040338ec203bc02082c7059200cc00c801f22b20164035879b02b10166083848103d900ce05f876101de332c67a864b1cb234f40208019003e009434586270f5a06ec6d38dc10a3e345c06580ad1b6a016401986b303e246746b286e50d2f0bb411740ad8c96193405640338082006400f80250ec203bc3258e591a7a33d43d68da71a2e032c665807b0066016c07280590d66467434b8905074a36dc8858dba8f5b1884314831f045e08ec6b247618c52189c2e987610032007c3cd915880b3139402c479b8c92193423f84810a111d863b080410c9639641248d528f0b192471047618032007c164874b018218a431385d28e971924326847f09022a8a2e7c4f5136d151e65e84cb1a9513d6324864d09ea151c26d84e31509151e27a86490a8e2a9227ac64b0c9213d455284df04262f6a27ac64b0c92193426d84e31715026e3258d3d1b8a36fc6658db71aca132c2d28a8f04262eca020c2c90136010223cc4cb098e33720afccd51bca26744db411988f2057a04dc01100ea192c72c8019003e009431286210c9a181420f809b090611fc21485af018208c409081191a8e08f46b641198c4218942d7864b1cb219243268119197a354c6a583dd099628ec1e289b08233189431085af0b1a04641eec3dd0b42168c6f543dd9afa167c6b741198c9619243268a3b047a35da020c2c7059200443258e5901ca009c012864d1836183c1768123181e181427284f5182e067c08c86df0e96010424183df186a16341ee8231047a30821eec64b0c4a1884326859d0b5e173c20e8c431d1e45bc56f404181ca0b1c16480110c1e048c60782ed09ca13d460b819f02324404302805d0c96396460d80270c4a1884324864d07ba30d42c68a7716da234c10585c300822da461f86c90b5d13d6307864b1cb2306c00880270c9a13d41ee86d7986a16345b744f58246006400f86210c5211fc6d381db063e04fc27a460f8c920cbc61645fd828e30b22e9c12101f1151e26f8a9e89eb18a431384f5036203e227ac48303d9139616385d309ea151c20086250c4218a434685f50c0a16bc2728dd9081210346ee8c35029e1cec09c85610641139620084e48ac3373c51a829e8a8f19241978db71b6a10348ae8c2c89eb151c2e984010ac20a3427a8d47049230d22b0c5470ba610042b0921d186915862358401220a15cc14285d30802192c32683d70ac1174e20985d28bab11ac092910500461e722e9c649058e10142e9832f1b6e151c61645d3881e101420086250c4218a434685f50ba630ec6f28605029e2b3439d81390b5e0c846e7829e8ba710042a386050ba63024364844d187d174e625864b0c920a1c1468c25183616348ba8c3f0bb617345f74573805200546c545618492351a2a3c40105920e4228ac015143113d602789da89cb192c32683d6895f0abc2fe44ad800e0fa222cc459048608f473b4459a0120924742443d8ac21eda21ac1d70ac90fc61f88e0f0482382a1f8c24304963cc21f2c8c911990436086821c87c3035c636439387263fe41218e5e8727092411e8e6086c7151c21a80c0862b21dc22c82411c45078e0f1851506290bde2c68b4884f72b445828359165909565868ad706b22cc20f1c247049208f474141958be20a020bfc46d1d5a1522064c0db0173012403a40af8a0a150200bc0af02fe17cc064801704da0b3412a801702fe09b400780210dad005e00b817f04f6032405c85cd05ee0d8c0ca8393115506561c98895114a3d441de83cf0bd206540f14393816e02f41bc8ec686c7003c010821b0f350bde17b85e912b90bde05c801704f605fc33c864112a615c410487e110e5032668c817f0be6032413a832704f6003c0418021043615c43cd894b10ca2294107843c8193003c01080c905ed09ee2e180168473105c2c941e39cd223fa0bfc0170b92251a05cc27b02fe078c05c8362832b226426f889c8173003c00f8115110602e405b8023032a441424185488447194c50d4195801e007c08a852b010a020449a85230c72005c0ca8353107e0e4c2c983e50042088c07d834d07c218bc2d784350a9a1d841f88819105a08e441043f18102020c30285d287cb02040ca8353002e199427a89fb09060f941f885c709d623ba1f8c85111aa12bc4634393801e007c08a80810a5606541a68393010a148c31c848d126a03ec01183bd07be2c8c2ca820907e2120c27a43f187e20bac391876f095a239c32985b687e31904674885487c3164c1f8436384f6078c07d801710b60f8410482eb0e461dbc2728f951ea20d8a272c8e901f6008c1de8fc91232120c59143e1802e1394007801f04f6078c08a817f010224d400b8ff506c7170c48f41e3802e431427290c504f603ec42d80170c82248c33b85e903c6082448641e38be6431400b85710b36247c1e7857282ff09ec07d801702fe077c0c2810f086a216c6ff860f11d105fe13d80fb016e02bc00f800f022a3804862885b02fe34642fa81ed0a5a078c1c988a105a60d8c87d417f8ffa06fc417883f012205fa13dc27b1256005c86287850f5a0f8427a883f10e6431440a91d111fd0f863c287ad107e43140df80171106175429a834d09ea0e4c1f087bd1efe24223dec6411a090f8632083e110bd1eb605b80af1a3207b41a985d48f0b)) (q (ReplayFast.packedGroup 6 0x19c01786250c4218a434682c90bea16bc51a85611b9e08c411a8081002607bc050831f160e019424180751896303c61d8c470b3e134c5ab40a1829e051c6078c3b12d6306c6128c0d007a01f407382370db21a6c1d183a7186a02b461f40658606355c2148c2c8067026c03381bf0066189431086290c9a0284032860503e60554022811502be284c38485af046208d4014831f1cd62c1c6658cf51b8a36dc6dd8dc101d6167c08f41f38c0a019c3128621045607cc5d4847f083e01042d78125046907ce3028067006618941638785024a005c020879d08fe0c646a64065837e01940ac40a1813606fc017868b0c961a34324864d058e0cbc184830308ce303c0a98c3106be212460d829f04da0a1c61281f30142304a14fc02f0c0a306c0df8c430c961894310868d0c9217d42b0829f0b5e1e742578483082e13d423c8c34895f1a2c314868d0c92193455185651e5a3c7a233c09b0c4a188434685f508ce1814257856105ea16ba257c14322ba32a465886490c960a3439d8c95090613d423cc58d13623a3c5db446782861924163809b065e0c0c184826d07ba336c2578dd100ba039c11b8287051a1b646c98d53239e01f40f982ad04b600f434d83a10c0a39ac6fe85db1bdd0f761638649065e0c2431286210d1a17d44db860505ea16bc51a85610e76120c2e7854685eb1b3c00a8a1282bf192c17a409b805e09b404d8c2102be35dc6b28143026e326466089b70d7a132c63289b31add057e0a78d64813700bc04d815f00ca04ec616406580ca0b1c017860f024a01043a58c4282bf026c0958137194206fc04d82c7025604e4115813702be36fa115c0650d16159424081b90081057e0df868b0d1a09b42e78d3d0e2e0a140cc8c6f1b0605dc61b89bf0d821bfc2df822a813709b404d846702be0f740a78ccb0d7a05140a78ca087bb053c637415f88ce026c163826d02be0f721fcc19f099604721eec6210c521e1425781430641057e27284670c0a18841fc80630c521d2c02080b707ba0c9445e815f08f226da1eec6210c4a16d43b083dd13a9119e1fc809b005e188431482c704da183c6078c3b18120c840cf86bd181a051c62184cb023a1b843ab860509ca33fc62543f9813600bc34586210c521a34324864d058e09b4233832f064a0fe46078c090d7a30341af8147188601a431286210c0a1e7458385b1189627d462385a10992153c5d543f98c421894164860508d6107c2d88075002a0fe2257cc8119b61af46584467805e188431482c9058e09b4190860f18de332c35e8ca1008a1e2a04dc09b051a00bc11e89b31835026e30286210c4a16d4146802f095e1cec2338429013512be11e8c1a88cf1a2c34682c900c6010c39d814308fe01045c0917c81431b9436c91cf0f5d00be124802e80b3132c4db402f8bfe016414285730c9619341ef864b00b23e542ff80a109ca00bc25786051912119c2328c851c2a30f2257c4e5005e0b1c05080590bfe0a142b9826d0f4205bc3d686050b7212bc6fb84671be512be230844d1bc100be2ff8059050a15cc050802f095e39ac63e44af8c0a3224142862518d2192c7ca86210bb612bc3ce8c790b5e167c51a89490ec211fc02044af8d16189c0da8c550a3e318c642402f818a17fc02c82850ae6192c7ca805b005e31a463b860500fa00d46448e6b055e31f41d2806f0d661d343c68d5103361e7463c402f8bfe01641428573014200cc16482c704da1eb43de844d1b1218146f0802f00de1acc3a384ae8f7b00bc03c805b0c9a363c3028df7055e01bc3d086b302de1e34713819b195a07b424187548f5b1a2c31392310a3e111a02cc5ff0142016c34682c9058e17d4136829f18be020c03c80c5005e139403787a10d6605bc30280590b7235646a38d55089a119c6a7846902ba32f40d6878d056a0acc6a18d310366019c8b4479b809604523aac64b0c9a281c2e48d90815b013c325864d015917fe14682871a6a0284302805909ca356415787551a9611942ff4755851a0a1c69a80810d1618a4313806908d645d461e8da7068a353c28e8d551a86499c67345ff9a8e18146ac8d4b074635442cf85ff0ea9028616380a101960314685871718b10f7e02a83de83e3014c08a40ad87560f7a050c2c700b202846858d1f0e2e0a1462c85731cd6113469240a180b2139430286250c420b1c13680a10b6216bc033846b008202b420e81f11a8e1c5c0fb8c3318ee01443d08177195107c60cd805b006a07c4143828d1a6a356415791751a9e3fc403741f180d607c40fb91571866014454841f184da317c3d0817319cd02b6235864b220a1b2401480150442351c6a780ad050e113462f40ad9ab2192c3268d3522ea353c2ed8b6b078a2d32050c4e50c0a016c32586490142019c51a82311b9e356401481ef1a6a02b41fd8d4b0b3e07c2056c6051ab20abc03e826d08fe39ac0208d4f0336176c23092068143139430282c701421c5c1428573015a0fec3b0c64b0c920f740f8cb710b922da2056c05901420a1416387170ae611fc22182431ada31942268d7280b3181432586250c4219341eb84170b5e01641188fe30143090c69840598c96193400980a08083192c34682c90bea45648b480811f7500ce325864905920b1c0088e5900821d840778033065e04fc08382ed00b232f46738d0b0dca) (q (ReplayFast.packedGroup 6 0xede03d82cd1dca02b476e81a507163ba40cd83ef1de2037c07291ef1dd6132c11f8ef5029e380a17ac38b1dd20b3477280ad1dba0bcc17a438b8032007c0019199023f047c2378ef88633047c77c846f0006047c77c801f00323ca406042f583360b3477283190032007c001845b0182037417a411f87de3bc41668ee50b4a02b476e80e50032007c00183f9076e030c0cd811f01823ba4179846d08d23bb47758ef71de60e2c4538b0e876f0b3477283b704823ba21dbc0ad1dba0b3477283b71dd60bcc77683f90006202a1dbc3ef076e3bc21fcc3ef1de211941668ee50b4a02b476e81a500f6037c07282ed0d4a047e1f78ef1015a3b740728019003e000c06180c108da11a477b811f1de50b3601282cd04610ede2328319815a3b7403d81a501ca037c35242cd8032007c0018319015a0fbc1fc82cd0b523b740d2807b1de2017406f80e5004e004400c801f004a000c6288c4f147e44041db87db1dee11ec2a5849f1cca08ba1fcca43044e16bc31c80f887df11ac0139105083e380c1f7824b1dd10fbe00f80030f390ede012869686d30da477240f78a161122056c0f71dca090c0564369800609041218ee909ca380a18cc45b04ae030217ac23f1c050b3600c801f0006030c90a429f84d63d0413240f7853e03da12bc0e301ba151c77440f7804a08ba06fc257004a08bc12b80f71df20ad406f40f788de095c00c801f004a000c06080f704d63b9c1568eed0ae6145207bc01f0032095c0138011004a3144627920101ee08c4159c5a908a503de013833104ae039400180f7093e3b742248edf1de6180c2ce85ad1de22c3c2a58ef685573d0478d834684af3b9400c82b31df2000c23782aa846f032c037422b855e28320d7c0dd08da018c00185d4822f08f41208ee30d8e3ba2001c0031dca02cc11b8e0304563b8411e8eeb1dc6053c1b381371dea107c12b8edd1de21d4c88080031dca0fe408b81ae815b02b47014257846e380c0018ee5080210a420f84251dea3bc477785a307da131c2658ef703723b7211bc00307b908966e1826a835f0bcc776419b819e0334770822b1c05045e0cd81b703763b746b887c71ded037e11b8eec812f02fc05984210fc601d2001c0971dba02b4001409781be025c00140df845e004c059800300ea107c778822f000607dc11a8eeb029e3bd4265915d0eba47345dc4097812e08b408b82251dd2091c7718047044215dc12b409784563b840598a35046208d477182ed048e3bac774814f064e0b3477a83191de2132c1fc86e10eae0bd430284651df1000e701819b18a2313c1f7824904963bdc7718eeb1dd2455c184830305fe0bb41858edd1dda000c77080df1dbe35c414286e51dce1b6436f8335232a025c1b4816d035e3bcc28583b71df10fbe0dc81b51dba000c77043eb883a1b2205dc4d307dd000e70180cb033602ec05b8c51189e17fc77c82491dc63bac0fb9157146a31d418582ff05da16742d48ef10c7e103476f8d710dca373437091011dde1d5c35c831f00de127c00183eb08ba35ea2ffce0301963b7c2ff8e030d823bc4232860f0d791b0670186c10c1f07dc30746c181d617fc70186bd08c23bcc30783b1033602fc701915705da3734777841722091af6075807b03361ed22ffce03055e0ad41548ee71dda3ba42ff860f84923b8a2ffd15706e236722eac017018111e60dd84788b7306dc09342259dba08ac06d82310b7201d411280db00ea10041158ee105da053c77a915d142618147778ef11df20e8c1fc91031aa116e677580491dde053c77a840f008e47343ae807116dd128603383130c7e0ebc07b90cb09410e1e20f838721c515ce12480dd1c05151e1258e028a2b3bac8d38ee289cb018c06d80c0895f0684153878c85570a941558ee923523b9a23cc46f1ff5119e60c86ce87bb090c772435f87621b3a18fc3af1ac10c660ff81f7052e004c50942f59e764574777429f86123baa146cf8300e9097612182491dca455c7714245855e1c2a11bc3031dd508ae0a48eea83e7053c775415f88ca351477c40ad826e3baa050c2451df501a659e8b2106b22bba020cae916760d6458e40338926177a017c02f0066028460b80ad029a04cc6218c0f136e132c2648c3b188e01a402040ad805e30b4050c0330c920b1c050832f1a2e02b40a58784815b0b1c32480a1065e00cc68b81311996018c4db84cb099236dc6e08041836a0102050c0630066188431480a10292053c09b8d2919720f744db84cb09920c946908d2b03760102050c0331a2e02840a58dbe814300cc68b8063136e04c40198d170c4218a4665831f099613240d98db71b82010623b804080cb354c65e80591a9500ce01782c9058e00cc176860f00ca01140958075028a1e14324832f1996192c31286210c0a107c6e28db70b5e0972032c2c7005e00cc176860f0c920cbc0df868b0d1a09b46508065033231bc61b86c1237e18148ae84e51b8a36d43aa841f1b6e026e1d18d5080cb0b1c324803305da0cbc017860f051a1cec69e84830b9e10a43c240338066026c01786250c420b1c3028065014216bc11a8139061230b2050c41d05ea1754307406589ca00cc04d802f0c960b24163826d00ca107405680a11426276c36b8c1a815b0d9c38b815f181e302402886bd1819028620e851480cb139430280330136) (ReplayFast.packedGroup 6 0x3ed245ac2091a2922be4578beb0b962dc2457c5c50b7e2db230ec63b0c6218dc31e8f230b690b9e3eb82e70c2e18748084597a24618b42cb48ab8a621312454c62d0c5e13ec66248a78be613fc67d48a589fa06ba451c57b03ee16523dcc2d30e3a1b743dc82090ace3cf2045ca4713f901de045807702ee05c477f48a1a4122a82137c26f1e4d0c4e189888d0941227603c807f1e1d22661a5833e911307dc44482308fd7194c3f54895912a134c26490aa912b42b426590b291231f8c2604335866a2bf21e3c4a7007e0f1a446c67d0c7e127624f849d005522268ae81f7008e08842bb8cde8ffb18e43fe40f381e6356c1104885808e0882441c0f31c4d21fe71381f10b3109de195865f04ed21ee026822090ef19ec593487387ce0b02437c64701fe2432436c49f01f1219604190f690c713243c747fb8ff6269242fc53716b917768d285dc90bb40a411e904690b708448bf4855952a137c54348158bee205410388f890a7131c2648fb290a318c431d85b0909b2b7452885eb17dd212616e82f0908f0d4c4f942f985f20e0a421d0e921f120fe2f489c09077277c27489c48b8f0a8c06785c6905f17244f3482d865e0552414c53d0ba9208640c8152902b20542c94819804e005408a4815995e08642cd480b840e487a402c8050ded202653689a501fe2c12402d1b10f1d1fee3fd89ae9003444c0f847fd81f228c23fdc35913311fde07f8f0885632a744be81c114dd0ab615882ad20650ba687482e8844b18c431482248fdb03d42dc42258c6e18f411247eb8caa2b5a3f3c65b15e51f8e0848111005507260ce81c88daf14a436b46bd81c21af22d5c19d0b55114e01a845284ff17ac13f42598cfe09623dac41d0f691c2e27e870a87df18941f7431986560c62146c0db05190f862ac83e08a77464c29d47bd818a3a820c8c2c703211cf626388de8d9b05c44374699864e24c2341c0230f7907d62fa81f48bbb14a4655453d81ae31221c7c6330c5616bc341841f0b6219fc8d5867d23c2002460a84830a821adc304838f0ba20f8c3668699249217742ed841d0d5a1cf429e406380c62ec230fc6450c3d1f862fa8b328c23191c30847db8bda43f23ebc64513c51f1e2f7885c8f7b003c4d641f5869e07d23dac46b0b811ebe1a4920483f3087411081f90fe11eb620b89d283fb01440fe41c9818e07223c7c1a512cd144e138899a8137101404d43ef8c5a18ec31983ee88b71c44734878108b6144a3c5c51505411e162468639245e12a23b0c4ff22451d762fa898e85ab196416a4755846228d42bd85948e9f455c3a5c3170b651d1e2fa82c70a2a07d223ac35108e91c2e08886ff87a21302372c33b024d0b361a88d41059905860b0878e8dbf14bc4f246d79816324c65546c18c963db235ec46f1b491ac62fa91068d4b1934697425d869e097234bd15d02a5183e59680ff135d0a0e04890d3050517fe1a685e48bab0a8414b834b04d5171e03e92068b83158c3db45ad86d6389a2d2c6451bbd0be689f82f8822f045c2d84573837215222a3cb7916ce138c5ae42cb8596030a28ac21d044217d492a44e5833e071a16dc63b05ba0b6c47c8fa4810f021c1388c9a88eb0c9c6fc40a78e9e1ad41f480a700dd11961ac8b2888b7112c3dd4453882220448fd8236884303a436943f98bda17a45f8416d869e05b21eec04b0fad0ee61dc83dd09fe2f021f7cc1907f50f761ee83b90a5214b426c83ef09fe47f45ea43ef89fe2f9a1eec3b909fe2fe21dcc3b9096e13f45bb85c70b822fc47a88bf487730ee4294843709fa17345b043b98a5a17341dc84fd16cd0ee629485cd09b213f45b0885316b90ede2e48b6e872f17d4739438b8772111a1c3c5e708e90da632390de863f403c1218e7e8633141c32f866e86170d4c0c94067810a019c8b642f5810a11cc6cf42cd86a2334212ec2c7072d095e07f884d096109162f8913483e709f426682e4835f0f3c26086391f49066e1a68ccd02be2f0a0b6c5f5100d057e796920a823f17245ee411d8376152208bc63b0c5a0c72061c3510735000e12b80028177100436440198bb60912001c0030b3a045a001c0c31c06000c03383dc8007005c0618e030032000c6288c4f048609247728ee31dd632348ab81f706160c2422d82ff01760c7c777846b18563bc208bc0c31c06090c1248ee5146a3b8a061c0c31df2005c031800301ba4852061c0c30b3a167c77880df81ba0e1a061c0c301ba005c031800308fe0302061c0c31de24574777840503e63bd406e83670eba06bc77b84c716ae47345aa40c388d6005c031801901863ba412082471dca3b8c02381f700560ea41da8cde8187005c00180db191a3b9420f81168177005c0cd8ee900061e7477880cb1dc23b7405d84cb1dea053477540bb802e066c774800301763bdc584846d00ce0da205dcedd002e066c77480030f3a3bc420680a70146037c06180bb00ce168c77240df8ea6440408e82ed04b9030e00180c3002e066c77492151df21e740608ef108d202b41d38ef2815b10346a840199dbe0fbc77880ad1dba037c03d838b1dd2066c00c8ef708c61ac200cc319059a02b452183ef1de2006422e8ef302be16d200cc2f51dda007c1c58ee90032000c0cd811f018202b476e81a500f6017406f80e5249a46541db82ed06f60cc40b6850b01d9)))) (q (q (ReplayFast.packedGroup 6 0x108c6eb4747877a1c2c54386af15291c2e30885e9173e3e144f846ff8bd22ab236bc5f31f4a2b0c2ca400d801a055a34ccead229116be40f829c8afb18ec2be45a9925e005c2c986390af6224229fc63b0a7d169e00b859b0b2a0f54492458b8be61d522beca35064914fe31683208a7714dc5f044d79f1a005c69186bd04b90c863aa832085e315ec3f141578b9a35aa006c665012e00742f98f510ae201542bb8661002e003449791e3121e08b401588e70fc60bc2006c0550aee1984325801724360f641d6850915460ea47b188890d5a356c3d8800d05fe055a23ad15b0f85119e1e4891887eb1274292439d817e180a1c7ccf108e641da04bc097060b17242e18bec84d3138c43d4117805209a2084c5c90b9a250204bc0170cc2042419381170906122424081eb01820dbc092869908ea194418786050b5e13e404b8a191032054208bc109022e181434c892b076d045e0848305002e045a187c15502b20114872430582120c9c182830f064e198400b897d03aa04943e24117822e0eda187c48b0f6e038c1ce430588fe0eda0fdcc0303f50c0e00b80c0855702cc91a41e99d5e092481341d3869e1d1a08bc36f12f904261db81171012042208fc153060a056a084c3b70556045c0f4860109fa005c24386bd0dae47846038109045a16a421d83030ffa05640aa88e722ba0eec3f14109822e005c1db82ab03d218042438c0709fa047c3fe81d30ebe24d408486fe823f005c1db82ab022e07a43008487131e301c27e86d712fa1af4302848312f2193433083e30b4e107c20b8a9102b247c407d83dd05fa14ec31f848d10f6047c271858b09ad07a61c7892b024a06cc27e864d0cc2005c0f4830f060605640aa846700e2042449a85ae83d313f400b85b10b6618e42bf857d082e224208bc3b70556005c08b83f50c0207a40dc853f0e1634321fac3f50e1708b427e84830a82125c29485231816339438581092001045e1db82ab022e13f400b897d0dae111409280090a7e343411685a90ffa239c4a584848ffb13f403883d1085514fe1f9843b132618f4385890e822f0edc155892b024a045c1168661002e14fc11385af0c7215f438587e30ff914fe1db82ab1256120c0928117045a25e427e801707e6107c20b87e302a613140df8869056e14fc43d84e3023d045e33081169257005c4be41178b6216cc42881170c720c94096892a92970f241dd458b962622842db8e0d235e162c58e46ff8c721bfc3fe492b9e22105c26044858c9a239c49541178cc2045a155c3b705561214404c017037625f2242c3b708fe12123e2c6510b5e107c4044485876e0aac241899b002e07a4330894b0f8907a62a4854b0182140c0f4848487eb0fd44288483133125f623f8837890e0302155c2ab076e269400b847f090e263c3e24809883a05623e2c979164a26b229fd0c112f90aae1db848308fe005c24380c1024a26941558a8d12f2190433387c30f921da43c3887b12fa255c08f8837091e155c0e08809130a14fc4f342ab8f8a0b6415549af92f226b61fc91ae92af17245cb47c5876e0fd44bc8641002e121c4ab898f164a26b433387c507f21c024d6c3b7134b120c4cd499d8bea18224abc3b7090e0fd42418979002e255c16c80c1024a266c33387c90f0e2c948d781bd037e155c2f48be49337266c43d84e31721255e1db8661090e0fd400b89570649266e2e48e8e933319842b983248d231a44304498f86e2030218ec2d9063a301c19044d789ae21ea4bec5c9167525e6329887b8b922ee2261c29910f60a721dbc5cd076d07f60fe84c287eb18041fa85b292d7088c54a45838376030229fc67b05a6160a141c5f10505121629385650a7e12124b3c22d03a5257633b8bf089570dbc06042e9891e03fc17484aa92af04940604859841221624a9c5ed0d01253627c852d0ac921a634786088dbf079406142cd83ca21a416686de88cb2534560894d08ca2bd24a6cb0106b22b2a4a5c2d903720aac19249498eba059a4a3c5f1144125062e18b688eff1dfc28b493d84a631aa49cc5372271073e0ad8157039e049a189c531144e043c27c81df1156013c0c9400d801a0c4a432c00d10c92236006888c893b003424e47fd801a1ff2448c00d112107f600681fc8fc700343f14815801a20523d7c00d0f5d202e006880a8d7b003435e42cd801a0b3216dc00d05b50bd600682f4926b003451842cb801a0b2a499c00d192d24c60068da4925b00346f8492b801a3992492c00d195d0d8e00683628ef300343bc4923801a2d9248fc00d1689076e00681da923700345884919801a2cd2488c00d1259243e0068c8a921700349004909801a481247cc00d11f1240e0068e7891ff00348b448f5801a369a479c00d22b123be0068c5691db003461e48eb801a2be2474c00d160d030600680c0890b0034242402b801a00aa473c00d2195161600690ce8b0716142c185890c3d238e2f785e71445237e33b8b76813f027c419804b0985237626f8b5c91b32d3c1e28b6c91af19e486d45a5891e169246ac0ff1789234e247861e91a31fd48ee48cd87ca05dc1f848cb8bee263a464d05b0b4642ba0c9c1931796063a463c3530531003687384830019225644a8fb69183028c03748bba2ee1e3a357c4df0d5e22ea2c2c585150122f627c8d2c9177137c76d48b9912a) (ReplayFast.packedGroup 6 0x23c8fa800d1992170c242431b85c221b2134c08f0249088e319806d22ba3e92047c1570906055c111831b011e33cc1bd8167001a0dd4332821d066e0cbc813826901150dee0ab8223011e059c006801706f611d20e7c10f09fa161c24d81ce88eb0d4429891f1021e07746138198876f17cc325911a8447055c241800d076e15c4047816704122c9418d885510de088c23a431b801a023c0b387eb06350dee05980b503c20dec16543b7a48e023c0b38b2513360eda23ac4e915c50cde00685c9008109166d98584844743fc392864113ee1edc340408f82ae023c6798f510ae20ef441982090b5a00341118a11140619041229221066e28aa122c97505a2182c07f84a109be1f5c2f48a368447088c00687eb02ae091455684750b5229f4271848314fd16a626f84e909062a2a122c64123a627dc392911f0b52137c36b8245139516a6910887d0d01088e006822314ba25dc52f89ff1b7a137c2d442238c8217ac4c58995131a19dc11145eb8dae1bfc56742458cee17ac380408fa48e023c2e48a52811f19940068245065e08743208e2b011e172455391d3041e1c9469f8680811f087400685c9011e26440488f26876f46bc32a8610848b055c1db82450c8217242a38701223e474c241860d15390ede12285471b1909161db86770c821c0488f800d0b92023c5328991048a0b9436e824d059e200c55b4611801a1724047861114c9151e2e4895c876f00342e48ae682af0edc0ab44758c8211d433344eb8b5e0a62250c0ff21710ede27585cd0e3e0edc00b800d0bee081c2bb8971125e379c47384a10412199456585470d0d1d1e3a38bde8e3f1c7c2e687870ae208247a883bd001a19043c288df0d021c9487f8a7a8f0b199400e86410f091e1e2f885e914451e1646f8a051b92262238fc5cd0f0a1e1c46f86410e3e172451091d314ed1e1e00685cd0b922b1a3c2c8e3128d1d7e2048ebc8e8f035c14e470ba13a103475b46ff8cee372236bc09101fe000a275c4eb0b9a2d42275c6d709d6237236bc3b70ae2082400685cd1be91a1e4fb8a7a8b6f2a1c4fb8ad08b532a045bd848f01fe297a2d3c7eb0cce1f0c3b48edb15ae1f144fb848f1529088e2f58222845b15dc00b892f0b26478c11681fc8b170d4c360457d809a01440cc45578aee3d8c1d491e283fb0f340fe44858cee2fd2190c2391ec507f62bb83d50909048e2f48bbe812f170c4f6400d801a120c00680970be6005c091852d125e07f419082070a7f239c250c7e315a507f600883d503fa169a190c09702460c840ab41fd925e192c00b85930c7218cc31681fc864317cc49786611ea215c42bb89608247199404b801d001a048c190815688ab081c414859a8643025c2f983ad040e192c00b86611ea215c42bb880100aa1b5c67e83a91aba3d8c709826b1112180419084890a7a03043f8829d0a461a1c2508d5b05fe075c0a84321812e3d441d486051c25048e04b8ec502ad018e00b88f9124a164a006c063001a025c09181db879e47c2091c3210412018c0ed8097001a005c16d8455102a009c73a8123020e150429f87b312f914fe8d681250cce1f0c3b4871d14d21e1407c4455824a46b40b3831a86d7170c5f04321812e003403185f30642165431c801705b628ca190c5f3002e166c22a88f880c7003404b85f300c60c761e784fd0b51018e0ed8063024b049440584e3106d049627484df0b862eaa031c00d08fe0c743a38097001a005c16d81db00c6205418e8321077a048c09285f30c96165431c86330c5a080c192836b0be6165431c8017102a03e459291ad0cce1f243c387c30ed203ec2588837235e155c41f81c116590c8618e83bd001a005c04b8063102a048c00881db05b617cc3af8321235a3cf4317820907a603ec07c43d38cce1f0c3b484b10ffa16dc37f431d801a005c04b8063102a048c01381db05b617cc2c986390a7e0c7407c436b890e263a18ec14702861f7a031c097001a076c00b82db0be60c742c58063077a0f4c8d6836b04121c2a1b5c6670f861da404b80170b2a2494091836b244221f48d7436b8c0e12c476d80fb10da2a247c289c680c719fc00b85f30c96164c91586390c5a15e41b580630fbe04ec243898f0af9162e0ed91ad06350c7604b800d03b6005c2f9831d07a61d7c79e85ad0b1520de2e18b8c9017170c5bf47fd8c222a1a2c5c487084a108c1b7cc1d02b50c760ed80970be6005c00691ad0b2618b42bd8487063608c418e431b964a47d48d74125801a11fc04b800d03b6162c0928017106d0496193836f024a0c6a3e2ccbf09511d7e00b853f02462492356c4372185076e006809719e615dc2f98dd70cc215c448c820908fe005c3af87c503b624d44058167164a1ab43db885510de203c26f8b0c8d5b025c00685f31bae19842b88919002e0b6c35687fd1ab524d60838a568ffb123400680970be6375c1de8cf302ce2c948fa91af1502194c5c247c5812e003467985f31bae19842b8820907a615dc00b82db0c961f143fe8207111a24ae8ea87b18f6221ba48cc41b11123d8a437cb9109c62e123d8c4e909be1ec45458bad0bd221ba3fec097001a17cc6eb8cf30ae21d1e10487468f8b025c00685710be6375c1e986610436228c20b8f628f6f292427492208f63449c4de470ba3ea1c2c5438dbd12d51d7e00680970be6)) (q (ReplayFast.packedGroup 6 0x1ff682c82431d811fc661784c08fdb3ab461185248fd74124231904e884f2d3c04689c28587109c2c9410b879e042c2c942c185860bbc20182c08fcf18e46f388e68a9719e449c453f8a5a13e429f88e7079a12f2273d18509ce152a174c20f05d10bc62f98e17114a24bc17847dd8cc23d442b8855700aa253a3ebc3ef22c6164a3e5c4371e8d1f2621b90308f3f16fc5fb4657945a03fc4b944a58c86129230ac4dd091e195c30f44a5894a184c30a879f0b1d1f1654f8ea515091de64c784de88cf119c3bc47c38c563f323dbc54115191ece0148fe08c1f2ce4596860f16b107ae0f587348f63316c0a68c708f5f0f44262428184220a021c1c52907051e5e454914c81e703c4079422d99a608b23c3c6471da111562fb8454824b0b1c09243f5816e0fd2101c2030649152679685488f0b2a5c41c475b81ba2f7a3a7c01304651bee1a885ae88c30d4c230460f8c1e29d2085c63902161bea04bd07718160eac04b41fb83ca14bc1a881fa8e8b293443f471f8eb61d4428f432981fe0ca430547098c760d0234bc25508ca0f9c034431f863e092411e8e90886b075c21a81b90d2d1c1e1219040812b17d404a46ff8e0e1ca42ba46d78bd223ea360ccd717291abe3578ad50cae2bb2357c6590cb62eea134c92504d11a960a6814f04751a8e4ee89c309b62732343cb8317320f9c5a746678b5a2362218c6430fb90b0e21882c3000519561df8b6e8ca7429c20490a88c8313744e1461d880a4222308cca71c69183620290aa8bd71fec232825510e601a22e9d0af081a3b0a2dbc5a10b3e414a1ddc62f0c5a0eea2d7c67d110d12963828b7b15021dec252435996322ce41ac8ae28b1316245f045ad87820efc5ca45a99cd614922d3d0b120f2176c85a42f385e62bc22ced22d179116265e78537177916165f38bd50a6e2f022a3c67d169514460ce85108a73382420582c08a43038c3d645158122361a03bc0771c11144e52c8d331cd908ee4668314811b0b0470484070862000c04681731ea902367b484071ed501de03b823b011913a6296910689c7138c2d085a32141138e824859f20a112be8ed874a892b40247998273206512165b0885f16cd072e06581ca848b18e4317824480730f9401c83f088eb42842d1905088c319f429586c08707125c1c183ab0a450fce39d82a087a71cec742438f8906007204ac70911e602540604387902a007202bc05714fa138c53f42df86963d0c3f182df04c244221c1c4971c4a33c2089c21321fd042e089810b12490b8617085d286df19fc4a44109821222ba19ec6530fcd0cde06285128643009c73a431180f62272112c33d04490c2e18887ec82c319ec0b04305835214e2159c021168d089e33b8386810f0adc0434223819e12ba100c67b101d055e9018922822317d43524097a0ee0e3c221408f821e14c4185405789d2421200cc08f02ae025c2fa831d060a055c047809700320d4c29880570c6a161a02bc5f52295006602b8157090e025c04785f519a600641a782c707a6004c8be81d28033015c0ab8097011e17d4669859d04da0034332832f066e0dd408886052122006482285b3083e090c757401994e208bc839802903de39ac8468461003104460068057011e0dd404b85f502ae334c19b8665065e121c83d811104021a4c1c184d9044608840fb82412089088e1e880510989080640f85f509d614545388047145104460068057011e0dd404b85f502ae334c19b8665065e41ec123902680af055c23f84870906025c047867f0222252402b4111802e0c0c48d81d50e69015e0478157012e00343328017065e088c302822704020fcc20e8317083e21441a2849b050e098402b88e71121015e088805684470d2c23f84870bea334c00b84eb04c20acc110804700a2088a159c0170bea121c23f82a107ba0a6c111c4fd06dd04860908a8c840329c411782010689025e04b808f0bea055c0068017090e11fc23a8815040e088c69181dd020e1cd43018abb0aee08bc52183208447055c0478475001a199419782230566055c23f86028567023c23a8207001a055c04b8017102a11fc332832f044608cc24288f305661c5c59f42b3a456457422c42238446081c32585f5001a15dc7a885710472457430e8585092a18141598a28892b00343a74485933a023a23ac1570906266c1c143d384d6130a1c1c547135d025e0ab8487012e11fc0ab436b8a46148431e8f2c824b0d3c2fa85af0321025e00687eb011e055c00b8475102a12141e98483024a0e0c33387cb0e8a137c1ab809706d644dc24a44df8696009c00889088707055c2418125001a1fac33387cb0e8a025c1b5849503820e0c2e18068892b29d48498b2c87a7055c24184750ae208247a883bd02ae023c00b8815004e110c0088665001a121419787eb092a0d2c48080c102423cb47a08931084e03ec441852512560f4a24dc34b1c0d12562b882091ea20ef459287b10b4e16da242c017102a009c00882070bea0d3c163917d053a09ac48d87ae88eb055c2418547001a1fac4cd86670f8620bc4ab887b1f0a12543578589154d099e314861c844f089c2d98a710689023613386a3011a3efa1bdce8f1bb509a647c8fa4835f1244888408f82ae120c1348157011e06bc26c837a811f023c18241af9c2e0f3c0d7857b0f2e48aa134c26906f7) (q (ReplayFast.packedGroup 6 0xd403787870d65015e281803a809735a46b2803b00ae3ccc071804b11a104ae8ae8e8480af015c7eb40eba0660cdc81d4057827a3ffc0958e8500ae411c01d854d03921bdc8fc91b10f7a10040758415209903ae01d84b90ab62c8c827812f07523e7482480eb120904f602b904702de00ec7eb8887034a15742b1904f209a218c36c919512b2142c2878441209504ae02b904701c60514212812b027a237202bc057018a031c44a8e8480af00ec02b904d02823e740a2816f0a9a3a142b18fff09ca1bdc0b5d1f924e905060c0805780ae3e7408dc8c71fae00ec2a684110f7a1ae437c81c902523ffa02bc0570996412401d844d2096041e24186c880af00ec0b783e90ea6015c824844d22ea412a02bc54d0e7a413c2ae8fff09ca1bdc8d888a880770aec01d8fff030a060c09e8d691aca2ff4514403b82820a5479982bb02de046c823818b08021eb407d816b20920e8c01d904d028a3a143de87a10d6609b43a68d5120a218140ef903a8077046c82380fb0f5a062c0a082bb052a05ac26c842b0ce61eb40958f9d033e412426580450236411c1d18061052a3ccc01d807905760504042818b020e015c1348a1501d63f5a134c1ef041609a4110900882d73ccc0b784011ace107420f910b209a19cc742850b0f7a1acc23e8fd708a206740b5816905ae43ec02bc0570f890a5614a82bb8f5a050440c8e6a830304bc826414183023ccc3d68141057606047998295809634244e88d651ad20a5215dc0ef0f35060608d86c3208d05067ce904b0282060482641418316100420e90490ae6062c20e904908ba0514742805d00fe046c823840109a6413c0a0816f072e088e01a904900ba032c0cf82bb24ea30ac35984e308fa1e3423c904506b636047eb414183161074824845d028a01fc20086110d661d3476784e308f241140a08fff0446228a0c0cf9d031613640c084c90996413c824846d083e02640ac41819f3a412c0c584010302107c2b9904883033e74825818b08023a140c086110d66467445446119d0a1ef4514845924723cca0c0c11b208e00d40c58401089a3ccc0c08fff1fae22ec11b411b831610042118417209a412408d8f9d0996324c825857391620ff63a983e9a20222a20b9c1b302b1046e649904b0f5a062c0948fff082e41242128e85084641342008fd7023614f479983f702e6131c351904f0632184208dc18b02523ffc20b9049209610947428423209a10040b7811b209e083623685728237131c47c8810800f1d348ce83e9000e046a0c5c20d03160e5e0a08ffe8317062c071820d028a23343d68819025e3e7450c90490a862d742698c6d209d062e0df83fd01c635a4332818b031a0e5c4d04665919a411c79980e3089a3ab4499904a87fb08343d68508841b41343d68aa31202413c332904d119a411c07188e31ffe153c10686cb20920fec1fe866f002a02fc32f80751c69238e09e81291d0a3e7420884c916b92336071805311c6412447d904d121a413c26388cc921b23ec480c46d184602640dc830e91f70514742812f1f3a238c82480e318da413c269840d16b923e68c688b0919b2d7420588cc91c71eb402989a891bb02e40ac48c782563a123d6c7ad208e231c82580e3021e2c7c46cc44d1e65231e071846909163a243d684d9181611123d6c0e30f5a236421284b9118d1dde3bb84f0918f231c3028a2891b3038c3d684b9091611bc46348cd80ea3a12463c6730b66138c45cc01917ed22be20583f691531e3c7eb48a58816132c1fbc3f70f79228e302903a913b0c5c82441df84e209e481981df2011225609e8ffe912316ac7eb488782523e72441c17718022f62405c1391f391fe622690468f0f12b40978f9c8d87113482540e381c640ec06e8a1c8d6f228c11745118a22174232bc49101fe1e1a2ecc52d0ff115f6323867b0d021ccc100820906d2299c15b824d059513ce23d860285cf1914173444f96961a5215cd1b71a45042e085801c83a70794297835103ea15f40e9424f901622e2106c4c708061cf43a9873909e503de07b8168838b1b0c227845f00fe031c61b8a3f038a083412782b921a9160e23685828a8f18e431d80f8859717d446342598a1615020f0c6571401073616581e1018100b601681cd04262802016c1cd14a1000600a8023005219fc0008547045e175c02f85d900121a84016837522ce4794135807f0c460df474a825922c209b48ec88eb1262301c35b91a323be117c38c45478cfe01d405a91650a8d20ee2bb865d22ae478a266c83b04b909fe15e827e83fb1984325867f03fa0b64608427f841e09fc2668cea90ff13fc365487d843224b241dc32f03ce1cd2328c219042e00aa101c62d0c76080c32846a390761a8a43dceaf04864112439c355021a0d1a18ac5f310bd08ee1f2823b062a0fc401b8ab3186d21be437824b04823a2a437cea7048640fa436d05f09923e8242fd0691cd5215642a824b048640f242acea304823a1a429c077132e25cc4c189cd137227ac10783e704524032428c06100fe11748e0483f80aa013c599483782ce45e22ceceb51d72143c729421f8b3a2ee20efc8370a5e366433f834d1a22087c0ef857c90730fec289483782ce3662417c375001120a61048200901f191c48644ada33a1d342698463095a2412405c8531129200e81782472105) (ReplayFast.packedGroup 6 0x228a01bc093208a068402b904b00fe00ec7ba82b50086411c04d8f33006e031c056812b01d7016c07540ad8086411c051904d209e223c20490488137010c823904f01c635946b480ad080211b465a809b0a7902b60499045056a068402b904b00fe00ec7ba80ad1d0a016c01880cb01d745cc11b40ad8086411c82780e31aca35a42368cb50a7a109404dc3530bea43ac24540438126411415a81a10146413402b904b00fe00ec7ba83bd094e02b4742804300c241242268f3301360a6c455841f1185010e02b904b00fe028c8268093208a068415a80ad1d0a010c46c809b88021cea021c057209601fc051904d012641140d082b5015a3a1401d8f75094e0ef482780eb018e033c799903b00860a4407b87490e9a026c824841f0d8e0f84804859b098a0bda07bc05720960e9401d8f75078e163457d900881d7015c825807f03420ad40568e8500763dd48e0924d18ba1b548e786f3089a3ccc021829b0d5205bc13680ef124240ec0028dad045640ca056c05b0822032c8b980348127028c0df803b02b6024c823904f00ae412c056905112de236205dc0e91fad02b60499047209e06ec071846d11fe028c02b904b015a23a404088d8815b40cc15780572096176c2fc803b1eea413482384a7081e02b4824841f10d213145a640ad8136167c2fd40938256028c826809308162272049c0cb00763dd4018904f0376038c23688ff046e1ad435f80bb1e6605dc04980ad092902ee07180810b05028e82780a301c619a2051c4230802015c82580a32092117403f803b1eea038c823846d08523a1400b80c103723f5c7ce81710445028e07180a28153148c2a040a388ee156c659405781523ffc05183eb00ad02a605184690b8210043da90490152411c042803b1eea038c17a815d209e1fac7eb8f9d09a603a405d8904818b241426980bb8dc21d5c57540a98146060423484230289028e01d80a91e6602ec02180c50146411c20d8184814703ac0b780c5076211c47eb80a3209e06a401d8f7501d2413449086d108fa03da075c0a91e6602ec02180e322f903160548f330176010c071917d0146413c8269049017600ec7ba8fd701d205bc029813c8177028c82780a91e6641342168d651ad23a1408380cd019640ec7ff91752092102c05d8189030e2ff205dc4c700763dd429e8019208e129c3bb873c8147028c00a923081471d44823847300763dd47eb80e901523ccc82680e322fa05bc49086d108fa02ec7ff91e10a1605a405181a50da63e740988e84815302a47ff8115209e02ee8268117037204ba054d04d010a00ec7ba80a91d0a031405d904908161ef47eb8175084203ac08d9046817702a474280bb030502a61af803b027a412482681311f3a100c82483a300763dd425381bf1ac6359c265812903263cec1f680a915061b6437087370eb20f1c2dd84f08327129c3a9873909de114489c412991e2440c39e4115885a064c01d8f75209a031c0d181770a9e071c09486f7208e46fc39e811483273a140628107820e412a0c5c03b1eea06c44488ffe820f00ec7ba8e850062038c23481070916100403786b30e9a324c82690470e7a45d4824410788d23a148fb904d00763dd40189047082201bc359874d0e7a041c82440ad82561ef43d086b30e9a062c81d860520a2324c82580ad2092105c1d4846b24321512056c3a70159062e136805504e2493c819418587563ddc8854183810a1ef4885850b01d63f5a0c0c4190d91051602b85c11ffd03ae01d8f7502ea03a435986b508fa1afc0b4803b1eea05d407181a9034e413c8228473120623d407541419f3a002c0df87f91f3a00ec18b815520921f046f4405d81c6274c6368dec8017067c01d8f7501ce01740bb80c7006e01fc0718d631ace2f6444186d9236244042a691710dee0414081844d0946411c024842507b231b41d0904f038a002a02bd049037e00ec7ba8fd701d205c40ce80571d0a00c406581410dee1bd48fc919500de05a408d8542828306fc82480571d0a032c01d8f7500623f5c0ce817109b211a421680e3038e15342458401084601bc2d590470d661cac3a6919d025e1e3c5758f9d03721faa02bcfd708d200ec07184290f82122c827855f00ae3ccc021819322f904f60949046825f038c4994129875601242128cba8237142c2204117837e00ec26c8154822b0d7c82440ef819e2caa02bc03b1eea00dc03c846300c2153407481a902ea015c82685631ffe031c0e48ab912da1bd4136919502d21354285833104a2111c08b903280af00ec7ba80e908c6131c182850b0882411c029c73d247a2482025c4c709a6202c826403b81de41242358115220a03bc824805300ae012c01d83b31a5a206208ac483007500d601a823681df038c0258b1f1e660f8c02b904d0076153408a8f9d099603bc3f5855d1ffe3f5c40281c8822b015c82680530236411a077c057209a014c823840309960ff45754053862e412402b904d22ba3a14205805722ba3a14025853d1e660c5c8248053209a1ef435986b9233a1be439c8129094604540778f9d1fae132c3c7412980ae413401d854d15b23e740948fd703923ffa02bc12f00ae04f450f9046827b04f479986c3025e015c364413d81c6012c58f412f80ae012c097904709722002097c03b0ac63ffc2ad904f028a3a140659049080e))))) (q (q (q (ReplayFast.packedGroup 6 0x389a030c039019a489c03081bb0e69018601c923f0be6489c05f81bb001201841ce80e30c1101862f9864b0ae23d44365865d0a02207403082190aae13dc17f8c108073027448b80390be6139c913839d0c110276076803909ce120c00e8ea90be6192c304922708f623ac1ce85590ae2032c22740398072120c754923f019a17cc32585590c12489c47481b90ab60024067403984be03b41ce85711ea201540fd809d019a120c302915d22c21f748ab803907b1010e2ac864b17fa17cc0dc918505160d2c4b882070ae2031c31c82030462010a071c5f30c9615642ad8bfd244e33ec1459184819f301418740cd83ae120424483028197443443940c787f615141da8598818b10543af40bb86da2312049c32f012502b626c91231545029e4c79186814b216c529820f154d028e0168d3c81372d0c5f381c113e5024e003803717ed01be1ab8f4880c315dc2c98c4d0fe5017602a83db09f60f7a02dc9cd07ce26e202bcdd71fea1fcc02a89a880a72cdc5f18a4b162e09fc54f4043865e00ee5fb869d0b0100c601880378b4211d2005c0b70a8e00aa003c0070086411a003c04b080200c4742800b1ffe35946b482492012001c35a87bd0c223ccc514804d006d001e01d8f75000e41340188e8500ae412c124900901c645c42268f33103e05bc05d8920800f012c20e80068097001c0259105002a010c82380572096038c6b28d69089a016c799404b88d6001a021c317000d00c68ae904700ae412c003841f0e762362003c00b1ffe001c098800b1ffe3a1401890490816010c826403180763dd4018805302de012c02b904b20920e9c030800b1ffe01fc6b28d6907ee22c40538f330eae45c435d8fd71b2a03a4066869b020640ec10587cd2012013414840538096002c7ff800700ae412c824803b1eea04c47428135209a22bc2058f33116214f43a990470e72129c00c84f08097002c7ff800703624124025904d098e413c611904900964134263904f001615747ff404b80163ffc021c135000f00ec7ba8f9d01ce015c825904908ba002c7ff8043208e113479980070a86031482781b50aba308a01fc03f15d61d4c3ab91010d762304541400780763dd40738057209611740058fff0536052c0b78fd7209a069420184cb1242001c36840439f3a41240058fff01c6010c799804b1d0a109402e904f035a014a02ec55d18d9014e0058fff00963a140a5904d099600ec7ba805720962a0c3708757081222c2025c0572096012c452904c8097015c825800b1ffe108c2b1805d081a0fda021cf9d00ae412c824845d00163ffc01d8f751aca35a429e8cb503123f5c0d28043207645747428031019a012c82684230b8211bc68785b3003a0422025c40b099601bc00386b2808714f4027803785221f32005c0370346015c825803b1eea010c823803f0016012c0298401085210747429049019601bc8fc885080b734244e9917d1796283a029c00b0086411c02b904b006e117c0d1807f01263ccc04d80531d0a016c0b591c08137032c1e940938086411c02b86c280a7012c02b904b0e763ccc09c814080974134021904700ae412c01d8f75006e3f5c07481710a1e248471686cc801700dc071800b00a63a14049804b07224122025c04b006d024e20f84292092131c8264053814a00ec7ba8043208e00fc02b904b006e117c04980a3080201bc359805301364122029c40100763dd4071841d08d6413447880171f3a014c06040a38086411c209804300d600ec8238037037e038c051904908d6286401180c100a60542051c03b1eea00fc052806f0d66015c825845f07c6026e61584ad1f3a026c81d860509c5014e02b904b1226062a005c0a50086411c0058e8500a6104c5ae405380763dd40219047007e015c825803708be100403786b30d721d3439c8aeb20921074826854f1ae9002e01d8f750176002c7ce809b2076014c81982af0c0a4142029c00b1f3a026c81d8043208e00dc01d8f750106181482882b5208a06dc3ce90490146014c09c904c814700ec7ba816f02ee3524799409b81c60a9c15182a9208a40cc82880831575002e02b904b0086411c01d8f75006e2f640498e8500163ccc39d803b1eea039c02b904b08be100420f80c52091024e88086b9014a010c93a90468087010c8ae8e85081a2272021cfd70086413401b8057209600ec7ba80e90a1e16ac3668e850dce46c409c8f9d120a2272021c043006e068c01d8f750a9e04ac018823723f635fa021c03b1eea05bc0bb853d1e6500de82780a300ae412c01b845d2092010c01d8f7501263a1421788908127413c0518057209600dc22e90490086413401d8f75083e2ac482384a7012606e455a8a190ce2009c7978b4f001a049a049c03b037e0552021d04d08022ac42079046806f028c8268037082a3a14021915d208d010e051904d081e00de01b9051012641140d080a3209a015c825807f00763dd40218e850062032c11b80eb0d720a9c15686f92076026c7998fd7050e05c42108cb5208d010e01b905101264114051904f037e00ec07180ad018e010c156886503720552063c0a3209e0184824904d00763dd4447841f1432411c79784a7118502b606788a2808700dc8288093208a00ec7ba804302e23f5a021c1a100ae412c03f878d0de6010a04dc1a100763dd40bb804381de) (ReplayFast.packedGroup 6 0x4954150413d8056242c4c040c383a2030a09cd245073d04d619e8bc0822b04544ef413187f6458c797412f8542011c0fc412b86a22d6a094cbbd15de2e6c5b9848f09ba186208dc9ed01fe2e6a08bc8eb0735045629b89d882171c9430d410785a21efc6774103818a0ae207bc6790cad03ce4218cee81df0b7451940ed8c9a13a201ac411006903ae2bf896681d3051c35240e78cc208b204ac353012902262f88088819f0cb428282cc819b0dd4065c67d00020c1a062c5f3019502b66f18868806f03142fb80ad006e032e7a885710fe60ea441d40ad96322a8489e862d0cba3cf41ac8209019a2f8201bcbe1018a2a8401b832f015a2c642e280ca819b1b7438d872705aa2b8a065c67b0c8e2b145ae8b630cb20b54394871d0f721b742478209114e2e42056c0c50bee02b47b38fa5043215e41ab835901c60d2c0ab40ad818a2a8401b832f06ae0d641a580ad0e123cf2056c35906960ef41ab85f704120864071889902ae0b3c31883cb079a2e440568f7b10ae0d643038edb178e17fc4e44037840e08cc2fb80070032032c339866d0c6218b479e8593019a00dc06783591132038e14280d3a36e182201bc37521ea180c01b40cf8b022f82066c4190fad032e51e8ae0818f0044163834f0e6a137c0698c7e818b006426b832d17cd029e19384d6814317cc085404f91b6013c3f0409d8d9602362f98f510fe610641d4883b1fe901de1a782c70e8d016e2b4843080a329c48ab8298809b125c1d640098012149c2f9804d128a164a026c04d0be600242938483075a1c7a026c009092e22f41c18008807303fc173403789361822019c3bf16b9002600c864b001218ac2f9862d0b2a00cc27c84830b26486c024821b0fea00dc03b8505065e18c41d68d5b077a082426c8bf7155e02747bd8ba0806f00cc2828483001200e400e862b0c6217cc27c83ad1ab618b42ca85932226486c0668231006e3ca46248e270142012e00c89f2808717cc3168c7a806f00e4241804b00661414004862b0c6217cc27c83ad1ab618b42c9804907b20ea401b800d17ed00e601984f90a0a120c2f980090c5a16542c9911300920f6401c8019243618c402180cd003a086c7138151024e16e47a080b313e61a746248dd4807303340284009890617cc01984f9019a01342ca85930092486c1ec8009007201467c69160807301dc1938000801300cc24185f3009a164c2ca80510012469c2ab84f900920f641d48cfd075a1414021803900b619d43cc85d70032168c5e6405b8c9618fc17e832e801300cc27c84830be601340288cfd00120eb4325863f0abe00cc282832f05fe17cc2ca84f90906164c90d80490436051c3258d1105260a2c00c86a5108d01462f9804d0b2600cc27c84830092444c90d8cfd0b2a1414066864b00a2002400e8e270436016c688829301420064423405b8abe00ca028c5f3009a164c01984f9090616541d685050906444c02180cd0c960e3c713806d02a20c2c31f404d806613e424185f30c6615ec02688db00a214bc2c5821a80a3016c028407789f217cc46d864b04360d3c1b2405b806618cc325863b09f2120c0268c110aee0fbc1c580190066051c07d84f90be6120c46d82090a0a13645d2805b1ef22e1c5ce8687086e426a02dc0330a0a2fdc2418a79006613e42828aad15322a145498437077e0f9c85b4051806613e42f98483009a236c319864b0c7630442bb83ef071615ec2bc8567075a141402180cd002e00ac424801917a22fdc357805114f21f64046842713de275c02d8437077e42da028c051169e2d7c4dc8657159101463ec808d084e265c4e683bf05a21852026c0a70066141403b85f30b360144026838f0abe17cc2bb848300660fbc3198505008603343258481018a301406380a11372170c4da40c7811a006404e8bf6818b17cc2bb81aa814f00cc282863b0af6004403b85f30b3608640288633001e0e3c132864b014e0d541b240a7808603341a384810912029c2dc911680ef00cc2828483003a00cc282857700aa00645fb804f0af2120c27c8b230086033400c85770af608c403b809d8b8a26e2019c5f30066012431691230be600cc0248039090600542bb83fb019a1594009852d0a5e010c04e8019245614f4591815302b60314197830900ee27ca062c1f5064e08c4429409d8be600cc0248483002a15dc1fd804300aa144c030c01916f1012668185948067120c2f98039019a1594296852f0d0a1224021864b11b600cc2c980490be600cc2c98039019a1594296848307b20ea4889921b11b61224297917d10be010c365867322460cec118832d100218c410d8aab0dca16e41ce8f41053e027403087fb018a174c2d390570b4227a204ec4651baa26ea024c3d92436086c400815302b60124197830d06020eba030c53905dd00ce0668483008600e42b2852d0be6236c31685790af6448c2bb83fb0b22144c5ae856710be08c400c8bf716be2dd421b84330bf218140198daf098e21ba024cd191a462aec39a4043890600e406685f30c96010c2ca922b0c6618ec3168049129a3042021c483008e122403a4039a44e027491f81bb0012033401c873500c2120c00c8042813b192c01c923f037600243fa80cd0e6a06e4059820700c23aa42f984830c120e742ad855908aa3d4410c836702b20cbc21a853f01e6)) (q (ReplayFast.packedGroup 6 0x24e31d85770c5a19fc32592430aee0d2c31d86031e8618b402b80090bee1824164875511e6263c00c8ead227a024a081c5e917f103962848820818f192c29991ba818713ac135801322fa050202bc0a70186040c2fb864b069e031c69182c70186007422a82890e061a5423786b70012015c68c826d057214cc21e848b1ea2128c49784bb01ba1944072823a824b1cec0fa40c78352030e68c85f7102a121c1038d2308de030c0c88125018e2aec30185770472099c12286fc818f11bc02b834f0bee192c063844e8187348c2378d19102a0044103848700ae0b1c1a785f70306030c48d826a83070024325917d0e061a542998cd30c05015e163834f1a3217dc230818300ae121c4be820709d60db413540578bee002403b84d7064e060c1c68d230bee11840b6800900ae06c42b881f503561cec31c849f0b3216e40c541b18306348c1a7816d1a3200242fb8219042e12740d5857704d6180467e82250a9214920d5c4f31e9e14920c1c7351a3200240d58815062a348c24f81830a4906ae12e83270356015e0b685f700ae0ae20d5c5f7058e00242668bde835300242fb8076834f2ef453582d514bd06968e98741192104a608d81288037067c02a87170be603240d08235001205bc2e28465069a17fc884801b0c62086c891826d159602bc11484851e6e1e84748419f8be603240d085930c6618ec0cf8693067e11942e28068834308d400481a10a5615043fe85890b8a12120d0c50d033f17cc2c58c531079035657d80d5184e166a064c6c70192166a0cec5f30b2a0024363875a832b192c3a24193a226486c171418b83e22822019c03305f50626019924c830f00cc34f418580661c620c1c47b013105f687a811c825f1cec097417b842a12920b8c20521ad02c62f980b082d700645ea817d16c205ac3cb8171179105ae0bd8bc900122e245e38ba709b605ac54d8647223e47545e985e90e0105ae0c18adb0cb600645ea816b02f62f2454d82d121fe474c1048a450b2e25c41de91d50ace234a0b5c01917aa05f40b5418380322f540be831916c105f60be85cd17a905f60be8183198602340bd8bc883071b2c0bec5c5179d05ee0b885c917a905c60b885cb16c105c689e865d0b7e2f3a0b5c50716c1021e64d808704e640720b4c24b0e0d056e0a0888481db03fc055c4cf05d501fe07d880e80fb1914340407b9306024450040798a364692019c01900f600cc425816910ea01fc411807900fa474c107872107fe065203dc07f00f6205c0c1807f00f602ac4188c730dda1dac4b180ed103609dc4138fb9105503b603f807b030602ac4188c730dda447c4b190ff0c16044c1048827114e20d2055c07b00fe258c00488350a0a1b2c2df895080f7060c03d8079015605ec3778743192102ae055820f0306070455080ab041e0844004886081570af40b4818301da01ec03c807d04fa1c3c389911f0dde31cc4388c9d01560bac440887901f6222c0b540ab85a201e403e82bd041e07ca03fc0ab01da01ec03f80791252204c0ad88fd18ce1e24378818482b7056c49b80ed102602ac494807b00fe01e448a84930a2e1e24378817d01f605aa0adc0ed102600cc055807b00fe01e449488bf03821dfc2498914815721c40ad88b3069600cc45f8183015624dc63981870dda23f43b580ff1a6e2452055c15b11660d2c4b180ab0f4a05c20c3c7a5100d060e076881282b703b40ad881282d3451c4b1415b92c6060c0b489371a3a03ec0ad416980f601e447e81690e621bbc0c2cc9d10e1060e0c18c730dd6479c0b4418392c603b4019807b00f21fbc4258e670e621bbc64e817d237a22da0c0c64312a505c629389a082d7176429e8441062103b6076896282af0c841c340ed81da055c0b38157108a22cc03d807d104a21c20adc15b10e1055e05583530bea1d742f2886700f601fc49488fd0c8a319c89281570fa105a6733887082bb06ec1b140ed8a5e03b40558d0e81db02ac241850501da213c00488610d9616f44a840ed8a0a03b43d28a4e81db0d34189884501da225c449889b09ba1b2c1a68893113601ec4a884b507ce3fda076c07b00fa2092019c03301da055628291c281db00cc0b587a512aa00cc67087ab0f521ccc0b4884102aa057445688f70cfe03b20b4cce10f561c542f3807900fa0a020aec15d101a01ec03c86ef193a21aa0aec95510d605a40ae80330a5e0d440b8893f19c21eac3998e67115a19fc1b686b10c5224420b8c009006505a6420895510d600cc0b4816b801224fa0b4c07900fa338438687c682bb21ac01981e50e6a057445680330dbe0adc1a8807900fa210410781f3059e0d020aece670e5e447c0ae8ceb1081057601981e50e690556733886a8067055449b803312c5056e66c8e66806724a48e184ff0a0e136403d807f02b623940198ffc82b714dc249832d2386141c27f815b0f061dcc26c881d12a2450c470415b80f601fc63390c711c9055603d807912c619248e181551542141c27f8907119e2e443d286fb0ffe3274894911482ab0554324815b0f4a1bec409415b86921e94403887111fa470c26c807b00f203fc64e86ed0ed612c469b8507006505560aa88b3238601ec03c88711026399c39886ef09fe327447e41578bd2256a0aac64906a21e942d740c3818607320a5c889000d051633f882e8283) (q (ReplayFast.packedGroup 6 0x1ac010404f88263772010c0210fa630ea010c405081a30d2007c68d0c523d0c040800f010600846c58f2104ea0c9c0078083004202046c58019009d028e1bd86c0813b1a34193804f058a247c25581d50731023600c8483011a0274325802f0c9200b4324864d17822abc5d080ed17cd027632489f2811b192c324802f005a08742418167106e1b1469a4087878a1292031c6290d1a19246d88dc11e5a0132030c0190b09013e3258649043a028a026c0190d39012624b819a80870184021832b0086349c030404380c2002c5b78b770bce29ec56582d111be00ee1098a24806f13541ca401b9936021c1378f3e8017006c8e2800b246e0cb4021866c8037002c21f801a804f093c5de801f8b6e232200dd147013a17cc069400b801217cc02b80110036002c319862d0aee162c33680b1065644f40138ead0b220dcc0cf80ac8017002402b8037003618cc31691230076002c29985f7134215dc00f828b0b36108c8a380ee803f002402b801b0c5a448c3368011029e081c2bb823103c61f648a385071d5a0dcc00f403b803618b43b040278bee166c10383531196013a005c5f7003618e4005803a803f19b4891914701d21fec42a401b803e17dc2ca801b0516451c304846f018a180a00fc5f70b2a006c1458b4122ba1a4c0088057006e081c004879708461b2c89182310c5e197c1ba83150a4602a4031825510a9006e2fb801f0036009c89e83150c5e002c29240278012013467e87ec8037007c00d80090a6617dc02b801b228e009c00880cd1341009e89e80b50f85007e2fb801f0f861d8200fc5f7168212dc365801b00221e5c8ae84bb0262081c11891230cbe015c29e880700121a642f5801100ae0dd400485411baa1ff44508115004d006e0088009228e17dc2f280570a820dd418a81451a22023400d80ab0092007c4be406386ea215413d84db02d236bc0b58ed90a1e396a024c5f70092081c03140ab816e048440a401b8d96006a046d1470a0e023400dcb4122ba015c1ba85f70b2a002405880ad003601a40d040378022002401b4027801202ac0138037a28e00da055c0570bee2bdc4d380ab0412166c67d83bd09b2095c4538b2c8157015c59785e904022bda013c02702460b4c323867b00ae2894104857112e22ef431686ff0cda02ac195898c815719ec3238cb706560952013c011164a2e8c05586470022006401385f7016613648918cfb0cbe0824380911f21fe2afa059c0ab0c8e00440048b190032009c02b80b3056e2bfc6cb8369228e1fea059c0ab00220064013805708aa082457f864700122c646cb8a2505a2451c4c340ab802229b2049c019004f040c0088027040e17dc00b80930fce2abc593907f040203ec10489710b360f544248924812700445578b25164e040c4f987f71741009e013821900ae004419780190016081c00483750d3a423c2c28017093a0c54292403b8b5241a4292402780ae00441978019040e15c44b882330af2001c5fb83750d3a00ec08c85a12121002e0088207004e09ac0dd81b9016602dc05c80930a6a015c00485f70a8219f405f91eb0bca201c28d8519001613ac1048219056e038c1ce80c7102a03e407d9147227a141c01b862d16820ef407280f105d61c8c38e876f0e7e03d413d80ab04a903d61c0860e81e32c9455680f50e521e442aa80f109b609540d340f58e3a29a4322915481e32cb40e0897a81cb15443c8871d0ed20bac2588aad04f6169a071c64b0aee197444640bf803200242a08027016e055c02b867d0022081c13581bb037202fc05c80930bee192c071823101ca0c94316859504122c9c557810304010396331832f248600ea071c2070bee192c2bb8f510092223429e83170cc20a741178e28801706e405982070bee25c42cd8b330af220fc624818d001502e600485f70d26038c4b8859b0c7202e2071c5f70516182423680e30aee180a071c69300122d0464980a901c608641038009093a1502071c0090f45024e049863b0c7a00243498b410173324c054409380121e8c04980090a820aac2fb863b168218c431b80e301ca02e4106800902b2054425c81950bca1422072c63b0bee205407880f50585038e318805701c644f416d832e81c718ec5a08631002202e4071832b224613fc0c940e38bee18ec02480570012055c1978301121e24bc0724093836a009e0048c228023024c1a580090556038c3d188150022009c2c1890881c7024c063c00902fd024e02b85f7012616545a080c7023e038c2ab86310cba1984197849b22ba28a2071c0930bee16541a5812901c60d0a094c0570252031c4fc90f50012122a094c09305b20d142fb80e30b29047e1038231040e08bc2fb80491682081c05e81fc818f024c5a083cb0bee01242ca91a50696081c02b80c710fa0fd44be838906f1031e08f80930012385c063411f812617dc2ca834b16820f2c02480570d06242c40a910905122cfc4be40ef856e03242e28acb16a229ec5948385137503260948aa8812718ec0498f40816b00243cb85328127015c04990f50c7246948a380c90a4a02d2064c34b0c763d0c31c801d01de205205ac64b23760d2c31d8f43001202d41788532816b192c049805721ea451c8dd8009016a0ee428440b5817e015c05a800903da192c8dd90f50af218ec2fb846f0c12032408f82df0a65) (ReplayFast.packedGroup 6 0x5ac03081590bbd025e2fa84871a3211fc06082c7069e030c0ea80ba8093036c04980190bce2ffc33b8701018e025c0968aa10092125c29482131239025e0498bff01b619dc00c85e700760df406380970086057427087ba818f14d42ee8060812f036c0498bff0032179c27e8097018d0576598812d001a03a2063c061022a01260b580db0cee1c443c082628077011c06d80930032179c01d836f0232011c02680f50afa045a01dc0f501b6024c00c85e7009219dc027803a8093024c5ff80db022a0b64024816b00c2227a049c09306a6031a00cc01917e5000e00c8002809f0064027407b803201ea09ac0190269014e00c80528137006404d402d803200b20adc0190f3d056600c8ba482af006443b4151803221320a5c01909d9051e00c9232827700648f9413980322592099c01912bd04c600c8b0a825b00645d7412980322a4a091c01914e5048600c8a84823f0064516411d8032296a08cc0191685045e00c8b26822b00645e0410b80322f9a084c01915e5040e00c8abc81f3006458140f580322aba078c019134503be00c8a0081db00644c140e980322732072c019132d038e00c80570dad036e00c8bf881a7006436b40d1803200241e28bf2819f125c0b540cd8e761b1c0ad40c799c60282062c839008502fe7358c23148102e65f88a53163a2cec13f8aa6816f14740b540b596fa2612058c3cd095d02b606786a70906015c055805709061a9c1eb806b03a61cec33540a38f62320a001c16f00050276248845a8007211c2fa80028133172c021408f8b7e2aa2046d099212a143c7f540738782010a001c0030b5d01ae00187f480cf000c493406580060d92031c0031e0501660018f2280ab000c876404f955e0b4c593404783ba023a01fc70b0812105475940358862042c0c0402f8782120c02140298bde0ce2010c3c30085003e00191ba801b070489c40038172003401080350c96000c310800f0292053c34585651112006431286490c9a107c2da802f17ee16fc051400f801a0084344868d006a192c10e80471866050c0078141026e03447ca81491112000c310862911d60c94014403580060034214800f006a36a41238d52806b26dc01a80030042003409b8065090613d201ac003083e0032017cd770c4a18843248de50b6a00ba001c00d001e1a34344803507e6000a01acacd0019000e006873b001a00840a1814f006a010c00c868b0d1a19243268199007e000c0278d0b18be354c0bb8641136d013e00c864b0c9200b2001c00f192a327c13c8002807f010c324864d145a078465884dd147100d60108149001900a60068073004204dc0a7800f0d1a19244168c8f022d00860068021005210a40078d9b001a36fc2e78241029634f2014c0210c92010c32680291b6e102401a402980421924021864d005236d420780358a1236fa014c00d0c9619343ea40218c961924326848300860f5c01f8db4801b18a43468055068200d4241802108da00340078621184602640dc839b064a00a40278c3080ab00844048034801b00d4243800f0d12016400680670c11003602a800f004218a43468f2d037606d4618839b001a00a202cc03509060084345862701510156006804f806a120c010846d009e100429a800f0c521a3461185410a92026408e81b90a160e6c0148dcb199e346c67c80590b563744652814700c500a6324804c801b00d42418487004211b4345862902ba00340ff829e801b1a2c010846d006a120c243815d001e192c314868d0c921a24014833f0532005c00688ed005a04e46858ce71a7234d46a1837f0669013e035804f00aa3082035c00f0d1218241258249048634e463a8d5e809f003c344843b0c1100d601a806b015900fe00c85ac806b00d462180210ab6355a01ac021007e00d434586270d92156c054403f8086192c32683d71d560084324855b0a1100d6325864d07ae010c20a804e80430084325864d07ae008404e80350826010a01ac00f01690086058809d001e008405b8423083a100409d81470496003c6d08da3198e327c23184d3007d008601a808d09060274215800f0042173c1258d38811b0274007808c8173003c3448608806b003c20b809d016a027401a80b90906003c32586490c9a02fc6638da90992028c1e28019170502fe125809c8173003c05b4035801e027401a80b7849636aa01ac09d0162121c241800f0d12182401a809d001e02c412581331a2500d620b800f006a02d61258da0806b003c01a808d849636a201ac00f0c9a153c01a845317222a8435c80ff0df202340968c9f06fe329400b8aba816700645d040b1813a003c1258d9a813b311c04e8c0f0162310c26489b68163311c04e8c0f035a02b4200841d084630ec61a84d308c62bac3a99101150617f460640ad8c9a192432583d7186a02ae00c8666813b30b4623868b0c92193409d8133025a310c60b8565181a153c4db8b91098e129c5518c3b082e30d2046c1a3039500a6007864b0d1a1a240fb802881070384481406b882a010a02ac00f04860904614402f8b462fda014c4c30439008602a864b0c9a282a007c605011a192c3248109001e023432586490bc6008400c802f043a00b460d402181b60e42007c021001e02343128621143212d42358029005e18142d8822f087e006404e4021811a010c325864d07ae)))) (q (q (ReplayFast.packedGroup 6 0x17c056c0990031017e0508cf3003a14f42b883d522ba012c02f8003023a086c04881f707e202c4714405f801202846798ead0be600742b8915d002e017c04d85d101ce455c1f286050a4216ca050c0a11172056c02b83cf0031028605080ad077a17b404781130c861c84392877b0d02184c109858e814302bc211914d0c9e18c48e1800b015a028425982ed16762fb45538bdd13ce08a416881c1034a0be452983571e820102057c00b004d02b613b80ad001616fc57440ad84ee2bba055c0cf00de12fa050c4830141029e02b809915c90286004802780ae009a045c10b0a6e0452021c4070085021e27080428103142c8f040798a3e05aa03ac52302d501c6295816a80df14a40b540698a4e05aa032c67d02d5015605e8778808b1964895403180160282011c5e901b5007e0378cb6802701548db8055228e008c0188065003e1aa4891915d090611fc06e86730286004c02a80df228e002c034821d00e204dc03c804506ea16fc02080751846461411a85b7100501d61278bb8808b002c3188f430a9208d43c980750c5e0c6c04082b3008a00aa040d18510d2147a03cc00b224618bc34983550d2208d48c28c230f26469428e80758b7e087a034c673028605240c7406580aa008c02bc5c5008500c606f80dd0852053c03a874f00610156365814f1039008e00580230906009e04c8bec80472ef400f915d0016009c0218429227a43bc31781430982008c2f680a517c22e6c26d8086804f172c011c00b17d9004e8a3915d01ba470c214814f008601d41b3881d0026037c119800710ba08f4202902a803f005426b814f238500568ae9147002a10a40a7881d01be17d411a80dd06ce007c1a5873b0542181433f806500460c8c336862f178613fc27180c8804702bc27185890086427c2029098802b0374339814322ba448c31784c1228e17d4365823501be007c007834b0cfe002c0a481370046010c03a873b025e0054302807900aa122c6368ead21ea009c02b816b017e01a42e28bbc80d3010c365823501921e4c1f38db90b4221b202bc0430a16015c0348be10b12020427086ac80ab010c52782c100a9020604c8be880d310cc3c983e7086e3614179886c80af2ef4219843701322ed202ac0430b96279a011d1470ce61b2c891863102864574317801f06963d0c06f800f090611fc0388549004601541bc82e10279015689186cb01be4574022d1a50775008e1a586311e860cfc26f826100f20eec015401f808a10a4339915d2246451c2fa86cb083e11fc1ba8149026e007c01183bb00aa3d3c30481bd11e50156022841f22ba10a4891801f077619cc0a1862f0982002c0a484830c561b2c8a383750a82146c687829b00aa37544e789df138a27c44f380b502e1007e02284290ce605240388143228e1b2c1ba800b003e01a402b805506a637544f385bf13d901a62fa8045085219cc09b8071228e1b2c20f848306ea002c14d8bcb0bca150402a824f177a16fc5dc401f808a10a433981370292050c20f847f0906451c1ba85f5056e181400f808105360a3c4be85e50f6d007e891862f0d9608d41ba800b00aa009c221801f0d2602a202ac0690b7e010200fc5f5031e375400f8054808b451c8ae800b01ba01d41b3873b0026005402286cf014e181414680ab0fe2022a055c5b306ea053c05584e300d1022e14685b306ea022c0218653081e1832055c043029e187484540a78bea1752045c04304aa1a5c13d8bfb008101564cf897f1356015450b408395422c64045820080f301e4222407785a60b4408140618fbe031201fc061007e000c024811880c3000c1a58061007e01dc58d910902fa18f48d2852480ef0d2c030801101a6036c33b80190ad244240ac82d9021204d43ba80f480cf289407a40618022034c03082b701b60d5c001867717fe437c08c406181b6093401f834b00220064030816b044e3cd42fc842d10d20dac7b240618022006406d8051849a1f9201fc5f5069619fc01f800300a20dc40db832f0906019418740518696000c1bc82d9122100fe01f8051000606fc1ab801100322ffc09180db028e179c3e7403f807e014415b83570022006400180db028e179c1b4811880ab1cb438e86dd10b2299a01fc03f00a3000c0d98376807f00fc1a5805100c237ec09f81970d7a21a2028c051007e01841a58dfb00aa06cc477803b029205344be846b00860f5c289406180a206cc001914880bf0024070897d003a07b202ac0090366000c02a40578bea1e2a01fc1b3000600fc02ac0e103da0d4c6fd86bd1339014633f8050807f00fc06c84830902020c1b3829705960a6a01fc5f5090612042b1860900861af4355803e80a317d41a58054800717d41a78003015a34641638481091203040ec80bb0185000e0008057000602ac00c82c70bea036c07185691a4601dc5ef85f9049a035c2f088b503e9011e1a780570bea03340924001814e05b41a780470a5a044403380db000607ac000816b069e0b1c1be85f504da464c8f280510e76112403686230bae1a841c682a500be10e48ef85110309011e0308003069e0b1c02b85f5012e019c1b6812f008e035c07081f50282396462281270772054a023c2c70006011a04bd1e522ca122a030c7350006079c16380478bea2f7a001c0db00ae00642b484831a4617e404b80470006) (q (ReplayFast.packedGroup 6 0x140018117001204e408a80f5011600c4249864702c2012a002c01b021600140258001003217b40018115015a190c00e811d0022055c08b87d1224a1b6c03780cf004613f425e40238006000400e811d0022045c002804b0036042c08a80190c8617b40ab87d1224a1b6c38886ef013602b4011817901f613f40554023804a00642f680050096006c08580010c86007408e801102ae1c443b28117000604543e891250db601bc06783bd0046026c3e78175066643ec07a40238052115a00ec0050002006c04d804b000609b404880230cf2007441987b118b631c409f80aa804709b4002804b003217b432187110eca008c044401b890602b2002c05f000602b4002810b009e03d408b8157003217b487d820101f600b437483530c6a0442002c0050032190c2f68003022a02b427e810f0a9602aa002c05f0036045c012835b06ba055c00c86430bda1f448928003022a04cc05681c309fa043c2c380ab016203d4002842f0311006e02f8157004a006432181170bda1f4489286810e6615340018531022a04e409980ad09fa043c2c380ab0162006c07a804f0116098c1ca842f03de0da43e78a6700ce058c2e3402580020462011c04b023a024401680010232006432183bd005e026c00e82bd05050076001867900de033c04f87b1097900060268000803713f424c88e70fc61eba000c0030002008c00e802d043a006c015834901b6031c01c802504b201bc06780a8804b1f240124039a2ea4694133815e8057006c00e8bff00a201e40ab80f500ee2e3a00dc01d00060004016802b0046014403c866100360adc3c280db02ae2ffc14190d504a603c200dc023003a000c000821d005601e433083271c56006c49d91788057000c000801d005a006406d805b00a201e407a811719d60b4c12987210eda00f43be844d1279007601185f30006000467987dd003a3d444198577033a018c02880790d6e155c3a5862f0c0247dc01c808b04b200ac643807b056e0122028c003000204ea01cc06f00e900ae3e580da8047008c45c80030be60c7402b4025819e0092011c15b0031007e03780cf003d000e01c80230006014c02a805b01ea014401580f880a303d4029805500b600e40288003064e01dc034806500e20edc06d8019005a460a034c0f500a6015402d805100720c9c03b81570f4e000c0118701223e0b94104802d1e7a159c05b405580aa00e4001802300d204540598d3709b61dc42d287250c2e03d48f4811c80d3014c08540518072000c034821d00fa03d403482090f4e008c0288039000601a42f98349221a0434884407d81ea01a410480390006008c1a8821d0be60afc0ab81dd073e035403f818e80d303d4034820f007201e6001811c80d301a469f802300aa203a034c0530046016c100811680a7013401c405182ae1a043928050807303d403c803900a602cc01187a70cf61c443b781151db6136c08540398072028403481168073014c01180b30072012a03cc0b301ea0024029802301061c9403c867b00f9020e00480191c960024029802300f3045c01c805f0095014e05980f500f20284034802300a617d41de83c50032166c414811680a701e40508069004602bc02980190042120c011808280a70284034800900a501a61a68068815f153402d8157077a02bc0278a24815f0824915802c80f3008c03c80b3015e042c07a811d00aa02d4107880e816b185c08a804b09b60ba2057c0d1016501e6059801102ae1e9c07a802300f21c043b580b5015e34dc09840b5804602d407a407980221e9c07a802300f202d602a907e80f3055c01180af16321c04004911f0032084c17540698cfe344402f40518dba02bc175402b8056080201ecceb041e1342014c42d00e900168b891cf20fe080401e84fd05a6128c33d816f12d2076c082848d003200140b290d10052096c53140498c8e083c141879501c900fe84f8fed0a1e426a01dc53b1779007e03a923100f1004601f800f02320124008400f80d2003a008c10b003e00ec008801901b6179c0a380b501e9007e08c803b0096004400c80db0bce051c321801e807f036c01f801100320d2c0288342816f04d40a590d8816b0154530810880ab015405940638cf2055c037806281631234067853711ad02be07880ff01f1028601180710cf214c43d387d1224a028405781af01b502be29880b2814314bc0458070810b437406d405f80be016a033c5ef01ea08540334081810a01d202fc0f50032017c10a80db0fb60c4c059405f80b600ec06d8009003200b43ed8313023d016e0b3803b8cfe01ac01d8071002200641a6803f06860d04126863d01b601d42168f348077036c00880190076190c05984910116437202ac0f501fe012a026c48302aa0024056403588e60202015c121041e047a00bc01710fe0282012c06f016d005e1de80a100be02bc21183d10792105c243847f00324574058853d009a005c0a8821d004a31840258091023900963218705006a1d8c077808901d9005e0268019002e000401280eb005601540ab80db01a6016a026c019042603d2012c32f004a08841178458804b0cbc1338025009a02d400b813d068e087478d8458816b00942dc817306f10136026837503d207dc43d40b1814202bc21183d1082e457400b846701d602c419781ce8163000c1a886e2815f) (ReplayFast.packedGroup 5 0x4065400f8006003c2df802a801f000c017801b001e008c2df89e70062001c0358035008500be00785bf13ce16fc5ee80090b7e2e5c01784db177100be00485bf172e006c01080230c8e001c4a18ae90cf203cc168810101fa00cc0178a2f013900ce1148659092219e4254861f0ece1da42b6856f224a1c9c3c88187006615d437385530a6e00da017c44b0e562ee2007c0090016008407f80230b7e000c00d8ae90cb208a4083803d005e2f7400780f70ad62fc2017c0090016000c07f8bc51771008e2df800314a616fc01180030042006c0178ae9057a083c00191d30e42279c1ff8514805f16fc001802a8047006c2df80210006029457490ff0e36015c3938039008a18c41ab8ca3007900860108003154d0086047802d00720262003c065000d0066004800a802f00245de811b178900260118008800300bc000401388de11ac00b85b28023008432a400180360002003c071007d00162f7817a8003006400280250002001c0088003046a01b4023821d0f6600fc5148071000a000c02082c907f60c8c6368012808f004411a8458800f00140118003008e006411a8007014e08a40644047804a001200ac0150171010e00a8144800334ec000404180ba000201fcd0f000100f600a8040807344f400040319a020002017d20f000100b632e80008057005459d402986c20002012c5070001008e27f8000803f1414000400b8002007c0058099172d007e00085070002002c3658b970b7e2e6a00ec7e90001006e8a38000802b00041968001001600040aa92370032007400d8015003e3e1c02b80a7177a27845c988d517ad007e00092370032005400f8023043a341c02382c71d6228d483e823f000d008e000801b042648dc00f801507ae40a200fc001246e01ca00ec00102aa00747c3812b09ae059c04b401da46e000200dc001246e00040058099154d006640e8000802f000411a80590c72401200ad1c50001004e046859d008600fa004c001224618bc00480012246197c8e1800b043a197411a8011087e078a008c0130001003636580008013005c25e8d2d09823ce4000800500060f7407d806f0d261a3c8e180150d9609642b0912300c2197c3d9813f0726002401d831e8013000433c91c30b7e0ac41fc8a6115d1001633980008007002c000c001000a024c00140018002046400280090006003403780cf0022027c000801901ea04ec08e81150216026c0258647010e02440518d968033000c0028e170af2007a008c00d000601bc067808100620012006c13b002219e400280090116016c00c8129025a03a4323800c8033124c0028009011603d432380848023))) (q (ReplayFast.packedGroup 2 0xf1400240078a9a00240038679007617b404e40018006002c04c80010022059c00a4011803a009a000c027001a007c005802701322574010801b00022ba47568011012a08241fc9190802300b4009400980122e6a005c0990012002c00d89e715d20044007802105a20ca4250848f09b200345de40018036) (q (ReplayFast.packedGroup 1 0xc007802917d90016000800f000a006c012800d15dd00160008029001e00643228021000a005a003c01909b2136c006800f17790016004800714aa) (ReplayFast.packedGroup 0 0x8029001e000c000848317c1000e00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36378 : (runProg 6 (evenMask 217) (s36378,get4 s36378 0) p36378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have good : Claims4 f s36378 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,Z7416,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5206 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5910,Z1818,Z1818⟩,⟨(R u120 Z2857 120),Z6708,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4343,(R Z7693 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5376 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6086,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6806,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z460,(R Z4590 u107 107),Z460,Z460⟩,⟨Z1370,(R (R Z5531 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2285,(R Z6272 u77 77),Z2285,Z2285⟩,⟨Z3517,(R Z6919 u77 77),Z3517,Z3517⟩⟩,⟨⟨Z689,(R (R Z4948 u90 90) u117 117),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5757 u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6452,Z2560,Z2560⟩,⟨Z3735,Z7148,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4200,Z7515,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5252,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨(R u121 Z2949 121),Z6733,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4392,(R Z7753 u28 28),(R u7 Z303 7)⟩,⟨Z1128,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1128,Z1128⟩,⟨(R Z2131 u107 107),(R Z6130 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3322,(R Z6829 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z520 76),(R Z4633 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1391,(R (R Z5580 u63 63) u127 127),Z1391,Z1391⟩,⟨(R Z2345 u77 77),Z6322,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3568,Z6940,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z4975 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5788 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u52 Z2620 52),Z6502,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3799,Z7220,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4247,Z7584,(R u1 Z45 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5288 u117 117),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R Z1919 u102 102),Z6008,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6757,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4468 u63 63) u127 127),Z7831,(R (R u71 Z333 71) u87 87)⟩,⟨(R u20 Z1199 20),Z5431,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2186,Z6182,Z2186,Z2186⟩,⟨Z3375,Z6853,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z585 76),Z4688,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1496 u77 77),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6364 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3616,Z6983,Z3616,Z3616⟩⟩,⟨⟨Z774,(R Z5017 u117 117),Z774,Z774⟩,⟨(R u38 Z1724 38),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u52 Z2674 52),(R Z6558 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3858,(R Z7295 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4291 u90 90),Z7615,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5319 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6047,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z6780,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4511 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1280 121),Z5492,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6232,Z2247,Z2247⟩,⟨Z3430,Z6886,Z3430,Z3430⟩⟩,⟨⟨Z609,(R (R Z4730 u63 63) u127 127),Z609,Z609⟩,⟨Z1565,(R (R Z5686 u63 63) u127 127),Z1565,Z1565⟩,⟨(R u104 Z2495 104),Z6408,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3670,Z7069,Z3670,Z3670⟩⟩,⟨⟨Z798,Z5042,Z798,Z798⟩,⟨(R Z1764 u102 102),(R (R Z5846 u63 63) u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2741,Z6626,Z2741,Z2741⟩,⟨Z3898,(R Z7332 u77 77),Z3898,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4108 u117 117),(R Z7491 u28 28),(R u1 Z17 1)⟩,⟨Z864,Z5215,Z864,Z864⟩,⟨(R u52 Z1826 52),Z5954,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6716,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z261,Z4352,(R Z7733 u28 28),Z261⟩,⟨Z1108,(R (R Z5382 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6098,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 Z3204 126),Z6810,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4596 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1375,(R (R Z5555 u107 107) u117 117),Z1375,Z1375⟩,⟨(R Z2289 u107 107),(R Z6292 u77 77),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3524,(R Z6923 u77 77),Z3524,Z3524⟩⟩,⟨⟨Z693,Z4954,Z693,Z693⟩,⟨Z1634,(R (R Z5767 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u52 Z2572 52),Z6462,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3741,(R Z7175 u77 77),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4216,(R Z7523 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z5268 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1862 104),Z5986,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2953 121),Z6740,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4406 u117 117),Z7772,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u46 46),Z6138,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3326,Z6833,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4647 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1427,(R (R Z5597 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2380 126),Z6334,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z6950,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),Z4983,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5796 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6518,Z2652,Z2652⟩,⟨Z3808,Z7232,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4256 u90 90),(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5294 u117 117),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z1923 u117 117),Z6020,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6763,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4478 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1224 120),Z5452,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2196,Z6192,Z2196,Z2196⟩,⟨Z3385,Z6859,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z589 76),(R Z4694 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1530 126),Z5666,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6372,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3632,(R Z7037 u77 77),Z3632,Z3632⟩⟩,⟨⟨Z782,(R Z5022 u107 107),Z782,Z782⟩,⟨Z1740,(R (R Z5827 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6572,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,⟨Z3863,(R Z7300 u77 77),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4300 u90 90) u117 117),Z7631,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),(R (R (R Z5326 u63 63) u90 90) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6054,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3107,Z6786,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z392 1),Z4560,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R Z5498 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2254,(R Z6240 u77 77),Z2254,Z2254⟩,⟨Z3446,Z6890,Z3446,Z3446⟩⟩,⟨⟨Z621,Z4927,Z621,Z621⟩,⟨(R Z1579 u63 63),Z5693,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7074,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z802 76),(R Z5047 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1787,(R Z5853 u117 117),Z1787,Z1787⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6644,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨(R Z4060 u90 90),(R (R Z7353 u28 28) u77 77),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4118 u63 63) u127 127),Z7501,(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R (R Z5221 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z6722,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4368 u63 63) u127 127),(R Z7740 u28 28),(R u38 Z267 38)⟩,⟨Z1118,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6108 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),Z6815,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4616 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,(R Z5562 u117 117),Z1379,Z1379⟩,⟨Z2313,Z6304,Z2313,Z2313⟩,⟨Z3531,(R Z6928 u77 77),Z3531,Z3531⟩⟩,⟨⟨(R Z700 u77 77),Z4960,(R Z700 u77 77),(R Z700 u77 77)⟩,⟨Z1643,(R (R Z5773 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2596,Z6472,Z2596,Z2596⟩,⟨Z3759,(R Z7181 u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7554,(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5277 u107 107),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u38 Z1874 38),Z5994,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2957 121),(R Z6748 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4418 u63 63) u127 127),Z7783,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5418,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),Z6154,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3341,(R Z6840 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z577 76),Z4654,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1447,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6350,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3595,Z6960,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),Z4994,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z6534 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3824,(R Z7254 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4268 u90 90),(R Z7596 u28 28),(R u65 Z69 65)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨(R u38 Z1943 38),Z6032,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z3020 57),(R Z6768 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4490,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5472 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,Z6200,Z2206,Z2206⟩,⟨Z3412,Z6866,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4707 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1542 126),(R (R Z5671 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6380,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3645,(R (R Z7058 u28 28) u77 77),Z3645,Z3645⟩⟩,⟨⟨Z787,Z5029,Z787,Z787⟩,⟨Z1753,(R Z5833 u117 117),Z1753,Z1753⟩,⟨Z2722,Z6586,Z2722,Z2722⟩,⟨Z3873,(R Z7309 u77 77),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7639,(R u76 Z182 76)⟩,⟨Z1079,(R (R Z5348 u90 90) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z6063 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3121 u116 116),Z6793,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4570,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1353,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1353,Z1353⟩,⟨(R Z2266 u12 12),(R Z6248 u77 77),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩,⟨⟨Z653,(R Z4933 u117 117),Z653,Z653⟩,⟨Z1591,Z5700,Z1591,Z1591⟩,⟨(R u57 Z2524 57),Z6424,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3715,Z7081,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1791,Z1791⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6660,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z4074,(R (R Z7359 u28 28) u77 77),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4192 u90 90),Z7506,(R u65 Z25 65)⟩,⟨Z909,(R (R Z5246 u63 63) u127 127),Z909,Z909⟩,⟨Z1846,Z5972,Z1846,Z1846⟩,⟨(R u57 Z2945 57),Z6727,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4384,(R Z7745 u28 28),(R Z295 u102 102)⟩,⟨Z1124,(R Z5395 u90 90),Z1124,Z1124⟩,⟨(R u121 Z2117 121),Z6118,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z6822,Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),Z4624,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,(R (R Z5571 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2322,(R Z6312 u28 28),Z2322,Z2322⟩,⟨Z3550,(R Z6936 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z704,(R (R Z4965 u63 63) u127 127),Z704,Z704⟩,⟨(R Z1655 u128 128),Z5781,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2611,Z6492,Z2611,Z2611⟩,⟨Z3765,Z7203,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,Z7575,(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z5283 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1885,Z6001,Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6752,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4440,Z7799,(R u71 Z326 71)⟩,⟨Z1184,Z5426,Z1184,Z1184⟩,⟨Z2177,Z6174,Z2177,Z2177⟩,⟨Z3355,(R Z6845 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4672 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1470 u30 30),(R (R Z5637 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2423,Z6358,Z2423,Z2423⟩,⟨Z3611,(R Z6972 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),Z5000,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z6544 u28 28),Z2665,Z2665⟩,⟨Z3835,Z7275,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R Z4283 u90 90),Z7602,Z88⟩,⟨Z1044,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6042,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u57 Z3033 57),(R Z6773 u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4500 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1274 121),Z5483,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3424,Z6878,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1554,(R (R Z5676 u107 107) u117 117),Z1554,Z1554⟩,⟨(R u104 Z2482 104),Z6398,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3663,(R Z7062 u77 77),Z3663,Z3663⟩⟩,⟨⟨Z794,(R (R Z5035 u63 63) u127 127),Z794,Z794⟩,⟨(R Z1760 u102 102),(R Z5839 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2732,Z6602,Z2732,Z2732⟩,⟨Z3877,(R Z7323 u77 77),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4331,Z7656,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5361 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6797,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z436 u77 77),Z4584,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1363 u28 28),Z5513,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),(R Z6258 u77 77),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3472,Z6900,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4940 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5707 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2541 121),Z6436,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,Z7103,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5199 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1814,Z1814⟩,⟨Z2825,Z6672,Z2825,Z2825⟩,⟨(R Z4086 u107 107),Z7398,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4102,(R Z7424 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z5918,Z1820,Z1820⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6713,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,Z7704,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5378 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6087,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 Z3197 126),Z6807,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4592 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1372,Z5549,Z1372,Z1372⟩,⟨(R u76 Z2286 76),(R Z6280 u77 77),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3519,(R Z6920 u77 77),Z3519,Z3519⟩⟩,⟨⟨Z690,(R Z4950 u90 90),Z690,Z690⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5759 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2561 52),(R Z6454 u28 28),(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3737,Z7154,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4203,Z7516,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z5254 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1855 104),Z5980,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2950 121),Z6735,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4400,(R Z7755 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z6132 u28 28),Z2136,Z2136⟩,⟨Z3323,Z6830,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),(R Z4636 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1392,(R Z5582 u117 117),Z1392,Z1392⟩,⟨(R Z2346 u77 77),Z6324,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3569,Z6942,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),Z4977,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5792 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2623 52),Z6506,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3801,Z7223,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,Z7585,(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5290,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6014,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6758,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,Z4473,Z7837,Z334⟩,⟨(R Z1206 u56 56),(R (R Z5442 u63 63) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2187,Z6184,Z2187,Z2187⟩,⟨Z3376,Z6855,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4689 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1497 u77 77),(R (R Z5652 u63 63) u127 127),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2449 u107 107),Z6366,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3618,Z6988,Z3618,Z3618⟩⟩,⟨⟨Z778,Z5019,Z778,Z778⟩,⟨Z1726,Z5817,Z1726,Z1726⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6560 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3859,(R (R Z7297 u28 28) u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4292 u90 90),Z7619,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u87 87),(R Z5320 u90 90),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1995 7),Z6048,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6781,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4512 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1282 u90 90),(R (R Z5493 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,(R Z6234 u77 77),Z2248,Z2248⟩,⟨Z3441,Z6887,Z3441,Z3441⟩⟩,⟨⟨Z615,(R (R Z4731 u63 63) u127 127),Z615,Z615⟩,⟨Z1574,Z5688,Z1574,Z1574⟩,⟨(R u104 Z2498 104),(R Z6409 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3675,Z7070,Z3675,Z3675⟩⟩,⟨⟨Z799,(R Z5043 u117 117),Z799,Z799⟩,⟨Z1765,(R Z5848 u117 117),Z1765,Z1765⟩,⟨Z2744,Z6632,Z2744,Z2744⟩,⟨Z3935,(R (R Z7333 u28 28) u77 77),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4114,Z7492,(R u1 Z18 1)⟩,⟨(R u20 Z866 20),Z5216,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1827,Z5956,Z1827,Z1827⟩,⟨(R u57 Z2938 57),Z6718,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4356 u117 117),(R Z7734 u28 28),(R u38 Z263 38)⟩,⟨Z1113,(R (R Z5383 u90 90) u107 107),Z1113,Z1113⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6100,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3205 126),Z6811,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z473,(R Z4600 u107 107),Z473,Z473⟩,⟨Z1376,(R Z5557 u107 107),Z1376,Z1376⟩,⟨Z2295,Z6294,Z2295,Z2295⟩,⟨Z3525,(R Z6924 u77 77),Z3525,Z3525⟩⟩,⟨⟨Z695,Z4956,Z695,Z695⟩,⟨Z1637,Z5768,Z1637,Z1637⟩,⟨(R u52 Z2573 52),Z6464,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3752,(R Z7177 u77 77),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4219 u107 107),(R Z7524 u28 28),(R u65 Z34 65)⟩,⟨Z943,(R Z5273 u117 117),Z943,Z943⟩,⟨(R Z1868 u116 116),Z5988,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2954 121),Z6741,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4408 u117 117),Z7778,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u46 46),Z6144,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3328,Z6835,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4648 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R Z5613 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2384 126),Z6338,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3589,Z6953,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),Z4986,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5797 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6522,Z2657,Z2657⟩,⟨Z3809,Z7241,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4263 u90 90),(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5296,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u38 Z1930 38),Z6026,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6764 u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4484,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),(R (R Z5453 u63 63) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2198,(R Z6194 u28 28),Z2198,Z2198⟩,⟨Z3386,Z6860,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z590 76),(R Z4696 u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1535 126),Z5667,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6374,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3633,(R Z7054 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5025 u107 107) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1741,(R Z5828 u117 117),Z1741,Z1741⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6574,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,⟨Z3864,(R Z7301 u77 77),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R Z4307 u90 90),(R Z7633 u28 28),Z141⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5331 u90 90) u107 107),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6056,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6787,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5499 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2256,(R Z6244 u77 77),Z2256,Z2256⟩,⟨Z3451,(R Z6891 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z623,Z4929,Z623,Z623⟩,⟨Z1580,(R Z5694 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,Z7075,Z3710,Z3710⟩⟩,⟨⟨(R u76 Z803 76),Z5049,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,⟨(R u62 Z2781 62),Z6650,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4064,(R (R Z7354 u28 28) u77 77),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4119 u63 63) u127 127),(R Z7502 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z879 20),Z5222,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u52 Z1834 52),(R Z5966 u77 77),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2942 57),Z6723,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z268,Z4375,(R Z7741 u28 28),Z268⟩,⟨Z1119,(R (R Z5388 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6112,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z6817,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z484,(R (R (R Z4618 u63 63) u107 107) u127 127),Z484,Z484⟩,⟨Z1381,(R (R Z5565 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z6306,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3533,Z6932,Z3533,Z3533⟩⟩,⟨⟨(R Z701 u77 77),Z4961,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨Z1644,Z5774,Z1644,Z1644⟩,⟨(R Z2607 u116 116),Z6478,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3760,(R Z7184 u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,(R Z7568 u28 28),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5278 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1876 38),Z5996,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2958 121),Z6749,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u63 63) u127 127),Z7791,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5422 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6160,Z2164,Z2164⟩,⟨Z3351,(R Z6841 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z578 76),(R Z4660 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1459,(R (R Z5631 u63 63) u127 127),Z1459,Z1459⟩,⟨(R Z2396 u102 102),Z6352,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3596,(R Z6961 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),Z4996,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5802 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),(R Z6536 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3825,Z7258,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4275 u90 90),Z7598,(R u65 Z70 65)⟩,⟨Z1032,(R (R Z5302 u63 63) u127 127),Z1032,Z1032⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6036,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u57 Z3021 57),(R (R Z6769 u28 28) u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4491,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5473 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6204,Z2207,Z2207⟩,⟨Z3413,Z6868,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4708 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1546 126),(R Z5673 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6386,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R Z7059 u77 77),Z3647,Z3647⟩⟩,⟨⟨Z788,Z5031,Z788,Z788⟩,⟨Z1754,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1754,Z1754⟩,⟨Z2723,Z6588,Z2723,Z2723⟩,⟨Z3874,(R Z7313 u77 77),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7643 u28 28),(R u76 Z185 76)⟩,⟨Z1082,(R Z5350 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6064 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6794,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4572,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5508 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2267 u12 12),(R Z6252 u77 77),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3469,Z6895,Z3469,Z3469⟩⟩,⟨⟨Z654,Z4935,Z654,Z654⟩,⟨(R Z1600 u87 87),(R (R Z5701 u63 63) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u57 Z2525 57),Z6426,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3719,Z7096,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5056 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R (R Z5862 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6662,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4076,(R Z7366 u77 77),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4195,Z7508,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5248,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1848,Z5974,Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z6728,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4387 u107 107),(R Z7748 u28 28),(R Z296 u102 102)⟩,⟨Z1125,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2119 121),Z6120,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),Z4628,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,Z5572,Z1388,Z1388⟩,⟨Z2323,Z6314,Z2323,Z2323⟩,⟨Z3563,Z6937,Z3563,Z3563⟩⟩,⟨⟨Z705,Z4967,Z705,Z705⟩,⟨(R Z1656 u128 128),(R (R Z5782 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2612 u116 116),(R Z6494 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3778,Z7204,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1888,Z6002,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6753,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,Z7802,(R u71 Z327 71)⟩,⟨(R u20 Z1187 20),(R Z5427 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2180,Z6176,Z2180,Z2180⟩,⟨Z3359,Z6848,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z582 76),(R Z4679 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),(R (R Z5642 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2425 u63 63),Z6360,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5001 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z5809 u107 107),Z1706,Z1706⟩,⟨(R u52 Z2668 52),(R Z6546 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3837,Z7277,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4284 u90 90),Z7604,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z5312 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1977,Z6043,Z1977,Z1977⟩,⟨(R u57 Z3034 57),(R Z6775 u77 77),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R (R Z5487 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3425,Z6880,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1555,(R Z5678 u107 107),Z1555,Z1555⟩,⟨(R u104 Z2485 104),Z6400,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3665,(R Z7064 u77 77),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z795 76),Z5036,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1761 u102 102),Z5841,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,Z6608,Z2735,Z2735⟩,⟨Z3878,(R Z7325 u77 77),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4332,(R Z7688 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1095,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1095,Z1095⟩,⟨(R u71 Z2023 71),Z6076,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6799,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4586 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5517 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,(R Z6260 u77 77),Z2282,Z2282⟩,⟨Z3473,(R Z6901 u77 77),Z3473,Z3473⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4942 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5754 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,Z7121,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z845 65),(R Z5200 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z5886,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2848 u56 56),Z6692,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4088 u107 107),Z7399,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4104,Z7489,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5210,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1821 52),Z5930,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6714,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4348,Z7714,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5380 u90 90),Z1103,Z1103⟩,⟨(R u104 Z2074 104),Z6090,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3198 126),(R Z6808 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4594 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1373,(R (R Z5550 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2287 76),(R Z6281 u77 77),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3521,(R Z6921 u77 77),Z3521,Z3521⟩⟩,⟨⟨Z691,(R (R (R Z4951 u63 63) u90 90) u127 127),Z691,Z691⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2563 52),(R Z6456 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3738,Z7155,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,Z7518,(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5256,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),Z5982,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2951 121),Z6737,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4404,(R Z7763 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5406 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨Z3324,Z6831,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z525 76),Z4644,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1393,Z1393⟩,⟨(R Z2347 u77 77),Z6326,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3570,Z6947,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4978 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5794 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6508,Z2632,Z2632⟩,⟨Z3805,Z7224,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4251 u63 63) u127 127),(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z982 20),(R (R Z5291 u63 63) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6016,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6760,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4474,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,Z5447,Z1222,Z1222⟩,⟨Z2188,Z6188,Z2188,Z2188⟩,⟨Z3382,Z6856,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4690 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1498 u77 77),(R Z5663 u107 107),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6368,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3619,(R Z6997 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5020 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1729 38),(R Z5819 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6566 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3860,(R Z7298 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4296 u90 90),Z7622,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5321 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1996 7),Z6050,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6782,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4555 u107 107),Z387,Z387⟩,⟨(R (R Z1310 u28 28) u30 30),Z5494,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2250,(R Z6236 u77 77),Z2250,Z2250⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩,⟨⟨Z618,(R (R Z4732 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1577 u63 63),Z5691,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2503 u128 128),(R Z6410 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3677,(R Z7072 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z800,Z5045,Z800,Z800⟩,⟨Z1770,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1770,Z1770⟩,⟨Z2772,Z6638,Z2772,Z2772⟩,⟨Z3966,(R Z7346 u77 77),Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,Z7494,(R u65 Z19 65)⟩,⟨Z869,(R Z5218 u117 117),Z869,Z869⟩,⟨(R u52 Z1828 52),Z5958,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2939 57),Z6719,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u38 Z265 38),Z4364,(R Z7735 u28 28),(R u38 Z265 38)⟩,⟨Z1114,(R (R Z5384 u90 90) u107 107),Z1114,Z1114⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z6812,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4602 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1377,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1377,Z1377⟩,⟨Z2308,Z6296,Z2308,Z2308⟩,⟨Z3527,(R Z6925 u77 77),Z3527,Z3527⟩⟩,⟨⟨Z696,(R Z4957 u107 107),Z696,Z696⟩,⟨Z1638,Z5769,Z1638,Z1638⟩,⟨(R u52 Z2576 52),Z6468,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3754,(R (R Z7178 u28 28) u77 77),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4220 u107 107),(R Z7527 u28 28),Z35⟩,⟨Z958,Z5275,Z958,Z958⟩,⟨Z1871,(R Z5990 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z6744,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,Z7779,(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2160,Z6146,Z2160,Z2160⟩,⟨Z3331,Z6836,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z575 76),Z4649,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),(R (R Z5616 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2386 126),Z6340,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,Z6955,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4987 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6524,Z2658,Z2658⟩,⟨Z3818,Z7244,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u90 90),(R Z7593 u28 28),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5297 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u38 Z1931 38),Z6028,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6765 u77 77),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5468,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2200,(R Z6196 u28 28),Z2200,Z2200⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z591 76),Z4704,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1536 126),(R Z5668 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6376,Z2454,Z2454⟩,⟨Z3642,(R Z7055 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R Z784 u12 12),(R Z5027 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6576,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,⟨Z3866,(R Z7303 u77 77),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4308 u90 90),Z7634,(R u20 Z160 20)⟩,⟨Z1076,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6060,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6789,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4566,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2259,(R Z6245 u77 77),Z2259,Z2259⟩,⟨Z3454,Z6892,Z3454,Z3454⟩⟩,⟨⟨Z625,Z4930,Z625,Z625⟩,⟨Z1582,Z5696,Z1582,Z1582⟩,⟨(R u57 Z2521 57),Z6418,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3712,Z7076,Z3712,Z3712⟩⟩,⟨⟨Z808,(R (R Z5050 u63 63) u127 127),Z808,Z808⟩,⟨Z1789,(R (R Z5856 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6652,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z4068,(R (R Z7355 u28 28) u77 77),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4120 u63 63) u127 127),Z7503,(R u65 Z23 65)⟩,⟨Z882,Z5227,Z882,Z882⟩,⟨(R u52 Z1838 52),(R Z5968 u77 77),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2943 57),Z6724,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z287,Z4376,(R Z7742 u28 28),Z287⟩,⟨Z1121,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2102 57),Z6114,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6818,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1384,(R Z5568 u117 117),Z1384,Z1384⟩,⟨(R Z2318 u46 46),Z6308,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3534,Z6933,Z3534,Z3534⟩⟩,⟨⟨(R Z702 u77 77),(R Z4962 u117 117),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨Z1649,Z5777,Z1649,Z1649⟩,⟨(R Z2608 u116 116),Z6480,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3762,(R Z7185 u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4231,Z7569,(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5280 u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u38 Z1877 38),Z5998,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2959 121),Z6750,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4420 u63 63) u127 127),Z7793,(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5423,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6168,Z2171,Z2171⟩,⟨Z3352,(R Z6842 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4670 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,Z5632,Z1461,Z1461⟩,⟨Z2401,Z6354,Z2401,Z2401⟩,⟨Z3609,Z6964,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),Z4997,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z6538 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3830,Z7261,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4276 u90 90),Z7599,(R u65 Z71 65)⟩,⟨Z1038,(R (R Z5306 u63 63) u127 127),Z1038,Z1038⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6038 u77 77),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u57 Z3022 57),(R Z6770 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4492,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5479 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,Z6206,Z2208,Z2208⟩,⟨Z3415,Z6870,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z595 76),(R Z4715 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1547 u90 90),(R Z5674 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6390,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3649,(R Z7060 u77 77),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z790 76),(R Z5032 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1758,(R (R Z5837 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2729,Z6592,Z2729,Z2729⟩,⟨Z3875,(R Z7320 u77 77),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4319,(R Z7646 u28 28),(R Z190 u84 84)⟩,⟨Z1083,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1083,Z1083⟩,⟨(R u71 Z2019 71),Z6068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3124,Z6795,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z427 65),(R Z4576 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,Z5509,Z1359,Z1359⟩,⟨Z2279,(R (R Z6254 u28 28) u77 77),Z2279,Z2279⟩,⟨Z3470,Z6897,Z3470,Z3470⟩⟩,⟨⟨Z657,(R (R Z4936 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5703 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2530,Z6428,Z2530,Z2530⟩,⟨Z3722,(R Z7097 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z823 1),(R Z5193 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1797,Z1797⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6664,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4082,(R Z7367 u77 77),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4196,(R Z7512 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5249 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1849 104),Z5976,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z2947 57),Z6731,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4388 u107 107),(R Z7750 u28 28),(R Z297 u102 102)⟩,⟨Z1126,(R Z5397 u90 90),Z1126,Z1126⟩,⟨(R u121 Z2126 121),Z6124,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z6825,Z3320,Z3320⟩⟩,⟨⟨(R Z518 u12 12),Z4630,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1389,(R (R Z5576 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2342,Z6316,Z2342,Z2342⟩,⟨Z3564,Z6938,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),Z4971,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),(R Z5784 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2613,(R Z6496 u28 28),Z2613,Z2613⟩,⟨Z3780,(R Z7217 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4239 u117 117),Z7579,(R u1 Z43 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5285,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1897,Z6004,Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6755,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4466 u63 63) u127 127),Z7822,(R u71 Z329 71)⟩,⟨(R u20 Z1193 20),Z5429,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2183,Z6178,Z2183,Z2183⟩,⟨Z3372,Z6849,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z583 76),(R Z4680 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1484,(R (R Z5646 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2427 u63 63),(R Z6362 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3614,Z6978,Z3614,Z3614⟩⟩,⟨⟨(R Z754 u77 77),Z5014,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1712,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨(R u52 Z2669 52),(R Z6548 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3840,(R Z7293 u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4287 u90 90),Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5317 u90 90),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z6044,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6776 u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4508,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6222,Z2244,Z2244⟩,⟨Z3427,Z6884,Z3427,Z3427⟩⟩,⟨⟨Z605,(R (R (R Z4720 u63 63) u117 117) u127 127),Z605,Z605⟩,⟨Z1556,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1556,Z1556⟩,⟨(R u104 Z2489 104),Z6404,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3666,(R Z7067 u77 77),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z796 76),Z5040,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1762,(R (R Z5842 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2738,Z6614,Z2738,Z2738⟩,⟨Z3879,(R Z7326 u77 77),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4336 u107 107),(R Z7689 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5373 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z2061 104),Z6078,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6800,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4587 u63 63) u127 127),Z450,Z450⟩,⟨Z1368,Z5519,Z1368,Z1368⟩,⟨(R u76 Z2283 76),(R Z6264 u77 77),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4946 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,(R Z5755 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,Z7124,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z847 65),(R Z5201 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),Z5902,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6698,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z4092,Z7412,Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4105 u117 117),Z7490,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5213 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5950,Z1822,Z1822⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6715 u77 77),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z247,Z4350,Z7719,Z247⟩,⟨Z1105,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6092,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 Z3199 126),Z6809,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4595 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1374,(R Z5551 u107 107),Z1374,Z1374⟩,⟨(R u76 Z2288 76),(R Z6284 u77 77),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3522,(R (R Z6922 u28 28) u77 77),Z3522,Z3522⟩⟩,⟨⟨Z692,Z4952,Z692,Z692⟩,⟨Z1633,Z5766,Z1633,Z1633⟩,⟨Z2570,Z6460,Z2570,Z2570⟩,⟨Z3739,(R Z7173 u77 77),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4215,(R Z7522 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),(R (R Z5257 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1859,Z5984,Z1859,Z1859⟩,⟨(R u121 Z2952 121),(R Z6738 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4405 u117 117),Z7769,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6136,Z2151,Z2151⟩,⟨Z3325,Z6832,Z3325,Z3325⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4646 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1426 76),(R (R Z5586 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),Z6328,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R Z6949 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R Z4982 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6512,Z2651,Z2651⟩,⟨Z3806,(R Z7228 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4252 u63 63) u127 127),(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5292,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6018,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6761,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4476,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1223 120),Z5448,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2194,Z6190,Z2194,Z2194⟩,⟨Z3384,Z6857,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4692 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1499 u77 77),Z5665,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2451 u127 127),Z6370,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3620,Z7024,Z3620,Z3620⟩⟩,⟨⟨(R Z780 u12 12),(R Z5021 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1736,(R (R Z5822 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u52 Z2680 52),(R Z6568 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3861,(R Z7299 u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4299 u90 90) u117 117),Z7627,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5323 u90 90) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1997 7),Z6052,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6785,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4556 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5495 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,(R Z6238 u77 77),Z2253,Z2253⟩,⟨Z3445,Z6889,Z3445,Z3445⟩⟩,⟨⟨Z620,Z4925,Z620,Z620⟩,⟨(R Z1578 u63 63),(R (R Z5692 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,(R Z6411 u28 28),Z2507,Z2507⟩,⟨Z3707,Z7073,Z3707,Z3707⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5046 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1773,(R (R Z5852 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u62 Z2777 62),Z6642,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4056,(R Z7349 u77 77),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,Z7498,(R u65 Z20 65)⟩,⟨(R u20 Z875 20),Z5220,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u52 Z1832 52),Z5962,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2940 57),Z6720,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z4366 u63 63) u127 127),(R Z7738 u28 28),(R u38 Z266 38)⟩,⟨Z1116,(R (R Z5385 u90 90) u107 107),Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R Z6106 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6814,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4608 u107 107) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1378,Z5561,Z1378,Z1378⟩,⟨Z2310,Z6300,Z2310,Z2310⟩,⟨Z3530,(R Z6926 u77 77),Z3530,Z3530⟩⟩,⟨⟨(R Z699 u77 77),Z4958,(R Z699 u77 77),(R Z699 u77 77)⟩,⟨Z1640,Z5772,Z1640,Z1640⟩,⟨Z2585,Z6470,Z2585,Z2585⟩,⟨Z3756,(R Z7179 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4224,Z7538,(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5276 u63 63) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u38 Z1873 38),(R Z5992 u28 28),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4416,Z7781,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),Z6148,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,(R Z6839 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z576 76),Z4651,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5621 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6348,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3593,Z6959,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4990 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R Z5800 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z6532,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,(R Z7253 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4267 u90 90),(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨Z1024,(R Z5299 u117 117),Z1024,Z1024⟩,⟨(R u38 Z1934 38),Z6030,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3018,(R Z6767 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4487,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5469 u117 117),Z1235,Z1235⟩,⟨Z2202,Z6198,Z2202,Z2202⟩,⟨Z3390,Z6865,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4706 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1541 126),Z5670,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6378,Z2461,Z2461⟩,⟨Z3644,(R Z7056 u77 77),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1752,(R (R Z5831 u63 63) u127 127),Z1752,Z1752⟩,⟨(R (R u52 Z2687 52) u56 56),Z6580,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩,⟨Z3868,(R Z7308 u77 77),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7636,(R Z163 u12 12)⟩,⟨Z1077,(R Z5346 u90 90),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6062 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3120 u128 128),Z6790,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4568,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R (R Z5502 u63 63) u127 127),Z1352,Z1352⟩,⟨(R Z2264 u12 12),(R Z6246 u77 77),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1585,(R (R Z5697 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u57 Z2522 57),Z6422,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3713,Z7078,Z3713,Z3713⟩⟩,⟨⟨Z811,(R Z5052 u117 117),Z811,Z811⟩,⟨Z1790,(R Z5858 u117 117),Z1790,Z1790⟩,⟨(R u62 Z2790 62),Z6658,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4071,(R (R Z7358 u28 28) u77 77),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4191 u90 90),Z7505,(R u65 Z24 65)⟩,⟨Z897,(R Z5231 u117 117),Z897,Z897⟩,⟨(R u104 Z1845 104),Z5970,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2944 57),Z6725,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z294,Z4383,(R Z7744 u28 28),Z294⟩,⟨Z1123,(R (R Z5393 u90 90) u117 117),Z1123,Z1123⟩,⟨(R u121 Z2115 121),Z6116,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,Z6820,Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R (R Z4620 u63 63) u107 107) u127 127),Z493,Z493⟩,⟨Z1386,Z5570,Z1386,Z1386⟩,⟨(R Z2320 u46 46),(R Z6310 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3545,Z6934,Z3545,Z3545⟩⟩,⟨⟨(R Z703 u77 77),Z4964,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R Z1654 u128 128),(R (R Z5778 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2610 u116 116),Z6484,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3763,Z7195,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4232,Z7572,(R u1 Z40 1)⟩,⟨(R Z969 u87 87),(R (R Z5281 u107 107) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u38 Z1879 38),Z6000,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2960 121),Z6751,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4431,Z7797,(R u71 Z324 71)⟩,⟨Z1182,Z5425,Z1182,Z1182⟩,⟨Z2173,(R Z6172 u77 77),Z2173,Z2173⟩,⟨Z3353,(R Z6844 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4671 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1469 u30 30),Z5636,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,Z6356,Z2402,Z2402⟩,⟨Z3610,Z6968,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R Z4998 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z6542 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3833,Z7262,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4279 u90 90) u107 107),Z7601,Z87⟩,⟨Z1041,(R Z5308 u117 117),Z1041,Z1041⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6040 u77 77),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z3032 57),(R Z6772 u77 77),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4494,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1254 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,⟨Z3422,Z6871,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z596 76),(R Z4716 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R Z5675 u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6392,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3651,(R Z7061 u77 77),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z791 76),Z5034,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1759 u102 102),Z5838,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2731,Z6600,Z2731,Z2731⟩,⟨Z3876,(R (R Z7322 u28 28) u77 77),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z194,Z4322,Z7654,Z194⟩,⟨Z1086,(R Z5357 u90 90),Z1086,Z1086⟩,⟨(R u71 Z2021 71),Z6070,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,(R Z5512 u107 107),Z1360,Z1360⟩,⟨Z2280,(R (R Z6256 u28 28) u77 77),Z2280,Z2280⟩,⟨Z3471,Z6898,Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z4937 u90 90),Z663,Z663⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2535 121),Z6434,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,Z7100,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z840 65),(R Z5198 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R Z5868 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2816 126),Z6670,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4084,(R Z7379 u77 77),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4197,Z7513,(R u65 Z28 65)⟩,⟨(R Z913 u84 84),Z5250,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1851 104),Z5977,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2948 57),(R Z6732 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4390,(R Z7751 u28 28),(R Z298 u102 102)⟩,⟨Z1127,(R Z5401 u90 90),Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩,⟨⟨Z519,Z4632,Z519,Z519⟩,⟨Z1390,(R Z5577 u117 117),Z1390,Z1390⟩,⟨(R Z2344 u77 77),Z6318,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3566,Z6939,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),Z4974,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u52 Z2619 52),Z6500,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3782,Z7218,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),Z7581,(R u1 Z44 1)⟩,⟨(R u20 Z976 20),Z5287,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1908,Z6006,Z1908,Z1908⟩,⟨(R u121 Z2964 121),Z6756,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4467 u63 63) u127 127),Z7829,(R u71 Z331 71)⟩,⟨Z1196,(R (R Z5430 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2185,Z6180,Z2185,Z2185⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z584 76),Z4687,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1495,(R Z5648 u117 117),Z1495,Z1495⟩,⟨Z2431,(R Z6363 u28 28),Z2431,Z2431⟩,⟨Z3615,(R Z6982 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z758,Z5015,Z758,Z758⟩,⟨(R u38 Z1723 38),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6554 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3854,(R Z7294 u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4288 u90 90),Z7614,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z5318 u90 90) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6779,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4510 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),Z5489,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨Z3428,(R Z6885 u77 77),Z3428,Z3428⟩⟩,⟨⟨Z606,(R (R Z4729 u63 63) u127 127),Z606,Z606⟩,⟨Z1564,Z5685,Z1564,Z1564⟩,⟨(R u104 Z2491 104),Z6406,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3668,Z7068,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5041 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1763 u102 102),Z5845,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2740,Z6620,Z2740,Z2740⟩,⟨Z3881,(R Z7329 u77 77),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,(R Z7690 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5375 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6080,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6803,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4588 u63 63) u127 127),Z459,Z459⟩,⟨Z1369,(R (R Z5520 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u76 Z2284 76),(R Z6268 u77 77),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,(R Z6918 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4947 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z5756 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6448,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,Z7145,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5204 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5906,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6700,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z4095,(R Z7413 u28 28),Z4095,Z4095⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36378 ok36378)
