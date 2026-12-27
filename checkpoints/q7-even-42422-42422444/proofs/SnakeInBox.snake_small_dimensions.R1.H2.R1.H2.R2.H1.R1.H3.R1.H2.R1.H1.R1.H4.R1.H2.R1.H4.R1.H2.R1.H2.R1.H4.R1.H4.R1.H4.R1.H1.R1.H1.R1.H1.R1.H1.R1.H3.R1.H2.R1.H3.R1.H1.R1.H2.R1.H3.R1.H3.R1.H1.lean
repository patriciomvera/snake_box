import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s19922 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7969714092754625363980) (lf 155653) (lf 155653)) (lf 130303739076749) (lf 66526963769417) (lf 125355869110316)) (node (lf 1187857) (lf 135802102669463) (lf 135805726941351) (lf 8043645209526441345082)) (node (lf 828750302433935496) (lf 106115288670369) (lf 16712130743) (lf 1130534358286712852)) (node (lf 1335331) (lf 14564270277) (lf 3162407) (lf 138001058758704))) (node (node (node (lf 1409359877) (lf 828753601907441700) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 137453719216338) (lf 125357211287616)) (node (lf 1204243) (lf 34638576050203) (lf 7382777930) (lf 125357748158536)) (node (lf 15944730714125) (lf 15235342531) (lf 1810621) (lf 137999849668634)) (node (lf 6778298403) (lf 557068) (lf 3211591) (lf 1130514570298343492))) (node (node (node (lf 7231862348606289805445) (lf 7969849217236121141290) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1369121227842879504) (lf 15101305049) (lf 126458467762266)) (node (lf 117108525670547) (lf 12684992669) (lf 1958065) (lf 137997836304392)) (node (lf 4228128799) (lf 954873085387358340) (lf 3227913) (lf 1130507970812559392)) (node (lf 100067236438178) (lf 1843401) (lf 109961632350236) (lf 855785093397463048))) (node (node (node (lf 94568470151309) (lf 891817186803892286) (lf 94568470151309) (lf 94568470151309)) (lf 12550824083) (lf 1099008066820260036) (lf 9150593961442522431532)) (node (lf 14563860629) (lf 7084410014100092207262) (lf 2023603) (lf 1130491476795719692)) (node (lf 87046201075363972919820304) (lf 48933166964805) (lf 3227925) (lf 1130507971215212582)) (node (lf 102266259726498) (lf 48384216547348) (lf 9150449837458353291292) (lf 5903624713299868942348)))) (node (node (node (node (lf 548883) (lf 972878683977744396) (lf 548883) (lf 548883)) (lf 8707709976289488486540) (lf 15101272277) (lf 105565330604086)) (node (lf 2214731785) (lf 105015642742935) (lf 1108016365720846502) (lf 8486484160886587736122)) (node (lf 972878685320429704) (lf 869299194036617376) (lf 8121139288) (lf 1130494776001740822)) (node (lf 11208532131) (lf 1663051) (lf 3309863) (lf 1130522265537675312))) (node (node (node (lf 2483134469) (lf 855785095410728998) (lf 2483134469) (lf 2483134469)) (lf 12819243183) (lf 14832853205) (lf 123158724870216)) (node (lf 1812127763) (lf 105016045559979) (lf 1941677) (lf 123159530176596)) (node (lf 121506840682637) (lf 1613893) (lf 7919747134) (lf 138001460477978)) (node (lf 94569074278532) (lf 7449731147) (lf 3342663) (lf 138002266128458))) (node (node (node (lf 1188989885118226436) (lf 7969849220534656024624) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 106114751766673) (lf 6913040483) (lf 126459138850916)) (node (lf 1237015) (lf 4362592315) (lf 974931) (lf 1130496974085505032)) (node (lf 253979) (lf 12027736546106405347394) (lf 3178765) (lf 1130534359092019232)) (node (lf 1035927981531652258) (lf 6107603027) (lf 126454307012636) (lf 855758702970912776))) (node (node (node (lf 647185) (lf 8781623061066245931070) (lf 647185) (lf 647185)) (lf 1499191) (lf 1099008066820014244) (lf 8043618185729653817398)) (node (lf 12416376969) (lf 864796144030826654) (lf 1859795) (lf 138001058463756)) (node (lf 123705863954589) (lf 48933166964745) (lf 3277079) (lf 1130522264866586662)) (node (lf 24741897609229) (lf 121510599237829) (lf 136349911810076) (lf 6493920523659648335884)))) (node (node (node (node (lf 1335429) (lf 7969714097152671875092) (lf 1335429) (lf 1335429)) (lf 3288719403) (lf 15101272265) (lf 105565599039546)) (node (lf 10805715085) (lf 9076653869361651925142) (lf 9076870067985174806694) (lf 9150539929242110165056)) (node (lf 50031738707987) (lf 5033730115) (lf 136905573990584) (lf 1130507970141470742)) (node (lf 11476983971) (lf 13826089154) (lf 3178801) (lf 138001998348358))) (node (node (node (lf 11074084997) (lf 972878685722574886) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 14832803997) (lf 1736788)) (node (lf 12013723795) (lf 1126004373065261226) (lf 7449927759) (lf 125358956118106)) (node (lf 990879889489035404) (lf 97926681115941660810297348) (lf 3252619) (lf 138003205521434)) (node (lf 125355869642884) (lf 1695947) (lf 3318163) (lf 5460866824533992112136))) (node (node (node (lf 109960827576452) (lf 104465953521726) (lf 109960827576452) (lf 109960827576452)) (lf 864788446912544912) (lf 15369789635) (lf 7084387488397454164012)) (node (lf 1252030385236402194) (lf 96111964126363120197550110) (lf 2023669) (lf 1130512367248523272)) (node (lf 10805829783) (lf 127007083520195) (lf 3162383) (lf 138001058660388)) (node (lf 3959791659) (lf 14295916739) (lf 8412490002516081475612) (lf 882780300735184904))) (node (node (node (lf 1216014783430770704) (lf 909834883848290372) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 531458844581576726) (lf 61029942616103) (lf 9150449851752004452406)) (node (lf 12416458901) (lf 35738289045536) (lf 2040053) (lf 137998105378828)) (node (lf 12953329821) (lf 57729259970569) (lf 3195163) (lf 138001058709546)) (node (lf 97318390292645) (lf 9003002018649834406036) (lf 9150611967044938924060) (lf 7305577262904345001996)))) (node (node (node (node (lf 1597603) (lf 891800691847462938) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 1794139) (lf 136351925076026)) (node (lf 1187977) (lf 16711622839) (lf 66527500738633) (lf 116561655005256)) (node (lf 10404369013426501148690) (lf 14161584323) (lf 2056413) (lf 137998776467478)) (node (lf 15235113123) (lf 5033730061) (lf 3277119) (lf 1130512370872401982))) (node (node (node (lf 13221601413) (lf 7969849215037097885734) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 1576312652178243614) (lf 1835104)) (node (lf 5704491029) (lf 12685107373) (lf 16040911055) (lf 126459138850916)) (node (lf 8117414157133615890572) (lf 125908377215173) (lf 3318163) (lf 1130494776672829472)) (node (lf 1324114369164197927) (lf 16040714443) (lf 3187075) (lf 5903624711100845686792))) (node (node (node (lf 95118293082253) (lf 1071965575314260038) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 57731139018789) (lf 119858310889516)) (node (lf 100066162565266) (lf 106115691372719) (lf 2007219) (lf 1103463281961631756)) (node (lf 1318945) (lf 126457260597442) (lf 3293455) (lf 1130496976098770982)) (node (lf 837765199746654370) (lf 981901281160872082) (lf 7822239228152575868956) (lf 972852293282758664))) (node (node (node (lf 1433759) (lf 972886378143219782) (lf 1433759) (lf 1433759)) (lf 105015777091735) (lf 131407143526599) (lf 123157516910646)) (node (lf 14564139157) (lf 106115691389105) (lf 8121147447) (lf 1130494775867523092)) (node (lf 123708011454621) (lf 110514274869385) (lf 3178785) (lf 1130514568553513002)) (node (lf 103915728511141) (lf 1777753) (lf 116559775957036) (lf 8781316788803793485836))))) (node (node (node (node (node (lf 286725) (lf 828752500785184780) (lf 286725) (lf 286725)) (lf 6936768500368374268044) (lf 1549291054346960968) (lf 126455380754476)) (node (lf 1140957193) (lf 105015642841255) (lf 131407143297191) (lf 9150449853951027707962)) (node (lf 972865490509791368) (lf 869299194305118384) (lf 16577781943) (lf 137998775828502)) (node (lf 2617548835) (lf 13490495625) (lf 3211559) (lf 1130507971886301232))) (node (node (node (lf 2483101701) (lf 855785095276511268) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 137453719216330) (lf 136352327729216)) (node (lf 1543675923) (lf 34088820293674) (lf 7382777898) (lf 126457259802696)) (node (lf 18143888187405) (lf 14161633475) (lf 1126034063100707004) (lf 138000118136858)) (node (lf 6778363941) (lf 1695823) (lf 3227975) (lf 1130534361507938372))) (node (node (node (lf 1122313) (lf 882798992432857130) (lf 1122313) (lf 1122313)) (lf 1369129474381430800) (lf 15101304993) (lf 136354072559706)) (node (lf 14295474325) (lf 864795044787617948) (lf 1941681) (lf 1130491476527284232)) (node (lf 270367) (lf 1026930679425286276) (lf 3260681) (lf 1130512368859136032)) (node (lf 126455515504802) (lf 1646737) (lf 116558702215196) (lf 972878683709308936))) (node (node (node (lf 94568470126724) (lf 8781541996272953114686) (lf 94568470126724) (lf 94568470126724)) (lf 409636) (lf 1099008066820260004) (lf 8486529189186280128556)) (node (lf 10805764233) (lf 864796144299327662) (lf 2056419) (lf 1130494775330652172)) (node (lf 10625756967207516225552) (lf 57729259987013) (lf 3162391) (lf 1130511269750145062)) (node (lf 1417261) (lf 46734747664404) (lf 8412670146501176623132) (lf 6051198665889813790732)))) (node (node (node (node (lf 548899) (lf 891794094777647124) (lf 548899) (lf 548899)) (lf 8707709974640019669132) (lf 136903762026697) (lf 116560447045686)) (node (lf 3288473609) (lf 135802505322647) (lf 1071983720075411622) (lf 9150566947541339553850)) (node (lf 972878685320413320) (lf 869298094524989600) (lf 136905708437720) (lf 1130496975025029142)) (node (lf 11476967587) (lf 745547) (lf 3326247) (lf 138000521297968))) (node (node (node (lf 4630683653) (lf 882806693175001126) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 14832853149) (lf 125357748158536)) (node (lf 3422773267) (lf 105015911276715) (lf 15906676909) (lf 125358553464916)) (node (lf 103914386137229) (lf 5704851525) (lf 3187075) (lf 138001863180314)) (node (lf 125355869642914) (lf 647239) (lf 3178841) (lf 1130534361910591562))) (node (node (node (lf 145140366778372) (lf 882809992917844030) (lf 145140366778372) (lf 145140366778372)) (lf 12953460909) (lf 827491) (lf 136354743648356)) (node (lf 1252030385236402194) (lf 4362592311) (lf 811091) (lf 1130500272620437512)) (node (lf 4228112407) (lf 1468229558448218178) (lf 3195149) (lf 1130494776941264932)) (node (lf 1400875) (lf 5704933443) (lf 7822194192156302082076) (lf 8781505937789120135176))) (node (node (node (lf 385055) (lf 1071961172301643838) (lf 385055) (lf 385055)) (lf 34638307680295) (lf 1892455) (lf 8486340043499488362550)) (node (lf 14563860617) (lf 860289795624386718) (lf 1859763) (lf 1130507969470382092)) (node (lf 12953329823) (lf 57729259986953) (lf 3293463) (lf 137999850209318)) (node (lf 26941055082509) (lf 119311307415701) (lf 8265123215508996046876) (lf 828743704692031500)))) (node (node (node (node (lf 1597573) (lf 828753600833699860) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 16711950553) (lf 1523770)) (node (lf 11879456909) (lf 9076626847213796245654) (lf 66527500755045) (lf 119859653066816)) (node (lf 10404224882845128286226) (lf 5033746499) (lf 2056411) (lf 1130511268676403222)) (node (lf 12013854883) (lf 14631420107) (lf 3244337) (lf 138002266783818))) (node (node (node (lf 13221568645) (lf 101166210678822) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1008927827197329564) (lf 125358553464916)) (node (lf 14161207443) (lf 1126003273486450858) (lf 909359) (lf 136354072559706)) (node (lf 990895282853224596) (lf 117111478853827) (lf 3260675) (lf 16845176858)) (node (lf 1324087980348203042) (lf 1695943) (lf 3342697) (lf 630578716367486984))) (node (node (node (lf 1946263557) (lf 1071961177267748926) (lf 1946263557) (lf 1946263557)) (lf 1466419) (lf 15369789603) (lf 8043618180232095678508)) (node (lf 12282159251) (lf 106115691405495) (lf 2056437) (lf 1130514566271811592)) (node (lf 12819112095) (lf 127007486189767) (lf 3211535) (lf 1130507971080994852)) (node (lf 10994520702001000833058) (lf 14295916691) (lf 8486276978811053899804) (lf 7969885227341442498568))) (node (node (node (lf 1302673) (lf 972885278631592004) (lf 1302673) (lf 1302673)) (lf 101717107957927) (lf 65427989127207) (lf 109963377180726)) (node (lf 14563942549) (lf 4362584112) (lf 2007269) (lf 1130534357749841932)) (node (lf 15100813469) (lf 57730333745161) (lf 3244315) (lf 1130507971483648042)) (node (lf 97318390292621) (lf 9002984002601856041108) (lf 102266124582956) (lf 7453151215494289850380)))) (node (node (node (node (lf 106663500726404) (lf 972865486348091418) (lf 106663500726404) (lf 106663500726404)) (lf 4228243499) (lf 6107586587) (lf 1572928)) (node (lf 11879587985) (lf 16711688377) (lf 1621353597059760200) (lf 8265096218100487585864)) (node (lf 1286173) (lf 15235326147) (lf 2056381) (lf 1130534358420930582)) (node (lf 8338730055520019054755) (lf 606276) (lf 3350935) (lf 1130514569895690302))) (node (node (node (lf 11074183301) (lf 855775195645329446) (lf 11074183301) (lf 11074183301)) (lf 35737416622125) (lf 1843297) (lf 1867876)) (node (lf 10182981046450943836164) (lf 12685107357) (lf 16040911023) (lf 136354743648356)) (node (lf 1302559) (lf 117111478853765) (lf 3350935) (lf 1130496975696117792)) (node (lf 10847144912193109418018) (lf 16040714439) (lf 3219847) (lf 720650709317664776))) (node (node (node (lf 774704907479523460) (lf 118759604682840) (lf 774704907479523460) (lf 774704907479523460)) (lf 12282388643) (lf 57181383442500) (lf 123156845821996)) (node (lf 10805764245) (lf 106115691372703) (lf 2056439) (lf 1130484879725854732)) (node (lf 53330676293661) (lf 126457663258823) (lf 3326223) (lf 1130500274633703462)) (node (lf 95669055742114) (lf 1744981) (lf 7084387479601361141788) (lf 1071931485487693832))) (node (node (node (lf 1695903) (lf 1071965570348154950) (lf 1695903) (lf 1695903)) (lf 135802505339063) (lf 131407143526567) (lf 8486484158687564480566)) (node (lf 12416458889) (lf 106115691389089) (lf 974951) (lf 1130496974890811412)) (node (lf 12953329809) (lf 14564270279) (lf 3211553) (lf 1130522265135022122)) (node (lf 97318390243469) (lf 53332287332425) (lf 1409068) (lf 891789696731136012))))) (node (node (node (node (node (lf 548869) (lf 828753600296828940) (lf 548869) (lf 548869)) (lf 8707709976289488486564) (lf 1549304248486494280) (lf 136350985551916)) (node (lf 2214731789) (lf 105015642841239) (lf 135805189808295) (lf 119859250413626)) (node (lf 972878685320429716) (lf 869299194305118368) (lf 2039929) (lf 1130491477466808342)) (node (lf 2885984291) (lf 14564270217) (lf 3227943) (lf 1130512369932877872))) (node (node (node (lf 4630585349) (lf 828755801064947750) (lf 4630585349) (lf 4630585349)) (lf 11879702699) (lf 137453652033738) (lf 116561655005256)) (node (lf 1812111379) (lf 34088820293658) (lf 6577274922) (lf 136352864600136)) (node (lf 17594132365324) (lf 15235375299) (lf 974911) (lf 138000520839194)) (node (lf 125905692565667) (lf 5302214727) (lf 3260743) (lf 1130514570432561222))) (node (node (node (lf 145136608681988) (lf 891806191687614506) (lf 145136608681988) (lf 145136608681988)) (lf 11879702701) (lf 15101272225) (lf 125359358771296)) (node (lf 14295408773) (lf 1564735) (lf 15973843120) (lf 1130493675550572552)) (node (lf 2080595991) (lf 1630279) (lf 3293449) (lf 1130514567882424352)) (node (lf 126456052375714) (lf 1843345) (lf 1277980) (lf 7305766411889671651336))) (node (node (node (lf 253969) (lf 7969903271426765963326) (lf 253969) (lf 253969)) (lf 409620) (lf 1099004218327990436) (lf 9150611975841031946284)) (node (lf 12416458903) (lf 864796144299327646) (lf 2056403) (lf 1130496974353940492)) (node (lf 10805829789) (lf 40136939708425) (lf 3211543) (lf 1130512369261789222)) (node (lf 26941055131685) (lf 48384216432660) (lf 8486457122796149047324) (lf 6124985642184786214924)))) (node (node (node (node (lf 1161964990027153412) (lf 972858889278275604) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 8707709976289488437388) (lf 14564368585) (lf 1490998)) (node (lf 3288604689) (lf 135801968320663) (lf 1108012517094375590) (lf 109964048269376)) (node (lf 32437539397651) (lf 1597507) (lf 136905708437688) (lf 1130500273559961622)) (node (lf 12013838499) (lf 120410416439491) (lf 3195179) (lf 1130534360165761072))) (node (node (node (lf 9463472261) (lf 891813892429758502) (lf 9463472261) (lf 9463472261)) (lf 11745452199) (lf 15101305045) (lf 126457259802696)) (node (lf 5570256915) (lf 9224227824150620029098) (lf 1957999) (lf 136353669906516)) (node (lf 121506572181645) (lf 6778593349) (lf 3195139) (lf 138001997414426)) (node (lf 1026915284114751620) (lf 7449731143) (lf 3277145) (lf 1130534362850115672))) (node (node (node (lf 145140366835721) (lf 891817192172601406) (lf 145140366835721) (lf 145140366835721)) (lf 11879686289) (lf 843875) (lf 136354877866086)) (node (lf 152834129715218) (lf 4362592287) (lf 679987) (lf 138001058430984)) (node (lf 253975) (lf 1468229558850879559) (lf 3244301) (lf 1130496975964553252)) (node (lf 25841543503907) (lf 5704933395) (lf 94568469331996) (lf 7305793433487435923464))) (node (node (node (lf 647199) (lf 7969885260326791331908) (lf 647199) (lf 647199)) (lf 34638307581975) (lf 57731273482279) (lf 9150422830154240180278)) (node (lf 14564139159) (lf 1581121) (lf 1728691) (lf 1130512367516958732)) (node (lf 15100813471) (lf 57730333745221) (lf 3326231) (lf 1130534359494672422)) (node (lf 26391299309604) (lf 121510330671253) (lf 8486484144393913319452) (lf 7010429357724455305228)))) (node (node (node (node (lf 1335443) (lf 855766396733440022) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 16711885001) (lf 119859250413626)) (node (lf 1187981) (lf 9076653868811560468630) (lf 57731273498697) (lf 136352327729216)) (node (lf 10404368998033204142098) (lf 13356277955) (lf 2056379) (lf 1130512368188047382)) (node (lf 15235080355) (lf 14631395522) (lf 3260721) (lf 138004682702958))) (node (node (node (lf 10000375941) (lf 1071957877524906022) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 794715) (lf 136353669906516)) (node (lf 945853788350218387) (lf 1126004372998078634) (lf 7449927759) (lf 125359358771296)) (node (lf 990895282853224588) (lf 125907571876035) (lf 3285391) (lf 138004682096666)) (node (lf 1324114368627269666) (lf 1958095) (lf 3285391) (lf 5903588682303826657288))) (node (node (node (lf 3020136461) (lf 972886383511928902) (lf 3020136461) (lf 3020136461)) (lf 450611) (lf 15504007363) (lf 8412616112101741101100)) (node (lf 12282224791) (lf 106115691405487) (lf 2007267) (lf 1130522262853320712)) (node (lf 12819095703) (lf 113263121064130) (lf 3244303) (lf 1130514568150859812)) (node (lf 102816082665643) (lf 14698569923) (lf 6863008536317934354460) (lf 891787499989942280))) (node (node (node (lf 1433745) (lf 1071964470836527172) (lf 1433745) (lf 1433745)) (lf 101717107957911) (lf 57731273252903) (lf 9150539923744552026166)) (node (lf 12416360585) (lf 4362584096) (lf 2007253) (lf 137998641610772)) (node (lf 106113677893777) (lf 13490512069) (lf 3277083) (lf 1130511270018580522)) (node (lf 103915460059301) (lf 9003002017000365523092) (lf 105564659515436) (lf 7969660049559096819724)))) (node (node (node (node (lf 1089541) (lf 101166210138138) (lf 1089541) (lf 1089541)) (lf 7449468971) (lf 6107521051) (lf 119859653066816)) (node (lf 1319057) (lf 136352328261814) (lf 7449698347) (lf 119860189937736)) (node (lf 18143888236565) (lf 13624729795) (lf 1941725) (lf 137999446966298)) (node (lf 1351717) (lf 606220) (lf 3195205) (lf 138001460822078))) (node (node (node (lf 13221666949) (lf 8781505954281794551846) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 6510288929) (lf 1884262)) (node (lf 10537312403) (lf 12953559213) (lf 131407076245678) (lf 1130480481410842632)) (node (lf 2214846491) (lf 125907571875973) (lf 3178761) (lf 1130500274231050272)) (node (lf 127005875298467) (lf 1695945) (lf 100066027552796) (lf 828753600028393480))) (node (node (node (lf 85771571798148) (lf 130854232637544) (lf 85771571798148) (lf 85771571798148)) (lf 12282388627) (lf 55531914428452) (lf 8486484153190006341676)) (node (lf 10134659209) (lf 105015911309487) (lf 2023651) (lf 1130485979237498892)) (node (lf 10625612834976808796176) (lf 126457663250626) (lf 3178773) (lf 134702523793446)) (node (lf 102266259734699) (lf 48933972254741) (lf 8043618171436002656284) (lf 5534689831825006821388))) (node (node (node (lf 1695919) (lf 8781623067663315697738) (lf 1695919) (lf 1695919)) (lf 101717107859607) (lf 127008828350631) (lf 9150566945342316298294)) (node (lf 14563942537) (lf 106115691323553) (lf 974903) (lf 1130500273425743892)) (node (lf 15101075617) (lf 13490512009) (lf 3244321) (lf 138000118644778)) (node (lf 130304007577741) (lf 66526963769429) (lf 119858310889516) (lf 972854491231764492))))) (node (node (node (node (node (lf 286739) (lf 855785093665898508) (lf 286739) (lf 286739)) (lf 8707655931444491223180) (lf 1549304248956297288) (lf 102266795671606)) (node (lf 3288473613) (lf 100617327796375) (lf 1108016365720846534) (lf 136351925076026)) (node (lf 972878684649324680) (lf 869299194305052832) (lf 8121139304) (lf 1130493676490096662)) (node (lf 2886000675) (lf 972888033719779464) (lf 3260711) (lf 1130514568956166192))) (node (node (node (lf 1409392645) (lf 828759099599880230) (lf 1409392645) (lf 1409392645)) (lf 11879702695) (lf 15101305051) (lf 1638472)) (node (lf 5570207763) (lf 32438948806682) (lf 1941733) (lf 119860995244116)) (node (lf 103914654638221) (lf 8338874188302428700867) (lf 909375) (lf 16845832218)) (node (lf 125905692565637) (lf 647243) (lf 3293511) (lf 1130534361642156102))) (node (node (node (lf 1188989885118226436) (lf 855785096081817648) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12953460911) (lf 123709823844512) (lf 136354475212896)) (node (lf 954848892909928580) (lf 35738356244535) (lf 974947) (lf 1130494775062216712)) (node (lf 4228112411) (lf 1468216364308684866) (lf 3326217) (lf 137999447556128)) (node (lf 126456052433063) (lf 123159128375440) (lf 125354795368476) (lf 7969849198544423469064))) (node (node (node (lf 385041) (lf 972881980096708670) (lf 385041) (lf 385041)) (lf 3355738132) (lf 9003074083391570215076) (lf 102266795671606)) (node (lf 14563942551) (lf 864796144299262110) (lf 2056371) (lf 1130500272888872972)) (node (lf 106113677910173) (lf 57730333745223) (lf 3227927) (lf 1130514568285077542)) (node (lf 26941055131661) (lf 117112149942421) (lf 125354795368476) (lf 6272559594774731063308)))) (node (node (node (node (lf 1204357) (lf 7305631310497920057364) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 16711885013) (lf 125356540198966)) (node (lf 9731940489) (lf 9076653869361651925158) (lf 1108016365720617126) (lf 116561118134336)) (node (lf 50029725442067) (lf 4765294659) (lf 1121531563521802424) (lf 138001058545686)) (node (lf 15235063971) (lf 119860593516738) (lf 3309867) (lf 138001461477438))) (node (node (node (lf 10000343173) (lf 909828290939273254) (lf 10000343173) (lf 10000343173)) (lf 12819226795) (lf 15101304989) (lf 136352864600136)) (node (lf 10134659219) (lf 1126004373065261234) (lf 909415) (lf 9150621005030519259220)) (node (lf 846764701413179532) (lf 6778691653) (lf 3219847) (lf 138002265882650)) (node (lf 125355399856260) (lf 909391) (lf 3211615) (lf 138004682096744))) (node (node (node (lf 13490004101) (lf 909831590682116158) (lf 13490004101) (lf 13490004101)) (lf 12953460881) (lf 15504023779) (lf 100067101294636)) (node (lf 152835740385303) (lf 4228341815) (lf 64877763379250) (lf 1130507969201946632)) (node (lf 516127) (lf 1468229558850871362) (lf 3260685) (lf 1130500274499485732)) (node (lf 32438747504683) (lf 14698586323) (lf 8043555121041219354652) (lf 7969876220142187741192))) (node (node (node (lf 647215) (lf 891820485338775620) (lf 647215) (lf 647215)) (lf 531458844581576742) (lf 61029942616135) (lf 8043645207327418089526)) (node (lf 10805747849) (lf 35738356162593) (lf 9224480056518695862450) (lf 1130514566540247052)) (node (lf 10805813393) (lf 48933166948361) (lf 3162395) (lf 1130500274902138922)) (node (lf 24741830492172) (lf 9003002018649834406084) (lf 8412724189696705167388) (lf 7231790286609372577804)))) (node (node (node (node (lf 1597587) (lf 828753600967917590) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 1117015867454554312) (lf 123157785346106)) (node (lf 11879456905) (lf 12953526455) (lf 66527500755017) (lf 9150566950839874437184)) (node (lf 10404369013426501156891) (lf 13624713411) (lf 2056429) (lf 1130514567211335702)) (node (lf 12013887651) (lf 119860593516738) (lf 3309873) (lf 1130511271360757822))) (node (node (node (lf 11074117765) (lf 7305766428382346068006) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 745551) (lf 1785946)) (node (lf 1220629) (lf 12953559227) (lf 7449927727) (lf 136354475212896)) (node (lf 990895282651824268) (lf 125908377182403) (lf 3293443) (lf 1130493677161185312)) (node (lf 1324114369164140578) (lf 13893198023) (lf 3252619) (lf 666607513386516488))) (node (node (node (lf 9887652997286160605188) (lf 108864000032838) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 483379) (lf 15504007331) (lf 9150539918246993887276)) (node (lf 100615985488019) (lf 106115691405471) (lf 2007251) (lf 1130534357481406472)) (node (lf 104464343359638) (lf 1035941177416278210) (lf 3260687) (lf 1130534359360454692)) (node (lf 102815948431523) (lf 14698569875) (lf 7084369465202851627036) (lf 909801898499457032))) (node (node (node (lf 1695889) (lf 909835983359918150) (lf 1695889) (lf 1695889)) (lf 105015777091751) (lf 61029808136231) (lf 119858981978166)) (node (lf 14563844233) (lf 4362469408) (lf 991351) (lf 1130491477332590612)) (node (lf 123705863938193) (lf 119310502125765) (lf 3293467) (lf 1130512369530224682)) (node (lf 95119232770189) (lf 9003002018649834291348) (lf 109962706092076) (lf 666609717644263436)))) (node (node (node (node (lf 872488965) (lf 828753601639006240) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 1126020867820241098) (lf 123158187999296)) (node (lf 1450129) (lf 1531963) (lf 6644391979) (lf 123158724870216)) (node (lf 18143888236557) (lf 14161600707) (lf 1941693) (lf 137999715434522)) (node (lf 3020202019) (lf 4966613004) (lf 3162439) (lf 1130534361105285182))) (node (node (node (lf 13221798021) (lf 855785095679164458) (lf 13221798021) (lf 13221798021)) (lf 11215908654132681342992) (lf 6510280736) (lf 2031736)) (node (lf 14295408787) (lf 12953559197) (lf 1958125) (lf 1130485978969063432)) (node (lf 2214846487) (lf 125908377182341) (lf 3211529) (lf 138001058627616)) (node (lf 127005875364007) (lf 1843407) (lf 102265050841116) (lf 765686710423339016))) (node (node (node (lf 94567664820356) (lf 7969885257028256448574) (lf 94567664820356) (lf 94567664820356)) (lf 12550824099) (lf 125909316706469) (lf 9150566939844758159404)) (node (lf 12416376981) (lf 105015911309471) (lf 2023635) (lf 137998104739852)) (node (lf 10625756950164884652048) (lf 1646665) (lf 3195157) (lf 138001058676774)) (node (lf 102266125508770) (lf 48384216547396) (lf 8043645193033766928412) (lf 666609712409772044))) (node (node (lf 113261375897744) (lf 135802102669479) (lf 135805726941383) (lf 105565599039546)) (node (lf 14564139145) (lf 106115557171361) (lf 16712130791) (lf 1130507970007253012)) (node (lf 8265006124671624773776) (lf 119310502125705) (lf 3277089) (lf 1130534359763107882)) (node (lf 103915460010125) (lf 66526426865737) (lf 123156845821996) (lf 7305631306099873546252))))))
set_option maxRecDepth 524288 in
private def p19922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24b6011808911a7011403888d30a79249e17282330f2a23d44898153027601ec0f289270a26023424e892b87261d12493c21d124e1644295855112530ebc0384927843a0902492c233123309dc0e049138466070413b87708aeb16d42ba48fd8032144c03d8155072e23e624e871691eb146c28b82330f2a081447a48c58a3614540398091118923d600888ed812a017a3cac51511d90b9628d85170a2a23e4172819b04661e5410288ed832207823cac19b11ca1e52474c46b069d239e2cf857891cb145417c88db84ee0b8a0cdc2e50eae1db40c188f903c6146c28b851503360194035813b11b61d24488878d040a08bc17582e7049309a4176892283371db4472878d033623e448981f30efe086428a88cf00e21554298858511b209a4473419b8eda23e448988e50f1a07cc3bf821905ca138c273819b12221d243ab81830492145404486d7005a23a40aa871b0e6a02a447688e791ce0b8a476c26911e914d629a8569019523a6114851509ce139427184db05d60b9c03f82f907620ecc4418293064e034c00d48e585ca1d5c3b6818311f2078c28d85170472081411788cf0e0202343a489070f291c06109851500e2235c2aa82ed0a620b8c2c2826903650b9648988f903c614540fb81fb0efe1e3410882e50276054c3a488cf011a01c42aa85310b0a1c043b688d711b222ee176826905c50b9648982e5023600dc124805c8f5b23b42c047018466062445d81c085cb244c39a88e904d223e40fd878d03ee1dfc10882e50a56158c2c088d90eda0a2438d88e50b2b051406542e591d2244c47c81fb0f1a165436b808b05ca1d240fb877f0422078c28a84e709b614f42c880450f5a08fc01082ed0e020b9c0788233052523a617287490a2a23a417147ad81b6011401087008b2b0b943a480fb0f290b9648988f903f61e3446d808d05ca1b5c2ca82690f2a09e407f871b0f5a239406585630a5615e421e815e8b2b244c47c81fb0f1a023446d81f70efe084428a82e305da05742bc852b0aa2233c03842e5922623e40fb877f123208cc3b681fb0f1a084428a82e50b2a0b8a172c91311f207ec3c681f70efe061c108826911fa0b92491c23f112e06ca490c5b90b0124660ac891311f207ec28d851505d60b9c14b830a92271bcc47c891712221d24042822912321dfc489892102aa1c6c39a811f0152233c46d890100e208643b681c104d2032c2b185650a5614bc2bc857102be10d408a492191f2245c11485151241244e47c891704521454489892191ce0b9a489c6f311f2245c48887490e6a047c48c877f0a36145c10581890eda086400c808511b6144c03d8155072e1c6c3d588cf01521074489491f8b7615c248cc6f311f2245c4888749010a236c11481e30a2a144c0f881e10eae00640148735023e015c2a4852b0ade2464173807b02aa0e5c38d87ab123b02a448dc41d0229246647c88e7122f146c28b8515041208341178914849323e428d85170a2a01cc03a82e704920254104820d122b062c0f0459f8b72167a489c11500e215c42dd85529223054c28a822905fa0b9a47cc8f90f29243e2bc815e920302a448048ff82ba01c4469857891f3145447c890711fe1e3417c82e7121b01cc128490b8a56242629e8044920f14540a982fb05cd23fe0d8877f0bf607943ab81e70de600dc10888f90e92236c47f811b00b6232c134827904ee1cd438d876d0152061c47a48ff811a236c10888ff02aa1c6c39a88cf120b02a4481c071120315542988567019923fe108851505ce1656176859491f317ec0d8877f0a2a01d410782290f1a07940f387570de600dc02d811b11f20b8c17682fb0e92165604688db02ba15fc29a8595048523e60d8877f04661db40c3820f04d209e447c871a91fb06cc2c0852b0a7a022c46d88f511f7000402248f98e6a051447bc0a911eb032c479c1b30ad216d42c348f181960114477c56311db16e429e48eb8b76157a474c2fb0f29239e17c8794836314540d848e581521cd2471c5390b11238620e83930f55237e2c480710a7215620d8c22f03b906ae0d580110361237628a827905f60b8a46dc13d0e6923660c381b285cb0b9438d48d7847e2356038859111a716e42a848d18236047408f87010de600d402d48cf8a260eac1d388cd8f4e22843d548cb8a2a01cc03a82ea919308cc463c1890381231618582e691870c541ac48c1802622fe00c81a8917b00cc441450789ee141a45dc2770f290b9613c879485c70b9403c82e29173145411b84bd00f60b9a285c193032a13ba205c4f10816142a45bc4f50a4522d628084f1053214320c7c18f003522ce20a88ae9163030c09948af89e2142a127c515055e0ac412f81da848f093c123807e915b08bc0ec48ab845a076a137c4fd059609ba454c00f002e0d020c6c18d03162252453c2af112a062c452c22f03b5228e0c581f503b122861db831d072d227e001889d8426226e0da88998482225e2c085b90b210ace28a82b90565225628a82b291271694448c5b50ad1063e0c6818f09dd223e1db8354911b142c27f835c9117005c063451189e21442444c09700a1221e20e86d2871f0c5c1c7488587660dd418a8356910702641c1805091030ecc1be8356871f0ec41c7487f87660df41aa44f9890621fa1e9c4f90a110f461e883d3003521fe0c8822d0391) (ReplayFast.packedGroup 6 0x6de0db846b097927763bf89a10ead12c609d899d0ad216d4044807b00f212c23a7c13b13be26742b185690b7216d429e85870e9d276625e878c9237276428d851902b204d409d89df133a159c2db85730152046c48d89dc8e9f022409d807b00f223c402282130432088400180230e9e06dc4d4846b097a1dfa4efc089027601e4478821304321c944d4872293bb04ec4ee85b50ad2033a4eec0890a8601142c3807b0a260e4c0018089027601ec03c88f1036e087c110846b0f3612f40cd49db80f624c24ecc11b027601ec2898721015226742b385b70ae6045420e83930ecd275e10d82110f052756260879e93a7120c25e49d1842a235a3b2c5130ec9273e1d383af0756233c25e8483139b0e4c3d249cb84461dfa4e4c2ef0485271e03d80790a261e6c45083970f32006418688e90391271603c88c691eb11ac0e1471980f601e425e848308d61c5438c836b11e9270e03c851511b206cc49dc93b0e7523c648c85b10b1206cc003800311e124662a2856b123127061d788ce926b24d40dc49bf89821d224dec5130a2a0b2433449bb8e8a22843a149b980e215442dc85910485242e4858550936f0bb40f18250936b26a436e49b38a260e9c1d5871711421c5248ac78304da1c32258c219030e155c2c38071037611ac25884bd119d1d3e28a874f122a1dba4d8c279131926be4d787349343062c4d049af85421dfa4d6c3970f0d26ae0c582088b53166c2d449a98a2a07cc0ee45778b6215da4d3c03703ee062c0d449a58aa601c24d1c76f05421e0a46dc51511b5268628a81f103bd24960c48924933f020c02b804712ba15324cec0a9019524ce25c8932933708940f0458f8a2a163a4ccc3b3062a0d524cbc09303f609424cac09303f6253a4c9c9110e49163e0c8822d03c114de2c7800d0b6214da4c8c2270381263e11388c6931b145417c82e2931712b424449898ab201c24c3c25704c926161cb879a930707843b949818a2a23640d9893b0e4525fe17c872692fb2364165824292f7095c13149798f360ea43cf497786e20094024455f8abe16ec29f49758e4612743974973910e1b024b8c3b500fd25be10882130eb125b6462896b829a03424b4c6c90efa1ddc4b3c36b00991d961d583a70ec9259628a815504f20baa4a6c08f12991bde37b89650db6047436f49658246047c37a46f78dee1c7409086e092af255c381813d0e09226624888a11131258606580a901461bd2298c5130ef222843bb452b842e01c42aa85310b0a1544295859112c11c06117851503ba07840f181810e01258628a896111b1258e2db858492bf15f44aec5b70a8123fe28986d311421b4246ec2e5042e173c28a895f12ba258c13c88dd0e420b8c39c82ed027a037c37c811d11fd258e2e7895d0e1205344b1495d811a257439c49638b9e1c24172895f042e01c42aa85310ace256c066496184d20b8c176824292bf144c1d483ad0ecb1d9c450876492bb022c07d86c692b702a43904959811a022c3614957827e051438e49558a2e1312483c51509ce136c0a9890705260baa2a5c5bb0a95235646a824092a709a446c4951812a253e01b805a9197253c28a8149119601c446b855505da14c4171858504d206e24a7c08d01161cec07186c8919710740a481e30a5e01c4040808b010e1b24372894b129914be0f185530aaa14bc29885710b0a06e40da8269000e232c08a811b00aa01843724935926a161244cc7670da624dc0458898929b00b402d494b8a36146407180dd0265252628d8519005a00bc09b4947876224c24a2c3a9075a1e9229dc5a900e214ec2ad45398b02162429585390a7a169c47a49438aaa01c24a0c0710aa2155429585310a7a168c47ac8f5009124fe2db85a2927b16242d885a6927706040f04937830e06d2498c513072524a628d851509ce136c149830b05c5245e189834e8f2b144c1d483ad0e0f1e1c45087848dd3079c04387948b9f1c1c48b81b105ca173c3748770918b02a439146e985ca1c1c2e782330a36145446286e906160b8c1738269051204ec49448fd8e5a228439746e9918a0b9438385cf046614540a982e705d60a2447e86e89233011400080ca91fb1c3c3938145010e079c176821d013a01fc1d188d6918b0b9438385cf0f011d361d8807e8b9f245c0d882330a36146428a851304ee241c17581c100f604ec00c8189026a0e5c462874d0e7a1c94373874f0ede1e1c08f841d03d2173a3a6c74d093a085c3a289310e5d1d3628d8519026a144c372874d0e461cec3bc81eb023e10742e748c582aa06c447e870a8e0f08cc383818912320b9428d8515118a04ec0aa815306160b8c13489368a6b14d403849398b6e159a49bc7811253085c387873f0e4e02a404680cb1252159c49ac5b70aa914d629a8556918b08cc4628707031201fc0e1893389c6136c1d98486925f14e42cb49278292053438148f5800a0d223cac21711ad1c1e119879505ca146c28b8515040a1c1c17382eb05da09dc14488c500fe23d43b8870f0f021c9c10e81450746235c045892f0d99244e39181450e1523d63c0875103ca1dc239bc5b90ac51c1e47a82330f2a0b9409d815502a6244c10e89270e9e1c1c38f8737126302341d78904924f0b94119879511ea244c10e8153027601cc28d8517040a249c39e83af125a1b2c497c02d00bd)) (q (ReplayFast.packedGroup 6 0x16e42c889c90ee607943a94167803a01ec03c84bd090604ec0b388db05da1be410889b88df300740aa858f0276010c38588c513d225a20b3c01d02aa05642c7851b0a2a0c2c171826902ce08443b84167803a04ec03885510aaa16e42db853d0b46159c38c899d0e4d007609d801d02aa054437c87690e721d843b2808900e215442dc859102ce27243ad41678982059a47ec72311c3061c374476b8a260e9c1d588fc8ed31be403d807902ce12f4235801d02a204ec289876b0ed2237c37483a7075626ea46fc08b09821cf23b4c0790a2a06040c387688ed71dac37c807b00f2059c25e846b0276144c27184db0a2a022424683451142237c0c08003030e078429883a711a5237e37481b5074e16042dc84c10b2227243c3476b8df201ec03c8167097a11ac00e815102aa04ec3a0898301121ba43b1c513074e0eac3cd875791421e6237cc167003a055437c821f042613043c146f982ce00740aa8761042a13043ad4167803a05540b3866f8cde088411187608cdf1db410f879e82cf059c00e815102aa04ec03c85150cde1db43a4879f119e01c42a885b90a7a1be43bf81e1031612c43ab46f98e6a04ec46780710aa616ec2c6857100f601cc28982a1030e074c0f188d111c2045a337c167003a055433786f90ec6055429389828ec70ebc09d81550dd211dc293846b00f601e428a87990ee6078400c835c8e1310743c346f98a4e1d82337c01d02aa01ec28983930a4e0bc624e879a82cf00740a880790112022c04187490e7a1b844d489470e76016e24e8744803b007409d80790a2a1c2402d89b302ce1c2c0f0801905e21c6c110866f0dd2022c04189b50e1919be03d846b08ee0d7438a42f1803a01ec03c87091366016c09d84bd08d619bc374821305e11ba646f81b482cf00744d9870900b604ec03d80790432059c38d84bd08d606d42c485b10ab201c4337c08b05e313043864167803a276c47c40c9859606ca02dc0790a2a06040c381e10e15007627384db0192016c178801d058a09b414a8167015209b410f807b00f2145433782a1060206e40d9846b030212f40f0861d8a4e1dfa180c13b0b1216c42b580d082cf087c03c89810b0216e42c885270e6a1304392808b0485007637c8729003a1d0402d80c905e21d8c3c7816706021e7c03d8079097a144c27184db0c3a1232180c7291306032409d807904420ebc18089150dd206d42c485b10ab2169c038876b01061e6c37589a911ef12743b946e98a2611dc3cc861d91421e6c20e861c8603088404589b882cf260c09d807300f214540b38301122a022c10988970f3e0ebc46b81e303ba1dcc37481e50dd6253c3a94897842601ec03c84bd08d606d43a8c89704851be603c80c9003a0bc402d89070e3a1d4437c821304321cf439d88dd849606c237cc13b00f601e428a873f05f21cf404586f90e9212f423582430b2616dc2c281b5126e24ea3b4c1e10e751be639e83af0e0214ac39d42f1803a032403c86f905e21ca4483871c85e3032400e86f905da016c3a8876305e2084c11089d512290bc64c18769036a16242d885a70ed61e6c1d382f08ed701ec28988a1072e1e6418683ab069d1da603d807908d612f43cf84710f390bc609d855900e2022c1784763930604ec47b8213044227543c1475180b6007406480790a2a241c17182690ea2084c11089bf0e791d4609d89c30b1216c42b5899c8df3016c06484e709b60b1414a86f88e630b2430346f984da1bd6164866f8a2a199a02dc01d019201ec03c851309ce136c28a87210e72241c14a876100b6158c20e8767072e00640f0875905420b2c3334563859626f202dc01d0e721d9403c80c9120e1d8427384db052a1c8409d807b0a26145402d875903c2077400c81e3072e1d9c20e816304961d6c04589d082c7144c28a866f059e1a0202dc01d0e7201e406489070ec21c8428a82a10cfe01e4064801d0e72241c3b0821b0eca059c02d875b06021d7a02dc13b00e6022c46b81e303ce0794371894f0e9500764f189df02c6007402d8269131a1d7a00ec9df13c6058c4ad808902b2032409d807b00f2138c26d875b1252237425e876b091a27a4026804512ee0d7c1b9801d00421d8c3b486f9036f0c541f5834082c702240b1857d0b6e15042b380450276000406641638ea2022409d815d0236058c2b185b90a7a1644022801d003e06dc1098242836f01cc02e86e682c704ec04481630a2a06dc13482e30a3605643a8830b120210f439880cd014603e437a4901815203323a8c1b704d2022409d898d0e4e02a44808751096227a629e85b90ac60332480c727011204ec03d89a10ee2240410c8071074e24c43c949e784960c1a4f2c95d0b25278e28a82ed00b609a417189de930701e428a8181030e260a4efc1590192055a37fc11d023e1bfc375891b806a017202dc0890276246c0db8721133a158c2b485b90b6a14f42ab876500e2016c3a7c74b0963008c022405b811201cc022801d003e1b8c4ca805b0eb607dc4b741b7811204ec4ef84b10e4a06dc38f89a10e46086447841b7811204ec03d8079030623c448c82210b621cd42c481b6896304ec4ef874f011226742b185b90a7a12c437389e1803e01124efc089042623c2258c13b133a15a42da85870ac616e429e808900f601e425888f1008a0884001802313ba) (q (ReplayFast.packedGroup 6 0xed4260877500fe1e1c3bc82c50a36145c28a809d012a1d1418386ef0412079c32847758a36145c28a81dd03c201fc0c58774917700040234775812a08323a3c5150462078400c851307720e5a3a1c46b0dd11ce61da84e309b6163c118810d891a12f200ec10d011600743928947098224520b3c2f10f3d043e2c7855a80b7274c2608784803b016c0a9801d0b1e144c28a810f02ce156c384870f85421a12384c79f128e0bc20b3c10f00b6054c0b38947083a1bfe29387aa82cf107439c410f80b6054c086808b003a163c2898515021e13044d18684821f043404584c1128e1c2202dc10d0112251c00e858f0e76043c02d8748821f043404488de821b007403d80790a260434087872d1142274c48a410f821a059c00e858f027601ec03c810f0dfe05440a9870f0af201c42a985bb0ae21d1c4e985130e8e22842ad874311f202a408c82a105e11d0e38d87430f3d1d1e38a87770f321d0e05482a102311bfe00e858f0dfe1d0c03c807b021a1c3c172821d02ce23943b846ff8e8600740b3810d0af2043c2c7813b00e21bfc47282e50eea1d1c28988a1093a1e4a3bac10d0f211d1e00e858f0ee11bfe2a985bb0b1a15c409d85130dfe045c2ad82a10f321e7c45082f08dff04ec039811b0ab61d1c29386ff0e811d1e3a4879f11a20a840f18119000e074a2adc61d0ee50d3e2ad8070821f04340878153069d1c4e20e871685a31074168470f8e1e086c10e879913a61e7a387c58f0ee61ddc4e988ce8df714c41d4877e8ad3233c389410f803a163c086810f0ad2055c37d82e5043a059c2bc813b0a26107438788a1120a1c5a387c10d0276241438a46fb82ce00740ab88e5021a01ec03c89d30f2115a608685688af313044e0456982aa0d3e3a18111083a149c168c513119904462898799114210743cd410f883a14c2086c01d0b1e04ec3a183ab021a1cd439186fb043a01c2086c5130222043428a810f120e1d0c1a284e309b6055c17284af090e1a22087c111120e0eac3a1801d0b1e04ec0ab82e5021e01c410e856901521c2a087c10f022215e2087c111120e0eac3a1810f0ad21c3a088c2d10e8600742c7815311b50436086890707561d0c09d8111069e01c40ab84b305c90d3e48382d102ce007409d85530b7615c408a80a9069e1c42088c10d120e0eac3a1813b022215e42b480708e271dcc10e879e8ad300742c7813b00f6144c0ab82e5043a1c2c20e80cd0ef215a41cb85b5061a0c5c2d2834706ca1dd22bcc5550b6e159c2a885b90af2241c0b3801d027614540ab88e50e7e1c4c0ae88bb13391c4e48383ab003a01ec03c8513083a1c5c1cb8747062e1c4a483c2d10e8600742c7815511b71dcc3cf82f1003a163c1d5813b05a21d0c3cf8773043a01c403d80790a260e5c3a383170f2d04361688743003a163c08688db02a2054c38887730f3e087448348db8e86236c17284b30e1f236c0aa8167003a23941d5813b00e215542db8567019a1c3a46dc11b05a20eac3a18167003a163c09d87730f3e1d0410e811f00e21bac2a989950b761d4c29688da8df70eac3a1801d00f601e42898915072e1d1c18b872a8b331cec08e86fa85a300742c787430c3a1d0c4ed8915003a163c1d5813b119e01c42a985bb0b1a0a842cc81d303c60b422ccc743003a0d1403c818109c6136c24381c285a31d0c4ed8915054200742c783ab0276233c03885570b6a16641a2816700e601e427184db090e071c128826905da0b42495c0710aae16d42cc85550b6e168c2a985bb0b1a0d94187834908d6070c0e3818104d2074c4db82d0922b00742c788f592ea1cd2467c21b13951d1e2aa85b70b460c3400c836511ea0d223a1c4c102cd0d3e472870e82cf007409d807b00f2059c392834f0f0605542e7870d097a274c054846b0f161e141b583ab019a224c1a6434f803a059c03d80790a260d3c3ca878d13a61e141d283930f0d0d3e00e858f02ce1dbc03d80790a260d3c3c288a10f0e274c24e878c869f00742c781670ede086c09d80710aaa16dc2d1807b0a261e2c1b5834f06920c3418989ac869f01ec03c846b08de27620b3c01d027601ec03c8513119e12f42358483122a08540b381510e8601c42aa85b70b461d1c49489170f520d3c186839692530dac4a04747803a163c10a813b00e2154c2dd857100f61cb43bb8715054202a408c841d12621e923a1c07b0a260eac1d389cc82cf245410a807b00f2233c00e84bd090611ac0b3813b0a261d1c3a1836b12820e944954915919e007403d8079097a120c23581670b1e04ec494873b0e8e1d0c10889149253233c00e807b00f212f4241846b0b1e04ec0a987190f3a1e6448ac36b075614ec1a648cf803a163c2e7871902ce04ec03d8513122a24a439a8749135e054438d80a9119e01c42a985550b7616dc2b885a3023210743d588a1072e1e9c1868317068e0d943d14929803a059c2e7858f0e32149c48ac58f0e821ca43cf877302a21c440548907893a04ec3b180710aaa16dc2d189c704d214d246dc01d0b1e1dcc03d851300460614006830d093a2612462c9450f4e0e943d547698aa201c239cc9470f35194617782a10ca1059e00e807b00f2144c4e78517098a056400e858f0276059c0ab871900e21be42a885b90b2227243c7827d13891c664eb82150ee51be603888d50aa2) (ReplayFast.packedGroup 6 0x5244dc4525846e0bac13482e705da106a056c01d000e145411b82eb04d202ac1da84730e0e1df405689d305121ddc1b58524815b016c00e80ab000e08dc1da8707097a11ac23987790a2a0bac134875912de1d5c4658926800f15a40a4805b015602b42c7871900e2154c2dd858d0ae208d43428007076a12f446d846b0f3224a43ce4007846a044400e82a10232001c0e981e7076a11cc25e807f0ca211ac04a86f111b611b43764685846a163c1da84bd11b611ac3bb89290ef902b605685698156255208bc07d0e9d02b60a480ab015a15a44eb80710aa216e429e81170f321d840c38743110a1e5c4bb879c822f01c42a985bb0b1a15c402d81110542046408b80070236074c0f181e703ca1a14337c0710aaa16dc2c285510b7216444be4569876a02ac00e85690f4a1dca2b4c149076a016c055811109ce136c10a80710aa216e42c8866f048627242b186ef0e7502b605680ab13ae016c08880710aa616ec2b8858d0ad21d841508119022e001c08d81d303c6079c0f286858dc625443a545698aaa16dc2c285510b72164446c893704d211d412185630f3902b61a2805b076a1ce44838773028e15a41b5877c80b702ac088801d015a016c3c685790f0a1a14386c3b30e0e12743b74707845e1dd22bcc5cf0eb61e3428984e309b60d1423b84910c81016e05680ab003a14541da82370eea0bac25e876f04d211ac2bc805b0eb608640a487568af3007411b83b5097a145417584e309b60d1424682770f0102b6055895501561e0c0a383b5015a163c11a805b0ede15e41b5878a815b02ac1da8783028e044400e87a900e2154c2dd8571015a1a143d2876f1346253a056c0ab0f06051c08883450e721dbc4d1857902320da405280a901591bf6150826d0cd11a1628987068cdf00743d245798156275c03885530b7615c42a885b90a7a072c08889a3117515a603885550b6e16142a985bb0ae215442dc85910a7a04443ac877300920004001811903660b1c12145258ef21c2c189896d0ada16a41a3449f8cde23940cd42f180fa14540f081dd0302078c49140ad8e1a1e2407086fc8157007411c8579044e02ac1d180ad00b62702056c227068a1d5426088c4815705242bc82270b1e007428a80ab0a4a0bac1348289015a0bc424f821d00e215542db856707661a12292c0ab0af2089c00e8751093e149c1d98798893f0ed41d987a685e30ecc3bb40ab8af2089c00e851501560bac13484c105ca0bc40558579003a089c28a82eb0512163c385875511f10bc605484b30a6902ae2bc8227015602b600e8750815715e4113858f003a0ed42b480ab0ee616c43aa82f0815701c42a985bb0ae201dc2bc82270222144c49d82a11256046429385250f4602b4055838f0dfe127c2674685933a1c5232ec5130a2a1a122bcc5790f22197428a8229003a091c17347918292197428a8229003a0b9c17c88cf07661e4239fc01d0452145417382f912221cfa467c3b50cba0b9428a8229003a0b9c17c875f003a1974114851505d609a411084770eaf24d4038465d8222007428988cf013e23dc1d184c112f219743ab48f7919e027c088801d0a2605244ad84c10b6219743cc88a10f3601fc11288f68cbb16c43b0851309c6136c28a834508ee1244344807f044a1dcc12281d10cb9256e467876107620ecc1da879b0f3219bc2d8831308ee01c42aa85b70b460d241b5879c919f15e4260895b098219bc293814700e2154c2dd858d0ae20444467809f0542061c08b81d300aa046c0f180610de5256e293876c929f046424f8525015a02ac2674945844a01fa45dc8bb023124ee29388ce926301c42a885b90a7a012400186e8922b093403f47af8eda11d43d746eb8dd61e843b9490b80e215442aa85b90b6e14f42d18047000a0d1a483c4e309b6083c08648f18a260e5a472c21704421d6a46fc22700fd1dfe3bf87a10de5234627184db11a1236e11a89d291a308ac086474f8aa216e429e851503c2062c3a748cf8aa216e429e84b113b9233613688f08f53085410f875a8f4b08c43ba47a1844a26a2088c51302221e7e1d883928eab0ec43a8c09f00fd16c6172879e8a57159c00e851505d609a44b6870b12ca1dc2135c02506ca0122088c41d022227040a487ab04d616c43bc87510f3608cc11485590a551d4620e81110dfd1bbe14a80e5051d16c6088826b083a1eac11785b08ab3022404588cf0e8909ae088841d0f5615643bc821d1382052413580710112022c3a28787122216c6293879a84d7044420e87ab0ab21de410e8149003a14542aa85b70ace161437f879b05d609a446c826b0ecd156620e85590116020c3c389a90ddd14ae3b3852b0f0d1566088841d0f5627040a485150b1e07843b3818b04421d540388023121511ce1dc893088db022c1d2892888371d4446c426b85122674389411182921564107822b046a08dc13581110f061d842cb879c84d7156403e841b083a05242898393046208d4115820f0ef21e1c3b3808b030e12ec3d485970f4a22143d0802506e2012429e85b90b0224dc0d9847308da09ac267459781160eac23a89288ab310740a4801d0a2a23341da84bd098211ac3ba89310f361de43c382e70116084417682430b26165c2db85b10b0a156449b80710ece0eac4e987a4919f24443c348cd883a0ed44988651803a)))) (q (q (ReplayFast.packedGroup 6 0x12429285690922045a2b8c51b01f60c0a08bc049000e045c4b980e502cd15a620e8167000e03ec364456385420bbc1c586808aaf081402f45318aae01c2292c51b00920c1c29785248a5b107428d830709ce136c296452f89ce136c20e852d82ce058c07482948a57146c28c8517041204d429582a10a5a107428985150d02194c17781e70dc114b628985150e7a1b9c08f841d0bb914ae289876f0dca1cec08f82ef083a177a292c0070a26145436486cb0d8625cc150852e8923107407d81678a36139c26d828f0606058a024c515009201e40b3872f098223d43d081e10dbe0044239c0070d820e64441872a82cf012403c800709c6136c28a849108e61b3c26081670ee6078400c84891101059e23984c102cd127e00386cf01f61e3a239c04900f2139c26d84c1093e1d9c23982950e2e09b429287ab09c6136c28a82a1095e12243354473893e001c23986d2893f139c26d852b0982124402480790a2a0544168837d129614b4008802d03c2127a296c07300a1127e28985150c3a0a8420e85270bba127c3a445258a2a1de40ee824b0dea1822248c04900f6234446285250f361d842d8879913060c4c23b84910e2202a424e87730dd626843a980290a5912463b0807b11a216c43cc847709b6138c248851b0a32144c0a88741083a12743b986eb0f42047c09a85ec8a4b0124292807b11a21bfa292c4e709b61494295c2950092055c20e816b02c5149626d804900f6234428d84e702a20b44074828f060a01ae20e81628093001c024822500d61b0404b807f0a4a0d14295452580d6130439a87210e5e1ca427384e309b6124439684770a4a0a54381826d0a61149603580070d8203a4393406b809208942ad80490396149437589a10ea600a43b084c112f216c43cd8515044a07840c08799062611dc0358711015214b6006852d0b76168448b406b800e01ac367455b813e154e1d9807e80d7012428a822500d60782298c513071619ea292c4c10dfe136c29284e7052a14c420e82cf0cb914c6289841d0ced14962608515009208940f0806b05a3001c29386d680d7005427384db01d20a3c06c40498092130447a806b02ce1bfc27384db052a0b44086849d04da1db2168c2a10a26145420e86688493175416585da822f139c26d8295000e144c28a86c70d7e1b3c4b986fc809301ac260811701c601ac26088f50492045c0b388f50a4e0a841a285130a2a1d24168837d129601242ee849f823e1bca124c1670dfe149c26d84e309221e9c20e824888e703a43c9426b893a16c2124c5130a2a0a8429387af0d11045e00386d30193127436b406b8982156a024c02d1111007620e8792800f03242a98947022e0124032806b0192001c00e85150e421c9413581b1045e07840f182e705d60604124426b800e0124032806b0192007428a85310a4a1c8a024c01d019211cc24f826b022e144c45080c9000e1c8439687250426012417283ad08ee1c0447e426b819209ac2a9c01d093f145411982eb04ee001c393426b84d611ce04580890192001c4c9871c84d709ac28a80c9003a083c17380070e42084c4bf872484d7045c00387250e5e1c841d380070192007428a80710e02155429887230b6e08dc2c2895305d5045e0648007003a1454114897f05cd032600380c90e5104461d183a511b61e62064c553019204442c7855908e6053c28988a1000e1cb400387250e6a022c1d680710aa216e429e83b111e20c5c135872a8223154c06487a9022e012628988a1000e0ee43a388f1062e1cac392872d0e421c8c01283650116012429e85b90b02044449b410d893e1c6a064c117000e0ed4064810d11b61cb2086c553076a1ea40038721000e00743d287230e4a022c0a7876b0cdd03261da8553000e1c943978215019208d425e846b0e66053c23640c98aa6001c39280070e4204341188723030e0e9410a808b029e01c42a885550b7216dc2c885850192090a086c34509c6136c086455993ae1c643b74553800e1ca426081168a63001c47a452b87661cb224fc49d0e15045e00385270e69044623a873280b7167c29e4007803a044400380810116016c08b89470ab2106c17285790e1a1e1220dc23712e1045e02d800701121cfa02dc11700b61c24289851502221c3c08b42f181ca0a5208bc0070116016c08b87830a4e1e3208bc00701061bac003808300b6149c3bf405b800e022c088801d0a2614541da84c100b61c3c3c140ab923e1682003c111003a02ac00383a300de127c08b82e50b9e14ac1d6870705e21bea08bc49f000e0e8c055801d0a36145411b82e705d60bb4134811708e6154c037853108361d92298c3a70f0d14be1778680893f001c3b1849f0542145408885130c29058e2b18162893f001c24f89c08a571e543c6449f800e02ac08bc01d015a0eac1d38530815b0e8c3d2405b8f4a1dba003c0ab0222016c00380ad05ca173c24f811705e3010c28984e309b6145430a84af03a2127444c8640822f02ac00380ad0b9e127c172805b0222007428984e309b6045c3838759095e190424883450a62232c48980710a5e235208bc007015602b42e7849f022e05240384117803a001c28a807d05d609a417382ed00b602ac05685cf093e15542db852b05e2045a2a9c2770616027403f40ad800e08dc00e851500b602b410882e705da) (ReplayFast.packedGroup 6 0x114c228801a8d7f0f3c20f46bd848a24520bbc2b90a4505a60bb816900fd1a2606183f08d0b08c40c581da8d03003c0d4467b862a0ddc1aa467780720172337c149029e053440a40d18aaa224c068466b8246015a334c02501160dc4023465d8692016c02345b780ae16dc0af4653829609b4065447f8072017a23cc47908fe13ba328c4310a450c86190831f09dd02b613688f30159187618d834083fb07f402f409b8452026c17e82508c2b055403f45f585f209422f6c03500bd17ae11582508987130c29145df84a2177603e83c68bb70b5c03f45cf861e0d1a2ddc0af01b116e601f83408837055420d45b78a9615ea2dac257054506de01e81b68b670ecc1aa45b187660f1a100c12b0a4507fe10081ff0a4516b604a812d00b9168e18a83408b3b13c4291459b8a5e243a2ccc3dd017506360c681a88b2f0a7c1704595925e090a2c8c03700b916361d9835c8b1300b402e4207877601fa101c2070a3e080a2c2c0370b03025402e454d80ae15344ae80448aff049c094852286370c6c18c84ee8af30114477850c8aef02741e345718b0e2244286456f927a0d22038c14f00e115a60a489048acf00f444545638426165a2b0c13f1259156610a89c88aaf054c20d4555874e245a2a8c4f11119152628a88a6800f001c4b94541807606a2299c5b70ac114be2dc87688a5b166c2d9452b8b6a16b228bc5b50afd143e2dd859c801b14cc006450d81521652088c13d0221118e2798462855f145415743f189ea0fc2210c5130841108e2898422883f144c20f446189e61182234c4f308d11196279846488cf13cc23343f789ea0fda1f9c4f507e50fbe27a83ee87eb13d41fa44d389e2143224fc4f10a1d0ad628a82b48563145415842ad8a2a0ab2212c513084900a61c480288923001c47f447389fe22ba21bc31d111d0c06018888885e3001c36b42d1800e1b52135c0070da506c600386d08337001c3654163800e1b22098c0070d8504be00386be8227001c3604111814a0474089410f8a8216dc2c989c8821b04c4290812e81eb085404682ef047d02b60a3826d133901c621b853480d715dc2c44029803a145401482e311ba00a400e898d00d500a600e822909ce136c28a80290526055417388dd003a00a4035c10d0ee100a613480ad003a24444d8895700e226843d081b100d6078c008802901ea258437b85670b6e15cc48e84730dbd00a600386c10d8625cc36286bd015200a408f808500ae04542a480c98b7215ba038c01d122201c4064810d893a13040cd40c98a36146428987230e76107407f80f5088e1dec0998599087a17aa038c00700e102b600e89b1015a00744d882f90e061c4c488870504720b1428d85190a261e8409a86dd023e0bcc2ef40ad89820432038c6c909820322035c5151335012600386cc803b01242c7801d0e5e23d4048872d074a0c4c03580ad0b1e1ca438e814101221cb4391821b0e4a023403885550b6e168c177851b060e08d4087818911d2070a087c7250b1e1c8c28d85170e3e08140f285f480d70074024858f098223d200ec01d0f1e0074168806a803b01ac088810f01f6038c27384db052200740b1410f80d6044408785708223044415085130a2a1854003888683bb054403f4111809201ac003858f0d9203ec3b8406b809209ac035879b12aa1e0c3a0808d027a001c367858f0ab208d404881110f320c4c03885550b6e168c1da84bd08d61e741a48363117a1e5a035c51b04d60c1c024858f00d61e1c3a2877905de0772035c04904d6146c183806b0922127c17882a1060202642c7851b09a6138c28b888308c2155c0c481ae81a7034c05a449f8b1e14aa248c58f0c3901ae024826b0a360c1c03582f08603144c28a802f005a252437b838b0bb901ae11a83b50132146c183807f02ae035403542f18b1e001c28985150d921b2c2b186c284d701242c7810f0f361dcc260826a821f043c26086fe821f0124260841d021e0a8432e40918776236a024c049012202b6393800701f61b02024c04901221ca43d487250e3a02340a0876b00e215442dc859113910246048849f01590b4600380fb0d9d02b604880490f3625543c780ad0ec1059e11884bc822f00c402840ad8e8204f400386cf074e0ed405682310eea03a40ab40ad800e1b3c04c8783011a084c03885550b6e16143b9879d126e1be423a80310a4a1e62048c0ad0122001c08b4091812202b402484e709b610740b382f102c50246024851b0606024405680fb05a102b604880ad0dfd07761508490815b0124048851b060e14bc1684091815a024208bc5690da502b60248117046214540f080ad030200643d484e309b601ec25e846b0b02054400386c70d7e06d4054826d0601024628b851b0092045c118851503ba07840c5820d015a02444b840ad822e145411881e1030207740f180490f52051c29687670f0e1d14177808d11ae225c056452d8092045c118851503c2060400884e309b614b4039807b097a16342bc80070d8e1b0c4ac82ef112d163600c800709c6136c365858190fe1232296c5170a3608c428a81dd03c2062c10681e3015a1ea40a385810a5a001c361895905de235a2c0c0070d96023c4b84579891a14961be8050822f012400381170da614942b4c0fb0f2514963bc82a10f0e146c183874505de124628a867e822f)) (q (ReplayFast.packedGroup 6 0x2e40c284c70cc9061605c832509ee0992029c4a90712170c02982930ba5014e197829f071202e41cf8053065e1f543d584b30ee60f8c0d0818507960f3429b45c3894e12a41498662873b01541c4839c8a9314740cb879a8943140c40a84a087c313ac2a4439b87fe1a7a192c6b90d690c8e3bb839b0646170c19183e107120c92250c795090d0c963ce85f886470f8419283e10eee0c8c1c484a08b0b12b436444a1873607a425044cd83461b320f4c1e90bcd12861cd85cc83d30cbc3d5839f03d21dca1cdc42b05761e62191c77701720c8c29086c511290c8e210832309910e361fe86b484cb142413283ff099a0f8c1e0832f0ca90c96264801900260c92149c44d095e1282127c09f04a1065e2c287a10f4a1dfc3d182bb026a01f403d838d0036108409b824f032e137c06d80f102e20a4c17442d3865e0e6a15bc2b704b20b4c157479d80aa0e723bbc3e107620e4400c85ef83b608943da41ef80aa07ba2c2c015002e1e72192c325062e1dda1f0c2b90ffa0f84158889509d6097c12c87af0bde161417447af80e601ec1c88013062e01741058461035d056e0ad82f48bdf01d403e824507220824009805c8b0b092c10285850411131e23983f90f5d0f861f081d70bde131c0f884630f2b0c9426446b987fa1b0a2f7c5ef002e13222f7c44f08c611840d384d7862e006a264c3b10721131e26283b102cd0f860e5838907c21eac35543e183961ff41c484c707c20fe423987ab0f2a1ae21f0c1cb0f56072c2f380b907c1131e0e583890f561ff41c484c7084e135a263c1cb098e200435d44c78396131c05c84c90ffd131e26385ee8993132428446e78a2a09643734815863a0edc1c8480187fa1eac35a47ff8f561aea3fec42b09ad1fee27981768fab112c2504649892e19220bbc51502ed1f4603d82e88f9b026402846c989fa0b2c29445f182ca01fa265c325062e1182252c1990316118a1f0c4a509960f82263c7ab094a17c426386c88f77113c27f84868d33100434c44d189a2148a2ddc5bb0211135e21084d70a2605da3dcc1a708cd1ede05c83e48f6b08c426247b386f6122a352c3fb07fa1a923d7c3e1099a09923d5c44b094910fe0ad843e8b6f02142db4769811a1da23adc08902bd03460a680d0815b087c05647598eb21d6a394c1490e511bae04a86ea8cd7009c3354559811a15622abc09d0aad1ea600f899e8e3f10a438f4701812a1c020fec09503f90aa611782a88e4700b439145ad806a16b23d2c7970f42017a3d1c39307220c8c21047a18022004c3cec1db00fa0e423cdc51f0a3a1e6621084ed11291e5e03a807703b600641c84795889a12923c9c0c307e91e460d181ee8f1f089c0e3478d8312071232ec30f069516ee2dd810a80c3025403040f583ca03d229cc65d0a711c9e0c387268f1700ec0634773865e1172386c7730e1a206a3c4c42d07e11e1e281844f090d162644a81f10a91153600f854c811f023c2c441ad831606b23c2c4ef06361e0e22b801a8f030adc44a477f832222aa2a6c0830a991b5621786d4851b122c243828d01b107260c481c88efb089c0e1477b80260d52267c255099d1cce23b87328ed3048c3b4473d83061cf2154c2a911451de609f808d12051dde0d484668eeb0be41744773824604743fe477185a2148a3b7c0490a451db60a680cc8ed71d9c1c7476983d6015a3b3c6cb068114ce29985728ecb129c38e47638116084c29789030a7a23ea3b0c36706da1f3217fc52305fe111a3adc75b10da0dcc437475b86de0dc443c475986ca0dac1b488728eab086449b47538faa0d843e84029805209aa247c44f08c5122e24784dd09151d3e3a7881902421ffa3a7c123023a1fea36bc4f30dad1d2e3a587b90f62047c3db474b8e961ed409087ba8e97048c08e87b28cbb002c001865c8e93129c230450f8a1e14fa3a3c2bd04960c2a3a2c4ab0a451d0e4f282408e83148c21883408e7f113c246473d84261ba229cc53903691cee15c82ae8e730c3c1b083468e6b060c399c22103691cbe1dd83568e5b01dc03a84bc8e57085c04389428a17142c0e04729883a0462393c21903751c960c881da8e47023c02847218a2a0adc29144c989920f8238fc3cf084117b628f851d026a17b4099471d889e1182368c46308c200fc36843a180aa0e8219ec335067a006a031c03900c51c6e3de882b06ca20b238cc4ff09a51c5e209849e8e230afc21887108e2b09541324179885e05e409a471388521afa388c17102690c160b883048e1f05cc09a470d82422002385c22d0322070a384c2270e051c1e319832d0c490a8e0e882a28e0b08444c447038312070a380c8ed0582017237fc3a70a5d1bf610f814f12851bee27d85288df308940ed46f7844a07c40c581d888bb112c22e46f58de622522ccc02b0b311bce117807e8de308cc0e046ef87ba100a2afc36f07ba157c02346ed814602a43ef455f8abe02ea375c4a900bd074e01f801a830b06140f481d28dcf1154372c50309dd1b8e1d6846f06911b8625182c503960ab236fc42d07dd1b761e783ee8daf129c29144f189e21b5616084a90a451b4e01c86d1862e0d02367c8af09ba118a366c25504c51b2e21483cf07e11b261fe850884e309541658270863313a42318461007e0c641a046c788561082362c25304c91b0e27b85088d83) (q (ReplayFast.packedGroup 6 0x13f6122845303c102f605e80d2881710bc1cd86c2855f082c106824503c10a8e0b9838a831b0abc3b284fd066e129c247803f089e0a8c0c681a903120fe4205840e89fb0ac4157c18d05460fe427e82ae8b6b1a3c1ff868c88bb0144081438b8812111a149c38b05250a8e22e8113094e13cc29b82a2854b095c15245378a2a0aec284445d80a6044c151c6c30c0a188c30c825705450fee0e585b48547186416482a287c3146c29b82d0855f0abc2538250854b0b2415242ed90fa149c43240f1826a03c409b42b787221144368413180fa04c2158c4a705610636218842f031a129c12882b18eca0f8424742af822605e2130c0730bf1094632d872d0989077e396865a836300fc230419b80f224320c6c113085e05e604f85de82d31cb42f5413180ee0942089c007057e05e40038711000e044c0b8813082c3062c0ef4131857e04d2097c0150d01044e1cd842b0d860d0a049c38b0d65016605180cc8093092c106400782d2129c27980070e4204a40248747031901260b482bf000e13cc25387210252012404982f90a2a142402c80528127129c157830709d6092c049847f08cd01260038169094e13cc39082b7025204b421882bf0a2a142439189a7112a0ac416b844b04c20362003c16909e6129c15f80070862148c391804902260bec458405980b2196a089c4f3094e0afc21885230a261e7c00e400782d20afc25381b1000e04a42f1803906820064336824b040a0c1c11781e081f30fec31a4007894e0afc1768723023613cc29184e30092119c369801d05f20bec0cd813112b204cc08980df027a04bc05480f9087605842bd891f000e04520d8c169057e1c8c25384f308ba10bc28481b109c611820d8c1b10cd911760b482bf0e46129c279845d025a148c02480f981f20e6c168445d82d20afc39186430252184402c824b060e17743a3829708ba0baa321c2bf094e13cc291851300921e7c00e82fb0265184601b88ec8bfb0f443c9434386861aca27ec173088d0bc611981c284e308dc25e426b89fa09c20b4c611006e05a447641fb85920bd20b4c1690eca1c8c25384f3058217f40fd842f0a12138c2898467072a07dc32f826b02c6127417841fb80b205a425381fb08d1187e1b187d28c2305a42f145fd894e11440b4846087f7190c1fd862e83f707ec32d427b8a2a0a7412c831b04f60ab20abc0d502ad07fe32a861e82d300e439184a709e617f42478611085e19b416081a503f607fc0d884c512660cdc25d801b02d2030409941b18da600e425384f300b207dc0fd81ff06821314135801d02c6066c18a841b0aae044c4ac8211036204bc1d285688c2319b42fe84a7091e01640d2861109720f1a32cc50304b613ba308c3c700fa0ecc2458787038115262a486588c131844398860884b7096c330465f8cbe148a2fec5fd0cdb00e447645fd8bfa19961d885c28cc3097400d45fd8bfa07ec02c82c1094e13cc330865a8c230b2c16786108cc708d40e146618a12131432fc8b90039196e1e383b50989196634182cf0ce1195e1a0845108c517f601c82c1094e13cc23184e308a21d020b2c0bd02ca04322f8c7c30a9a20222edc4350c6d152616582c90cd905be0b785f08a6f04d407981368a1310bc291445d82aa112e20b810285ab0b542ed42e980ea01cc174440b89be1a221c6c3bf078a1bd20cbc22905d1014e029818d0d6a065c38f8053031a0e7a0cbc19700a60634361838d0d550fbe123830a833311543c140538c7210d4029871f0bfa068c029871f032e15240cc845c80a7065c27b80530a120ff435340538856014a0cbc435032e0fbc38f86b283330ca42634197832e0fbc0c686ba832f0fbc0cb81990cc1065e1f78197033210d432f41998332068c3b9419987de0aec32b81a30d9a19d412c8895064a14dc0e5877f03321abc225850313150fbe20583ef031a1912205c3ef0cb2140432d81a30ee61174354832d08161a7a32cc3ef0cb60fbc0d186cd0cf10fbe0cb818d073e10d40cb865903461dcc22e86a706520fba32cc4350cb1195621a8692832f0aec36384ed032e2252029c0530845065e21581970845112e22584a28bff0c841ae450b846a142a2fcc07b078d168647585a0831b0aec0c643cf882a0f3a2e8c46308c20f8601f88bf068106362e884a707c2118c01f818c847b08f411d85308bcf062c37c45e5894e123a1fdc3c907f60cac1ef45e3894e11a22ecc01100320d022e9c4f3089e1b922e8c4eb08a60c921cdc39b0d4a1a6435645cd8b960ab21cdc6a907361ada2e5c25f04c2006a2e1c31707210fbe21883ee8a931b0c200869c8a6f113425786e10df5131e21880c3081a0fda259c4a70b390f8623083e108d1103e246848907760d521f7c40f07dd12862278464879b0f343cf43ef81860fda1f1c40f079f0a6c28843cd8e3e014a1e5c4a902ed0e7e21a86b0873b19f41658696868710d435b4325912a2294157432388520f3c1f786cb062e00f41a142d3834617fa132c40d07e107a6281878483430b2c179418584b20ad2029c79f064612a42a48053030a129c2f183890faa068425785e48343129c2f184a90b96068c1c487d5095a1b3425085d8830b014c19183890f3a12a42fc40538646129c2548549030a014c1c481e8830b0e74029c05307120b4a029c3230952152402984a70ba2) (ReplayFast.packedGroup 6 0xb7c37b45f5844211c42b0c6e90a5f14bc00189088a4b1bcc3f3849d102a1fca232c1530ac21f821a9c191031208cc22b801900221d0402887a70fe21dc41a983790fee185423286b9020a14942fa87728f4f0044028835f0ff206f400a846b075a0d343d3879d0fb91e9e2d288910e821f8409f86ed8dda03323d2c3bd11bd1e8e39a87b08f43084404f87e88f3b055406c479b8ce21f9a1ecc28709de0c6c05983d107b11a361be868d11010d5e1af837106ae0c543f745718a4e1fe20ddc57103751e6609f81410fba0a243f647958f2a02643d8479589061fc43fb808100460dac0238545013e24bc3f4879384220794120466b8fe619ac3f8478986be020404c872085171fac49287e2812f025c03f41b38436250a037c06f01da06cc142c0e50fd503b607687ea80df03ac36d86d901c601bc3f6828505161e0c3c2c3ab0fe11e0e190887e8367042c13c87ed00df1f84037809f01321fa408582ef052e186a037c0d504d201a41d187f50db61b6434887b1021609f414082750fca01bc3f885ff064211ac2d983750fde1fdc4bb853d12421a62037c06900de0e8c1b483ad0ff201fc11887e7030e06cc3d6804c8eff0c7443f47778fd609f43f241d38636074a330c4750fed14960c8818904060044330419583121f8c0ca80110a491dce3f387e30fd2080c0f28600832b06540c887e7033a01dc04b87e9040607943b983790fee119435c86008ee700641aa477186fe0d5403b80508e731ce445e87ee8edf09f43f5476984ee1faa3a7c4370fe11d0e28687de8e630264398835f022d1cc6398808d0fc21d0607d87ea8e631fdc11083ad08ee002c2c9853b04860b3439887ec801711dc1d6893f12c60d2400587328e6b03fc3f54325811a050c1924731875e0c940a681430fba038c3f0432588e20aa610986e90e7a23540c081870fc6078c3f382a9115a0aac192462988e218a2390c04d0f611c7e46687dc8e2f1fac388c0e901da1ec41b487f48e1f03943f0813d0fbd1a4607487ea8bc31a4405c85e08e1b0c3c37146fb827e033a37cc53d0e6e033a37ac035018d1b9601e80c68c53088449846258c4a0ff431446e187760d722b0c3af0ac11b7604189e08da700241a346cb888615da363c0970d8b00cc02846898e1a1a2235dc4e109d6121a173c74f05cd1ae63f184590fdd155608f815e8157155405587288d6f12ac19f87b88d6707cc4a641dd83ba041a169c2d30c8916ae2cf85aa80b7016c30246b180b6012a22dc44908b51abe1e086388d5b12ec26246ab8a060a52153c25703a20a9a354c6570f1e1312328c4f505821942258c4ab08c508fe11f84b08a4713d428984290a451a9e28e852104111a96426847510511a6610f81b88d2f020c023469384620782347c3b306b50b9e17387f08d1b004c02846898fea203408f881085cf203c08f880a83071fbc3f287f1075a060c187836105cd015e00f8056815302a408a423f93ca08fa341c37513311a0618983a506910e2e216838a8cfb08441214679806206bc0d4867589561182338c191045a0702335c3b7063a0d72330c09f0a49197e23887350b1614b424d453b8a760d2400586e88caf08d40e3465581161d0c02341c9846a07222f8c03f081e06f40d445af8a2617c221cc439022a247c2d7464382d60b6c1844635857a279a26bc03f09ad188e23b847110ad044e01080a5023a022408a8113008d187e0a680588c330eac39c4611845a01fa302c3a506260d1a2fec0a5027a04522fcc43d02861d6a2afc0210abd17c6215859c8bd7216c42a84751061099621880c304c9177e20688308adf0ce43a445378952092c26240298a0600a4275829489fb129c26fc3390e39129624186628903009c3b4440b810a19aa09ac4ab02690f8621486dc85db140414c871685cb144c3d382e511420072173c4770ade1cca148c13f00b109ee04e897084a310243c4420b8eb21f3c30f87d883d3137c27080b4831b114419b846082ef195c234413789d613741484113923e14fa060c48109dd00a6281848c800f063400382c1022603042ef81a50052069c21885fc818306341608029094e001c2188337026a0cfc00d80c1026d04d622981a508c5044e01484310c0903e625281e081e312ec0f040298052113c2538765031a123c0d38341062a0c6445481a50582044c00384f301f213f438785eb04120c043b780f107360f82078c29d0a0607a4139848c805306341608007094e00a4104820d031604d4078870f0bf103c609a818d000e129c16081e309e614dc20b839b01e104d621784a704a200a60c682c1000e00a407c81770e1e0c040c682c1094e04d20bbc4a709e605dc2ef4029831a0b0425384f31152082c0d381a506021c2426b80290a46102c0c682c1094e13cc10587090602069445481a709ae00a42848113068207c412281e3000e046c215827b082e0e6c13084c105ce024c176427b89e609ec20b839b0be1082e0c682c1000e129c27980f902ee082a07cc42f0856102c07c86b6826b13cc20b839b0ee103c608d8137026a03c407785f088170634160800708161c3c003818d0582102c308820b034a129c2798417073617e410483010ee117e637b85f88c23102c302c18d09fb129c3fd420b894e082c10684fd08c517e610485eb83c2177603a85dc8bbf129c105820d08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x78403e80b30162005c36d86d900161f941a587f105160d721a5c00b0fca049434887b1075a1fac0dd80c1002a09f40e2846b0e222502005c1250376078406083af00161ec41a587410fc204944c4892f11c21f9c11785590fd9126e09284770e7a1cc43f1447d8c521fda13fc04d06be0d52005c1bb0182250c0f0807d002e09fc3f88717001509fe1ae835508d60d7c498421f800614920f0c21f0fe2000c0f0807f002e0f0c2d9421f84fe1fe400181e100fe020410f87e50fbe030423b83ad093509fe0f0847d0fda02cc05880170db61b64138846b08f21fc413f800303c201fc040821f0fca1f7c06083a50937126c09e809d0fc1126e38b853a872f10641cb427f87221fca0f0c27f03c21f9c1d1807708fa1fb410f87e50fbe03041d9841b0fe21fe423b814911c109fe10f80b3090a0ec421287df07621fcc20e83b30ff2122c3f283b30fe211dc32041e183c21c3c3f541e184fe00541e681e084ff1f7c06083a30a6215d405080150fe609fc394447d8fbe02c40508015058a15c424d857508fa0ee4296447d893615d42b884850fbe0b1410f87e5016602c400a86db0db215e423584790fe211f40a3c1470182028400b82a111c204641d2858b88320e5c3f94579897a15c2296c7f30e520a8423e44a58dc21fc224dc017016202cc2b885430fbe051c06084850a62000c1d1807f0db61b641d587f108f21e243974485800602044b8447d83b61f9a1a5c4710fed0bbe1d683a90cd5076e0f0873b03b5087e3b7821e851711f424284ee84ff0a7c0f042438132259c3d8421f802a0702060c21f041e00540e0821f01821fe411182ee81830ed4060421b81a21f72060c21f041e0054001807f018207843f3821b0fda070c3ca828a8183083c10f8017001e005436d86d90b96090c0e1847b0181090e00b829f043e083c05083d7072e1f7c3f984bd08d6120c05587f0843f1f940e3c22104fe1fe20ddc14d02861f740b7c2850fc105461108477037503fe2ad87f081af03943f040cf8776000c1158096815b08ac4b840458112011a002c58b124216a429e8349000a012a001c0030f621d043f080cf0fea02b42b680d70fba01143f286fb01fe05ba06bc0030d221ec2067c0030f4502b62d480d70fee000c3d880450fca01cc45e8051015a004c06740ad80061ec405687e90b52035c180852d0fee1fbc35c836d0935035e3fb80030f6201143f2835f06fa0e0c3f887ef08ea1972056c7f700061ec43a087e1008a1f9409d8213011a02b41af837d0fe211d41d5853a819f11ac23a88810fe102b63fb80030f6201cc45e8051022e1fbc35c80130bc618ac1b1887f0fe1000e3fb80450fca071c04487e102a2054c3ee87df0fda09b406780ad0ad6224400188e30a86035c2358698838f071c02287e50276090c3f8847506d614ec10f87ed01fe23bc026424384861fcc02287e5038e04ec03d85f50ff20d2c3fa84a512ee19ec3f744a5808a1f9409d853d04fe1bfa1a5c0450fca0dcc026853d12ba1cdc37e80ff0fd9090e02287e5038e04ec21b835f06ea1fbc01286290ff2090c13fc2130ded090e09d88d2838f01ec1d583a70fe21fcc18e839082df09b43f64125811a022c3f087410f6103fe09d81550dda1f7207ac2170485035e025837106d61fbc44287f0819f05443a187dc808b033c02287b10ede03fa022c0d7019e05443f0808902aa1fb409d8079008a15144ae892f024a070433881890fce1f8c07a81b30fd20ebc26087f8824b1dbc06740d7819e01e436d86d9004600943f187ef0312070c0e08503050e035c0e940cf8fba05bc3fc827f019e071c09242ef8ed21fb2067c7dd02761ec4092808905de1fd406788910a8601341b987f682df0d2c0b7827f8e6a09fa0b7c16f0fba0564177810282df06240c887e703261f840a987df056a1fb415084c10fce1f8c3f4820303ca17ca092c7e102a61fb4092834b0ae104963f081530fda1f7c03d8079032606443f382b5054205bc09285be85df1ec404482ef0ff20d2c0c487e30046011429e873702761bb2177c7b1011204ec23281c7094a000401185350fc6085c10e82ef0fd218543f344a58112071c2bc87de86ff01ec039837f0ef6014213fc0ff0e821b6c36c810504e609fc3c187410fea1f7407f82690fc21fc437d856d0b520eac39c40ff80f20704039801100a21fac07f87f50e821f8421e86ae869712943f8865700f2070406a87dd0fee09a40e1846b0276033c2b688910b52150c39a87b106d6012c002834a8caf01e40e187f7094a1fc40e0826908d604ec3fa836701aa1f74067856d112216a42a1834b0cba00143f7804b117a1ec2232c3ad07521fc43f9835386f610da0e3c4ad04d201cc03c81c10ce2071c0c487e70fc6087432b846506a61ec232bc26900f207040c487e3038e0bbc45e87ef09421fdc22c863a85df1fdc17787a70ff21ec404487ed02761be4134898f0fc6008c32b8671008a120c3f3895d0fe20eac0d946f98f62022409d87030fc6008c37c80448e071e9c3fc87b10fda1c0c3b887f08b2b1cdc3a142ef8f6202243f6813b00f21fa410a82ef047e09a42ca8918847f1ec43f682ef042a022446387e3047e078c0f287250fcd1e9e29387ec8e0701e424187028ee3022409d836b0756242c11182150ff21bde26087e88dd309a40e04615931e) (ReplayFast.packedGroup 6 0x1fe200ac0030e9a1fcc02180150fe1010e0018552802b1fdc00280970f62000c03f83b50ff211bc10b81bb08d900163f487f7012e1ec4002846b002a1f94055870900861f8c01183b30fe211bc1b587f9008e0ee429e87f30b3e181200ac005000611c423a87f90fe208ac1034005802a1fe404b87b1000601c43f280c1128a01fc3f3800504521d543f68963124214f402680970f620dcc3fa84650df901c605680150ff2025c3d8800311be02c43f8836b07621fcc18980710b52151c059898f0fc6008c02540b3812e1ec418980710b52151c1b585030166012a058c227016102b600180ad0fca02ac11387090fc6010c07f80970f620dac01183a3008e14f42cf834c815b00543fc80970f62000c11080c1128a01fc3f380050eaa248429e80ad0fe20eb403240ad812e1ec41ab80ac8183088404b87b1000601f41d1804301fe01961b585388087025c3d880650085005600180148167025c3d8800b0db61b64000802500461fbc3f1898f0312074c1348287043502b639080978132030404b87f9000602b400a87e8815b1f9404b87f9000625c43fb80ad0fe211d404b87f90e821f8411882370fce1fb405987548183025c3fc8003046a02644b840ad8132025c3fc80cf0fd20eec3a087e1000601fc1078235046208dc3f287e70fda061c056846b036a02ce4b185930ab1025e3fb809708d611bc3f880ad81321a3204bc097117a1cd43fa80b3015a060c3f140ad812e1fc41d687f7117a1fbc1b1830f0692169c47180ad01661f9411081b90132000c39887e90d221f7413687ed04520ef403f40b3816602b404b87f1075a1fdc45e87ef06c60c3c1a485a901321d043f080030e161f9c10e80c10f320d3c09287a50fd1030638587e70f1e1e343f482030fc6079430140b3812e1fc41d687f7117a1fbc1b1830f069224fc25687410fc2002c001848b016600c40c4801b08aa121c14685030fba263c33888c9027e1fa43f387ed024a06ca059c4ad012e122c05688bd0132000c25080b3077a1842059c7f7117a1ae4056809900061e943b940ad8fee025c3f888bd0fde0d8c04c81170d721a8c25086a0812f0ecc04b87e5032a149c08c87ec812f1e9c1d787f70e821f8400183250fd208a404b40ab8006027c46f40a1824a257402640698fba052c38f4065811205ba021c7dd024a1fa40018043000a156c3f880a106d616942d488910a8e1db4000804a800b1ec409287e900d208ac11382250ff21f943f384710eaa01943f8836b000901963d880890fc20a143ee81250fd2089c3f282290fda09b411587f908e208943f38755124214f42c3889100ca032c000804b06be0dc44cc87ee8143000c04081250fd202b43fc855b00fe1fc41d8807106261fca038c36b0dc501ae0a186fe802b027c056400b8fbe01ac3f8800b0fba030400a87e9024a0eac2b44015802a1fe4001822b0ea200541da87f8802b00543f2800b0fba051403587f1018211dc1d6807101421fa409280d104da051c3f640a180e201ac3f880150fca002c3ee822504521f9c3f6818704da0542038c06b0fe200543f2847700161f740508003016603a4040812500e201fc3f4826d07621fb43f587f305f2165c05540e980d61fc41d680150fca002c3ee81450182262447180e90fd2126c399852f0f6103a600587dd002a1f9406887eb04da1fb405980030ee90346035810f0fe102ce03587f1075a00543f2847700161f740a280c1014209a429a807180d61fc400587dd0142000c040807f076203443f94015802a01c405981250efa1fa2059c07103c2005405980e883c301ac3c24071802a01c408cc2330ed20702038c0710fed043e1d680e980161f740a280a1018214d2038c06b0fe2002c3ee800301d208d42428071074601fc04e8243013e02643f0853d0fd21cdc2868269047d01c6005806b01d208d424287dd028a03040508531112201c44b540e983d21aec24384e9016901ae00587dd029a01ac3f2800b0fba03a413687ed0182043c2358119028e000c0f0855b0fd107860928119021e11ac00587dd01d209b415487ec828f08a411787e90fce0494470406b823203a4134800b0fba00544c8867103821fa43f38233024a1fb40a5806b0e0a0b1c497867c823304643d8801710fd046608c80690746005c13f4119814201b400589e90fb9043e00b858c81d30ecc00b835506be043c448854306fa1ec407487e9024a0132087c00b0fba053400587dd0142032a074c00b0fba0284058822b044e08a411287f90fca1fb43f387f708e21c9c471856b0ca502c6001855a80e30054374406b8fbe028400587dd029601ac08c80c1083203a405887e504da01c2074c3b7083a1fca058c01701621fe445080d7893a1fca059c269038902c6241835c80d7002c3ee814b018215cc2ba895d0a620e8c00b887f06aa1ec41af804c8017005c00587f900d612940f0800b0ff208ac3f482370fda049406087eb01d21ec438880e5009a043c3f0406b83c2002c3fc82350fca08c43f3818704561fa409282370fda01f43ef80b30162030436d86d908d611e43f8814700d606d2005c1e100161fa411282270fce1f94145858301ae11ac3aa40d7851606ec06082ef134a1a443f587b10112035a145c7df03c2002c3f482290fda08943f382a1037601f40508017123e046424e858a8017)) (q (ReplayFast.packedGroup 6 0x37c07684c109760c240d9827a81db0a5c002c005078e15dc04f8308800b0a5c00281bf059e05ac0ab40df87620ef414240bf843e1b0a05ac2470d5a01fa048c2bd021d013e16d82d9059d00a608182790215007612182cd003a0abc0b1802901aa054c20684f50a0602441418277021204143c1804f017e06642434091881a122424584e908ae11541ba8230805310341678503037e08a42448269051d007612182cd016a12ec20682cf01da1e7c06a801d012200a40de847b01be0f4417282dc81bf1034027833b070d02461a880910d5613b407a825a816b090c166829501aa037c0de850303fe1aec24384e908aa03d40dd80b483ff090c16682950782035406f81bd081a0d441be83750376040c1f083f702b209a411c82f703fd037e28180de852b140c16781bf01bf122424581fb000a13a414a80df05bd0bbe009839085cb0ccc19342df8f660dd41f942dd89ea0f4432c40058a060012167c3bd078601fa166c243058f1b0c1e0821f843e18c2157c4ad05530b1427b8528854f147c26242a385ba0b7c03f428787aa0e442114243850e090a147c457051d0a8614683b10e250a16389828c848709f4142824305190a3e274845503760fc2142c27d081209f42168447050a12ec0b6827a850b10b41df83c5088e140c14281bf02da01fa146c26709320e7c322427d84fa1b0a145c4990c75086e102821b041109f613e8626850f0fe436142858916122422a85b284ff189413ec49907fe18ca0a8c15107e909b620084990d6908ae16c81bf0612140c114822b000909a628e84c484cf1a7421a869e849302741f741418282014a121c3230e250906249862c80bf1b5402f423f89561942099c86b107a11d4431410d82661c0408642378c5e192c24a864c846713ac27084e709da123428586ba845b0a1c11683d8844306241108663006206bc3be81a909561312118c1bb07e508b628984ef044b0f5c1ea801a844322f40c48031035e113c33c40b589d202d210fc3fd0c71086e01b81ae8427084c045889f0ca9086643a8843093a21c2103c2111285074e25581d3026a0cf20fdc4e109d612220f4c2c10bd1079612e80d283c3065406841d383a6118200bc0170026031a0e9c6c1034e11a20e3c2490592071a0e8c8a90dc9071e16785d6816b02d40cc41c3823a07ea0ddc0bf018a006a0a7c13d029d03b621480ec822704f408940a1804a02820b7c37b02dd03d620680f480db135403641b9803e1a5a0dac11d0bf906ce14b8642809312a40244195812a19da0b1c4e309b6121c1be8489068a1244172858f093a058a0c7c4a9055d061e21782a280930af40244183893219220b7c3b3019d054601d818e829f02142aa414b828a240202bc1e700ad051e1b1870c80db137427584e300d905062548650824b070c384845308c50466262898f022f1a0c245410f8952092c060804881ff13fc3dd873f091e08d446340ad857e02b207ac0c506760fca06cc2ed01b103b61f086650d7d03a6279874480cb0af403240d7857616ba068c20d04060ae434940cf888a15da065c12f0f15001600284888007091c00140c1835606bc25489aa816704fc0af40b18e0e02c4195862a81630cbc38340ad852e0c12055c4590096143c19840a186de17e44af8044812f02942af407182ce09c4156400b857a002a037c0350b0101b6190835880d312a42f6406584960c0a026c21911c1010e12b81a3054e07443c8812104cd005619c83f309d21d22005c4a90a45001627584dd051d000e15f83068003000c13480150fca000400287a10f35000e00187dd012e1ec4002808100ca1fa400587f10fee0dac02685950a7900560e380008017000410a87ed04221f9c10b87f904261f943b484f8800300041d387f30756010a000c1bb002a1f9400187dd000a020404b87b111a6000401185350fc609a4005401580061f740a680650fd2000c3ee80970ec61ec2005c189000a01d40e040038016000c06c8777002a1fc433080650fd2084c04b87b1002a1fc4005800301b201bc00280810e2e14e2032c09f00090056076800b000603640378269000a020403b80970db61b6404e809f0fc2042c3f4827d04f20a0413a87e50fda17fc109814108d61d5a002c06900ca1fc400280150fca084c04b87b1024a000c1d9806d0fee01fc11887e700e2250c470895d08d619a444287ee80e301b403287f10766000c03f8237014101b603687f30ff201943f883b3000601c405086f3093a1f9a038c0ab00ca1fc4038846b0d1d02ae0348005002a1f9410980970f6204942b040a1829e1fb2038c7f900ca1fc41d98069000a00543f280970f620494001835f014211f42c9852501ea0b343f6406d802a00143fc806d0fda01a43f280970f620494038835f029e11f2038c0650e9d01b603287f10766087a034c005002a1f941098125012e1ec403680690fda000c1d783a70ff21fcc11b874c80db002c00180aa80cb01940368070815701bc06c4065802a1f9433080970f620014109812500ca1fda038c005002a1f9404b87b10ac61fda021c8150fe1005600a822d0fce08d43fc8005024a025c3d887f700861f8c3c9849d0b261fcc4ae86650cd21fba021c005002a1fdc04b87b1041e01f4092800b0312010c26b87ef0cd21514497824103c623041c84043802a08b43f3823501ae) (q (ReplayFast.packedGroup 6 0x4e614e817b0c6904de2e582b4824b129c08b411990721f1c42f88670ac6212208bc4cb0991014e1d28942806f014c21781610a2a0aec36b81ad02e600da029c05302c1043e39b859f07561b4c3b64105875620b2080c70b05e20ab207ac4e90d6e0f42076c4a701d901b603688c308c102b603c80ac81d3136c26840df90c211dc41d40d18956040200ac3710029013e160804e81970ed40b340c5884e108203ac4a900ea091411780b881830f2431b40bf843e18fa05ac07d0fa102ae435886306d61f2a048c47108de20da043c86510821274434406f8e960da4173406384161d643b0806280af01bc10c836500ad01ce0f885e680df1f5c3df849d0fb5018e3ac875280af21ec43b849d1089015642c883508ea2172027c513085603a2026c2a50386261a021c0010a0d010639187bc80770ae40dd825f03ae2252011c5150281007600e82368033020c02b4015804602aa008c1490871003e1138124800300040078055095203b4027800f0002015400882c1086200542728264802b12a445b4011802a003c1e18055000212a426f8019057a092c29b80bf002201740484019802a003c1de800108d60d7c0028505053a010c171803b048a130435e885302760064414848b00820df440a88230f82213c4cb81f10752201c41f80830099006633881c1107e0064264849d109d010642981171052212c22c865e8077001400a800105c60154254800f09be010c282829d078611ac0f1835f108e018c2c88807010e010429081f5107e1b0c10883f9007606bc0c08189113620a201dc33b00760fda020c591108e12a40f180b9018219c4018804080c7001400a800105c60154254800f0086141414e8847078611ac0f1835f00c6148415386c307f201bc38080d10406201c0c08191010e2274414406f80220cec068806f07ed018e42381e301720834338808f008301cc4144015801e0ef41e183c100aa000428a804102820052020c4a9016a0b540b58634802b00040078055000a141414e80df048a130400a80cb06a20dec341837d03f60acc03181f303ae01041e882308083031402040df85720ef41e184a909be02e40ea81d701ea06bc018803b01bd03d625483c3077a0834037808f01bf10340ee810a819719c40e08193056502fe349821a80e7084c3e0406385721622030c4d90465005635d848b0ce20aca001c8150cca0e1a000c00f078202fc000800f0d860fe4027856f0672005422985410bc5000600783c1001e0154361800109fa000c029800505c614140d58043053a208c1698043087a0bd430d4003801e01540008053000a000c15f8431098e030c0b8847f02710156163800e800701d4039807702ea0bac0014043800a1822000c00f008613f43b285e500c60674065800500021b343274001800a1b342de80010c15010e2fd80050086141414e806101be06ac00285bd0c1e068c02a88028087010c06fc4cd0c75010e00285bd0c1e068c02181ef04c6181c0e582530f01003e313800f020902e607a8204801f189c08c80b90952043c216828b026a063400780de825f0d9c3e2410f8d86100431c40b981721d941948505000e17ec1d085c48173046405c810f030e09b2087c49901720db430083a10b8d02e61e98499021d000602a80b900010466318827d025e17943b284a7000a1b0c1ff81190b6a1614339412f825e09f43b28505000e129c2798005057a092c29b88bd097212ec0ca820901f20f2c36588a903a218d43ce82d70556040c1c68416825f0ac413e410f800a183a083c2c101d100de01b803b027101fe227873f062a103a00dc337089e0cfc16e400580360f0400d8005094e01fc216818d001e041c09a80df87a206ec128400f801e0cfc08780de820f006c2828005000e129c03f842d020e04dc19485e3025e043a09bc1570b820e842fb410f831a13cc23084e909c613740a84107894e063428187650bca113c2f84101826a0784234407f8036054c2828005000e041c00284a7063204d427985030eca179422781d1007e04dc08786d1062a1b9c39f878701e2088425c8163078a065403f86a70412107c28d83d90ba609cc0b6810082c700143b2831509821e1a0abc4970c060e842e44153800a0ac4083401b8036001425380bf01db0ce420680ec826f140c25d81bf0911043e25387490b72118a00dc01b020f189c082c4970c7903d62c8820881db063423084e908a608c206fc46908c60cfc36040d38e8e14dc2ab8064803714140028007094e1d942f2803f089e140c06f818d081e096c0de801b07a206ec06940df807e113c28184f30bb20d0418c841707360c5439f822105a2174c2b3822d04e6041a06ac22508490016002804f809e18ea056c07b0979013e249863c805f00640ec401d830609040c1862a800b140c00e8297000a0f041e283bf02fa08ac03f82db01aa06cc0568137005e1304243840906fe16cc00b8100800b007414b8005095a130425d81b304f60aa41844005803a0a5c00282d905b603b42458503090e13a4144804f01be141420b802f02f60bf43a68269083e0a32017c105021200bc3e640ed8ab60ecc262807f0a3e0922002c01d052e001406f83bd04fe1b0a06fc0df058a13dc07684ad0a5103b600e80df05b60b6414b80ed00fe091c04e82a7061503b600e80df009e0a8206fc01d052e) (ReplayFast.packedGroup 6 0x1dfc0008085005f00bc41540859062038c40b882d0002204c30f88930c3100661c480830002204c41880850286048c21e815f005e15f4415893f0c320062041c7bd010601a6417800110261ef40108003076201a41e3835f008e14f42cf8665106220ac30c8815105901a61d887bd0b8620c40008813004220ac1b780470a7a167c30c8069105901ae18b87671141017e1bb8436807b0044067881e806b0004409881d02421ef404180a51056025c41883530e3606e429e80c90292045420c879e804f205c006c13f0002204c0518123004e0a442b28939112223ac2be80bb07320f6c415803307060d04186813b00190096177805c802320b40ac800110262074052811d027a00443de8021011200d42be857b12ba247c0238115004a1c6a01ac159105a00443de80890002204c010881d027a04741d8800302be10ec1e3835f0702011c415853d0b3e04142e74011903a0ec40008003070a0f1c2208011100a00b4086805c805f0c5c01983830ed5009620c838e80331dfc41640118002204c01383ab087602940a48121002220c4222881f010a053c2db859b0af6078c107891f022a044420c829f039e0e5401788248023000440980a50756004420c838f1056005e30c85a10b31000601e882d0766017c1aa803d105a00d4012801900020c7c36f801680bf0f04000403d8006006448d8805068a017c40b81050079017e0128831006a20ac1b080dd0f7a06e429e859f0c3100f60128831006a20ac1b081090b9d00d6341882d004a20c445e87bd06d222f43de8019032a201401e81b90a7a150c39b852b006a0f6c06380af013a205a01ac0251062000421d8402804b009401a805f036e20aa02fc05f100a055c0128035086d017e00180191235009601a8019004a20ac1f581d0804b0004222881f01ee1ef4044882d06ca00940878046806b104400040198ebe1d740008019100a000c01a805e806f22f43de4019903a00dc40f80950f7a000421d814f0afa257449c81b900d60064418406b81c2052c40b4037806e20ac08d881d00d605140a58565123e02a420c841d071e20ba04ac0371056000c07b838301ba03bc0614037806e020c04280950f7900de00080371062027c40b80f7023610ec3de8445103e02cc2be80b192ba02864bb8832813f04b401bc037102e02c440e800108760dbc0dc85430a2e053c06d881e80d30f0421b4037819a169430c882d073220544174001800200dc40f80f30a2202fc418403790660544402812b0236027c415806906be0284416830f02b620c407b87bd03721ea429e81e30b3e1b8c41a84c1006e209a0adc3f90a22000405f40a182360dec1be883101421ef20a8c15b025700040958017099104b60708830825704b4402800102560544096880502b700d437585ad0eba1d7c1004151815e1bd2096c09f02ae20aa095c817105e01a41af812d06fa04ac416412d902e027c415806906be1ef4012812d0a7a1cdc04e412d80961ef204fc06906be0dd4416809f102e1994417812b8c0a04262d280cd9122027204fc665105e01a41ba882d07061ef41af809f032a016c402409f80d2036c40f8375105a20bc1c187bd070220c41af811b02b617e2004c59f0e6e0d1c00480cc80d3042403480f3103d01a6034810901ee027c00080170b661c6c313406982b20544001875f02ba04ac09680690b39057604f882b100a000c1cc82610bba1d3441741518212000420b4109906200041cd85051062027c41580030212207c21e815108e620b41ac835b093e004c03d850100a216ea084c0ef0f7a0dbc313409f800600f4084882d02ba027c418415d81ee1ef4084882d10660dac313415b91ce181204fc62706d2027a084c001007a168a061c6c5021102c606e87bc8003000441580b1105e000c061891b023f0e6440240b180060ec41e385df00020fe41f0879e800319941f583ed07ce0002049c5ab080900064198001105e144420f8092813f01443de409d8296207202dc05b03710266341882c806f079c0f58825006e208204ac0ef103d01ae06d88168007025404c88050f7a1b7404c87bd00060274341806a813b1ef4416808186d620ca035c82b003f0dc4419401986e620ca001c09d103e050c00c8099003e000c04f8827003e01ac00c895d010202c44128105040d02c603b83930cca1e5c1f0882b016212ac15b406b803210dc04c8002803f0254402882f003e20b43138375023d007e29e859f003e20d4340846b0e59006600c806b105d047e1cc882a8033027c4138095100a027440f80990f7a007c41a801910260d4c0b0406b813a207c00f88350286020404f8827012a201404c87bd0032204c0b0837b0a86145c29e806b02b6057408f881c82b7027c413821510260fe404c87bd012a201411d854d0732056c41583e5078a0fac34d40198a7e152c09184810816006441081e30d0a20920b0c82d021f14f408780e1102d007e04e881f0286025440280990f7a0ebc04f8827003e20ac395895d0cd220ca0abc399105d007e341882d075a027c413821701321ef404a8805003e0204469809d0286207a0a9c537076a09c20a8c3610c321694295840682830e5c08a413b8a9e0e9c042840b0a6205740cf81cd047a07b203ec44f09fe103c463807d046a0d543dd41398272019200dc50309e6145400d82590c39)))) (q (q (ReplayFast.packedGroup 6 0x1af4151804304c222cc004402787f218c43db85c4804b130425580ed0026196a006c4f308660f2a005c013004a176c12582bd0956013c01380750016074c1e182cf026a14dc1eb80b905ae03c4020400b81a60a5c01382fb0a6e12ac027800b0026003402285e50092010439184e907ae119c3ce8034808b14dc00584ab034e06941128041089e1b442124041804e10941d88270804f009c0e9812507ae1092013c065052e0104006c00b0956003401340418956092c00981390cb500fe36483af0596095417982f50d9a09bc04681430e79008e01c8329094e00dc01f80130c12008c15d80d7112a138445783f90c6203041ef4039894e00dc01f846109c613ac01c8521055a182201fc68f094e1aa431384c1015618f401ec09101bd00e6253810702d2093c262403786021b1c23440358dca112a019c135094e03e43498245098900c6179897b047206741fd8204804f004c013402f84ba02f2016c1df04d100ae0f880cb0989009e29b83b50aee054c31a402581a6010c14d8646804305dc01c818e803f11cc253876501fe0ddc18a807d091d0076253801989ba1742009c0130826005a009c4a70026005426e88af002d00560d8846280270f042538015088e10b42178519078a00642798177003e118400e84a7003e118400a8447085a0f041a08315115217640bb83c5085e017408b801908e6144445782ed0536074427081a908ba03643ce8079015a1cec0ed86270042071c0098086803b0d042ec81a903a2040c085801d053a0a0413a831a804301bc344401f802a0f0400c8447085a129c0bb8451089e0d6422f80630c4d007629b841b0c6900661e08015094e13cc00c84630bc6138c27584dd00660e2c30e4019878200c41e28050802b005400bc0430c7d005600a84a709e6005c23083c1077e1114221868308e6144445780fb09b6140407482ff003a13140b382710392006407283cb0cde182408c80130c4d00662708018803b138403981f9013600660b982b50585005e26e8445115d0056253801508261b3a00ac0430bca005422183bf050e031200ac17d0c9a1a54257844d09f60a4c29484a3058a0b241ce81cb030a1a2a009c01306e60da44304013825e1f22004c29d001100460c585ee80130004004864c801b1c7424780ff007e168a001c64d0a92000a004c62300a9000e35288508003000400b882a8003004c1af8001102600343de8021000614fc02540038002204c004883107ba00343de8011105e0c4441980151042000c4758399100a164408d80190b310026009837b0011004e004801d06aa004c00b882b002220bc001875d0ebe0e640138804803b0ecc00440178d060022006c8bd10560044417800906fa1c8c08f4009801a207c00480e3001a207c3de801d105a0da400b8830803b00044098021002220bc41686b10c09005e07380098002204c40b80a3002220bc41683a5002e20ac1cc880500121c6c01740098002204c0518011105e0e94006881f011e03f408d881d106205141b085990012157200bc817105a005c402814d001a207c00e87bd01fa20c40008813002220bc02c856d0b520094302401d802220bc040805a802f205c008882f105a0e94006881f0002204c3ae875f032a19b4094881d028a005c41388bd0f7a0084045801f10620e0406783b509e2122c41980070039007e1b48047001214f200bc195007207f42bf400d828600444178001102600b4415802b001a005c00f835f070a0dec3de882d0112011c4ae8052804f1bac2d8805d0e02142200fc00d005a20ac008882f074e050c0138805006a007c3de80b1128500d60448040804f00b4415801102ad007e00b8011105e1c8c40280eb004d005e418802d10560044417800110262074052811d083a166429981b4801b019c016882b001a1ef400b801f0c4d005e0008813005a20ac0158011105e0e9c1af80470a7a150c2cf852b0b9e20b41bd8831087a1bba006c001102600640068817006a209c00b8825043a130441a4017801a205c01a8827041e00b441580011026130441a8223105205542ad882d006e005c0758830806f0004409811b02461acc40240358006085410b8829083620d2006c011105e00b4415800110260a4401a87bd001a201439180011026028c008882f074e0d7c1be802f105900d6448854300ce00b4050882a805b00b445e87bd10660dac04c402d903a00b44188011105e000440980a5083a044c0da87bd0ae624e4075876d102d00b601681430002204c21e8037004201144af875a805b0004409811b02460654402402586ce20ca00cc0a510390046012881f00320d4c00840258002204c016882b00560064001875d0ebe00d440283b102de033c416835f070a20cc0128835007a051a012c3b1097e15fc012403d8d621ef201ac019005a03f401a402f8eda15b42d485ce805b006402f83b1070200f200cc00100322014034802d005e020c415837900d5020e041811b005e0c741db881d0292000440980a5106216642ae80c90281020e00c880500d200b4001805c805f00644028069005a000c02e8831105a01a40008813103a029408d8017005d01a600c880510620e243ae875f0f7a01a40458089104e207c40a882d06d2020c09481270985020e0008813032a010c41583dd0126186200cc0830032207a041c3890106) (ReplayFast.packedGroup 4 0x12ac00180f50d0e261c4bd80b7033a12c4234833f03ca1b02001c005001612ac34389870bc2013416481e90061000600081a7008604d40098343044a049421240018016001414e8043026a179425881c508a2000432682e30a92000c42886e108e2214a002c0050cea001c004800d00fe13fc00b400d800a001c0048675065212ac23182b90a2a002c009806d001a010c007801b031a0094259802b005a0ab412284e1115e008c0134025853a105c1cd85eb0c99006e15c84ab002a118c01585cc801f002c006800705d202d400983c6801b001412c82b3095600ac2314009857204d400481c504b20402004c4ab002a19d415c813500121bc433882ad0b9a0c5403040098956005433a81350035001e00284ab002a0f3409a80d5000e0014009856f0019001e00284ab08c60ae433a8335002a172c0e9889503ee07540b282ce800b13ac39d800b001202d427483cd116a001c2128004800f13a4003802f03a5001627983cb002600140768432800b13cc2278009001602d445a83cb00ee11441e6801309560d64007841707d2196c2f18037005600941a18267000a015a007c07b001601dc009817f09e60f2c05a845109560ed42628037005200ec219400989d6113c26e851509e617fc22782b909d601c426e800b002612ac262824d001e)) (q (ReplayFast.packedGroup 3 0x540b480110aa2001430486cf118204da002c63d007a04ca001c001094e000c14d83e3079e00642694003916a129c26284ad0c361b2430640018026129c00580050006000427184dd089e041c2698033053222cc00382610bba117c17080390059001e2558469026a0b0411f8020800700142558463033a25ec3094001802618e4000800b0956095c131819d0d9e0fe430d843f0b8900060028043000212ac00183f9115e1b3c280819d0d9a199a001c0050026185c02180010016000c11c867f087e0bcc45a81c6800700140218001001612ac26280d1033a19fc0098617087e098c12a88b50ba900060028001026a) (q (ReplayFast.packedGroup 2 0x2c31e83cf000218ec003800480171c6400b40098002005a002c00508b5001e24a8626800b0cb43134003807e13ec22484cf0d921c54165826b05ea068405384b7096a1de2000c00307c600041e7829b003a134a001c8b5002600040018179094e007c35480030002066c0cb8131082a22cc36784dd1182) (ReplayFast.packedGroup 1 0x3800b007e000c257800900020014364860e8007000c005c0050c19000e00180068003000431040078002186a002c8b5002d000600b829b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19922 : (runProg 6 (evenMask 217) (s19922,get4 s19922 0) p19922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h46 h47 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4153 u20 20) u43 43) u84 84) u107 107)
  have u67 := (R (R (R (R Z4154 u20 20) u43 43) u84 84) u107 107)
  have u5 := (R (R (R (R Z4155 u20 20) u43 43) u84 84) u107 107)
  have u69 := (R (R (R (R Z4156 u20 20) u43 43) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z5079 u20 20) u43 43) u84 84) u90 90) u107 107)
  have u53 := (R (R (R (R (R Z5161 u20 20) u43 43) u84 84) u107 107) u117 117)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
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
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19922 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6942,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1121,Z2259,(R (R Z5067 u20 20) u84 84)⟩,⟨Z334,Z1377,Z2657,Z5513⟩,⟨(R u76 Z593 76),Z1649,(R u121 Z3048 121),Z6168⟩,⟨Z811,(R u104 Z1855 104),Z3498,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7491 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1148 7),(R (R Z2344 u77 77) u111 111),(R (R Z5121 u20 20) u84 84)⟩,⟨Z387,Z1461,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5674 u43 43) u107 107)⟩,⟨Z657,(R u65 Z1701 65),(R u126 Z3209 126),(R Z6244 u77 77)⟩,⟨(R u26 Z873 26),(R (R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54) u166 166),Z3644,Z6608⟩⟩,⟨⟨⟨Z87,Z7656,Z87,Z87⟩,(R (R Z1205 u20 20) u56 56),(R u104 Z2491 104),(R (R Z5167 u20 20) u84 84)⟩,⟨Z473,(R u126 Z1546 126),(R u120 (R u104 Z2914 104) 120),(R Z5968 u77 77)⟩,⟨(R u7 Z713 7),(R Z1760 u102 102),Z3353,Z6316⟩,⟨(R (R Z964 u67 67) u84 84),(R u120 (R u104 Z2073 104) 120),(R (R Z4909 u20 20) u84 84),(R Z6839 u28 28)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7780 u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u121 Z1280 121),(R Z2607 u116 116),Z5296⟩,⟨(R u76 Z576 76),Z1600,(R u121 Z2957 121),Z6044⟩,⟨Z782,Z1820,Z3415,Z6416⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z2159 u46 46) u58 58) u170 170),Z4989,Z6886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6997 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1126,(R u76 Z2281 76),(R (R Z5089 u20 20) u84 84)⟩,⟨(R u7 Z339 7),Z1384,(R Z2661 u116 116),Z5561⟩,⟨(R u76 Z597 76),(R Z1657 u128 128),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6184⟩,⟨(R u65 Z840 65),Z1871,Z3505,Z6520⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7588 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1163 71),(R u126 Z2380 126),(R (R Z5131 u20 20) u84 84)⟩,⟨(R u1 Z398 1),Z1475,(R u126 (R u120 Z2813 120) 126),(R (R Z5754 u43 43) u107 107)⟩,⟨Z693,Z1712,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6260 u77 77)⟩,⟨(R (R Z911 u84 84) u90 90),(R u7 Z1993 7),Z3651,(R Z6668 u116 116)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z7701,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1222,(R u57 Z2509 57),(R (R Z5178 u20 20) u84 84)⟩,⟨Z493,(R u63 Z1557 63),(R u57 Z2940 57),Z5984⟩,⟨(R u47 (R u7 Z720 7) 47),(R Z1788 u3 3),Z3372,Z6348⟩,⟨(R Z969 u67 67),(R u57 Z2089 57),(R (R Z4916 u20 20) u84 84),(R Z6854 u116 116)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7793,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1341,(R Z2612 u116 116),Z5423⟩,⟨(R u76 Z580 76),(R Z1604 u127 127),(R u121 Z2961 121),(R Z6064 u28 28)⟩,⟨Z788,Z1827,Z3427,Z6436⟩,⟨Z1082,Z2173,(R (R Z5027 u43 43) u107 107),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7078,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1132 7),(R u76 Z2286 76),(R (R Z5102 u20 20) u84 84)⟩,⟨(R u71 Z362 71),Z1390,Z2665,Z5615⟩,⟨Z618,(R u1 Z1666 1),(R (R Z3123 u116 116) u128 128),Z6200⟩,⟨(R u65 Z849 65),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3545,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7593 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),(R u126 Z2393 126),(R (R (R (R Z5148 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u65 Z427 65),(R Z1497 u77 77),(R u53 Z2837 53),(R (R Z5790 u43 43) u107 107)⟩,⟨(R Z700 u77 77),Z1736,Z3322,(R Z6280 u77 77)⟩,⟨(R (R Z916 u84 84) u90 90),(R u104 (R u71 Z2007 71) 104),Z3756,Z6713⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z7739 u28 28) u116 116),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R Z1229 u84 84),(R u121 Z2541 121),Z5222⟩,⟨(R (R Z519 u3 3) u43 43),Z1574,(R u121 Z2949 121),Z6004⟩,⟨(R u71 Z736 71),Z1794,Z3382,(R Z6364 u28 28)⟩,⟨(R u53 Z1032 53),(R u121 Z2117 121),Z4931,(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7806 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1364 u28 28) u155 155),Z2620,Z5441⟩,⟨(R u76 Z584 76),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u126 (R u121 Z2992 121) 126),(R Z6096 u116 116)⟩,⟨(R u76 Z796 76),Z1834,Z3443,(R Z6456 u28 28)⟩,⟨Z1103,Z2185,Z5045,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7300 u77 77),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1141 7),Z2295,(R (R Z5113 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z367 71) 104),(R u76 Z1430 76),Z2680,(R (R Z5663 u43 43) u107 107)⟩,⟨(R Z625 u5 5),(R u65 Z1694 65),(R u126 Z3198 126),(R Z6228 u116 116)⟩,⟨(R u65 Z856 65),(R u38 Z1931 38),Z3610,Z6576⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7601,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u47 (R Z2423 u43 43) 47),(R (R (R (R Z5158 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u26 Z459 26),(R u126 Z1535 126),(R u120 Z2857 120),(R (R Z5802 u43 43) u107 107)⟩,⟨Z704,Z1752,Z3326,Z6300⟩,⟨(R (R Z942 u3 3) u20 20),(R u71 Z2019 71),Z3866,Z6733⟩⟩,⟨⟨⟨Z287,(R Z7753 u28 28),Z287,Z287⟩,(R u121 Z1274 121),Z2576,(R (R Z5277 u43 43) u107 107)⟩,⟨(R (R Z545 u67 67) u107 107),Z1584,(R u121 Z2953 121),Z6030⟩,⟨Z758,(R (R Z1815 u67 67) u107 107),Z3388,Z6404⟩,⟨(R Z1070 u69 69),(R Z2131 u107 107),Z4956,(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7828 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1373,Z2651,(R (R Z5474 u43 43) u107 107)⟩,⟨(R u76 Z588 76),Z1637,(R u57 Z3022 57),Z6120⟩,⟨Z800,Z1848,Z3469,Z6472⟩,⟨Z1113,Z2242,(R (R Z5063 u20 20) u84 84),Z6900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6949 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1123,(R (R Z2264 u12 12) u43 43),(R (R Z5068 u20 20) u84 84)⟩,⟨(R u7 Z335 7),Z1378,Z2658,Z5519⟩,⟨(R u76 Z594 76),(R Z1654 u128 128),(R u121 Z3059 121),(R Z6172 u77 77)⟩,⟨(R u1 Z814 1),(R u104 Z1857 104),Z3500,Z6500⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7522 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1149 7),(R (R Z2345 u77 77) u111 111),(R (R Z5125 u20 20) u84 84)⟩,⟨(R u1 Z389 1),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R Z5675 u43 43) u107 107)⟩,⟨Z663,(R u65 Z1703 65),(R (R u126 Z3210 126) u128 128),(R Z6248 u77 77)⟩,⟨(R u26 Z882 26),Z1977,Z3645,Z6628⟩⟩,⟨⟨⟨Z141,(R Z7665 u116 116),Z141,Z141⟩,(R (R Z1207 u20 20) u56 56),(R u104 Z2495 104),(R (R Z5170 u20 20) u84 84)⟩,⟨(R u76 Z479 76),(R Z1547 u90 90),(R u120 (R u104 Z2920 104) 120),Z5972⟩,⟨(R u47 (R u7 Z714 7) 47),(R Z1761 u102 102),Z3355,Z6324⟩,⟨(R (R Z966 u67 67) u84 84),(R u120 (R u104 Z2075 104) 120),(R (R Z4911 u20 20) u84 84),(R Z6844 u28 28)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7781,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2608 u116 116),Z5298⟩,⟨(R u76 Z577 76),(R Z1601 u127 127),(R u121 Z2958 121),Z6052⟩,⟨(R Z783 u12 12),Z1821,Z3422,Z6420⟩,⟨Z1076,(R (R (R Z2161 u46 46) u58 58) u170 170),Z5015,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7061 u77 77),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1127,Z2282,(R (R Z5092 u20 20) u84 84)⟩,⟨(R u7 Z340 7),Z1386,(R Z2662 u116 116),Z5564⟩,⟨(R u76 Z598 76),(R Z1658 u128 128),(R (R Z3118 u116 116) u128 128),Z6188⟩,⟨(R u65 Z843 65),(R u53 (R u38 Z1879 38) 53),Z3506,(R Z6528 u116 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7589 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1165 71),(R u126 Z2384 126),(R (R Z5132 u20 20) u84 84)⟩,⟨(R u1 Z404 1),Z1484,(R u126 Z2816 126),(R (R Z5755 u43 43) u107 107)⟩,⟨Z695,(R u38 Z1723 38),Z3318,(R Z6264 u77 77)⟩,⟨(R (R Z912 u84 84) u90 90),(R u47 (R u7 Z1995 7) 47),Z3725,Z6672⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R Z7733 u28 28),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,(R u120 Z1223 120),(R u57 (R u53 Z2512 53) 57),(R (R Z5181 u20 20) u84 84)⟩,⟨(R (R Z514 u3 3) u12 12),(R u63 Z1560 63),(R u57 Z2945 57),Z5988⟩,⟨(R u7 Z722 7),(R (R Z1789 u3 3) u43 43),Z3373,Z6352⟩,⟨Z1023,(R u57 Z2091 57),Z4927,Z6855⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7796 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1352,Z2613,Z5426⟩,⟨(R u76 Z581 76),(R Z1605 u127 127),(R u121 Z2962 121),Z6068⟩,⟨(R u76 Z790 76),Z1828,Z3428,(R Z6444 u116 116)⟩,⟨Z1088,Z2177,Z5029,(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7097 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R u76 Z2287 76),(R (R (R (R Z5106 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u71 Z363 71),Z1391,Z2668,(R (R Z5617 u43 43) u107 107)⟩,⟨(R Z620 u5 5),(R u1 Z1672 1),(R u126 (R u121 Z3156 121) 126),Z6204⟩,⟨(R u65 Z851 65),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3547,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7595 u28 28) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),(R Z2396 u102 102),(R (R Z5151 u20 20) u84 84)⟩,⟨(R u65 Z428 65),(R Z1498 u77 77),(R u63 (R u53 Z2840 53) 63),(R (R Z5794 u43 43) u107 107)⟩,⟨(R Z701 u77 77),Z1740,Z3323,(R (R Z6288 u77 77) u116 116)⟩,⟨(R (R Z938 u3 3) u20 20),(R u104 (R u71 Z2010 71) 104),Z3800,(R Z6715 u77 77)⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z7740 u28 28),(R u38 Z265 38),(R u38 Z265 38)⟩,Z1235,(R u121 Z2542 121),Z5227⟩,⟨(R u76 Z522 76),Z1580,(R u121 Z2950 121),Z6008⟩,⟨(R u71 Z739 71),Z1797,Z3384,Z6368⟩,⟨(R Z1044 u5 5),(R u121 Z2119 121),Z4932,Z6865⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7813 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1369,Z2622,(R (R Z5445 u43 43) u107 107)⟩,⟨(R u76 Z585 76),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 (R u121 Z2996 121) 126),Z6100⟩,⟨(R u76 Z797 76),Z1838,Z3445,Z6460⟩,⟨Z1105,Z2186,(R (R Z5059 u20 20) u84 84),Z6895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7303 u77 77),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1143 7),(R u47 Z2308 47),(R (R (R (R Z5118 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u71 Z368 71),(R u76 Z1439 76),(R (R Z2689 u20 20) u56 56),Z5665⟩,⟨Z652,(R u65 Z1695 65),(R u126 Z3199 126),Z6232⟩,⟨Z859,(R (R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54) u166 166),Z3613,Z6580⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7603 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1184,Z2454,(R (R (R (R Z5159 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R Z462 u12 12),(R u126 Z1536 126),(R u120 Z2858 120),(R (R Z5805 u43 43) u107 107)⟩,⟨Z705,Z1753,Z3328,Z6304⟩,⟨(R Z943 u3 3),(R u71 Z2022 71),Z3868,(R Z6764 u77 77)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7764 u28 28) u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1276 121),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5278 u43 43) u107 107)⟩,⟨(R u76 Z573 76),Z1585,(R u121 Z2954 121),Z6032⟩,⟨Z774,(R (R Z1816 u67 67) u107 107),Z3390,Z6408⟩,⟨(R (R Z1072 u69 69) u117 117),Z2136,Z4966,(R Z6883 u116 116)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7832 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1374,Z2652,Z5483⟩,⟨(R u76 Z589 76),Z1638,(R u63 (R u57 Z3029 57) 63),Z6124⟩,⟨(R u76 Z801 76),(R u104 Z1849 104),Z3470,Z6480⟩,⟨Z1114,Z2253,(R (R (R (R Z5064 u20 20) u43 43) u84 84) u107 107),(R Z6925 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6961 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1124,(R (R Z2266 u12 12) u43 43),(R (R Z5071 u20 20) u84 84)⟩,⟨(R u7 Z336 7),Z1379,Z2659,(R (R Z5551 u43 43) u107 107)⟩,⟨(R u76 Z595 76),(R Z1655 u128 128),Z3071,Z6176⟩,⟨(R u1 Z817 1),(R u104 Z1862 104),Z3501,Z6508⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7568 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1158 71),(R (R Z2347 u77 77) u111 111),(R (R Z5128 u20 20) u84 84)⟩,⟨(R u1 Z392 1),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5678 u43 43) u107 107)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u65 Z1704 65),(R u63 (R u47 Z3230 47) 63),(R Z6252 u77 77)⟩,⟨Z897,(R u7 Z1990 7),Z3647,Z6632⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z7671 u116 116),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,(R u120 Z1212 120),(R u104 Z2498 104),(R (R Z5172 u20 20) u84 84)⟩,⟨(R u76 Z481 76),Z1553,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z5976⟩,⟨(R u7 Z716 7),Z1765,Z3357,Z6328⟩,⟨(R (R Z967 u67 67) u84 84),(R u120 (R u104 Z2076 104) 120),(R (R (R (R Z4912 u20 20) u43 43) u84 84) u107 107),Z6849⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7783,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2610 u116 116),Z5301⟩,⟨(R u76 Z578 76),(R Z1602 u127 127),(R u121 Z2959 121),Z6056⟩,⟨(R u76 Z785 76),Z1822,Z3424,Z6424⟩,⟨Z1077,(R (R (R Z2162 u46 46) u58 58) u170 170),Z5016,Z6888⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7064 u77 77),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1128,(R u76 Z2283 76),(R (R (R (R Z5093 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u7 Z342 7),Z1387,(R Z2663 u116 116),(R (R Z5589 u43 43) u107 107)⟩,⟨Z605,Z1659,(R (R Z3119 u116 116) u128 128),Z6192⟩,⟨(R u65 Z845 65),Z1908,Z3519,Z6532⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7590 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1167 71),(R u126 Z2386 126),(R (R Z5133 u20 20) u84 84)⟩,⟨(R u1 Z405 1),Z1495,Z2825,(R (R Z5759 u43 43) u107 107)⟩,⟨Z696,(R u38 Z1724 38),Z3319,(R Z6268 u77 77)⟩,⟨(R Z913 u84 84),(R u7 Z1996 7),Z3729,Z6700⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z7734 u28 28),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,(R u120 Z1224 120),(R u57 (R u53 Z2518 53) 57),(R (R Z5185 u20 20) u84 84)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R u63 Z1563 63),(R u57 Z2947 57),(R Z5992 u28 28)⟩,⟨(R u47 (R u7 Z723 7) 47),(R (R Z1790 u3 3) u43 43),Z3375,Z6356⟩,⟨Z1024,(R u57 Z2093 57),(R (R Z4928 u43 43) u107 107),Z6856⟩⟩,⟨⟨⟨(R u7 Z315 7),Z7799,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1358,Z2617,Z5429⟩,⟨(R u76 Z582 76),Z1606,(R u121 Z2963 121),Z6076⟩,⟨(R u76 Z791 76),Z1832,Z3430,Z6448⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z2180,Z5031,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7179 u77 77),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R u76 Z2288 76),(R (R Z5107 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z364 71) 104),Z1393,Z2669,(R (R Z5623 u43 43) u107 107)⟩,⟨(R Z621 u5 5),(R u65 Z1689 65),(R u126 (R u121 Z3157 121) 126),Z6208⟩,⟨(R u65 Z853 65),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3548,(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7596 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1174 71),(R u63 (R u47 Z2404 47) 63),(R (R Z5155 u20 20) u84 84)⟩,⟨(R Z436 u77 77),(R Z1499 u77 77),(R u63 Z2842 63),(R (R Z5796 u43 43) u107 107)⟩,⟨(R Z702 u77 77),Z1741,Z3324,(R Z6292 u77 77)⟩,⟨(R (R Z940 u3 3) u20 20),(R u104 (R u71 Z2013 71) 104),Z3823,Z6716⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7750 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u57 (R u26 Z1239 26) 57),(R u121 Z2547 121),Z5252⟩,⟨(R u76 Z525 76),Z1581,(R u121 Z2951 121),Z6016⟩,⟨(R u71 Z748 71),(R (R Z1813 u67 67) u107 107),Z3385,Z6380⟩,⟨Z1051,(R u121 Z2126 121),Z4952,(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7817 u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1370,Z2623,Z5471⟩,⟨(R u76 Z586 76),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 (R u121 Z2997 121) 126),(R Z6108 u77 77)⟩,⟨Z798,(R u104 Z1845 104),Z3446,Z6464⟩,⟨Z1107,Z2187,(R (R Z5060 u20 20) u84 84),Z6897⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7322 u28 28) u77 77),Z35,Z35⟩,(R u7 Z1145 7),(R u47 Z2310 47),(R (R Z5119 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z369 71) 104),(R (R Z1442 u84 84) u90 90),(R u53 Z2735 53),(R (R Z5672 u43 43) u107 107)⟩,⟨Z653,(R u65 Z1698 65),(R u126 Z3207 126),(R Z6236 u77 77)⟩,⟨Z864,(R (R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54) u166 166),Z3633,(R Z6596 u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7604,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,(R u47 Z2461 47),(R (R (R (R Z5160 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u76 Z467 76),(R u126 Z1541 126),(R (R Z2877 u117 117) u127 127),Z5956⟩,⟨(R u7 Z707 7),Z1754,Z3351,Z6308⟩,⟨Z958,(R u120 (R u104 Z2062 104) 120),(R (R Z4906 u20 20) u84 84),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z7768 u28 28) u116 116),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u121 Z1277 121),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5287⟩,⟨(R u76 Z574 76),Z1590,(R u121 Z2955 121),Z6036⟩,⟨(R Z779 u12 12),(R (R Z1817 u67 67) u107 107),Z3412,(R Z6410 u28 28)⟩,⟨(R (R Z1073 u69 69) u117 117),Z2151,Z4971,Z6884⟩⟩,⟨⟨⟨(R u71 Z332 71),Z7839,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1375,Z2655,Z5486⟩,⟨(R u76 Z590 76),Z1640,(R u63 (R u57 Z3031 57) 63),Z6128⟩,⟨(R u76 Z803 76),(R u104 Z1851 104),Z3471,(R Z6488 u116 116)⟩,⟨Z1118,Z2254,(R (R Z5065 u20 20) u84 84),(R Z6928 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6992 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1125,(R (R Z2267 u12 12) u43 43),(R (R Z5088 u20 20) u84 84)⟩,⟨(R u7 Z337 7),Z1381,(R Z2660 u116 116),(R (R Z5557 u43 43) u107 107)⟩,⟨(R u76 Z596 76),(R Z1656 u128 128),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6180⟩,⟨(R u1 Z823 1),(R Z1868 u116 116),Z3503,Z6512⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7578 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1161 71),(R u126 Z2377 126),(R (R (R (R Z5129 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u1 Z396 1),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u126 (R u120 Z2809 120) 126),(R (R Z5753 u43 43) u107 107)⟩,⟨Z692,Z1706,(R u63 (R u47 Z3231 47) 63),(R (R Z6256 u28 28) u77 77)⟩,⟨Z909,(R u47 (R u7 Z1992 7) 47),Z3649,Z6652⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z7688 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u120 Z1217 120),(R (R Z2503 u111 111) u128 128),(R (R Z5176 u20 20) u84 84)⟩,⟨(R Z491 u90 90),Z1554,(R u57 Z2939 57),Z5980⟩,⟨(R u7 Z719 7),(R (R Z1787 u3 3) u43 43),Z3359,(R Z6344 u116 116)⟩,⟨(R (R Z968 u67 67) u84 84),(R u104 (R Z2078 u102 102) 104),(R (R Z4915 u20 20) u84 84),Z6852⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7792 u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2611,(R (R Z5422 u43 43) u107 107)⟩,⟨(R u76 Z579 76),(R Z1603 u127 127),(R u121 Z2960 121),Z6060⟩,⟨Z787,Z1826,Z3425,Z6428⟩,⟨Z1079,Z2171,(R (R Z5023 u43 43) u107 107),Z6889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7075,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u76 Z2284 76),(R (R Z5096 u20 20) u84 84)⟩,⟨(R u71 Z361 71),Z1389,(R Z2664 u116 116),(R (R Z5608 u43 43) u107 107)⟩,⟨Z606,(R u1 Z1663 1),(R Z3120 u128 128),(R Z6196 u28 28)⟩,⟨(R u65 Z847 65),(R (R Z1919 u69 69) u102 102),Z3524,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7591 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1169 71),(R u126 Z2390 126),(R (R Z5136 u20 20) u84 84)⟩,⟨(R u65 Z415 65),(R Z1496 u77 77),(R u63 (R u53 Z2836 53) 63),Z5781⟩,⟨(R Z699 u77 77),(R u38 Z1729 38),Z3320,(R Z6272 u77 77)⟩,⟨(R (R Z914 u84 84) u90 90),(R u47 (R u7 Z1997 7) 47),Z3752,(R Z6712 u116 116)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z7735 u28 28),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u120 Z1228 120),(R u121 Z2535 121),(R (R Z5213 u43 43) u107 107)⟩,⟨(R (R (R Z518 u3 3) u12 12) u43 43),(R u63 Z1566 63),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5996⟩,⟨(R u47 (R u7 Z725 7) 47),(R (R Z1791 u3 3) u43 43),Z3376,Z6360⟩,⟨Z1025,(R u121 Z2115 121),Z4929,Z6859⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z7801 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1363 u28 28) u155 155),Z2619,Z5435⟩,⟨(R u76 Z583 76),Z1614,(R u121 Z2964 121),Z6080⟩,⟨(R u76 Z795 76),Z1833,Z3441,Z6452⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z2183,Z5036,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7217 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R Z2289 u107 107),(R (R Z5108 u20 20) u84 84)⟩,⟨(R u71 Z366 71),(R u76 Z1426 76),Z2674,Z5630⟩,⟨(R Z623 u5 5),(R u65 Z1692 65),(R u126 Z3197 126),Z6212⟩,⟨(R u65 Z854 65),(R (R Z1923 u69 69) u117 117),Z3550,Z6572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7598,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),(R u63 (R u47 Z2415 47) 63),(R (R (R (R Z5157 u20 20) u43 43) u84 84) u107 107)⟩,⟨Z440,(R u126 Z1530 126),(R u63 Z2843 63),(R (R Z5800 u43 43) u107 107)⟩,⟨(R Z703 u77 77),Z1746,Z3325,Z6296⟩,⟨(R (R Z941 u3 3) u20 20),(R u71 Z2016 71),Z3854,(R Z6732 u77 77)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z7752 u28 28) u116 116),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u57 (R u26 Z1242 26) 57),(R u121 Z2548 121),Z5275⟩,⟨Z531,Z1582,(R u121 Z2952 121),Z6028⟩,⟨(R (R Z754 u77 77) u111 111),(R Z1814 u67 67),Z3386,Z6400⟩,⟨Z1054,(R u121 Z2128 121),Z4953,(R Z6872 u116 116)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7821 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1372,Z2632,(R (R Z5473 u43 43) u107 107)⟩,⟨(R u76 Z587 76),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u63 (R u57 Z3019 57) 63),Z6112⟩,⟨Z799,Z1846,Z3447,Z6468⟩,⟨Z1108,Z2188,(R (R Z5061 u20 20) u84 84),(R Z6899 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7413 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1146 7),(R Z2342 u111 111),(R (R Z5120 u20 20) u84 84)⟩,⟨(R u104 (R u71 Z370 71) 104),Z1447,(R u53 Z2738 53),(R (R Z5673 u43 43) u107 107)⟩,⟨Z654,(R u65 Z1700 65),(R u126 Z3208 126),(R Z6240 u77 77)⟩,⟨(R u26 Z869 26),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z3642,Z6600⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7643 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1203 u20 20),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z5163 u20 20) u43 43) u84 84) u107 107)⟩,⟨(R u76 Z470 76),(R u126 Z1542 126),(R u120 (R u104 Z2907 104) 120),Z5964⟩,⟨(R u7 Z710 7),Z1758,Z3352,(R Z6312 u28 28)⟩,⟨Z961,(R u120 (R u104 Z2064 104) 120),(R (R Z4907 u20 20) u84 84),(R Z6827 u116 116)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z7778,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u121 Z1279 121),Z2596,Z5290⟩,⟨(R u76 Z575 76),Z1591,(R u121 Z2956 121),(R Z6040 u77 77)⟩,⟨(R Z780 u12 12),Z1818,Z3413,(R Z6412 u28 28)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z2157 u46 46) u58 58) u170 170),Z4983,(R Z6885 u77 77)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1376,Z2656,(R (R Z5512 u43 43) u107 107)⟩,⟨(R u76 Z592 76),Z1644,(R u121 Z3046 121),Z6136⟩,⟨Z808,Z1853,Z3472,Z6492⟩,⟨Z1119,Z2256,(R (R Z5066 u20 20) u84 84),Z6939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19922 ok19922)
