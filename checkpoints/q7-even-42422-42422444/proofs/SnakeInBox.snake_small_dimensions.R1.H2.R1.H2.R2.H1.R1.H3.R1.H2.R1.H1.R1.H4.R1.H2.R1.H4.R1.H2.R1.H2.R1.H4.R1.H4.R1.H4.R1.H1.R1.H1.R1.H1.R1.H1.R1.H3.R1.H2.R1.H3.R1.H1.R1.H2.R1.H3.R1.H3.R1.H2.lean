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
private def s30802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117002667811340360) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 123159933534262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 1130507971080994852) (lf 13490495625) (lf 13490495625)) (node (lf 3211529) (lf 972865486348091418) (lf 3211529) (lf 3211529))) (node (node (lf 13490004101) (lf 7084387479601361141788) (lf 13490004101) (lf 13490004101)) (node (lf 16040468655) (lf 1035937872572366920) (lf 16040468655) (lf 16040468655)) (node (lf 5973270551) (lf 1130511271360757822) (lf 5973270551) (lf 5973270551)) (node (lf 3473717) (lf 855785096081817648) (lf 3473717) (lf 3473717))) (node (node (lf 12013707411) (lf 14631256122) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 137997836943368) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 7010528434717234380808) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 103914654638221) (lf 9150539918246993887276) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 1103478675795738646) (lf 5033730115) (lf 5033730115)) (node (lf 2007267) (lf 6272640659568023879692) (lf 2007267) (lf 2007267)) (lf 15301640203))) (node (node (node (lf 1597573) (lf 136354072715384) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 9150449853951027707962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182526178574404) (lf 1130512369261789222) (lf 182526178574404) (lf 182526178574404)) (node (lf 3195157) (lf 891813892027105312) (lf 3195157) (lf 3195157))) (node (node (lf 95118293049477) (lf 8486457122796149047324) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 136354476015736) (lf 12953460909) (lf 12953460909)) (node (lf 15101272265) (lf 1130534361642156102) (lf 15101272265) (lf 15101272265)) (node (lf 3375425) (lf 972886383511928902) (lf 3375425) (lf 3375425))) (node (node (lf 954848892909928580) (lf 125357748158536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559227) (lf 1130496974353940492) (lf 12953559227) (lf 12953559227)) (node (lf 1108012517094375590) (lf 7453376393276635529224) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3441021)) (node (node (lf 1297071879269613584) (lf 1026922976333217844) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5704851525) (lf 134701180551194) (lf 5704851525) (lf 5704851525)) (node (lf 958565) (lf 972854492306014220) (lf 958565) (lf 958565)) (lf 1035922479140667399))) (node (node (node (lf 4630585349) (lf 10469408796) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292748) (lf 7822320312737077985344) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1843345) (lf 1103492970789290026) (lf 1843345) (lf 1843345)) (node (lf 3522845) (lf 7305766427282834440228) (lf 3522845) (lf 3522845))) (node (node (lf 1302663) (lf 11543150636) (lf 1302663) (lf 1302663)) (node (lf 1387172460461588500) (lf 138004682154094) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305049) (lf 7305541231908302716936) (lf 15101305049) (lf 15101305049)) (node (lf 3293515) (lf 8781623061066245931070) (lf 3293515) (lf 3293515))) (node (node (lf 14563860617) (lf 1835114) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372719) (lf 134700106727444) (lf 106115691372719) (lf 106115691372719)) (node (lf 13355938164705535475754) (lf 7231790286609372577804) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 837755301926486044)) (node (node (lf 12953329809) (lf 15034171444) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 16442523674) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1121531563521802424) (lf 7305631310497920057364) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126453166161972))) (node (node (node (lf 7231862348606289805445) (lf 981879287236100124) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 1117015865776078912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623764) (lf 138000521297968) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260715) (lf 7453376409769309945894) (lf 3260715) (lf 3260715))) (node (node (lf 11879456909) (lf 1835060) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 1130496974085505032) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139264549) (lf 7453160220494521352200) (lf 57731139264549) (lf 57731139264549)) (node (lf 3539301) (lf 1071975465952804952) (lf 3539301) (lf 3539301))) (node (node (lf 972878685320429704) (lf 7379517379178834346028) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691421881) (lf 1103489670777962516) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449960495) (lf 882782497342177292) (lf 7449960495) (lf 7449960495)) (lf 1138740)) (node (node (lf 8338730055520019054755) (lf 837769593363054646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1103490771094913056) (lf 40136939708425) (lf 40136939708425)) (node (lf 909375) (lf 972878684648833046) (lf 909375) (lf 909375)) (lf 1026922976333217803)))) (node (node (node (node (lf 548869) (lf 1026937269984591883) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 1117012566570106934) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 3326217) (lf 855775192826560538) (lf 3326217) (lf 3326217))) (node (node (lf 221195) (lf 9150422815860589019164) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1117012568583372884) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1130522266477199422) (lf 1777753) (lf 1777753)) (node (lf 3408183) (lf 891809490222497840) (lf 3408183) (lf 3408183))) (node (node (lf 945853788350218387) (lf 12483117114) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 32439015923739) (lf 1103463281961631756) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 846764701413179532) (lf 119858311020588) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13356277955) (lf 1103486372377247766) (lf 13356277955) (lf 13356277955)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651)) (lf 15436177510))) (node (node (node (lf 1597575) (lf 136354475212811) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 9150485882748046737466) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 1130522264866586662) (lf 1695947) (lf 1695947)) (node (lf 3227927) (lf 972865487422292000) (lf 3227927) (lf 3227927))) (node (node (lf 774704907479523466) (lf 1026940572277702684) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 1117019166055792742) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1130534361910591562) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522881) (lf 111063023288394) (lf 3522881) (lf 3522881))) (node (node (lf 12282159251) (lf 15034122324) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 1103486371706159116) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498697) (lf 909801898499457032) (lf 57731273498697) (lf 57731273498697)) (lf 3359103)) (node (node (lf 10805829789) (lf 123158187737140) (lf 10805829789) (lf 10805829789)) (node (lf 97926681115941660810297348) (lf 134701583253530) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007269) (lf 747678904554307604) (lf 2007269) (lf 2007269)) (lf 1116987273641295883))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 8486403099391829803072) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933443) (lf 138000118644778) (lf 5704933443) (lf 5704933443)) (node (lf 3277089) (lf 855785095410728998) (lf 3277089) (lf 3277089))) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 1396149973036711974) (lf 1103464381204840456) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 8781541999571487998020) (lf 3490125) (lf 3490125))) (node (node (lf 14563942549) (lf 136354743648356) (lf 14563942549) (lf 14563942549)) (node (lf 7084410014100092207262) (lf 1103472078591655956) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1941613) (lf 666609717644263436) (lf 1941613) (lf 1941613)) (lf 123155772432412)) (node (node (lf 2617548835) (lf 136354475212852) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1130493677161185312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056379) (lf 7305793440084505690132) (lf 2056379) (lf 2056379)) (lf 837769590141796363))) (node (node (node (lf 319495) (lf 9150359765465805717532) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8412670170690432434248) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 134703329247300) (lf 121510599237829) (lf 121510599237829)) (node (lf 3391789) (lf 972868785957175334) (lf 3391789) (lf 3391789))) (node (node (lf 1187977) (lf 16643981364) (lf 1187977) (lf 1187977)) (node (lf 135802505322647) (lf 1103486371437723656) (lf 135802505322647) (lf 135802505322647)) (node (lf 59930430971941) (lf 720650709317664776) (lf 59930430971941) (lf 59930430971941)) (lf 3211625)) (node (node (lf 1270030489893355530) (lf 981886984891351084) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 106115691389089) (lf 137998642249748) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911023) (lf 76972793479180) (lf 16040911023) (lf 16040911023)) (lf 12886040640)) (node (node (lf 10773132750418740527108) (lf 981890284097372214) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 1103500666699710496) (lf 57730333745221) (lf 57730333745221)) (node (lf 3195139) (lf 882787997316579350) (lf 3195139) (lf 3195139)) (lf 1116994970222805003)))) (node (node (node (node (lf 286739) (lf 15034171531) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 8486529194683838267446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 1103475378334548006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260685) (lf 12348882970) (lf 3260685) (lf 3260685))) (node (node (lf 1400971) (lf 9150449837458353291292) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8486529211176512684116) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 1103500669115629636) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359035) (lf 909831590682116158) (lf 3359035) (lf 3359035))) (node (node (lf 46732801187861) (lf 14631305280) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 137998104739852) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 127008828350631) (lf 101164197412872) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 990895282651824268) (lf 8486529189186280128556) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13624729795) (lf 1130512368188047382) (lf 13624729795) (lf 13624729795)) (node (lf 2056403) (lf 828759097855049740) (lf 2056403) (lf 2056403)) (lf 16644137080))) (node (node (node (lf 1335443) (lf 1117018059967332363) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 123159933567034) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 1130534359494672422) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 7969759141945038684196) (lf 3195163) (lf 3195163))) (node (node (lf 1187979) (lf 1026943870812586012) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 1117018066946818148) (lf 12550856883) (lf 12550856883)) (node (lf 137453652033738) (lf 1130534362850115672) (lf 137453652033738) (lf 137453652033738)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591))) (node (node (lf 10805764245) (lf 136353669906516) (lf 10805764245) (lf 10805764245)) (node (lf 35738356244535) (lf 1130512367516958732) (lf 35738356244535) (lf 35738356244535)) (node (lf 1621353597059760200) (lf 666609712409772044) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539327)) (node (node (lf 15100813471) (lf 1026930672914726964) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 16845832218) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781943) (lf 882786895388688404) (lf 16577781943) (lf 16577781943)) (lf 105557411659787))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 954868681233039424) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 138001058758704) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 972878685722574886) (lf 3211559) (lf 3211559))) (node (node (lf 1140957193) (lf 126455380754476) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 1103469878763061256) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 1071964470836527172) (lf 3490133) (lf 3490133))) (node (node (lf 12416458889) (lf 837764092583641132) (lf 12416458889) (lf 12416458889)) (node (lf 864796144030826654) (lf 1103475377126588436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 893029) (lf 828744804203675660) (lf 893029) (lf 893029)) (lf 85769020735499)) (node (node (lf 11476967587) (lf 1117019159478976564) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1130496975696117792) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056381) (lf 891794097059708948) (lf 2056381) (lf 2056381)) (lf 1026920779927552054))) (node (node (node (lf 1368199) (lf 1116978477548339228) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 123159933681736) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 138002266783818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178801) (lf 855785095679164458) (lf 3178801) (lf 3178801))) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 891787500862357512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076771388835266596) (lf 7305649318299359805448) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391851)) (node (node (lf 18143888236565) (lf 981890283426283564) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1103469879702585366) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941681) (lf 7231844329804901122060) (lf 1941681) (lf 1941681)) (lf 13422911560)) (node (node (lf 94569074278532) (lf 864791191127326774) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532535098123534344) (lf 1103473179177041956) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 3285391) (lf 8781623039076013375510) (lf 3285391) (lf 3285391)) (lf 123158187737099)))) (node (node (node (node (lf 1106053) (lf 126458468065382) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 981890284365807674) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982089117834) (lf 138001058676774) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3244303) (lf 7305649331493499338784) (lf 3244303) (lf 3244303))) (node (node (lf 1946263557) (lf 900805694495195164) (lf 1946263557) (lf 1946263557)) (node (lf 106114751783085) (lf 1117009263874359380) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762026697) (lf 1103500669249847366) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522875) (lf 891820490707484740) (lf 3522875) (lf 3522875))) (node (node (lf 117108525670547) (lf 136352327729216) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004373065261234) (lf 1130493675819008012) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135805189808295) (lf 8781505937789120135176) (lf 135805189808295) (lf 135805189808295)) (lf 3219847)) (node (node (lf 12819095703) (lf 900819985864507444) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 137998776467478) (lf 15235375299) (lf 15235375299)) (node (lf 1728691) (lf 882806691430170636) (lf 1728691) (lf 1728691)) (lf 954857688331354156))) (node (node (node (lf 1089541) (lf 1117019160754192486) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1117012566838542394) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843407) (lf 1130507971483648042) (lf 1843407) (lf 1843407)) (node (lf 3391773) (lf 792723701350400036) (lf 3391773) (lf 3391773))) (node (node (lf 1695889) (lf 1026906484061798428) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 1117018059967381604) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 5534653800828964536328) (lf 15101305045) (lf 15101305045)) (node (lf 3342663) (lf 891817186803892286) (lf 3342663) (lf 3342663))) (node (node (lf 10805764233) (lf 1785962) (lf 10805764233) (lf 10805764233)) (node (lf 11732417495893935570990) (lf 134699570495500) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 59930564976683) (lf 6272559594774731063308) (lf 59930564976683) (lf 59930564976683)) (lf 10470121500)) (node (node (lf 15100813469) (lf 123159530078260) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276696404162) (lf 134703462531098) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 206716307144808) (lf 6272613642368306118676) (lf 206716307144808) (lf 206716307144808)) (lf 14630871092))) (node (node (node (lf 13221601413) (lf 774704901304713244) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 1117012567241195584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 1130512369932877872) (lf 1744981) (lf 1744981)) (node (lf 3326247) (lf 7305766428382346068006) (lf 3326247) (lf 3326247))) (node (node (lf 3288473609) (lf 12885426228) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 747672312786239496) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 972886378143219782) (lf 3375461) (lf 3375461))) (node (node (lf 828750302433935496) (lf 123156845461548) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1441187619047604256) (lf 134702523645972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941677) (lf 765688905285713932) (lf 1941677) (lf 1941677)) (lf 11543863340)) (node (node (lf 12013854883) (lf 981886985562439734) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 138001058627616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941725) (lf 720658410730946582) (lf 1941725) (lf 1941725)) (lf 900822189384204346))) (node (node (node (lf 9740205138888510980100) (lf 7822239228152575868956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 123158724952136) (lf 7449600047) (lf 7449600047)) (node (lf 5973368903) (lf 16845832296) (lf 5973368903) (lf 5973368903)) (node (lf 3309873) (lf 882798992432857130) (lf 3309873) (lf 3309873))) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 1130514566271811592) (lf 12953526455) (lf 12953526455)) (node (lf 1099008066820260004) (lf 7305658325498614562824) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3285391)) (node (node (lf 1279039888305635340) (lf 900814490588217388) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869299194036617376) (lf 1103473178237517846) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 679987) (lf 6272631652368769122316) (lf 679987) (lf 679987)) (lf 1785995)) (node (node (lf 1026915284114751620) (lf 8412616117599299239990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 1130500274499485732) (lf 14564270279) (lf 14564270279)) (node (lf 3514795) (lf 855771894291628058) (lf 3514795) (lf 3514795)) (lf 105562445267008))))) (node (node (node (node (node (lf 90117) (lf 1117002668079775816) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 1026940574022533174) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502109321) (lf 1103489671851704356) (lf 119310502109321) (lf 119310502109321)) (node (lf 3227913) (lf 765702099425329178) (lf 3227913) (lf 3227913))) (node (node (lf 900799099506311300) (lf 7379535384781250838556) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1117002666804592712) (lf 11745452199) (lf 11745452199)) (node (lf 679959) (lf 1130512370872401982) (lf 679959) (lf 679959)) (node (lf 3506485) (lf 972878686393663536) (lf 3506485) (lf 3506485))) (node (node (lf 14161191059) (lf 15033909306) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1103512759717183496) (lf 1531963) (lf 1531963)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135)) (lf 3391859)) (node (node (lf 121506840682637) (lf 123159933452332) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1130500273559961622) (lf 5033746499) (lf 5033746499)) (node (lf 2007251) (lf 828753600296828940) (lf 2007251) (lf 2007251)) (lf 15301959780))) (node (node (node (lf 1138823) (lf 125359358771211) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 7822320309438543102010) (lf 102816082665643) (lf 102816082665643)) (node (lf 182526178574348) (lf 1103492970520854566) (lf 182526178574348) (lf 182526178574348)) (node (lf 3227925) (lf 972878685319921696) (lf 3227925) (lf 3227925))) (node (node (lf 6346382602072256233604) (lf 954848890023739420) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 125358956167268) (lf 11879686289) (lf 11879686289)) (node (lf 16711950553) (lf 1103500669518282826) (lf 16711950553) (lf 16711950553)) (node (lf 3408193) (lf 108864000032838) (lf 3408193) (lf 3408193))) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 1130500272888872972) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720617126) (lf 7969885227341442498568) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473789)) (node (node (lf 158331889221648) (lf 1116994970222805044) (lf 158331889221648) (lf 158331889221648)) (node (lf 6778593349) (lf 137999715434522) (lf 6778593349) (lf 6778593349)) (node (lf 958549) (lf 675621309711040532) (lf 958549) (lf 958549)) (lf 1035922481624170540))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 981894682815037504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159128375440) (lf 1130514568553513002) (lf 123159128375440) (lf 123159128375440)) (node (lf 3178785) (lf 828755801064947750) (lf 3178785) (lf 3178785))) (node (node (lf 1433735) (lf 100067101294636) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1103458883646619656) (lf 1499191) (lf 1499191)) (node (lf 15101304993) (lf 666607513386516488) (lf 15101304993) (lf 15101304993)) (node (lf 3342667) (lf 1071961172301643838) (lf 3342667) (lf 3342667))) (node (node (lf 14564139159) (lf 16644833400) (lf 14564139159) (lf 14564139159)) (node (lf 106115691372703) (lf 137998641610772) (lf 106115691372703) (lf 106115691372703)) (node (lf 13355938164705535279146) (lf 7305577262904345001996) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 864776894657298443)) (node (node (lf 15101075617) (lf 125358956118068) (lf 15101075617) (lf 15101075617)) (node (lf 1026937276696404100) (lf 16845176858) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1121531563521802424) (lf 7453205263087864905748) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7113965579))) (node (node (node (lf 1105927) (lf 8412490002516081475612) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1026926275271098432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308434414017740820) (lf 1130534360165761072) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867))) (node (node (lf 1187981) (lf 15301640244) (lf 1187981) (lf 1187981)) (node (lf 105015642841239) (lf 1130500272620437512) (lf 105015642841239) (lf 105015642841239)) (node (lf 59930162520133) (lf 7969669054559328321544) (lf 59930162520133) (lf 59930162520133)) (lf 3408231)) (node (node (lf 972878685320413320) (lf 7822239236948668891180) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691421873) (lf 1103490770289606676) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927727) (lf 891789696731136012) (lf 7449927727) (lf 7449927727)) (lf 12214255627)) (node (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1130512368859136032) (lf 57730333745223) (lf 57730333745223)) (node (lf 25636487230) (lf 101165136936982) (lf 25636487230) (lf 25636487230)) (lf 1026922978950807610)))) (node (node (node (node (lf 286727) (lf 1117009263874179083) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 1026943872557416502) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181262915) (lf 134701181108260) (lf 7181262915) (lf 7181262915)) (node (lf 3178765) (lf 792726996127137818) (lf 3178765) (lf 3178765))) (node (node (lf 352267) (lf 981890282352541724) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 1026943874570682452) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 138001460822078) (lf 5973385289) (lf 5973385289)) (node (lf 3424567) (lf 972874283515314224) (lf 3424567) (lf 3424567))) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 1130484879725854732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208337187768711561254) (lf 882806691161735176) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3375481)) (node (node (lf 990879889489035404) (lf 1117012565899018284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 1130507970141470742) (lf 13624713411) (lf 13624713411)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635)) (lf 868363))) (node (node (node (lf 1204363) (lf 136354475368568) (lf 1204363) (lf 1204363)) (node (lf 837765199746654346) (lf 981901279482249274) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695943) (lf 134701315325990) (lf 1695943) (lf 1695943)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 774704907278172292) (lf 1035947771532460060) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 136354072559722) (lf 3691421747) (lf 3691421747)) (node (lf 1126020867820241098) (lf 134704670769240) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3547567) (lf 118759604682840) (lf 3547567) (lf 3547567))) (node (node (lf 12282224791) (lf 125358553464916) (lf 12282224791) (lf 12282224791)) (node (lf 12684992669) (lf 1130507969470382092) (lf 12684992669) (lf 12684992669)) (node (lf 66527500755017) (lf 972852293282758664) (lf 66527500755017) (lf 66527500755017)) (lf 3383707)) (node (node (lf 106113677910173) (lf 1116998268757737524) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 138000118136858) (lf 117111478853827) (lf 117111478853827)) (node (lf 2007253) (lf 765693303332225044) (lf 2007253) (lf 2007253)) (lf 1116987274916986924))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 900825485704495168) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1103512761998884906) (lf 5704933395) (lf 5704933395)) (node (lf 3195173) (lf 882806693175001126) (lf 3195173) (lf 3195173))) (node (node (lf 1695919) (lf 14631141420) (lf 1695919) (lf 1695919)) (node (lf 1396149973036711958) (lf 1130485978969063432) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 6913040483) (lf 7969660047360073564168) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 909834883848290372) (lf 3391829) (lf 3391829))) (node (node (lf 12416360585) (lf 15435907174) (lf 12416360585) (lf 12416360585)) (node (lf 864796144299327662) (lf 1130493676355878932) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7315742821) (lf 8781316788803793485836) (lf 7315742821) (lf 7315742821)) (lf 1026906483658555403)) (node (node (lf 2885984291) (lf 1035953265466703924) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 1103473178908606496) (lf 127007083520195) (lf 127007083520195)) (node (lf 25502318700) (lf 7969876226739257507860) (lf 25502318700) (lf 25502318700)) (lf 837769595577647158))) (node (node (node (lf 581639) (lf 119857236836380) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 8486457146985404858440) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 134703463465030) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457325) (lf 828759099868315690) (lf 3457325) (lf 3457325))) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 1130507969201946632) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139018789) (lf 855758700152045576) (lf 57731139018789) (lf 57731139018789)) (lf 3309929)) (node (node (lf 1270046982634954762) (lf 1008908582655574060) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 106115691323553) (lf 1103512760522489876) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407076245678) (lf 6272613637970259607564) (lf 131407076245678) (lf 131407076245678)) (lf 13422362631)) (node (node (lf 10773348923200854310916) (lf 1008911881861595190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 134700912672800) (lf 48933166948361) (lf 48933166948361)) (node (lf 3219847) (lf 891795196571336726) (lf 3219847) (lf 3219847)) (lf 1116994971498381370)))) (node (node (node (node (lf 548883) (lf 125358956118027) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 1026920777712959542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113263322349706) (lf 1130496976098770982) (lf 113263322349706) (lf 113263322349706)) (node (lf 3293453) (lf 909831583300042778) (lf 3293453) (lf 3293453))) (node (node (lf 1663115) (lf 981894680399118364) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 1026937270387376212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493385) (lf 134703328591940) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391803) (lf 972881985465417790) (lf 3391803) (lf 3391803))) (node (node (lf 10182981046450943836164) (lf 15033958464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559979) (lf 1103469879031496716) (lf 105016045559979) (lf 105016045559979)) (node (lf 135805726941383) (lf 7305766411889671651336) (lf 135805726941383) (lf 135805726941383)) (lf 3506553)) (node (node (lf 8117414157133615890572) (lf 1026915280154820652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 1130514567211335702) (lf 14161600707) (lf 14161600707)) (node (lf 2056371) (lf 7969786150348663422988) (lf 2056371) (lf 2056371)) (lf 94567328546860))) (node (node (node (lf 1597587) (lf 1117018061242564708) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1026940574290968634) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1130500274902138922) (lf 16040714439) (lf 16040714439)) (node (lf 3244315) (lf 765702103586127908) (lf 3244315) (lf 3244315))) (node (node (lf 1187975) (lf 123155772162076) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 126458870448230) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 134706147213416) (lf 15101305051) (lf 15101305051)) (node (lf 3227975) (lf 7969876249829001691198) (lf 3227975) (lf 3227975))) (node (node (lf 10134659209) (lf 1835226) (lf 10134659209) (lf 10134659209)) (node (lf 4362592315) (lf 1103492968776024076) (lf 4362592315) (lf 4362592315)) (node (lf 1621361843598311496) (lf 5903624713299868942348) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 136348770959367)) (node (node (lf 123708011454623) (lf 1035937872303685684) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 138001460477978) (lf 117111478853765) (lf 117111478853765)) (node (lf 136356019617974) (lf 891794094777647124) (lf 136356019617974) (lf 136356019617974)) (lf 109955995041803))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 9150539929242110165056) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1130507971886301232) (lf 14698569923) (lf 14698569923)) (node (lf 3227943) (lf 101166210678822) (lf 3227943) (lf 3227943))) (node (node (lf 2214731789) (lf 11543593004) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1130491476527284232) (lf 101717107957927) (lf 101717107957927)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 7969903275824812474438) (lf 3539285) (lf 3539285))) (node (node (lf 14563942537) (lf 900814488306352172) (lf 14563942537) (lf 14563942537)) (node (lf 860289795624386718) (lf 1130496974890811412) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315693613) (lf 7231799293808627335180) (lf 7315693613) (lf 7315693613)) (lf 1116978477548142603)) (node (node (lf 12013838499) (lf 136347495776308) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1103478676466827296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007277) (lf 972858890352525332) (lf 2007277) (lf 2007277)) (lf 1035927979182309430))) (node (node (node (lf 1630343) (lf 6863008536317934354460) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 119860190068808) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 134704671424600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211569) (lf 972878685991010346) (lf 3211569) (lf 3211569))) (node (node (lf 1543675923) (lf 14631223350) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1103490769484300296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 125909316706469) (lf 6272640657369000624136) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 18143888236557) (lf 1008911881190506540) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118384) (lf 1130491477466808342) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15973843120) (lf 7305631306099873546252) (lf 15973843120) (lf 15973843120)) (lf 14228185172)) (node (node (lf 125355869642914) (lf 9150449851752004452406) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 1130494776941264932) (lf 13490512069) (lf 13490512069)) (node (lf 3293443) (lf 747685501624123418) (lf 3293443) (lf 3293443)) (lf 1026926274868150283)))) (node (node (node (node (lf 1138821) (lf 14630600715) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 1008911882130030650) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315480645) (lf 1130507971215212582) (lf 7315480645) (lf 7315480645)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687))) (node (node (lf 3020136461) (lf 9150485866255372320796) (lf 3020136461) (lf 3020136461)) (node (lf 11879702701) (lf 125359359737956) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 134703462809670) (lf 14564368585) (lf 14564368585)) (node (lf 3244351) (lf 972885284000301124) (lf 3244351) (lf 3244351))) (node (node (lf 10537312389) (lf 116561655005256) (lf 10537312389) (lf 10537312389)) (node (lf 1126004373065261226) (lf 1103473177566429196) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1108016365720846534) (lf 7305793433487435923464) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375485)) (node (node (lf 104464343359638) (lf 123157516566580) (lf 104464343359638) (lf 104464343359638)) (node (lf 8338874188302428700867) (lf 1130534358420930582) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224480056518695862450) (lf 972878683977744396) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119858311290924))) (node (node (node (lf 872488965) (lf 136347495776267) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1117015865373425722) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843401) (lf 1103489672254357546) (lf 1843401) (lf 1843401)) (node (lf 3440925) (lf 855785095276511268) (lf 3440925) (lf 3440925))) (node (node (lf 1302667) (lf 9150611967044938924060) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703204) (lf 137998776573974) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101304989) (lf 630578716367486984) (lf 15101304989) (lf 15101304989)) (node (lf 3490121) (lf 8781541996272953114686) (lf 3490121) (lf 3490121))) (node (node (lf 12416458903) (lf 16644784248) (lf 12416458903) (lf 12416458903)) (node (lf 106115691405495) (lf 137998105378828) (lf 106115691405495) (lf 106115691405495)) (node (lf 61030076604459) (lf 6493920523659648335884) (lf 61030076604459) (lf 61030076604459)) (lf 774704907143184412)) (node (node (lf 106113677893777) (lf 1026937269984591924) (lf 106113677893777) (lf 106113677893777)) (node (lf 954873085387358340) (lf 138001997414426) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 206716307144792) (lf 828750302298767380) (lf 206716307144792) (lf 206716307144792)) (lf 15032811531))) (node (node (node (lf 11074183301) (lf 6862963500321660567580) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 1026943873228505152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 1130514568956166192) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162411) (lf 7453340380972290916390) (lf 3162411) (lf 3162411))) (node (node (lf 3288604689) (lf 13422362676) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1103473177297993736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 7010438362724686807048) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 8781623065464292442182) (lf 3424613) (lf 3424613))) (node (node (lf 972865490509791368) (lf 1026915279751774252) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223028272) (lf 138001058529300) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676909) (lf 792710503452590092) (lf 15906676909) (lf 15906676909)) (lf 425991)) (node (node (lf 15235080355) (lf 1008908583326662710) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1103486373048336416) (lf 1646665) (lf 1646665)) (node (lf 1941693) (lf 828753600967917590) (lf 1941693) (lf 1941693)) (lf 954865384912748602))) (node (node (node (lf 9740205138888510980100) (lf 8412535038512355262492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 1117015866312949832) (lf 11879702699) (lf 11879702699)) (node (lf 5973368855) (lf 134706147819630) (lf 5973368855) (lf 5973368855)) (node (lf 3375413) (lf 891806191687614506) (lf 3375413) (lf 3375413))) (node (node (lf 3422773267) (lf 12214681654) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 1103500665089097736) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099004218327990436) (lf 7453232278088559411208) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309935)) (node (node (lf 1279038238836817932) (lf 8412670155297269645356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869298094524989600) (lf 1130494776001740822) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1666395640378834994) (lf 828752500785184780) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 1835143)) (node (node (lf 125355869642884) (lf 900819988146356278) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512009) (lf 134702523777060) (lf 13490512009) (lf 13490512009)) (node (lf 3547567) (lf 882793492458504218) (lf 3547567) (lf 3547567)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 155653) (lf 119860995645524) (lf 155653) (lf 155653)) (node (lf 10847144912193109417990) (lf 1035947773277290550) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270217) (lf 1103490771363348516) (lf 14564270217) (lf 14564270217)) (node (lf 3260681) (lf 792723697592205338) (lf 3260681) (lf 3260681))) (node (node (lf 1138699) (lf 981886983817609244) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 123159933780052) (lf 12819226795) (lf 12819226795)) (node (lf 5570617367) (lf 1130514569895690302) (lf 5570617367) (lf 5570617367)) (node (lf 3522869) (lf 101166881767472) (lf 3522869) (lf 3522869))) (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 1130534357481406472) (lf 34638576115755) (lf 34638576115755)) (node (lf 61029942616103) (lf 765686710423339016) (lf 61029942616103) (lf 61029942616103)) (lf 3424627)) (node (node (lf 103914386137229) (lf 1026940573351444524) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570650179) (lf 134702523662358) (lf 5570650179) (lf 5570650179)) (node (lf 2007219) (lf 7010510422517748121612) (lf 2007219) (lf 2007219)) (lf 15436144742))) (node (node (node (lf 1204359) (lf 15033253899) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1008916280176607290) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495254454881517580) (lf 1130514568285077542) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3162391) (lf 101165808025632) (lf 3162391) (lf 3162391))) (node (node (lf 702640716170477700) (lf 9150539909450900865052) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460881) (lf 1117018066544164964) (lf 12953460881) (lf 12953460881)) (node (lf 16711885001) (lf 134703731245130) (lf 16711885001) (lf 16711885001)) (node (lf 3440961) (lf 1071965575314260038) (lf 3440961) (lf 3440961))) (node (node (lf 1252030384766599174) (lf 13422641224) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12685107357) (lf 134702523580428) (lf 12685107357) (lf 12685107357)) (node (lf 9076870067985174806694) (lf 891787499989942280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506557)) (node (node (lf 1297071879269613584) (lf 900825483422728244) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 55531042054213) (lf 134701314785306) (lf 55531042054213) (lf 55531042054213)) (node (lf 958517) (lf 7305586274501646270484) (lf 958517) (lf 958517)) (lf 94565113888779))) (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 1008916280579260480) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1103500667370799146) (lf 1728595) (lf 1728595)) (node (lf 3211553) (lf 7010528451209908797478) (lf 3211553) (lf 3211553))) (node (node (lf 1695879) (lf 102266124582956) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 1130480481410842632) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272225) (lf 5903624711100845686792) (lf 15101272225) (lf 15101272225)) (node (lf 3440973) (lf 7969885260326791331908) (lf 3440973) (lf 3440973))) (node (node (lf 10805747849) (lf 126459138850916) (lf 10805747849) (lf 10805747849)) (node (lf 105015911309487) (lf 1103469879568367636) (lf 105015911309487) (lf 105015911309487)) (node (lf 13355929156955920744490) (lf 7453151215494289850380) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 119857237549084)) (node (node (lf 8265006124671624773776) (lf 136354072559668) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 138004682096666) (lf 1630279) (lf 1630279)) (node (lf 136905573990584) (lf 7969714097152671875092) (lf 136905573990584) (lf 136905573990584)) (lf 136347495333899))) (node (node (node (lf 73735) (lf 8486276978811053899804) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 981901280421773384) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 134702926594110) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326251) (lf 891803992664358950) (lf 3326251) (lf 3326251))) (node (node (lf 10805715081) (lf 15435874356) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 134702523547656) (lf 100617327796375) (lf 100617327796375)) (node (lf 59930162520101) (lf 675614717875765256) (lf 59930162520101) (lf 59930162520101)) (lf 3457383)) (node (node (lf 32437539397651) (lf 819749697295401004) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421857) (lf 1103500665894404116) (lf 106115691421857) (lf 106115691421857)) (node (lf 1648378493627318318) (lf 909804095509053452) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 12214951990)) (node (node (lf 55528894275619) (lf 7379562420672666271798) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 1103492970118201376) (lf 48933166964745) (lf 48933166964745)) (node (lf 3162371) (lf 7305766419586253045782) (lf 3162371) (lf 3162371)) (lf 1035930178205564986)))) (node (node (node (node (lf 286731) (lf 1117009265149542484) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 1035951071812173878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1486246156182241290) (lf 1103512761596231716) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 3195149) (lf 111063023042586) (lf 3195149) (lf 3195149))) (node (node (lf 614411) (lf 8412580074508629049372) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 123159530258516) (lf 16040583343) (lf 16040583343)) (node (lf 8120901717) (lf 1130534361105285182) (lf 8120901717) (lf 8120901717)) (node (lf 3473719) (lf 882809992917844030) (lf 3473719) (lf 3473719))) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371814629402) (lf 1130485979237498892) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143526599) (lf 891813890416492552) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 990895282853224596) (lf 123156845903916) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 14161584323) (lf 1103489670912180246) (lf 14161584323) (lf 14161584323)) (node (lf 2023603) (lf 7969759128750899150860) (lf 2023603) (lf 2023603)) (lf 1138794))) (node (node (node (lf 1335435) (lf 1035953267949748324) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 954865382698156090) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1958095) (lf 137999850209318) (lf 1958095) (lf 1958095)) (node (lf 3293463) (lf 7010510435711887654948) (lf 3293463) (lf 3293463))) (node (node (lf 385041) (lf 119857237278748) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 1035953273654001764) (lf 3959857203) (lf 3959857203)) (node (lf 137453719216338) (lf 138003205652568) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195205) (lf 1071975470918910040) (lf 3195205) (lf 3195205))) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (node (lf 864795044787617948) (lf 1103489670241091596) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 66527500738633) (lf 1071931485487693832) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 123705863954589) (lf 954873077803057204) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907571876035) (lf 138000520839194) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712130791) (lf 101165002080276) (lf 16712130791) (lf 16712130791)) (lf 102258474123275))) (node (node (node (lf 9463472261) (lf 14631010332) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 9150485886046581620800) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1130534359763107882) (lf 14698586323) (lf 14698586323)) (node (lf 3227941) (lf 891813892429758502) (lf 3227941) (lf 3227941))) (node (node (lf 7600842271574581133446) (lf 15033794604) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396146124410372118) (lf 134699301421064) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 7181475939) (lf 666607518621007880) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 972885278631592004) (lf 3424597) (lf 3424597))) (node (node (lf 14563844233) (lf 136354877866086) (lf 14563844233) (lf 14563844233)) (node (lf 864796144299327646) (lf 1103473178103300116) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 893035) (lf 675616911664529420) (lf 893035) (lf 893035)) (lf 1026906486276390940)) (node (node (lf 2886000675) (lf 125351439925300) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 1130494776672829472) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056429) (lf 882786897804951572) (lf 2056429) (lf 2056429)) (lf 119858982379574))) (node (node (node (lf 1122439) (lf 1026906483658752028) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 954873079279550536) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 138001998348358) (lf 121510330671253) (lf 121510330671253)) (node (lf 3506477) (lf 7969786166841337839658) (lf 3506477) (lf 3506477))) (node (node (lf 1319057) (lf 105565330604086) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 1103489669972656136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 59930162274341) (lf 891787497707880456) (lf 59930162274341) (lf 59930162274341)) (lf 3342697)) (node (node (lf 1270046982567772170) (lf 837764095804915756) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 106115557171377) (lf 1130534358286712852) (lf 106115557171377) (lf 106115557171377)) (node (lf 1958125) (lf 828750301761896460) (lf 1958125) (lf 1958125)) (lf 13422878792)) (node (node (lf 125905692565667) (lf 8412580088802280210486) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 137999447556128) (lf 57729259970569) (lf 57729259970569)) (node (lf 3252619) (lf 8781541974282720559126) (lf 3252619) (lf 3252619)) (lf 900825487919087680)))) (node (node (node (node (lf 548899) (lf 125358956437604) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 7379562422871689527354) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516682) (lf 1130500274633703462) (lf 119860593516682) (lf 119860593516682)) (node (lf 3162383) (lf 118754235842586) (lf 3162383) (lf 3162383))) (node (node (lf 1155085) (lf 8412616103305648078876) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879504) (lf 9150611997831264501844) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136904298930389) (lf 1103512763743715396) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473723) (lf 104465953521726) (lf 3473723) (lf 3473723))) (node (node (lf 10537312403) (lf 125357211287616) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276715) (lf 1130491476795719692) (lf 105015911276715) (lf 105015911276715)) (node (lf 135805726941351) (lf 7453340364479616499720) (lf 135805726941351) (lf 135805726941351)) (lf 3539321)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 1103500666028621846) (lf 15235342531) (lf 15235342531)) (node (lf 1859795) (lf 792710507210866700) (lf 1859795) (lf 1859795)) (lf 819749699509993516))) (node (node (node (lf 1597603) (lf 126452897759334) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1035947773545726010) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 134702523826218) (lf 15101190345) (lf 15101190345)) (node (lf 3277083) (lf 828759099465662500) (lf 3277083) (lf 3277083))) (node (node (lf 1302673) (lf 1117015863360159772) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1117019166458445926) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 138004682096744) (lf 14832853205) (lf 14832853205)) (node (lf 3260743) (lf 882809987549134910) (lf 3260743) (lf 3260743))) (node (node (lf 12416376981) (lf 15302606948) (lf 12416376981) (lf 12416376981)) (node (lf 4362592311) (lf 1130514566540247052) (lf 4362592311) (lf 4362592311)) (node (lf 1621361843598295112) (lf 6051198665889813790732) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 10470088732)) (node (node (lf 10805813393) (lf 1117002666804314164) (lf 10805813393) (lf 10805813393)) (node (lf 125907571875973) (lf 134703328296986) (lf 125907571875973) (lf 125907571875973)) (node (lf 2039929) (lf 909808493555564564) (lf 2039929) (lf 2039929)) (lf 116553870114827))) (node (node (node (lf 10000375941) (lf 10469851164) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 123159933616192) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 1103489672657010736) (lf 14698569875) (lf 14698569875)) (node (lf 3260711) (lf 1071957877524906022) (lf 3260711) (lf 3260711))) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1103472077786349576) (lf 101717107957911) (lf 101717107957911)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 909835983359918150) (lf 3318163) (lf 3318163))) (node (node (lf 14564139169) (lf 954857684640104492) (lf 14564139169) (lf 14564139169)) (node (lf 1581121) (lf 1103478675661520916) (lf 1581121) (lf 1581121)) (node (lf 892973) (lf 738667307118837772) (lf 892973) (lf 892973)) (lf 1116978478823964700)) (node (node (lf 15235063971) (lf 7379535399074901999670) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 1130500274231050272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007261) (lf 720658405899059222) (lf 2007261) (lf 2007261)) (lf 100064887128118))) (node (node (node (lf 1122313) (lf 7084369465202851627036) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1117012567778066504) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 138003206307928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244337) (lf 101166479114282) (lf 3244337) (lf 3244337))) (node (node (lf 1812111379) (lf 15033876534) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1130512367248523272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307497435301) (lf 828753600028393480) (lf 130307497435301) (lf 130307497435301)) (lf 3457387)) (node (node (lf 15944730714125) (lf 864785693569187884) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118368) (lf 1103472078725873686) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 811091) (lf 7453205258689818394636) (lf 811091) (lf 811091)) (lf 14227767307)) (node (node (lf 1026915284114751620) (lf 7822320307239519846454) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1103475378200330276) (lf 119310502125765) (lf 119310502125765)) (node (lf 3318163) (lf 765699900402040858) (lf 3318163) (lf 3318163)) (lf 1035933476740448320)))) (node (node (node (node (lf 1204357) (lf 14630871146) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 8412580091001303466042) (lf 58827831861283) (lf 58827831861283)) (node (lf 5033730061) (lf 1130511269750145062) (lf 5033730061) (lf 5033730061)) (node (lf 3293455) (lf 7305658338692754096160) (lf 3293455) (lf 3293455))) (node (node (lf 80999653353768227677749252) (lf 981901277468983324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460911) (lf 126458871365734) (lf 12953460911) (lf 12953460911)) (node (lf 16711885013) (lf 138001997692998) (lf 16711885013) (lf 16711885013)) (node (lf 3277119) (lf 107764488405060) (lf 3277119) (lf 3277119))) (node (node (lf 14295474325) (lf 14631370824) (lf 14295474325) (lf 14295474325)) (node (lf 1126003273486450858) (lf 1130494775330652172) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1108016365720846502) (lf 7969876220142187741192) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391869)) (node (node (lf 1318945) (lf 900822184887795764) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 134700912082970) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 101164465848332) (lf 2007157) (lf 2007157)) (lf 123156846174252))) (node (node (node (lf 1409359877) (lf 136348770959466) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1026922976736215098) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141137) (lf 1103490771766001706) (lf 15101141137) (lf 15101141137)) (node (lf 3473693) (lf 882806693040783396) (lf 3473693) (lf 3473693))) (node (node (lf 1433739) (lf 1035913683316555804) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703188) (lf 138000521404464) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832803997) (lf 5903588682303826657288) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 7969903271426765963326) (lf 3195211) (lf 3195211))) (node (node (lf 14563942551) (lf 15302656100) (lf 14563942551) (lf 14563942551)) (node (lf 106115691405487) (lf 1103512759985618956) (lf 106115691405487) (lf 106115691405487)) (node (lf 58830516477995) (lf 828743704692031500) (lf 58830516477995) (lf 58830516477995)) (lf 85765396856843)) (node (node (lf 123705863938193) (lf 116555346772020) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026930679425286276) (lf 138002265882650) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905708437720) (lf 7010483405318030360596) (lf 136905708437720) (lf 136905708437720)) (lf 15033524276))) (node (node (node (lf 13221666949) (lf 7379472334386467536924) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 1035951072483262528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1103500667773452336) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195179) (lf 7969849215037097885734) (lf 3195179) (lf 3195179))) (node (node (lf 9731940489) (lf 14227767348) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 1130494775062216712) (lf 135802102669479) (lf 135802102669479)) (node (lf 59930430972003) (lf 7231799291609604079624) (lf 59930430972003) (lf 59930430972003)) (node (lf 3457381) (lf 1071965570348154950) (lf 3457381) (lf 3457381))) (node (node (lf 972878685320429716) (lf 94565113954348) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223028256) (lf 1103486372243030036) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 101164465209356) (lf 1957999) (lf 1957999)) (lf 1105972)) (node (node (lf 12013887651) (lf 8412553067204515938358) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1130507970812559392) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810621) (lf 7010510428015306260502) (lf 1810621) (lf 1810621)) (lf 119859250815034))) (node (node (node (lf 1188989884648439812) (lf 819740901202378780) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879702695) (lf 1026930673317609544) (lf 11879702695) (lf 11879702695)) (node (lf 729159) (lf 138004682702958) (lf 729159) (lf 729159)) (node (lf 3391797) (lf 909820590197129258) (lf 3391797) (lf 3391797))) (node (node (lf 5570256915) (lf 105565599039546) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 1130522262853320712) (lf 16711622839) (lf 16711622839)) (node (lf 9003074083391570215076) (lf 8781397851398063046664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342703)) (node (node (lf 1279039888305586188) (lf 8486457131592242069548) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 1103475377260806166) (lf 1597507) (lf 1597507)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669)) (lf 1835019)) (node (node (lf 1368103) (lf 954863183674900534) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 138001058660388) (lf 119310502125705) (lf 119310502125705)) (node (lf 3383707) (lf 891800691847462938) (lf 3383707) (lf 3383707)) (lf 119860190339144))))) (node (node (node (node (node (lf 286725) (lf 123159530528852) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 119858982109238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 1103492970386636836) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 3293449) (lf 101166210138138) (lf 3293449) (lf 3293449))) (node (node (lf 106507) (lf 837755299711893532) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 119860995375188) (lf 16040452267) (lf 16040452267)) (node (lf 581655) (lf 1103500668712976446) (lf 581655) (lf 581655)) (node (lf 3359031) (lf 7969885249331675054128) (lf 3359031) (lf 3359031))) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 666609718516678668) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 7010555456314998652936) (lf 57731273252903) (lf 57731273252903)) (lf 3506547)) (node (node (lf 121506572181645) (lf 1035947772606201900) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644392003) (lf 138001058545686) (lf 6644392003) (lf 6644392003)) (node (lf 2056439) (lf 828755799320117260) (lf 2056439) (lf 2056439)) (lf 15435874315))) (node (node (node (lf 1335431) (lf 15033524330) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 8412616119798322495546) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182526178525196) (lf 1103500667102363686) (lf 182526178525196) (lf 182526178525196)) (node (lf 3211543) (lf 7305793446681575456800) (lf 3211543) (lf 3211543))) (node (node (lf 774698310208405636) (lf 123159933321244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 126458467795046) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1117015867454554312) (lf 1103512764146368586) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3506497) (lf 972888582535184458) (lf 3506497) (lf 3506497))) (node (node (lf 10671546515) (lf 136352864600136) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 138001058463756) (lf 12953559213) (lf 12953559213)) (node (lf 66527500755045) (lf 8781541966586139164680) (lf 66527500755045) (lf 66527500755045)) (lf 3539325)) (node (node (lf 158333969637392) (lf 119859652853812) (lf 158333969637392) (lf 158333969637392)) (node (lf 6778691653) (lf 137999849668634) (lf 6778691653) (lf 6778691653)) (node (lf 2040053) (lf 7969669061156398088212) (lf 2040053) (lf 2040053)) (lf 94567328989228))) (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 8412616123096857378880) (lf 97318390292621) (lf 97318390292621)) (node (lf 696403) (lf 134701583761450) (lf 696403) (lf 696403)) (node (lf 3244321) (lf 828759099599880230) (lf 3244321) (lf 3244321))) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 1103463281693196296) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709823844512) (lf 7231790284410349322248) (lf 123709823844512) (lf 123709823844512)) (node (lf 3457357) (lf 891820485338775620) (lf 3457357) (lf 3457357))) (node (node (lf 12416458901) (lf 15301689444) (lf 12416458901) (lf 12416458901)) (node (lf 105015911309471) (lf 1130491477332590612) (lf 105015911309471) (lf 105015911309471)) (node (lf 13355938164155175485482) (lf 7969660049559096819724) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 123155771523083)) (node (node (lf 1335331) (lf 125359358771252) (lf 1335331) (lf 1335331)) (node (lf 6912811079) (lf 1103472079396962336) (lf 6912811079) (lf 6912811079)) (node (lf 2056411) (lf 828753600833699860) (lf 2056411) (lf 2056411)) (lf 136348770959412))) (node (node (node (lf 188423) (lf 774704904928591900) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1008922878185996360) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 138001461477438) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375405) (lf 8781559997477323096102) (lf 3375405) (lf 3375405))) (node (node (lf 11879456905) (lf 868404) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 138001058430984) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930430971973) (lf 8781325793804024987656) (lf 59930430971973) (lf 59930430971973)) (lf 3539303)) (node (node (lf 10404224881745549475850) (lf 9150404810258172526636) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 106115691389105) (lf 134700107366420) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911055) (lf 972854491231764492) (lf 16040911055) (lf 16040911055)) (lf 12483387450)) (node (node (lf 55528894341157) (lf 7822284278442500816950) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 1130514567882424352) (lf 57729259986953) (lf 57729259986953)) (node (lf 3187075) (lf 7969849206241004863510) (lf 3187075) (lf 3187075)) (lf 102263910383674)))) (node (node (node (node (lf 548875) (lf 15034171403) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 123157516992566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439491) (lf 1130534359360454692) (lf 120410416439491) (lf 120410416439491)) (node (lf 3244301) (lf 118759604551706) (lf 3244301) (lf 3244301))) (node (node (lf 1155211) (lf 864776897476165660) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 1117015867118256212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901705) (lf 1103490773510832196) (lf 8120901705) (lf 8120901705)) (node (lf 3522871) (lf 891817192172601406) (lf 3522871) (lf 3522871))) (node (node (lf 46731190509573) (lf 116561118134336) (lf 46731190509573) (lf 46731190509573)) (node (lf 1414164371814563866) (lf 134699569856524) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407143526567) (lf 972878683709308936) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 990895282853224588) (lf 1117015864433901612) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 15235326147) (lf 1103490770423824406) (lf 15235326147) (lf 15235326147)) (node (lf 2056419) (lf 765688909446594572) (lf 2056419) (lf 2056419)) (lf 16643981323))) (node (node (node (lf 1597579) (lf 125351439925259) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 9150539925943575281722) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893198023) (lf 1103512761730449446) (lf 13893198023) (lf 13893198023)) (node (lf 3162395) (lf 828755800930730020) (lf 3162395) (lf 3162395))) (node (node (lf 1215997189231296518) (lf 1117012564825276444) (lf 1215997189231296518) (lf 1215997189231296518)) (node (lf 3959873587) (lf 125359358820452) (lf 3959873587) (lf 3959873587)) (node (lf 137453719216330) (lf 1103512765085892696) (lf 137453719216330) (lf 137453719216330)) (node (lf 3162439) (lf 130854232637544) (lf 3162439) (lf 3162439))) (node (node (lf 819742003734659206) (lf 14227947604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1103490769752735756) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004680) (lf 5534689831825006821388) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3441023)) (node (node (lf 12953329823) (lf 123158724673588) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182403) (lf 16443179034) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712130743) (lf 855765297221812244) (lf 16712130743) (lf 16712130743)) (lf 102263909990452))) (node (node (node (lf 10000343173) (lf 15033663516) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 1008922877649125440) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 134702523875376) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (node (lf 1396149973036613654) (lf 137997836304392) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 7181492323) (lf 675614712641273864) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 8781623064364780814404) (lf 3473749) (lf 3473749))) (node (node (lf 14564139157) (lf 16643981418) (lf 14564139157) (lf 14564139157)) (node (lf 864796144299262110) (lf 1130494775867523092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7315742765) (lf 6272568601973985820684) (lf 7315742765) (lf 7315742765)) (lf 1035913685531148316)) (node (node (lf 11208532131) (lf 1117018059967332404) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1103475377931894816) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056413) (lf 7969885233938512265236) (lf 2056413) (lf 2056413)) (lf 123157517262902))) (node (node (node (lf 1237127) (lf 85769020932124) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 9150539933640156676168) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 134703731900490) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522861) (lf 792726999885283370) (lf 3522861) (lf 3522861))) (node (node (lf 1450129) (lf 109963377180726) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925158) (lf 1130511267736879112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280644) (lf 6125057697579801018376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359083)) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 137998775828502) (lf 106115557171361) (lf 106115557171361)) (node (lf 1958065) (lf 7010483400919983849484) (lf 1958065) (lf 1958065)) (lf 13422362635)) (node (node (lf 125905692565637) (lf 8486367065097252634678) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1130534359092019232) (lf 57730333745161) (lf 57730333745161)) (node (lf 3260675) (lf 972859989864153110) (lf 3260675) (lf 3260675)) (lf 954868683447631936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126458468032614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7822284280641524072506) (lf 1400875) (lf 1400875)) (node (lf 119860392116362) (lf 134702523793446) (lf 119860392116362) (lf 119860392116362)) (node (lf 3211535) (lf 6272631663363885400096) (lf 3211535) (lf 3211535))) (node (node (lf 24740957921293) (lf 8486403079600620503068) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369129474381430800) (lf 9150621005030519259220) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101272277) (lf 1130534361507938372) (lf 15101272277) (lf 15101272277)) (node (lf 3506491) (lf 1071961177267748926) (lf 3506491) (lf 3506491))) (node (node (lf 14295408787) (lf 126456722931776) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029098) (lf 1103472078054785036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407143297191) (lf 855758702970912776) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 12819112095) (lf 1116987273641803820) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 134700241584150) (lf 14161633475) (lf 14161633475)) (node (lf 1859763) (lf 855785093665898508) (lf 1859763) (lf 1859763)) (lf 837764098019508268))) (node (node (node (lf 7158066364012550996100) (lf 126453166194790) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 119859250544698) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695945) (lf 138001058709546) (lf 1695945) (lf 1695945)) (node (lf 3293467) (lf 7969786163542802956324) (lf 3293467) (lf 3293467))) (node (node (lf 1433745) (lf 8486529180390187106332) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 136354475212906) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 5460866824533992112136) (lf 14832853149) (lf 14832853149)) (node (lf 3293511) (lf 7969885257028256448574) (lf 3293511) (lf 3293511))) (node (node (lf 14563860629) (lf 15436824678) (lf 14563860629) (lf 14563860629)) (node (lf 4228341815) (lf 1103500665357533196) (lf 4228341815) (lf 4228341815)) (node (lf 61030211084331) (lf 6124985642184786214924) (lf 61030211084331) (lf 61030211084331)) (lf 10469212171)) (node (node (lf 12953329821) (lf 119860995194932) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182341) (lf 138001863180314) (lf 125908377182341) (lf 125908377182341)) (node (lf 1693419988130267224) (lf 972858889278275604) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 14630158347))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 119859653197888) (lf 130303739076749) (lf 130303739076749)) (node (lf 981901281160872082) (lf 1103490772168654896) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309863) (lf 7231979452087373643814) (lf 3309863) (lf 3309863))) (node (node (lf 2214731785) (lf 12214255668) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 1130493675550572552) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504007363) (lf 6272568599774962565128) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 8781560015069509140550) (lf 3514795) (lf 3514795))) (node (node (lf 14564139145) (lf 119858310578220) (lf 14564139145) (lf 14564139145)) (node (lf 35738356162593) (lf 1130500273425743892) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941733) (lf 747674506507796492) (lf 1941733) (lf 1941733)) (lf 11543085067)) (node (node (lf 11476983971) (lf 7822257256844736544822) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 134702523744288) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007229) (lf 7305631311597431685142) (lf 2007229) (lf 2007229)) (lf 1116992772475125814))) (node (node (node (lf 1188959098322862084) (lf 7379517370382741323804) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468967) (lf 1026943873765376072) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 16443179112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260721) (lf 7969849217236121141290) (lf 3260721) (lf 3260721))) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1103492968507588616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1099008066820260036) (lf 7010510420318724866056) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506539)) (node (node (lf 18143888187405) (lf 8412616112101741101100) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305052832) (lf 1130493676490096662) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059)) (lf 14228217940)) (node (node (lf 125355399856260) (lf 1008916279908171830) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1130496975964553252) (lf 110514274869385) (lf 110514274869385)) (node (lf 3449251) (lf 101165807435802) (lf 3449251) (lf 3449251)) (lf 105560230330379)))) (node (node (node (node (lf 1335429) (lf 136354072559627) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 8486367067296275890234) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315480589) (lf 1103490771497566246) (lf 7315480589) (lf 7315480589)) (node (lf 3326223) (lf 7305703374689027883040) (lf 3326223) (lf 3326223))) (node (node (lf 95118293082253) (lf 8412670146501176623132) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 15034171498) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930377) (lf 1103512763877933126) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935))) (node (node (lf 14295408773) (lf 15034024008) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 1103475376589717516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1071983720075411622) (lf 882780300735184904) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3416479)) (node (node (lf 35736342732817) (lf 119859250151476) (lf 35736342732817) (lf 35736342732817)) (node (lf 4899512387) (lf 137999446966298) (lf 4899512387) (lf 4899512387)) (node (lf 991349) (lf 8781541968785162420236) (lf 991349) (lf 991349)) (lf 1026915282369413164))) (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 9150611983537613340730) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646737) (lf 1130512369530224682) (lf 1646737) (lf 1646737)) (node (lf 3490077) (lf 972878685588357156) (lf 3490077) (lf 3490077))) (node (node (lf 1695883) (lf 1116978477548781596) (lf 1695883) (lf 1695883)) (node (lf 11363716796102272647188) (lf 138001460928574) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008927827197329564) (lf 7010393326728413020168) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260747) (lf 972881980096708670) (lf 3260747) (lf 3260747))) (node (node (lf 12416376969) (lf 15436873830) (lf 12416376969) (lf 12416376969)) (node (lf 106115691405471) (lf 1130534357749841932) (lf 106115691405471) (lf 106115691405471)) (node (lf 13355938164705535475786) (lf 7010429357724455305228) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 837755296490422283)) (node (node (lf 123708011454621) (lf 1117009263874179124) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 134704670638106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905708437688) (lf 7231844334202947633172) (lf 136905708437688) (lf 136905708437688)) (lf 125351036878859))) (node (node (node (lf 13221798021) (lf 7822194192156302082076) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 123158188081216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623812) (lf 1130522265537675312) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244331) (lf 855775195645329446) (lf 3244331) (lf 3244331))) (node (node (lf 10805715085) (lf 1785908) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 1103475376321282056) (lf 135802102669463) (lf 135802102669463)) (node (lf 57731139264581) (lf 7305586267904576503816) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506533) (lf 972888577166475338) (lf 3506533) (lf 3506533))) (node (node (lf 972878684649324680) (lf 1116987273641361452) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926222913568) (lf 1130507970007253012) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960551) (lf 855760899175301132) (lf 7449960551) (lf 7449960551)) (lf 425995)) (node (node (lf 15235113123) (lf 8486340043499488362550) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1103489671583268896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126034063100707004) (lf 7305658333195195957270) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 123157785698362))) (node (node (node (lf 1188989885118226438) (lf 9150404801462079504412) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 729111) (lf 1103489673596534846) (lf 729111) (lf 729111)) (node (lf 3424565) (lf 972870984980430890) (lf 3424565) (lf 3424565))) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 134699302060040) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820014244) (lf 6494019600652427411464) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3482023)) (node (node (lf 88521223348365) (lf 954857686116761644) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1130496975025029142) (lf 4765294659) (lf 4765294659)) (node (lf 2056437) (lf 738667311682322444) (lf 2056437) (lf 2056437)) (lf 1835147)) (node (node (lf 10846928735012479320070) (lf 9150539923744552026166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564270277) (lf 1103486373316771876) (lf 14564270277) (lf 14564270277)) (node (lf 3178761) (lf 909815090625380378) (lf 3178761) (lf 3178761)) (lf 123158724673547))))))
set_option maxRecDepth 524288 in
private def p30802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c7d9808f069a07841448f9904b63e860eb822e9f33078463e8f918b920d9c7c4c2d7069507866188f9118c607847cd8fb3048e3134137808b00d2172405786190bda194c7be82c31f1107866188f9b1f663e446318247189a09bc1a6858f0b2607847d68bef181e07240478fb90b92035c582804d1f4206645cd8bc501ee3e647c4cf8906953e6603482c31f3117c62f8862b02493e86036827f0b92164c2c8858f0b0e0d4c1a780cd06ce10a42158efd05e60e6c0948f149f230d346078c3103923e6c11885d10b9a0a4412d8285178a02245b680db17de3e7c63e4b6d84d201a42e480af1ef618641aa85ed0696194c16181fe869b3ecc7cd82310b92092c1278c4d18c6022c1338b6d0332065c5cd8bef00ce036c05786190bda194c1a68c311ef63df41aa82c306952db67d98b6d02de015c7dc8f8d811e02927c2cf910c9d0d360388289039e0d341064b6d9f663e341618fbd160a01947cd824f18c6092c626826716da179c312864f1efa30c41738b9b1f0a04925b6cf8d1f663e6c1278c631f7a2c1406c80651f422fbc1258c4d04ce08c42e485930b0e17fc33880771f920a4c01e835516da0d3c0a3828905e53e367d08bef0b923e341a54fc980ca04c403b803d16d93ef67d08bef02a231f27d0cfb31f36093c63180db1f7a0a2461880691f920b0c63e82d917363e147d04fc99f7a0a2461880691f663e6c1278c6301b6092c6268267011617241a583551f513f1e2f38615015d3f161498f1f03fd3f0e38b864e9f7b06747d98f9b049e17442e48353069e0be41bd4fb3967e3e6c7dd8fad17de034c13f80871f7a31347d98fc3018206645cd8bc502e603dc0338fa3015e09bc618820d05863e860928fa10c493f0e7cd8fbb04fe17247e14fb39f363eec13f85c91f663f0e7c4834e9f672cfc7cd8fbb1f5a2fbc5e281731f7a31342e885cd04c2073c618826f00d2034c0438199173603dc7d94fc18e3218c27decb3f1f363eec7d68bef01a609fc04382310b9209146078045178a05cc04e860b0bce18bc7de834f03322e6c7dfc0f702d13ef67cd8f891f7717442e685c904be098c04882851f693ee67cd85d10b9a172405880b5016e0d3c14f80e304be3ede1318fb583a208ba357c7170d5d3ece0b48fb1815e18c47d7c7190c2d3eb60cb85c904fe3eae1b5834e9f373e6c63e4fa9834202bc7bb86429eeb3dd40b9808f167d3e761a9827f06f53dc62c9858700de01c41798f709f3717247ce8f9f1f36318c1b3834f1f4f02d41534f9f8b92065c1b4834e9f373e1c6268f6f0466303c11a8b3f00ae023c1338bef1f3e2c147d3816f01463db416182d905ae2f145cd8c3101ee07347cd4fa780ca036c133808b1f4b02bc7d1c6151f43179c32181a29f3f015c04785d10b9e0374051814b03193e767b78f87189a172405b80bd04ca09fc6318233046a303c59f8057014605bc7ce834b06aa0da45f780db034219242f88677052d3e767c38c4d051230c40e6826505860b645cd8bc501ee3e6e0348f99824a07fc7cbc62b0df219527cac12500ee3e4e3128f918e2e17fa7c7c7190c413e361b48c7c9f171cac3804f8986ce31f27c3c5c903f702440fd4f8581ee2f127c1c5f50cad1bc638f86f09f03195c05785f50c3907ee142822a83e707cc00f81fa9eff172416c836906953df60e681fe9ef70a4c7bcc0af0ce23dde38b86149eeb05bc0b8817316da2cfc7b9c05501453dc62e480c101860d4a7b7c5c711953db62e48f6b816a02dc1a94f69839e08327b3c37b069d3d96039838907a93d8e0108f61806a07c2394c0531df917f62f187290bfa1c6e38d85ca869b0b5c63e434b869a031c1a5468f8b920a342b580c9069d17ee2fd868e9e8f3d1c3484f5f83b2076c2cd4f5d8b4e0bfc2df45bd8b4e12642de45f98bf21c4a7adc5ab0bbd3d067a086909eb31c3433ec71f0cf93d5e2d78f558b4e0bf42df4f538b4e0bf42e04f518b5e169c17d85c09e9f075401b4f4d86ba0b2c350c6a10d0f1cac3434f4b894a3cfa33fc11d031917de33f835d0bee1a927a4c7291e8f1cac33d4f45857a3c462e58f110cfd1c16382857a9e8718ec366c7110d993d06395870a9e7f169c2de4f3d8b920c6418d82b704513cee388867e9e730a9414e80cc9e6f077c14382289e6b0ca42ef4f33850a089a798c28304513cbe19a82c89e5b168c245844708bd3cae00e803307753ca60e981d11e393c9e18c8f1d0122074414282289e4b074412482269e47024c217839108310006003800104d20804790c2951e3f193c38b8670863b1724191831c9e3b172418e4f1b864e177a78cc07307a13c5e37c862a9e2b02fc06280369e27172c36d8f118e221c820eac1d303aa166a787c073085e0f42786c0730b7a16b41ec4f0b8206115a2e1c5ad0b853c2601981208b8b169c2e24f07818e0712782c06d01ce020a781c4c30bbd1046049838b08213c062158eff80e60fcc1c483d29dfb01b4074840101053bee036842b07f60f4a208c42908213be621583fb07a13bde2e5835b0e3a1c7c3514ef58656177a779c72b0e353bc62e5866b0dfe1c8a21ec5171dc910d621a843d01993bbe2dc8eed8bc61c2c775c72b0e513ba62ca858b0a42146c145820c889f113c22880368b77167c2dd4ee7855e0cc41854ee583ae0a0c10a4ee3891e27da2dbc59f0b6d) (ReplayFast.packedGroup 6 0x17a27dac6d50cc52fe62e48bf9186602447da506985b240a2833d0671789414e0e89052a0cf0c1c62650658832316a831c1d104bd1ae634f86b8a0c3023c2e482470455417e02b824b20bb07440f8505b8c2e02ba82ccc33060e314a7c4c5c91f11415e0489034a0ab40dc1af4b2782de05cc81d8b26a0a71724048824504594146145857283433fcc0d04fcd839e3f32827c06501a2027403c8fa90c1d413607b8124a0970c1c10f502d80e240b2824c08b043d16e62cf85b89f93159c7e4504786660d6a822c27b045d40d62e49034a087163c2bf85cd09f11a4e38f86929faf019406b81a1024a3f5c32346618df21982820c489098d40fe039842b07120f42309c6630daa184a81ec0e1049e0a9a81dc08f01c2093c7f450399f5a2eb281bc70f0d4940d60eb8283045d40ce33180170daa17ca818c27d041940be2dc902b8b961c3438f871c9eef02bc7bb8078940f40ac19b8a068bf317e4368502d84fa3da2815c5c70b9228da814c5c906ce0d2a503c5c7140d409e2ae851ca04b15742b9470f8e221c3a811c61d015d40862e389388d971c7c365501f8b4a0ab415e501d8832321280dc22f187140661b38bb0a02f3df419a8296a02b0ab415d501387da010403d46218c421c643005011975614ec5de500f885a0332806c26704d2304a805c487187d40260338ae1189230fc1f3807e9ee717240cc82d906a52d1e05a80bb1ee52d0e5a38b43161605c45884b4382ee05cc5a14b47968e2e7c0ba8b14984b14947918c24a00f049407b80f31685310e11080af1f5e197232dc7170cb517b62e38c431e4630fa2f3c06904da02bc30c85ed0ca618542f38671200d2db604882850b9208ac1178231038e2db2803c5c9200e3df2802c1cd0a12081a801c7090ca53fce3238fa98e12180a7bfc0691fe5190e1a6826d10c2172480190050c860b647bf8ba706962f341aa813f026a2b745a7806502e23ea2321c861200a400c321500581122e9a801c0db200a2f32321c86116f6400c033834d04da172405786150c32179c2f686430c5240245e6836906960b0c0925009a006019c2e4812505860d2c1aa81a6a00f0b0c1a58355052d401606c815115b9400e07b8ba68d231cac3484c9d8a0a142464e500181920d4a7ffc5c71ffb024c20a4ffb81b603645694ff98b4a0aec7ac85b89fef023c05346738cba19cc14a4ff58b9a15ca7f9c03d00ed3fc62e485930b0e065c7cf82f306a5183638c860c9ef33de414a4fef85863df27f6c5c7174e2ef42848f2317753bce2bd85cb1de61c027c5c57b1f161b627f5c0e31fd3015c05145eb8462023403485c90c2e18642f585ed0c62194c1028201058600447b6835302d202f40b7809b01522c82328c6511fcf1c6432e4fcf9f9e194a7f2c1bf06f53f8e0348fba984b309457c8fbb01b23c827f0c5d10b9e04e4099818c9fbf17442e7804d009e06427dcc4291f7117d632786570bce17d42ff86b705253f7630c80ae9fb702bc30a86190bce17b42ff86b305270a4c03d4fd98e121aca7e8c6570daa1ada7e5c1c7045d3eee0e682009f73023c7d9c5c708293d9e2e885c90b26161c179837b06952fde62d8f2318b12d2e29d83830819002e045823501aa002a430cb4b1f763e1c1a68861186e0d345a588610ba217240458bf71ece0dec1a582c305ce3f427b3cbf7069a2d2c43082890b92065c1a7835305ce3d9c5934f9980ee00140924f67970e019c06a823506aa09cc0458f7a8ce71c643394bf7869a2d2c4308c509633024c21480cc90c33eec7c3828900e217442e785c90b8e0b5c7cf8353041a02ec0648035039e063c20c8f6716322f545d68b2317f230cc0b9823910c12c667d08bf71f323ecc119823516313e661368be7166a2ef406d81731f492fde2e885cf031e171c5908bf717562f4411e817310c13d9e0cc80bb1f0e3ee45bf4b4b851201c45a581cf1f960a241a685d10b923d9c0cc819706f60d2c1618f988be317c40574fd78e1218a27ccc08f1f323e846288fd184da2e1c5ec8bb100ce03dc06d81251fa218a47e7c7090c3117c62f8861a9ecf0a247b38b4b039e023c03880cd041e3f262c785870856146a33cc5f50cf10a4e00483c8801709b42e382931ef619c4005806700d6179c5bf8b910cb63c8c110853b17253e86044808b17552d2e144808f1f320d342e885cd0b92096c5a5834f06a60d5416b82e71ece3e8461b8b8718a22ec41398089011e019c7bd80d91fae2b9a7d0cc5117fa08cc61b4b778e2e18925a5cfa10ba21734144808f1f32096c1a680b50332065c7e4808b04e63f3c5fc8b7717462f2406d8fa5011e05bc0b880a300aa2d2a7e7c34d0512023c7cc8fa11f9209cc0458197033202d42e885cd04b63f3c5ea8b831faa2b8c7ebc04d014d3e960338fa49fab019c01f80d71fa701dc0578f779eee17fa7e7c34d0512023c7cc8fa11f92065c0cc80c90ba2173412d807104663f2c7e7808f0b8e036c7d9841517cd3f3e139808b1f9e19c42f386151fa32e1c03380ae9f9f09cc14a4fcd851201c47e5c2d704193f261448071041a0b5c61b4fbd8df218d27d9c5c71f653ee601a85c70192066420c8b8316ee2e4c1198fb38a7626227d0c5d10b9a0a240478f9904b63e827b3c5d10b9202d406f8f669f43007c7cdc08f01c6029a7ccc5c91f410d362e885cd0b92)) (q (ReplayFast.packedGroup 6 0x19404480af0c2a1c5c2ff8fe91f2a41b45e44f959f46019404480af1fd2185438b860b001606642f08089018e02ec2e48c39045641841188f9516553fc62f08c1a9fd33e8c0328089015e185c38c86bd0cba002c0cc80c90176171c20a80890b8e17242f08c1b20362afc64286258a7628dc110840d061218927c0c5c70b923e045ee4fa3801606540cc80c70b8e172406b80d901a22e7c5ee8bef17aa2c548308fb917a23e065f38f67860e187629d8a368017002c06380bb00ca17245b78b7b0112029430e8b7f045e00d47b38b9b04ee3e0432b80d901a241c45c14f8181920304280850907b22e427b3c00b16de03240638b7b014a0224032856b0a023f2c32b82691f45195e7c082008c3b002c5bd80a516de022406480c700ca09bc7b38b9b0ad6140410086570daa18740578fcb81b23e8e2b78b829ecf002c5bd826f014a2dbc0448abb018e01942e385c91f662e4c29d8a370bc20c245c58ff116e6035c05786170e32197435e8221081a18962aa8385070e3bca091c33503fd029606380bb0b92071c0e6822f16fd002e2c9858702461894052800b065e0bdc19781230336179e16385e697fb178462645e78b8e190c0d98a008073171c2e489d88017179c5d9803917ba189409180a517fa319c0058f669f3314ec61c4f678b8e244278fc27700ca036483a400b9766022480d80b5018e02ec03285c903560dc483780d904d230746468f7b046208ac61c800b04662cac7f48c00983b09a406480c70ad614041008f1f052d179e0638123007202943128ff1173e30742f3826904de2f545e88b2785423e1a2f3cb9f0112032406380bb00ca17245ec836717aa03642f38bef0ad6140414b86750e12194c1008fbb1f9517ce1178bd08bcf2f545b685e717a1029601c8123018e2c9c0528bb31fe22e7a052c12300722c9c1aa8625183a2ff4052826904ee4244837435987a60b161ed807a814b2ff4162901b01ee01941ac82010cae1b542f980a5190917ce2e3908286b3032406385010ad632342828c8a814b2afc04480650c3a17cc31b80af02d203640b780a506b2005c3518385070e30a638f87030af52ff680d806518522ff40ff4c2984d209dc8488c52983b189401c8123018e17247f8834b05863074134827720f22f5260ec06520f62ff632b86d50c5a4132593c6250246164c2c3832f05ee2c9a5a7c33311d52c9e16390768c4b00e409180c70b26161c5e68ff105ee306c31289e9866a41da312c039179a031c0918ff11836164c2c382f7174e022405d80650b921894609822b0462190c1508c1501b24232321c5c70b9227a419b8a188c4b00e45e680c702463fc460d8ba70b8e17241838a19018e048c01c8bcd1fe2306c13881ab0c4a30541b88c188c4b2e9c04480b50176019406c8f7b046208d41198b1d1fd22fca01cd0951f322c9c01c8625058640a460c40399f32425459380d7033a048c06480c700ca163c2c38c151ece190c2b58c2d0a422e8c03f807721160f6c1f78039007a30746148b4f17f30e2423583ba964f2c9c5fe81a70c8e192438486f90c06194c33b80d70192031c060806500fe0f6c7d18bf904de3eec243850107ae31627d1c0d704d20a5a0d3c0d7034d2ff606b906d1747180c3848647034d2c9e5d182c301ae0324060806520522ec404480f7164e2ff401f81c920da17fc38b85e5002e0df4243847f18da31d41fc83d0964f2ec404480d700ca414c5938c371f46427a836c06520d942961508376a1470c1c19c50a19f5219d284ac5c906aa1894161834b1f31029605a80bb007200ec0528b2aa037031c05d85c9038e073480d4f99833a048c0cd462b82e205cc5af8b2b00aa0292312c0d700ca42545d18ba701124134312862b0e2e1be42ff861b015e3e6484ccbf320db00fc03b4f9981ae02d405d806500ee00e401d8b1d2076028c60a824b20193e5601d90a09747035c852906d175a3e645d19053175609bc7ca4f9981ae0324063806503923e547cc82770daa2f1432b90a2a0db429484c80d700ca413431287170bfe41b4591803b00ed429606b82691f2941b6032904d0c561be432a86250e2e17fc06b80c9018e41b47ca807704ee001c01f909b2147080c280856aa14305cc04e509b989a414c607506d80ca413431586f901ae41b284cc06521324134312862b0e2e1be42ff86552135427e13780aea13b15ac6315095833a17442e7818f212a426404485d10b9e06740c780652132413431487090c6603dc0b78168a137035c06480c700ca3e5403b826904de09dc003803f17f2080c83085010ad6313284cc0d7018e3e54134826f175a41845d5509780ca01da7d9c0c901763eca84ac16f00ca2e9c04480f7209a18a4384863302d1424e138826718a542462b78c8ca11f145c2b5508d84d63dea845c0652025422613c8c4ca10f0d5c14b50858b8e3214841cf232103121c6414f69818e03047b4507f87c20f2283ec501041d0a4e06480c700ca15ac28b850117222e641f38292a0f7031c05d85c91efa07fc7e5cfcb17a13e560328f990daa195c0ff8011000e3e527ccc0650c0e18b47cc4fcf9f9e081283cc56f17dd41de2e385c9066627625e4cbd120a62f2283ac0af0c2a1c5c3388296a0e70d5411882a6a0e34184586506f98a60b1c5c1506d84de022c835c61b015d3ebe00b80af1f5e) (ReplayFast.packedGroup 6 0x423c7f8401382ca002c82b8fa10192031c0328013032a065c34e80af0c2e1c64318865d0d7a0b1484785c7058a3c8c5a383d1052603dc0b6830706122afc642853b1fd200541c2838717da08821e8cb9b17c63232162cb91187e2f8c641429397162e4c5e68fe88027002c82b80131732031c06481650d3a0d3413982931f2230da009cb9900160a4c0b290571f42019405780131f220d345a9862b0b8e3c8c00590571f42019405786170e321af430a87170bfe0b147f48c70858b0324060806506fa002416283d096a70594636462b8016415c61b40138c2e1c6435e865d0c623e842e3862b02d605a40098b47060e320c6468f231fd23212315c0b5017605bc5a38b530bc218ac5ee4b5397de32347ba8307046205b4008821e968f2ff461c461f8c3e02ba34ec69d04e209cc641908f19191a7682b8c39187e423c7ed461d9fb630020b2c00b20ae3e840328b9902ca2f145d5869d04e602ba19cc53b190905962e3833902ca172451b8b4717320f142c7858703360d342af851b14690ce65a38339170d05960b28b471732002c82b8fa100ca1874057819b16a60d3230ecb4706720a4c00590571f42185c38c863102d203dc30e8b8a980330e41398c8c968f0ce45cc800b20ae3e8403281991872323413980af0c2e1c6435e8b4717472d2c6424b478016415c7d0806506722e646468c3904e602bc06480c7018202ec2e38419181e0e2c6404165867205945a38195170f065c5afc48717152d4e139848716fd2d1e5a381990526002c7c88487170d2d1e0b7833917320a4c00590571f42019461c8c8d17ba09cc0b88173015e2d7c595861720762d1c38c8c01046217a432e8ba28d3b2e6400580c9018e030405d85c71fe21064607838b176d186e5e8817116a50ce6005905717322ff45cc8fb31fe2002c82b8fa100ca3f6c05786170e321974183861b043e08c419c461b9732002c1e280c70182071c2c785870a36083a19ccb991f663fc4183800b20ae3e840328fdb015e186c37c869d078a0a4c05a80c70182163c2c3851b04260a9c16183550671402603280af0c361be434e86190e121acc30b87190cba0f841bf83c90a02083c10981c70586087c83983389fe3002c82b8feda04240445e24fe98a7610327edc2712111303e30c87090d660df401a806507c241f41e44b998ade0a4a30ecf91170d0a4e00580c9018e0a4c30e8c53033221845c1908f090e316230ec00b20ae0a4c6198bad060e032406385c70b922e6462c8f2318b6423c30e8c6297db15547794bcd860e004c0b64b998016415c7d08293186609c403280af0c321c2435980c90176171c63083e717320f241be838320c92e6606480c70a02140c84e42938016415c7d080c9018e2f342b585010a2e303c1358293032a2fb47c4848717312fb600590571f4209ac03280af0c2e1c643188bbb187e2e445f1c30701ee05b2149cc0f04d603240638bcd001615ac28b85010526415c7d08bed17c63e261f38f6980ca3f6a607cbcd00160324063856b0a2e0a4c6078bdd17c606642438b72981f2f3400580c9018e15ac28b8195032e42045c54bcd8016415c43085f305263e840328bcd181e2f145f79067032a2e6c07b80af0c2e1c64318816c981f0194005829310c2415c2f985e1179b415c7d08bdd17662afc6468c39032a2e2c05780f70c2e1c64318865d0d7a421429d840d070a00540b6838704420c2411b8ef29747002c82b8c391f42032405d80650b8e00fc0e5801704420df429d901c852717342b9819d0016415c7d080650526066c2f980af06b2185438b8671210e319c16d8f688be7424c1358c3886b302bc7bc86150e2e19c48438c3904663002149c00b0192031c2b5851720ae3e8403282931f120d541ac826720e90d660058f8906aa066482b807516fe2e8c8044293801606640ce90570ba217241bd834b05860a4c1338c368527002c82b8fa100ca02bc30a86190e2e1c242ff86b30c520a4c8268bb0801701940058199032a303c2f98ba7179a306c04480d7015e185438b867106b2421c60a43598ade0d622f9cc0f0192031c1ac856b0a02002c0ca80bb00ca171c2e485f3173e035c7ca822f006a071c20c8657011a2ef27cacfa11756073432b45f3981e032406383590ad61404005819500ca02247ca85f30cae3e8e06c856f17a917ce06380bb0b92071c0e685f29f2b022460780c9018e0d642b5850100ca035c78fc657000e3f4a607c35900160664607827504d215bc6294c0f86b2002c0cc8c1b04d615bc60a4359801606641ac8bc9979209dc13c8c1a979330c413a8c8c86b33e8c00581950332031c05d80650b920d646188bc517de323404480af0c2a1c5c2ff8bc9189a08bc0e8906d181d2f265e2808900ca02bc30b87190cba18c405a8307039a087c1188f7502d50d667d1800b03320d645e48ff11e3e06642f0901a9e3f019404481990cae14242f085010192031c06080bb0b92320c61c822f006a0f625e4c00b033217845d94359801606640ca835901163fa45d38bb3173e2eb41ab8f1e86b33e8c06480bb00ca171c5e49021174e0d647d08bab202202bc29d8f23083218647f68bbb06fa0e2c3848bb70d6641fa1acc0c9018e030405d80650b9208bc8308035038e2c44043803b015e195c30a85010a121c5c5dd85ff06b12f267d1800b032a))) (q (q (ReplayFast.packedGroup 6 0x185c38c865d0c6218742e385c9060e1f740b6816b002205bc10f8231046a08cc58e8b5780ca02bc30c87090ca6185438b8671202d1a7621680fd00161a747b98c388d3b10b430e80fd011201942c9858704d602bc30a87170ce22e2c14b908713d2303c5e8416582ca03f4849861d011201942e385c9015e185c38c86310cba1a7460d83070fba05b40b5801102de087c118823504662c7658e8feb17e51a7630c87090ca6185438b867100ca3df47dd82c30a0e0a5c4f48c8a82cb0f1430e842d02ca3fc45ab83e71891187607e800b0b8e187434e8c63157a31645c88b9988562e0c6198b938a7624e25c1c28507a12af64308c1518c6171c2c78587078a142429289368d3b187407e8089001601942e4842d051a0f441a9856b18660b0c2808abd0d3a30541378f80957b002c146842d0ad617241a9858f0b0e0f1429082d718a1187607e8ff501fa10b430e905705161a746198b8307ce318230ec0fd085a314c55e8089001601942e385c91eea02bc30b87190c6218745c88f7318664164830461d81fa02241e28165186641645c1816d07ca03d407b861c93b30c1c16389d89723171c5fb4b8b80163dca5c1c08900ca03f484980af0c2e1c6431886150e2e17fc10b905917312d5e0448065015e186438486530c2e1c6431886150e2e19c42ff8c13187201ec002800702da07fc1988296966b402c5bf481997923f6c0f04625819602fc2e4822f0456071c1188fc48c3b2e0c62f813716ad14f6183890081fb189413e905700e20a4400585d10b9e171c2e480fd10323eb41a7835306aa0b0c173853d0d3a0d3430e80ef17160334047881d031e14ec3a28be702e62cd230ec00b17a22dfc07780f7019a3f5c0478173164114f604480650a7a187413980af0c321c24314842b1721206607e862504fa415c038829100161af434e881915822d1a40ccc8d01de2e2c40c80cc9583171c2e48ac08d7b18742f0842b19051876216842b194114f62158c3e81fb03f42b7834d090e03f4312800b04fa17241a982e720ae02240328b7f171609cc5c980af169640ec30b40fd8c4a09f482b8089001601942b7861d015e185c38c86bd0a7a0224032862520ae09f407e856f0c3a02bc038800b0b8e172480e8ac1860e1f7407780cc81fb189413e90570112002c032842d0c3a02bc30b87190d7a03f429ecc39191a2e2c5d140fd8112019405786170e32197431880b90c4a09f403885c70b9240741838a37201205b42f08c97002203f407d8ac10822087c162854f0a7a3bca40cc81919092e468268b909463171c2e48a308c4b31b431285c904fe002c1a785c70ef22f8a777c59f1ddd31b631285c904fe002c1a783671f3210ac6364bd9801609fc2e4834f06ce3eb45ec4f99885a18941a685c904fe002c1a783671832002c312827f0b920d4c161808900ca09dc2848f819f9e02ba55fc26f1ef918967c080ef157e306c044800b00ca171c2e490650ade2f2464680af0c2e1c6432e86bd102e320c0398f23190a2064066827b1872073431248198b8e02447cc881c902f323460d85c70b1e161c2e483c50a12149440b8819154e28d4066827b18720a6c10c8986a0cb3e0460d808900ca10a4215842d190a320c5e48c8d0706142405786190e121acc1e483e719153e062b790650ade2f242f08f80a0cf03bc81a4f818112019405786170e32197431885c70b923e040778307039a1f740b5821f013605bc11880a9167d41962f08c30a0c328dc0b685390a7a03f407d8ef2a0771c6435e5035812209ec0664b99973205b280ec5e11f01406e03280af0c2a1c5c2ff807b000e195a808c2a3019932d6618850719693ffe5958cb118713fc62c7858704ca004a7f4c2e706a510662e3809308313dc67b880cc9fb709b413b8c149f9701c413e80cc989b31346588b3e9f47163c2c38fa29f670a2c847429380ca0a4a7d1c28100253e4604886150e2e17fc03285c9045e074484c4f818c2a1c5c2ff906d21353dd6135827518293dce14383d0996309ec8304415812610a420a4b8b8126171c5c54ca988523ffa5c5c42901de2e2c20c4c8d869a3232638d00b16fe3dcc61b4c5b80820f8403d4c0f85ee04ec1774bcd81ae03645e68be6980303647c44bed81b203445914be39e720d9c7b84bcd9f5a316a1e8c5c9012208bc01385d10b9a1724048822b045e03340e883d09733001403c4b8b805203325c3c2331edd0f460718262867317240488287045e00d42e3843108310a4e280865682cb10b42c78587012240d414380138a4215aa005c01301b203440058bad16223ee42b78ff080172e1c0648fff02ca065c2e385c907a228dc00585e10671002e2e485c707a2031c064800b00260364149869d02ca06545cd847f1962131451843d1970e05940cb8195060e2e2c1e8847f19110f460b2819701920a4c5c3830707a2320a5c3c0c70192002c00980d905261a740b2819716a7415c5a3469da11e15bc62c43d1816a0fe42628442852705940cb81950026034400590570b8e17241498b4716be0c1c51b862b0a760f44162462b890e2e6a1e8c5e11f722cfa162c5e119510a4e0b281950026121c7e541658026036406b800b17aa05947c88bd882cb004c06b80d1162a3ee4005905717a205947c08bee82cb004c06b8fa28027002c06480c70b8e05940098bbb1e46) (ReplayFast.packedGroup 6 0x3dea35ec00b15c60374807469d8a4218ae1fd808281fb004c34e86bd0c56004c07e813b00711af601c800b02a22b82053c25b014d1a762e8801306ee193c149465d8ba20ddc327c5930b0e00e410f8643827e0bda318c5d10b9e173412f818f0c620c1c32185c70b9228644b48357046a2c52321c5c70b922f545918173110918c62e38c3316422f440b9835711150a4e00585c70b922b845718ad3060e0a4a315c151007317442c9858705de0dcc10f40138b92004c05d80c700722ef42b78fed196208bc588801f069b002c567841d1dfa2eda01cc013018e02ec005858f0b0e172401c834d15d615bc3158c39045e00d428e8efa8c570d342b78c8d0026321401c853b0c5602d40ca82c48c57066c30bc00b15d60544633434d8b26161c1a6856f0072004c06380bb0b92065403d83fb1fc2185c00f804d045e14f230bc0b50182020a29ec5c70b922ff418385e1110a190c5f74039802600e46428c8316be306c0648fa3191a320c28485870b1e14942e885cf0b8e06545ee86170a7630e47ff8cb102e6063c45540398b26161c01c834d85ee004c0cd81af043d00e62c3801301923e8c2e88593032a01ec09f82ef06ea087a009c5c90026024413d822f004e10d41a68c8316be002c01c8aea869b1724009809104f608bc013834d086b03bc21580cc8073004c04885c904f600e4117434d8b92004c048827b045e009c2b7807b01ce161c1a6859305ee007c29e8083086a0cdc518453d8b0e163c29285c70a7a30c46108c2d0a06281229ec5c7140a32743158ca0869b15bc2e48013012209ec117803900f7002c2f08b04807300c401385930b0e04fc177812e8027002c009856f1fda01ec1a6803915d6321464680e70a76319c0a882c580162bac03985c707f6020c027804d1fbe2d0c4564039858a0c1c2c9858705ee171c2e48039146e048c29d82c7186100e61838038869b01ec2b7834d0a7a32121a6c07b0ade0d347f6461d90e60cd444040fd8b26161c17b800b0b8e172456e8acb13b22baa009c07b0ade3fb407e813900f615bc7f6861d0c6203f42e3864f190a2f74646853b07f63f8400988ad02e62caa327cfed0bc20c1c2e385c917de0fec7f08013110a190e0b98b3e8c6303f4073834d102e320a1a6c5e10b0e163c292834d194118762b7807b085618741628c848c3b161c2c785250d7a0d3429ec6170a7632321a6c5c70b920c1c2f08cb5146903f600585c70b922bac57c8f67160901ee2b78b4680270134073806f0105002e00580130c62190c30e853d0b8e3c8c00980fd00ca163c2c38ba717762eb4134807b069a14942848f950f0e2db230ec0130c3a002c321c5c905120d4c16b80fd1761187630e863181b2035c00980fd20722e7a30ec61d0b92004c0058265069e03f45d3826920322eb230ec53d01fa2eb45d380fd177a0234009800b00ca17240578b6d0c3218c45d58709051a194c7f783528a7b004c07e800b0b9209fc80c834e802703f45d98643002614f482b85f30b8e3c8c07e8bbb01fa01945d68fa101b202bc30a87170bfe10a420c838b18b62eda29ec64300263dd430e807b8b8e3c8c07e806508620ce420c838b176e2eb45dd8ba7175601041f080d900f617fc38b864f0a7a3eea312c2310529048e3128b9a8027187407e842d0026048c7d98bba8247190c2168f7501fa2ef45d380fd00163dcc5d5808d175a03645ab4013885a190c07e8bad177a09ac0468013051615ac2808c011785004e32180fd175a03f45d38013050e2eac0e6808d04d6036403280af0c2a186438b87090ce2194c091829680270f142c78587002517ce84985f31865190e07e8bb30ade1872318c0fd1fd9189629d8b7e8c3b03f42f08bc48a7b141c5e141658d5e17fa07ec00b0b8e03f406780d701b2059429e8bed17aa023c7dc8bcd0bd60d3455e8b9918b117ae146842d1f3e3dc229ec16501fa035c5ec41658bd603f406881650b8e14f45958c8d1f722e4c6424617983632342e3858f0b0e14946418509154d14f62e385c90a7a17aa2f6c13b05ed17ae07e80d902ca17ac62985e118c517ae07e80d11ffe03f406881650bc231320b2c0fd01b2002c2e385c9085a15bc0b2853d18a50a4e1ab8a18843f27a432141659ee630ca07ec0fd0c3a059410f834d10c22064149806500ea171c2c785870b92240449c855f043214ec6128936852703f40b2821f10c220641a6861d0112002c03285c70b1e161c1498b83182624e42af89370a4a0f142f680af0bd63de2149c16501fa087c430881901120194057800b02ca1724065835305860d3c1aa861d085603f410f8861103231c414980650c49087e0b2828d0016172430e821f04ce0d3c1aa808900ca41d210fc00b02ca1724146835301fa10b45c1821f211e0b9c59a421f8c3a002c07e8165051a10b45c1856b0a0217241a982c301120194609900d1f01059634e808900ca187407e816520ae17cc05786170e321974318828b163a087c216856b1f6614046418f891915087e14580710112002c2e385c9060e1f740b68011043e08d4216856b019a14040718b3b1f6630045984b1d8516415c216856b1f66140461f8f89189105960b2869d81fa3fd2149c0cb1f21059607e808900ca059434e9093015e185438b85ff163a320c60d81cd05263c04640901319152c760448065015e)) (q (ReplayFast.packedGroup 6 0xaf2160c5a5058111962d1846488c7168c23144618b46118215dc5a50575117e2d1845e89df168427746db8e221c12345c7110d151b5e38886da8d571c7c38e46698e3e19a231cc71f0c711936384864c8c471c2431145e58e2e1792354c6ab0d511a6635586988d0b1aac342466f8d5619ba320c6ab0c811b4636b86d08d931b5c36446bb8dae1aea31fc6d70c7d1bd637f86f48dcb1bfc37246c78dfe1b1a36ec6ff0db917be39585ee8ddf1cac377469f8d3e1bf2376c69f0dd91b5636a86fa8dd71b5437546498df219222f4c7190bd11ab638c86ac8c971c6432545cb8e4e172a390c7250b951c7638e85ca8e0f1c8c2e547018e42172a2bdc7070af517be380857a802f17bc00b45e98bd2005a2f2c5e5002d01de06b806500ed20660348abe902f03dc092c06702491c0e03890308d87169480a46bd81223cda359c0911e611a760488f328b87169c2e1469b81223c92335c0731df102ae04780aa89f316a427c443d80e210f2106c0710419104e0498412882f024c20b421580e20852108c0710421083e038820e842701c4109422f812208ba113c091044d08a6048822884570244115422d812208b218cc5c9063111c62d58470895b171c25644af8b8e12ba255c5c709550f4e03983d2825f01bc09740a3811e028a054c08f015113de2d484f689ff16a427f44fb8b5213ea27ec5a909f911de2d5847688e716ac239446f8b5611ba23ac5ab08e9020e03680828b7f169c2df45c18b4e170218fc5c9063d0c6e2e4831a862f172418b44b18b8e12c21eac07307a90f5e03983d6808b102402246638b5a3cfa330c3911e1d19760288f048ca701c4772464f80162c1231ac00b15f918c60058af88c5f002c57a462980162bba30dc00b15c518660058ae08c2f002c56e461580162b5a301c00b15a517ce0058aca8bdb002c567453d80162c020d0c28d201d01de0d08076881b1bfc33543d98c061c2433a9086870f03647bf418b864e096a0c4c18b0bba06221c2c38502e605c46a243859aea05d46e1434d80d20b1c82641e180e60f62091c6610c6901ee13a8069214601ec7be40a58bba0dca03dc6530e121a6a022c0130b9201141a58b2720420114009902900f50116009827f0b26161c2e4804505e606641a78b27014a408207ec69f0d850296009804500f7078461b40458586408405280130b9209fc1b3834f01763eb4834807b011a048c8298cb11f0e03f4118801f008a052c8038b430c521c243198385069a2c421c2c08d1f7d01160058acf15a62b5c56280f7008a05cc069809d02d2182c184c7170c5d048e0098fad02460c240f0c53b0ade0782184c5d10b9e171c5d581570296131c0c6861b114d048e005853c814b004c2e4827f06ce0d3c05a90690522023419785c716f62dbc55d80a5054e08c42f68b7f024609bc52b8221146e198c184835b0daa1a8c360871f081a1c0c1c283870af517b6009906906ce2dbc55d8fad16e60a4419785d10b9e171c658818f161a05cc445841f1ded048e2b781228aff03cc092453d95c215bc29d8b04858b00cc1e042938066007420083be81fb172482240a780162b9a03dc06700d22dea009c01320ae01ec7f680a70c2a415c7d08bb3173e00e45dd806b175609c45d680db01f9029e03d801320ae15bc7f6407b814e319c05385ed00f5029e05383070b8e1724480421f832a0332057c0350781029e009807b0016415c5708151186d01ee00990571f4201ec0538c851fea314c5ee80db00162bac82b85f3051600e4641806b070602bc30c87090d6610b42b5850119160f241ef87291901029e009807b0ba20ddc10f853d0c2e023c1498307058a03a482b85d10afe163c2e68efd09ee029c0e781f68c5704a40844617a0ae18c229ed05717f9087e009807b0ba20ddc10f8292858b171c2e4804f009a3f7c5a18884843f0a2c21680e90ba20ddc82b80710c62023c066819b0256087a149d057052501ee0099057001601ec5758c851872039c2b78c8d0a760b146418b5f028211f4644407b802615bc03d853d0c2e09f4038821f05b6066c5a98ac1060e10e451846178bc231f229ed0570ba2173c1ba8617031e14f230bc0e704fa01c42c78587009a020c17c83fb0a36084a01cc4331f65004e00980390c2b2ec40058151159d004e009803917662e9c7ba8bad173e036c5de808d00d203f605786150e2e19c484340398072185c07e45ed8016054457540fd8072004c7fa8c6701fa306a1e8c2870ad50d660368051010503f65ee800b15d6022421680fd050e0f4409f819a81fb002c57580e918a6036c0348269015e1864384865300da30e46458fbb06b2141c028862b190500e607e864f0026164c2c380390bda087a07ec0130ba20dcc07e864f02a201ea327c01301fa17441bb864f00f5179e04885d10b9a17247db822a81fb1a7407e8091050e1724117865d006a009c2c9858f0b0e03240ca856b05ee1af40ca800b15ba2b2c4f485e68d3b17342e8801301fa024414385c9045608bc0e882630cba037c013900e8cbb004c07e8091050e172411781c7004e007c2c785870cba02d4064856b102e1a740058add15a63fec03483571839205e01a80270016163c2c38ae30d7b3be4290465d8b9a174404882870b9208ac11781d104c6009c1188f7501121af432e800b15ba2b4c7fd806906ae) (q (ReplayFast.packedGroup 6 0x12cc413436d8aaa2e8a1b0cda905fe1e441b08f8906d202f4016820d0e721d947db836c9a9f3c44361436d811e024404d8d811a9e0b1c6c4436185fe1e447c482311f72006c01681f106c20db47db8fbb0aae36ac6bc87388ae31c3433e86c286db3edc1b08231011e02445d48d591aae380c11e85711c150d86047809106da35541b08dd5011e08e41198d5a86c30d8439c8e171f2a35aa6aac36106da1ce4118801b005a07c46aa8d791c2e3e561838d6e9c2f3e546dccfa10ef136ae3b081e70f0535ae0488dab1ad605cc0ba8db89ad736ac04780911a7205c46b54d79811e02446bc81731c2d3eee04985df0b0612ac3bc4fb9817a02ec049835300253ede10c878c9f6712ec0df818e9f130ca404781b71f12062408587bd203e1a142cf8fa38aaa172a7d0c0931c0b12d45ee4df38d0a1b4a6eacd59047a382a6aac08f0122355470182351c09368e0db818e9aaf006c01681f09a9b355c1638da31baa05dc6a64da9817600ac0974d57811e37cc6d481771aad3e7e5c182609f33156412f4df58e0e1b742774dab811e02446ac8df502ee36aa7c0c3370f9937e61308dbd803600b40fb4bc3978615026b7c08f1abf357c7c08dbd02ea35ba6afcd5f1bf136be3428dae9f2f0b2c2dd85fb0e293e56015801b02413e4e1568f449f2306dc1ba4f89811e12ec7c3c1b9031d3d3615783311e9917e62fc84608f5f04443d74f85983a117a6d7c7150b71357e6d781771abd3e060b881731a7d35de0ba8d769eff0a0c0eb820e9efb0fb47bac4eb12413cc613e8f309ee724ac1d1891a9ee3153c2af85fc9e6f153c10c871b0d220c2a799c08b04ce408a798c1cf041d3ca67cd832b1f193c9e13a8fdc9e4b03ac790c19701993c3e21983d69e1b09ec1144f0984f609140e882269e0b1a9438785ba9dfb13342784ef99aea3c72772c59f174537b66f58ded0a0a377a309c235013a184c8244dc384fe0a9a55fc049157d35d60488285019932d6144820c996312dc0c8462187d6117403c8621022532862ac8ff6993b17a43004c9780be00da646c1cb04724122645c4d7191316c42cd4c858a060f22641c0cb0172083c00f8082990315041978217062d31f619d82b1062d31c625185c498db12e42634c67894612ec2634c638972177a630c4b908dd317e7a1846098b70a141a84c59889a11ba629c64102f5314636b86f2989b30742324c3f8aae177a61cc5a7186f0cac1e1c5590bbd0ee61dc8021078530ce2c785de98630164616c38b0775309679f858909f130861558685057530763688720983706742634c15896a11342384c138a962e7a607c44d08e90c3e199830e8a871c6c377854298030ec423b4bfd85560cd41654bf98e0e1bd42a2438d8b2a13e427b805f071a0eea333c6ef0ccd2fb62468bed08c12fde25b84ac97e718fc3904bef85520af25f6c6d10e2616ea5f3c6cd08c12f8e26a84d3006d2f7622684aa97b30a6c8084bd58646177a5e8d03706b906f60de81ad01992f3608e8470979304440bd4bc38dea1c1a5dbc71b055a1a441884bb3a05616da5d8c2ad06212eb614381d104512e7e046808b173d2e8e81585ba973f13342a246b780d21adc7ec8f831fba00341004b9b811a3f1a5ccc01d03e12e4e1c483f51e312e4602c8f8c8c17010c03380d3171615fc5bb860a971705dc04e4b838b5207da5bfc04101b20fb403c4b7b8976064a5b9c04107c22dbe1e4816500f12be604e8af903452db616381248a2701647fb450d8a1a144c2cd425184a2177a5afc4bd0bbd0e561ca83930b350d367c2820083ff0b1c1a68f9703fd2d5e1c783ba96a709fc075836b054d2d2e0e4906d1f0a07fa5a3c06f033203325a1c367054d2cfe1b685de967701547fb4b15869e0d441928b14966b0a04153421f80de087a2b8c5710bbd2cc61538b2b8196110a593c0eb088615c47814b2380323e32590c0551f192c16070805716092c761838166962b0ac478e4b11865615641304b0d867e0332582c24f1fed2c0607f812e95fb017c1dd41a1833201bc0d04af98c1a191257acff303452bbe01d909695d70ab41854ae78e0e1b1c2124ae380ba2fe2570c42b1e312b7615d867d0d460d6a56bc42b0885095e0c285de84ab095c12a85de95a7038c0c38f8c959f0e2478c4acb87120eea562c5a70bbd2b067908200957f11740894abd9e5207c255dc02703e12a9e02b8f8c946b10ac0f04a31809a3e3212ec4330199096612e85db04b1060602b80df04aa06040514a199e2613c2502c05713d3038c7c649d9813a183c480cfa9212d22ae1c483be9117172c354835c910306040c185de871f0e3c1c6859a90e7425c395cf93102d19ce343867a8cbf099c11981cb0ce60882326c1e90c9a197a393c0ed08850bd640c86551e2e205a176c2ed0b1a0bd2392c2050e473f441e4465780d2195a38fc0691f011c7602e8f088e33023460045f580d617d238bc08b20951c4613590868e1302345a545eb832e17aa382c06b20091bfe043904e8dfb169c78646fb8b923c9a21ac07308691be602d81f080fb019403e407980ca01e203fc06500fd13c62d084f082cf02240b341ff80d207fa110c08b044105a6044816882db02240b643c980d60f2204ec087013905ae044816a840701a4101420780d2081a100c069040108160348204857f169415f42bd8b4a) (ReplayFast.packedGroup 6 0x38840518e1f02260e7c12980b300323e340398be100da18bc1ed80c504a212ec221439f816600647fb411380e601bc6eb80f300e2387401e83db00c600a400c8d73010e034431289010c1e02741188abb1c3241b40e486010bd23e3c1cf81131c4e11641dd490180e635cc068803d120118960398ce88147331c0398b230786332c6748cc707862c8c0398ccb02de01c470e83870c0e19e413480d90166006431280a2999701cc0378dd701e601c470e83870c023e3c01e83db0226116480b83a11c4d2c8e59183c3198e035c01e89010c8d2aee00c8aba96470f0c66380d700e6068c674816f164518ce60a83ba8c47188c31943c3a09e01b40398af30c5e331c08583db018a00a400c8ccb0982125c1dd83c31a363304209841d1a4134362c584709997332c036806f02b5332e036807300de337c262847f1a4533262b7851e998f358c6e5807300da331c80a8d0c998f358c665807300da331c0a78cc899ff09a467f4cc79b96358c6638cca9b9301bc03684870be533fe1378cfe999b01bc0368cdd07be3392663cccd00da0f7c6634ccd80da053c6664cc7829e331a57acaf5212d358e6e483ed1b9a358c6e780731ba1358e6e580731ac537266e68dcb199601cc74c814f1b9137f62ab8d509b9b0f9c1f08dcb199601cc6b1814f1b992cfe354835a84a3030c0598b3f04a20a9a6e7c14f1995372e66583db2026413a6d3c685058136962628fd6999736941ed8029004a006482784bb09720eec6d381211995369e0128019024201cc0368da719920fac6e44da787ca0f746634ccb80e601b46658dcf07c2372a6d2c06f207637f48278da507ca411480c8da6a08b121c6d2cdfd209e01cc037904520323692822cdfd209e11fc8224f598b723d6415e504580e640646e74dfd9bfa40ee039806d20764114827c3db1fad411680c9044a09b0f8c1f48d1aa08b01cc0369044a097177c1b784c6a08b332466583e3199940ee6868d0f07c634426fec0731bf93b1e81d8ec507de3b1a81dc3eb07da3b6281ccecd19320fac6474ecd87c20f9c1f28ecca063073432b502984de32327f1c26f1fc5347e69283dd1a3d0f0e05980191e520f0c7cd50218692344a80ec029003216ac2d483bea033051c2634b87970e1862022c0450c61382e705901ea02f00a400c83baa02b34441ef8d0aa02700a400c849707751c4e26884f88d771aec3895011973617fa291c67d0581147e29185890a3d37f66fe83ef07ca3a8a6fecea107ce3aaa6b1cd6307da0f847514d639d320f9c74e4b2381662c8a674cce91bfa05d46b94ce982ee05c46b14c3f8b5230fa662c0290032155c1de4cc38e1a19f415d4cbd997a331465b8173198532f68088cbd02ea33a2808c17702e232ea5b7c015000e2dba806c55709ed1ab63568600a0170c9c150837aa01316bc17d85bea00f156c2ef5005888e117a56ec2ab15b92dce1bf8b729b03360415d4fffa1420a527f8c32f05ed3fbe1ad87318d521cc27f6c5df097a0eea7f5c32106ed3fa625b85de9fc3156c27f4fdf80e601c47edc4d10a413f5e06280b308853e7e2eb8f9e9fa309a432b45f58bea08027e7c32306313f160e48fbf84ee08027ddc2891fd118de05c80b70ad5184e7af820c8c230c1c11a861102ce001400886128c2318dc7de8fb50c221c5c003809c8c27099c3094fb980ce408a103c26f040d3ede06e80828ccb0884332869f0ac93e0638386f50a7d31f61908c7c9b77172419085de9b5b28d42034da3889a12b222dc57508b613c259dc5db0bb2063c59d818c9aa3134427b4c2d89f213dc02f8c2c884f155404d87070d8e109a6a7c3ad076a00da162c01d05891f7e24b8c148157016405547cd8b4a353a3e5ccf51c960f8472647a79ab609023cbc10b057d1dfe24e85c0869b0d3403c424184821f7c12087cb017a00b410683610f2e36a405d808f0efe1d0404d8d511b060b1c1a98d9684830d843e68dbb0482368c25185c10f4e02fc05e80bb0b5a1e8c2b583530abe0cdc74b4da386c2368c7db8219012636b440e4da39f0212cc0498da29f6f02f405d809106a639c2120c2410f21361e11e8d869b7709046dd87909f47024c7ccc4b7095d3e562d685be9b7736ec4084f8987063eba701c02d041936ee1b085bf0f9f024c2c584b08f9b1f3c12087d706c2024c3e68dad8966368e255858b104f128c2e04241812609043e787cd0f3312cc257473b83860dea120c73b0b3e090415787988483090404984af10391e6619b8f3684830d8439d8799104e12cc6d18745055e167c10c854f1e6e172c197866f0481368e39d8799104e12cc40e482786c21d2404d808f0122209c6c347998efe1e643e74d798af61b4422f479386521e4a3ccc2af0b3e023c0db818902161ef415e86851f451e4e25e8da28483029404d829104811cee1b08f950f32380c39d808f0056006c3ce8793024204440e187959b7636b40b98d3c86c30bfc3c883611af2356c3ca8e03055e3e243cc8f959f421e6a7c4c73b091a1e4c0888e17857a382e34287150b75380e3bf879c9bab15343d34d4d9ad635bc1838d4c9b13124c2374d818dba1a026bcc3610f2e356e193808f01220a847cc4d5785560af21b0c3610ecd355604784bd023a06423bfc329011e3eca1b0c3610ef212cc3bf4c5398a6172a6a6c08f1a9a35ba413c219103a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c1d38551116642462d28dd782223072556caad155e2f9e2a68dd6916316948508aaf042e22c42d281110a9a2f9a80bc9cb0b4a085c8448409202e3e7c848848d117e04441d38551183b111c60e50919f3e16948488111074e154462650918b4a427c45f50179396422420490910966405a848d09b21221234558509b95722fb445c5091842e42447dbc5a50a9a2e8a4e5c217064617242048fb713962b14259909a939f0e9c80249cb8812085c7db9095139e42742598bd50afa16042d189cb139a1234850c447074e15447c249cb8b46153476385430aba157c28d89caa13f15445d14c8b8b920ac4645509d8812085c7db909b91ce168c76389c6a13315345d95095872210bc20950938b323f3a848cab70b4a3b1c558508f8a9a1aaa4e7c9cf1f3e274a846c8e511ce157c2f15089896e405a843c5a917a9330e1558cc29f0313342a58f80a10b14ac4a250838a4616ea5eac5c917a94206064835098a331445d5507f8b3e16844e74bd186622f42400c063100141f619a8bd0a0f703a4041507985560afa83bc29106bd415682a85baa0eb0cd42f15073835203327a3cf4715d53e4e2d28f929e830ccc2dc8f4115d541c66d7901ea0df0e641c584f6a0db3d242f15069873a13da832c5bb20c31c3433e86cb1da541666f98460a0af17dc6ab4be797f21c042ba8be6a0a713448274fbb9f76118260ecc1d08c5413e2d6851a8a47148c386504580be07da5f6c44717d940ee2a58a5aa03b15f42ef4b01960205825d8cbb11e8e1b0a2a3c4cf0abe151a80cc0c3006d2fb60888beca02f12b42c185c717a92f465e885baa02b07bc27e50138b3e168c4df4fd78e1a16da7e8c15d080605627dfc11108ca3eee6f982c09f6f26ec4de8f9f8b423b1a794c2870ae53c9e0eb8283045d3c961fc851e9dfb0cbc1bb4ec78a963b1a769c4611d9b15e415e4ec7899a2fe2629c5a30222314a762c30118e52bd606b8af48c2309ac308462581b6189274cc5d31f3d3a260348f269d0f035c0d141ff84ea07fa35ec5970d79372e0758dca9ae7152c6b94da39d9a3b1a6c4c4b91b4532860718ca098cf06e46334bc584fe3c925c5c04317151c5e13887168e23036c38845eb81da17aa382c2730e091bfe01d86fe977b12e46c44bbb896a368a5d5c54b1df92e9e0cc8fba8aff038c794452580ce15fa19cc0890b8e02345de8f231776022c5d59057174e0ce45e2858f0b0e14926e4c06d00e637243174313850a0c4a6eac5551ba939960268fb695a701545694e279bd238747fb4e219ffa104c226838b08e9387e7fe8413072e12b270ec01f00421bde11480cb082519b628485f48ccf1bdc2ac86670cd938662ed85d90f8712b42cc8f1c8cdb1524046808701161f0c2ab882f03ce090c33686c908453806044808b176137a605b80b90452376601a84128ccf155c2a4808701161e043ab86670f02079c3ab4dd7899e2fe2292c5090a4a1e1a6e8c44d173f047423a47c38ab21e923ddc1e704851ede0e7820c8f6b1c1c363c6c70845199e1218667173d1ece15882ee8def17642a4808d010e155c3e187bf173e1bdc364842507461ecc3dd839d074e1ed4249846f089a1eda6e7c27d04253736018801d03ed1af618c831f06461af26e5c371038936962cb852096df03642fa4b019602058a054c0e3015117d65b785f4840f07341034d7780b604826b9c3a71df90f0e1e18d771c01359e25c84709ac716c4268851a9aa73c7412286fa946326c453481111129276601d89d881bb03745184ce390c60e9c42f41f583a207d266cc59b071e335626c803699a70d4c1a88cd186423c72359c1d70d65276606889d8999b20fc42881e71081332e2ac82a6986f12ec61b42eb8a3e146c175812e998f09f41074cc580423c623b9c55109dd1d761558ef2873f14247df40638eba0e7c031806f0ee60f941f38dee8ee701bc0368ce307c633923aec75d209d18960bb86248ebb0e7c0318cc707b61d741f083e70ee6332c260806f00da17cc2ef8cc51bd1332e037901d17191dce1f384c500de1dcc6ec4af984d23f4a55dc5ff212d1dce1f083db0ee602cc03780191e52404c6a9477381ae00f40bb8af48ebb01bc036839f0be6018c5648ccb0d361d743b98cb900de01b41cf84c519a2331c02180d302ee339455d823115f12aee036839f00de01c466a80630a0e2aec66981c91976195c66c82770ade339a665c3db198a333265dc1c91fa11a6e26085de86270c4c34d4b2383e213f2480c5ab0b4e129a3b9c089010e01b465d875d8166006479447358d96117a319c7730e6a04443ae441188ae166a1e1c17702e2359a1cfc48700c50e1e2c58f3e84a7162c2cc82f6818b18d42ef40a3814e177a031c06301460f6c6d24063998e01bc031806d0216057a031c0a30786331c03980c5073e018c74383ef1d11018e1cf8253198e0f0c06c810b07b601cc0388063082218cc1f78e65070e3b52319c0d900e601c40318e631da60e1e1349011070d104601480190c661042312c23d01390e7e0aa80a284a7028c1e1807307b636947634251874a122c76240c584a60944062425387b636941ed8073198a3b1a062c07300da18bc08583db018a02cc014801902aa3b1c2218b2707760ef426184710b2a13e41268aba84a30f6c039901d1936044e1f68c8e81470f0c66380731646) (ReplayFast.packedGroup 6 0x9d45a54e1d8b4a3d1270cc38b08253206267855f1902178a66cc4bd023a126c23b4ccd85520aea661c55715891bee27b86fb09fd3236295902e983b148428e84331e312fbe83a83351fdd2c8e0f18ff883ab07540f8435f8d561a8c1af4ae79396105256ec55114c5282624e89cd85fe17124e5cbbb03c926f62ac8bd49327154c451499184fa15ca45bca09066a2962451c1e70d8922860f388d4913f1acc18b48799e3a0c64142822890df14b4486486d83ce232a433c59f17651b5e2cf87011e76355c36b8ba290cb12d4226846f182a0e2c02e83bc90c7155c70e485f83ce23323d0c49b08e11bde06d8cba8dbf16c466c46d78216122423846c78aae2c8a362c5a5184115862c685208a7f169435544f185620c7a26fc33515b912a62a986aa884b06dc0c9442189be3bca204c551074e1f0a1ccc5510d5507960f28414872f15f42c0851a83cb07941cb85590a9210245738399084a228c4bf809b084110961cc83970ab22b9c0f284250aae227c2d284091f0212a42af88a08953155c44f855910be079c2d2854908121c047c08f3b0aba389c2548878884b0e640f283970b4a152420490a30ab223221ccc8dd03cb0e5c2ab85590a92102457381e5084a22e4437839910cd10962ab85590a9210944e684f10222264a212c5a3214d079620481e5084a0e5c2ab855915ce158443685a30a92102438387010dea3cec29f88b7183a22ec2d685bf05fa21ec1558ccd057515860f286c7072d112e08886df175507960f283970a92102437b44498b46405a0f2c3970ab22b9c43681e50aae152443185a30e023cec39086d102222fb44e5899483cb155c33385590a9210244c881e50dae21920f2c3a70ab217642a48303081204443628099074e168c7c087071d8e1c842b0855f0dba1b443d08d7308c607946468449089640ca4c8c5a30aae15642a48bef132125f600f87028daf14fc37986d7215921b64be83970ab22b9c20484250aae21b4363c09b0a92102436389bc92fb25f41cb4ae78bb2077470c49bd8b461c1a254c5b1212a12a24bec559118125ee245844720b1223615585ee8df7165c37d48598b620bca425c44720b2355a3e1c5a31f091ed666185ba8a87172485844f181362b9a207c49f1e7d0e5e84487c3072e212c2a18397081e25fc04d89bd08121554210c5a50f69103e2a18e1d072e150c204840f08421694204854d0e0e1bd429f90a3212a10244bd898112fa3e042d6855d09533b3428d44218a9a25544dd809b0b421ed2207c54d1192167c8514397a1121f0c2a1840f10b20e5c43384211c3a22e2210c5550733079c1d38399117e168c39087010da21b5c27885750996117c45e84890cc50e662d187210e021b4436b84f10aea123422f43978a8638742a190890f86103c60e854d0b4642542e4840908421c1c37a839718fa0c8421288bb0a7e169c56288b7095216b478e831b0b2e0cf43098520872f168c2a687070dea1aac39690950812109444688bb0a7e169c21488b7082616b41cb83991916146c43d8ce38aba41d2210c54d0b46102467184209e7b079c713c2ab057530762a68be7891a2f9a42cc8591c3a21bc204886d084b0e9c2a685a30e421c0476386c90dae109411c8d728f8712dc19287c2881f150c70e8543081e389c84e81110b461024851899295cf168c1d38ae6932742742d18993074e30726d3cda70b95389e2048e1d13992fbe38386f50a7d1b360f18712881f103c8448bee8d8b044421286c50d9a118c70fc44509592fbe2a681110b46172c3428e1f0bba2fbc78e4e1f895a0e5c518440f8a86103c70eca31164700d40108b228a7f133c2af853e92b7026c21246f78b4642aa326c57304fa108e07782a6881f150c20484230a9a0c0c20783a70b461c843808f810d921b5c13984251ae6026c04c81cb0c9a3232207c5a30812103a211c54d0b463b1c207c72112b61b2404d842283bb1bdc70e8e270d66024c70f8325031e032c064840f1e2a12b40c88f3d03ba162c0988147036e42ba858c325095a160c2ef50af85e60d42610cc210b9542b66668d72a1570e9c21050a986420ac419d8318a14f264c851c09b0f6942762a885551325426e0e184c6a113150c2148413006a3ca6114827b1e513bc60f382438aaa026c7788242939b168c4e646f7806200cc37b49cd92ba27342aa83a71da7026c5734b2387320e2c59146e1822241922a1c3232112150c18d8f1d0b2e0adc15886e1213a426c1a846e1816a0324209802107163e3413084f703ed1b7e36f86e10d0a1b4476982bea1431a142a685caa13f0ac418e509d816e032c14d841304be00847c6509b8542415e12d8a0504bd413e19a9056a02f1c8478882bd0da23b4e2bc846297cf168c5d149cb8cc6122476945438a8608945f389cb048a13e4766c39914612fe6088908297cf2f9c0198a3097cf134427c84f703de0e2c78a8412955b11542564a9186760be41b94a318852104a4e5c57308520f42210c7210d921082458cecd08c5150e4e58217212a422419185c9081222c42a18f9f0aa22a44518848f14da10ec5464a91916628c654c8ac509662a322a1c5a515262f9c2a68a910b962fe42a18685099215dc2ae904f152a22cc15e848f146210ec54548b38b4a2e8a458c9cb0b4a085c84483230b92102480b8ac5096622c42448663155a)) (q (ReplayFast.packedGroup 6 0x12dc5508557186316ec3858eeb204a178a37dc38b006d18660db86188cff105c269838b09f9186604f855709f213fc26983bb00ba06220d2c2a104c5027e30c85570b5206946dd8183013e402c37d409f8c320ca40d285a90aae36ec0c1867f18620d9c2e490cb013e0772618c55706320ddc2cb82a101c2144c27e467f834a18642ab85a91b7642a40c18187097a0ca42e490cb1cca417c78e831b067e431415c812e8bd715cc21c8860834b18642d485570652069425e85df1cca029c2f583690cfd027e04f90a08bd716a42ab8329097a177c2e384150025069630c83290aae17ac0d28183215e01641dd803521da2e7e150825b170f0ddc301c285045d17b6878895e834b155c19483551cca05bc2d485df0b1e029c27e8c3100260d9c1b4861b0c063fec0c685ed026a17cc07b81a50c8b19147e0816883f707ec5c345eb8c320ca473285570b522e7c25d90cb0bd6163c27b45eb8bd643b25cfc619065239942ab85a9173e061c2ef80a7029e3fbc31a4b9f8c320ca4732910703062e7c04f82a106ee2cac80582f921920d4a883c3290aae16a42ef85c7014e1054009836903193d1e20c8012973f015c7cd49f3889e2e7a4c5c9c5131628e47a38aaa8c3327cc30c91070df517de2fb82baa20f155c27b84ff0b2e092c18e50eb822a43aa882c1b9098d261e4c4855f130d404e2d29012a203167c1b650fb85de050c17b50f78512083a430c28d0ad51a3e17b83008c33440402b86191f35193e199835c8c3327cc6fe8e650aae16a4118832b21f643dc25d90cb0b1e171c27e84170496093c34786310026186430d864f0696218413383d50a760b0c30b862f039a1c143288220a1ef027c4f9855721ee13fa881cf150885348e1ef8d22a20327cc85750ff9d2617847564bf788aa2fda87ec447151119ce713867317f943ee2ab84d313e613da87cc70d0cfa1b0c50d4fdf8b1a3f7c7a250cda19a231a87bc24f214143d61a381a91a4b04ac0cd49f380b2399404785570b52349438989f3097643b419581ed049e09542f585731b923f241d78569006e06f408c818c8bd730c4047855702de16a404f824b049e09542b986310026186430d808d034217ac7fd82670be63e943014f4784323d1a4f9d0ed1a4a155c389809f03da27cc2b38442a1e716c47f6859a93e7110c065842b0a3e358c10649e393c627ca5a7c33313a923b63b68b4f11d9434622690d0a1e3268c10c89d2a19b433446a50ef894e058a866c52b11a13fb61598fec818701c406190cc8d1f1a3c2ef4d259a4a43b602c8f9aa1d70c04874c12902b5349669290e5885238627f6c2b5006d34967f6824f013e0cac2ab85a921ca4282672cce5090e34923b6c335066e23f2031c0630ed9439e145820ea1cb432c2b9868f8d1e004a850c443085a15ca510d0a10d8527ce510833713e5438e1dd84d309f13fb602c8feca1c306a40c64fed8656155c2d484f90b1e134c7f650df822a06a40c450dd8a56236a86dc12b02b543660d4819aa1af343c4ec8d9a976f16945db4a6194c2293c2488a44942f0ccc18549e7942e0cdc4f349e3866a0ccc4f1410389762b12080c1010206166a0dac1b5010541ce0da9072a1ab063c0a48190a1a734ac37f8da0a1a312dc2554f478d860ccc7a350cf855a0aac4ed4f499e9241d2866c06f01820d3c17650cb8976177a864c199218b129c0ad4b0d867a2c32813c48d15093c4e00c802900da01cc1e084069df312342478a6c9b03123c5204cd5891a123c5324c81816e02d41a84bcd8b162f325d5c43908823be254cc27f06a12a5e2518f3e9517128c331472f8e5e41d2398c7310bc5103e2d6840e93ff1cb42f149838da240120eec1dd130527262468a8a932f3ce41bd41dd83ba2eec49946ef89ae33520eec94103ba25fc47086ef03b925fe24689288ddf152c45941df9b022eaa0eec1df03ba1bec55841df83ba263c4e481e7156e1bbc78981de8db70aac36d46ef8aa6152c4cb41df83ba26fc192898103ce2a644bf85a10d561c6c362872d0dde27fc1588f1d10f2320410b86b303be2a5c86285b1204d35ce293893e92ff154c2a5897e8af70aac2bd41dd83ba260e37d893c83bb260c0ee8a9e913f0ac444f87b29307077419290cb0562152c2d0871b0e0e3bac37786dd190227044c18a9d03ce35cc3318bab150a126486450cb83ba260c0ee854b1382228c50050c9874629c24e5c9cb1f31431e17f8f909eab16b47aa4f499e92389a862c4cd0a8107761928bf70b323c7425b81dd095d0976039825ca13b153484e50c3872a0782789c5a31e2635ca309c28b0c25430627b805f03e13bb677685baa17f032422146fb864a1bea85ec58d1eb942ee25289cc9ec3353c27b4c5b89f213dc55ec05f1ec20eea55acf1d18b60c6237dcab50aae1bec27c805f157942e61d08f2ca16f0e7480650b583a23c32859c5570e2542c61ce90af8aae13fa366c5570d9942b62aa854d12fd25762a6855512b942ae00f8035077532262d484d11911429e2a6898d8aaa2632844d0891259428e2a68a8ca11314ac48d505985560b2255ac59709aa21e253dca7b156e2ad41e3855f1db540ce0118f84a02f3d1418b4fefa02e12347f75017951e123c5334ff99e32147a7f7c48b14f53e1618c831b01223d127c0c09106353d1615b82b9006d3b3604781909d8f) (ReplayFast.packedGroup 6 0x364e1d88d509b1b145c8734625808618925c5c0d317151b7e2ad86de98b312d462c4d818b4a41fa413c5af05fa209a3aec5a50eb917c603385f09afb02247d24d2b8a121c8c1cf4d2380a23d3a254c5a1095131362d18c4c85330a7c14c80cc9a3b085c12c4bb380ba0eea5d1c0ed201d2af624b8d6694f7125c84d4a4f84c6098414c822e9493368c68e8d231a5527ce09482f293a7162c2c6810893a30c9404880bb017a2c5481949a989a60ebc27b461181aa1842400d0e309fd1866524855f1495145605e901883cb38743e341b59f5a004a0c8c5970b120bc2061cfc10c01028e28a859a813f16c4290402780c6009c04f832b03ca030c55e81ed014635540f784bd13e5030e0f280a3097a009c1958619013e06d40c8910f01850646013832b014635542ab809f097a0ebc36f83b7006e04640c841b58c32009c19580a31aaa0c040318557004e027c19584bd075e1b7c1db80370232064c0da80a7097a16a42ab8ef5004d1b7e26a81ed09f1079605184bd13a503162b4822e8147031426885571bfa009c38981ef07760e24014802f071a3cac0f6832b0c32027c2d481e513523e1c595825f0cba028c4008fef1c61079606284d10aae37f4013871303de0eec1c48029005e0e3479581ed0656186404f85a90b9e12ec0f28ba3053619744008cc9205a1b7c6b182e50ace41cc253816090030c042d886df05a614820f2c4bb0656322c0f2825f2142088c640820d0a42163418c41e5865640b4290858d1aa50316013832b013e155c062825f04c607440f288011f0e2eca400c1e5004e027c2ab832b046216a44b984a71fde293a062c0270656027c40081e513a23e1c32e80270656155c06249d18aae16a45ea8abc83cb079425b84bb154120060f28801004e0cac2ab85a91e5627440f781ed0cba3cc437d80450bbe0794013832b0aae16a44e88f310cba20040f68f2b03de1bec02290cb096e2a824e8c0270656027c2ab85a914f62f544e84a7b8976155c0f284f909a6129c7f783d50ade29ea646c197031103162d484a71fde0312527c16f0322063c887814521ad0796013832b013e07947c38a4e979b3ff40094a4f813e009c19581e5149e27440f685570b52129c7f78bb304be19740624bb39e122e8a527c1e513a7009c4d4c557210d0796013832b0462027c2ab816f097626a40f284a71fde27440f68ba30cba435a4e8c55704c2098c52784f8930f135473541e5935212ec04f898703ca129c7f78d9b1d4e107474d49a98aae261c4e98027013e0cac4c389d1157a07b40f781e30c3212ec2ab89a9094e3fbc5d182910546197482a90eb22052e8e12f8b2b845e298605b8b2a935329844d490f90b752af62ab826104c613f4527c29b09aa08ba4e9c4d309ed274601386190602261c25d832b0aae13fc86482b11aa5262e08a862a930f261c1ce84bb096e027c2ab90c905223fbc2dd870d0d9641540c4810b08ca2a124c3c619097629842dd86190976298425b839d130e111c54249878e1a1b2c22f8a4e92db06e44ac402792da37f44c383af0aae1c4c02f84d1004e3ecc0f881cf09122f3460e4987a1e225b24b8c33320da1b0a4b6cfb3004e12248828d8c90c7167c817436d891a36020dec08302b5009e4318dfd0aae1c4c55e83af00be07c40e78027005a3ecc1b684391ff215a40de8959892e131a431c36d12b2218c4b6893a92b30db430c85570b5225cc43188d591aa404c48c890b0666261c4e88f7113a5218e1b68fb30c32027c43191012199218e43184af12b125a6156830c92b316a42ab89730b3e25644ae8ba292b3167c4ac85bb0e2a1aa44b8896920e235f432749738b920c94865496d823a1f7a4b5c23306b525662aa8bb286db364c30c855706da37f438981e321ca43440ee8951131624624a8c1dd220216ec386867d12a21b0c4ac495192da3edc4a8436d83ba18641b688d512323234485436d86da07746c986191f663744880896b12e50db60ee8d930c320db446a89191cda43948684e6d9472323647485a5130f0ab4736436d9b26186487290d10b761c54354870b1dd61c34349867d03ba0db44b5898706660d6c84686c304662baa4c3c59f1212241c47f854f191925ae4b58333130e3bb21b6c59f06da25ca876c59f0aaa40ba79bc5550e013b3e10b8aea9d3f024478e4e6d9216253c1998f369cd7155c27c4d7d821635f2717cecf1d65361e7358d871c5d38de74685e11d3d1bee04986fa9c63174486a86349b2743c46c6d0ed0aae432230ac6151cda364c11c8e369afb06740c446158c2a08cc11e8d8c8c2b35f411a8e30861b0ccc18641fb8c36004c0fd8614a21f063c0a38190a21b02c405e82a6a217104c2698c2c9d9f17847675109894e3aaa82ac19d20a9441e13d822a8d8f1b1c209479381961e4a878c55721e13ece25e84bb1f66155c86490f19bfa2af438950ed8c322cc20dac053036942fe05a90bea193428431b8572a18b18dc85050c180be13da7d3c0c71f4d3ece30c84bb166303bc5984b878c6e2cd23c9c0b9054d186604f83291f66027c3c9809f0c3206dc5c3505f83a208b25c3c329031d074e2cb81d3218118660db8619013e417c86283290aae0a8412f81ed170d431630c8557218a046c0f8803509aa0eec27b50c5813e06225ccc0311731417e19481dd05420ddc7f782a1065e))) (q (q (ReplayFast.packedGroup 6 0x1d3e0488d030f0633b21dec50707791d3626885ad0a421b063db871283f31e4436087651b5202fc05e80bb004602c4047801b0106380c25281f90b8a05440a581891a9a1d12360c76701220c6c3b885db0162006c0168083094a07c461240fd811e024432882410ab60c9c12f4011802203f436087908d7b16346d245618a3e024418f86bd0ac11c263eb80bd0176023c1a98da90fd620cc3fd8731033a06246a687548d8302fc05e80bb004602c4015801b012200b40418e031e96129485d812f0b1a16b42e28351063e052c0a886c103ee1ca43848e410eda1d92384c08f03121d3c3f291270fa51b0604781890fa21d346a687e286c334d42758d4083f31f3c79f40fd80221e442d780b10036020c2528f52802300443c481f901fa00441b085070f2202f405d802d20120d3c1078767198233da0fcc0fd00220d8405e801b012200b4158831d03f21e2428386c10f3e36ac1078cee8d830d84283801b005a07e400880bd005a083c3b0875903ce33ba07ec01106c202f405d816b077a141c41688390fa620dc2a580fd0d823d741a846c18f821dc445187a281fb02f405d835301f91afe05e80bf0ad50ef605e80bf0ad602f40168215012633ec04883bd19fa140c41b416b8b1a02f4016821501760244669831f01fa1f5441b87e70a0e0cdc67b40fd9b5202f40168215017e02442b580fd02d60ef428387d3066e1f921deccf30a7633f20b5cd010a76346207ec0bd005a08540498d1519c233ec6b682c70fa50046008848706c1025e0b981a28023025c00880bb005604bc04985b105b20b9c04f8595096216fc4104097812633840478cb9083a025c8b08cdc812f16b40498ce1011e32e4017801b083a33741de85bd078100461b0806b0126023c042802f003602443c88f551b52337c2438ccf1972335c67080110e12339c20e915b19ba0ffc1de401184e20c1c36086bf01fa3ed47de861f02da05ac04b80110e2d337e2438cda99830ccc3b448338f4e194604886508ee30244191831a8ca30c8418d43618ee20d843284783860e344a328c833105610ec8b088030746346a1b0c5ad0b7e0bf42d68501017a0244016820d0a42165c3288cd106c1194605e802d041a33e400d8cf10122340c3c186511fc51e0e0488d03039a33b40478cc1017a02ec11c90290e2e0c0c81047718f121e448af87830a5202f405d802b005a083c3b88cf905fa04bc3b28cdf058e344c85d8350a2c300bc00d83c11f4220828afc5bf017e02f401685af0ad608548aecd270a0a33e2678c1f719e1456e05f80bd0cc615aa690c0911a06024c6908d270a7620f482988368a47148c2dc51598ab22b128abc3231f0940562ad83b720291cc619987310c9d3b267648edd07d23b6a766c13d05e11a3e10f815e86e317542eb8dcb01d63b342be85850b4e2f141b88fcb0d1d45567e5851c8407072410151538b4e16ac7f74daf9b5e389a8a8c30118ed217e42f893c8aef15dc15d514f8b5201440fb81d103e6175c2e98e650cba097a8a6c5ab12513e2e0df84c689df3e2c277416582ca01f28a5c3f3192537d62658df4a29306c426348ab80a622aa8a3c5a90b5622aa8a2c111109d450e46d8111109145061fd8e64a27f15a45d1513d8ad215ca89dc5b105ed0c461568219062144e68828dcf0ae544de837841296bf16ac1958b5ea26b089418e51338ab613e2897c065225d44c62e885cd04b607ea897c06700d6337a895c5ab0b8e12d42ef4f478bb2177412f4df79e8e0e2c009430b866e0abc1854d5da25637dc6ae512d81220a1c5d1512b82ee3572894ce8f0a0e392250fc275040927be50f833713dd3b5e06880789ccf0a1c1174e6188560f5a6fdc5a30d5535c624a8f3e9adb35b473085031ccd35b628385051dad2c3e6b68b9d02ee2c3a6b6c17502e22c4a6b0cd6102ea05c46b84d619ac205dc6fd47db9ada350a3d7c7af0fb537165708db78042020a6d9cd471b6e05cc6e24d6d9b8205cc6d94d5d9ada05c46ae4df782ea37da450c949114223a2893c3371abd075602881d49c07380c0665125807e01e233bc6490ced448e109820f05ba3d7a04ec03b013944861f783e51bd5447e28385f4a23b0fcc81f511b87060f2288cc03b00f1256625c8958a22f19e43884d59811602246ac429784ce0a5a88ac05103ee07c472bc55b09ed390672b85071c8213ac7584e579c5a13ac72b442f83ae0a0c1064391885e0e440f0511381de44461fd80828d6f14147e286590dda14c2007c6b70792003c00a8656a21f019c03482cc831715640c551058516084a7ffc0d91ffe01e2881c05f183a440610481f0a1f3111c24685f8a0ab171c82a50eb835e0d0c1bc50a5864e429237dc05f0df5438e2ac8dbaa1af123473650d18a1214147515027a04e24ea5b7c26916dd43362a88ab8a1930e0402580169f57065c7d5509b80ca3dda846c091011e09643ac5087807a03d40b880d702d2030c03c507f81220a0c066506d81ea05a2310c03d0c410d961b285dea0ab12dc56250338762156c6a8502f8aa23b9280cceab1d42141c7284d2b839234aa7fcc41309613ede84e8ee49f6704446ab47a1897a04743d04fa5893639427c3c3b120193dc62438e4c9deb0ab42f74c9d993a01e22fcc5f90b6d3a6e2ac82a10ae539b62dd870d0d964012718c5b1013e165c17b4dd18aae) (ReplayFast.packedGroup 6 0x5e2c0857d0a36012c297877119662e5c64d8c2b0586019c092837f0392142478b8787002d14be275852f0ed31da42828507193d1da66178503183d14be2d48944877f0a8400e85a91b9a03c401980310b560a6c56a8765058604a4564856f03f22bfc58181250c5a3e0c37583bf08760f0457684eb0a5e083c56d85051f8914be57f85a90b0215f42d585010a3614bc1fc89c915f50efe00e81f915fe16a46e68ad5006616ac1df8f7515d91d962d3830115c91d8609381088e9315f42c2812b05ed1d168a1891a83f30a843b081f90e920f6c2c0857d0b0a175c2ac856f0a361d146498c8f07c60f9c6488aed02ae39940a0875905e51d161ed87448eb33dfc79882608e93169c180877118d631a41f3872915c907e63b083db0b0215f42d3829b054215bc3a4830118d2451c780801f03f11d263ac876107b61d2481f8aec8e930b0c3c487770536004421a842b0ec20f6c1518b470eca1d243b4881717691e262b7876107b61e2481f8c948f1316a42d583b90bc231fa3bbc76107b616a42d583b919251d8615082310eee01d403283eb07c20fb46558c9b0ee20b0c3c48143029e05543b08b6717d603cc292860b1e2e2ce4123824f188e302c84a808b0396432465247898eee1e0e1f68c768ef310ac0958f19005e10d23bbc3db0b0215f42c285d7054215643bb8aff0ee215bc8a78e650eb2146c1308c9b1efe0f74655815702820bca3bbc5a705420f7c3bb830118d61d64572477787d20f7c1ed85810afa16142eb85590eee2bcc64c856f02ae453c73281410a360bcc7bf82608eef0f6c3ac856f0eee2b0c330841d15ed1dde58185a9048e093c56f8ad509d6425457b853b128d1dc62d391508edb00d40108e988ed3032456747658b5216ac1dc8b8c8e933c5c30283ef07b6169c2d587690eca093c3a48c03192200fc84b84a701ae06c45ef47699e2e18143b3c0d115dd1d962d485ab07722cb23b0cac907da2e5a3acc3db054637123a7c02115c11d360ab8c768e9301648a347458b5216ac1dc473994d6225c08889b28e670bdc384c1d303e51b06199833513b51af619a8b4e8ca3039c2b0c053010514e63fa87ed1ba21fba1c2c3330fb108561f984f6802300446dc8779003600ac7d1812080230e1429c8011033a3e8410a86511f4617dc3de88070e921e74223811118be1582328c0bb0162356c0e2832b011e32c22fbc48d100d14e61c285390bee1d1229cc6510b560e143dc80110b3e02ec058816f0d7a356c2ac81c5092e359c25c844517aa1f7440e82ad0a9a3bcc77284cd0a72205235ecdd510221ee400888b3091e1af2328c3850f720674008859f100a19443a286c10f3637545f985608d831d1408880bb0162356c0e2906509221af621d87fc8ca30e142fbc1b91021158604d811102f90e161c287788a73123c3fe840f10210e1604781890e723e841c2876102221dda1c2c78d070a35ac7d080110a721ddc2cf87210da214d6223848d08c1124e0888e1c87870f0c6d943858126023c1c284931bfe05dc6b244938126023c1c28db4881f12e42498c0086bf167c1af43bd811e0244588421b805e00ac22b40118022086c4154011802202fc01781e1017e00bc0088f19069316b47a5421b802202fc017821b1e32103c0f0431b86423a7a10dc821042b024c3cc41f9841a14720f2c58d0b2e146a011c03b0a6a3b5c3768608802300443c88f5703ca02f405d81f90ed21d9410a873900461d9c10d8351066a023c048831f1abe16340aa8f3e8047079410a87390eca1da405e80bb06060abc19883490046078c18d821b1add0c6e3b4819d0bee1d82011c0bd03ca02ec18183491b521da43b2833103f2085439c8023017e02c4701831b043635340ce81550cc61e242828730842b086c10a431b80ca024c0478085012239147048d851cb6377472c8e2d0396034401d80f707ce0e0c64e421b82161d943b48023017602fc05880bd1c061d8415582bd0cf63bac34390751e5e1574282851f0f1108563b28769004602ec05f80b1017a380c047802f003606240ce8761055627443b6876706ba1cc4352855d0d16147c79785050f1107e62df87cf0ef1079680487a7017602f480480910ca242f4669416b8fba086440e40fd85623a7a008c0111eae1e4204cc091213d00460088099017e02f405d80230162380c7ed851f01fa16b42ae85610fae20f43f58709055e153408581e48133004404c81f9017e02f43c8821502d615ac1de8d20842b023c79f85bf029e05540c48cbd0e7107e60fc855b0162006c01680830f2212947a58c250b121ca488a41f9817a02c400d8083042a0a9a04cc099043607e210ecce90fb5086e05e80bb0162006c0418351042b42ec3c841f983f2026405e80bb01220d4466983bd0b1a3d7441c41f9813202f4016820d01fb02f405d80910d7a334a04cc0110126023c042809101fa07e43a687330fae20f43fd8215063636a43f5874f066233ac6808cbf1a2a341c66d821b043a03541c180f720d63ebc7de809902d10c6e05e8091063615842ed86c0842b004441e87fb0fae02f4048802d107208543ac87830fd60c7c18d87710f8e165c2ed87ab09f2153c0f18c208f071d3c198850719ed1d66578850715b11d3600880bf017a1d342b585570ae50ef605e80bf0ad600b410a83bd22b91d3605e85570e99)) (q (ReplayFast.packedGroup 6 0xa8411883710032105c090805d08621bfc319817317d6160c5ef4633976a2f042c1c5a91efa10ec2d4859d229a238449e84eb09d2375a218c5a90b4e16ac5968b3909d624ac4a488e317da214220bc5d50bae063a00cc149028e04c4218801902de06e437f8777166d00662d581210032105a218c57d0b0a0bc42178b85164a319460b80d1058e3b1a20bc1970f4635d21b8c1f90bae01942c282a305360a841188371161215bc04380d10dfe44645b5816f0bfe105c5a28fc704f209dc5ae8b4d032e3eac0388bab0389105e0b98b4086e307e42ac85d70052078c13080750baa169c1508231082e0c041b88193086204ac86d866d0baa175c0c982c30ade07e4014803f03c601d42c0857d054615641ff83f900c21f4428d80790eb217fc5bb8b0f0f9e1da442944318ade07e42ac85d70052078c13080910b0215f42d582a3053610d428d8759086210dc3199034886316042be851b0b561e3439c8cb31936142461543718542169c180856f012216042be85d7053615640aa813b086210d428d875906e21e345cb8cab0902326a1b8c5a90b5610ec21b8f1306e110c62c281971f9e3c9c3a44417964a1bfc0ba8bae815f10c42094029805202bc122876d0b5216ac39581f9005202bc122876d0e0a105c2c18a311665160e2b78b3d048a160459c8b1f0b5236f42be829b0a76160c21a8b2f0a36140c79888350f1a10dc1624583967a065c2f08b28882f034401480af048a019420b8b1f165a15bc04580410b062cf220bc029015e09143b684170e8a107461d856f192a09cc01d808721351d1601d808700ca31042b78ca70b0709cc7bb44178baa160c2568416815f00a438280650bae0a8c2ac8261162e021c068803b03f201e42ff856f015e3034601841d180e10a47e3827904ee2ffc5f8819700e235d2358c055024119b62d58744871701642d485ab071500a6014824f048e2fd4382829b046215bc05781f9181a09cc336824f048e2fd404785d50b0a160c3584029849e091c5fa808f0e0a17542c2858305460a6c11880ad0ade07e460680290cda1ac6039842b212a2f1418e8c0709562ffc7b38ba08cdb300c2b78c0d181616042be8c050a360dfc642866d0d62083c7f381c720920c0c2f08fab17fd00a604785a90b5601647c683b9078210dc01490728e0b0a6c150870501ae03445e3903d16251cae02f83c08e470174090438b87160f02382c29b054202bc3828bc717be40f41228b130eda28c420e8be48e0b02bc0fc856f0b0215f414d82a10ab208c4382851d0a3601c421582c50e460fe43958c03207a073c5c18b2d00b61bfc0bb8b608e570194020872b048e093c5fa8c0d04e64254603901100f11cae03a872b039e40b45c1805b21b51e7e2ea85ab0b0612ac542472b8bae3024130842f025611fc5ba4723885616a478c8661006a00840fb8c03180e1c8c123841d162d1c8e60685a90b562fd484a8c070a7629f41d38a6c8e0b019414d87051e62083c7bf8035038e2fd42b78c0d04e6022c1188a31180e14ec6214705815e07e42b7829b054219b481e82450eda1cac1ea878d19261dc46598c2b188e326c161837f0e0a1424391478d8ed2248a395c56f03f202bc336824505420a6c81e876d0b0a10dc209831d0e56324c59c841d19491cae3958c95167a1074653472b8e5601942828b1b1822308c88c827320211cae2ce88e512962884483466d8b5216ac6058c0d17e2300c2828945074e24b2057c1f90ade16a42c0857d0b560a6c1dc83f30a3602bc1079045181a30145f882770cd902be2d485ab003e02ba2f2c27720350b162d485d7054615645ec9035011e37e200bc5a90b4e0a8c150801d1b9a005c3c680ff0bca0c040a3811505860b145ba8ba1178e205c06b8f170c0a07e488c8f8d162d0b162d485ab058a005c01f82a10b4e179418082c30f1a04540a380ff003a0a8c3e8872b0f3d1f4606b80d11f1a2c4a395c2a10b4e179418082c30f1a03fc00b872b0fa21f4e21d87768fa316a47be87d08e570a842d385e506020b0c3c6814f01fe005c5df81f9172a1cac89247d187d644942ff8b770f9f2e5c40b8bc08f3f2ed44398b8c8bcb1e3407f801705420a8c2f2802500562f643e780750f3e05823e7c1150f4710e40e245e581921e3407f8b85175e16a46e68bfb002e009401580310baa160c14d87bd178a12b45eb80d70f9e31a43d185e50bfe07245bb8c17102e0b0c38147cf8b5216ac16245e5802e0094015829b00621e3407f85a91b9a2fec5d787bd178a2f5c06b8b85011200fc03280f10f4617fc2f28487070231ac7918c6e8f833ef40b447bd970a15f42c282f118ca083460b81c903fd1e362c285830ec21e323d5c0d70f4f3c5c30281f900f11e363c6802500561e7c5ec47a383f244923cfc5a70b5610dc21c84a68f1b1e3400b85a91b9a03c41508c09007e1e441618129172a1e760928f170c0a1e6e0fc807c8f23169c762478d804a00ac151829b0f1203342c285830ec11e262d385ab086e10e47f747778b4e45342468942877f2fec6348c7b18d6305c1bf8d2a802f0a8c1df82a10536005a297c14b02110a4e5c7847f1931012e21981e0802f007404185a9004a00ac01885810afa16ac2b783fb052610dc202851b019a083c0938017171a323c2408c90802f16a46e680f1002e2dd460484811809) (q (ReplayFast.packedGroup 6 0x3f0c0018aba8527054469e40158a123f6480183c9002a0e7a130cd470407055c69e41eb81b607aa0fcc0111a9107ae28281cb839607a60448d30839709a4034865719763de40e381cd1a6a08c469c83130d3a0c5443c400d8a0a1794001800d0699072603f8cb6835334f40bfc13f028632dc1f28d4682cf04fc69e41399aba1e52091c12313da0cdc50e4123866a0ccc4ee40f393de0cd419989de80df145c882402993d60cdc50d401994a6224408889aa802f006400b802915a201bc0aa813b15f611fc564406f80322b94014c017005205440ab813f17d211fc5b84029802e2f5c014815318e500a600b8bd7027211fc5c2401780320a8c150801705861d94014804f0266020c0a687910b4e0c045c283fb090231aa014c2a10032005c16187650b4e0c040ce85d50bae08c45ac802903262c945c5860f1fb215bc39481f90ee231ec634866d07f631ac023c37f190900a61508017058600643b28e6508761ddc2028790802f005c01480190b0215f414d82a10ade011c037851b0426050416d8ae480df0fe409187790ec9011e2b7801700520064023806f01e6444c58185e115d101be00c82a100de03ce1fc874e80df444c3b282d715c9011e2b78017005200642c0857d0b0a175c151829b0ab2146c79887591efe083c109801f038e011c178806f0876020c5648077890e2bca023c157029e2b24579912f15aa2b7c5638047011603cc29286270bd20dfc1c18aed07162bda037c2d71202101457240178052067403b8167002e05740279113170a121c63540178ade01c42c0857d053601bc00b9153086e0fec162851b0256084a00bc56f00e2005c2c0829b05421e44655812b00220b1421a843705d6320a03bc167005216042be85d70ab201dc2b7817f0eb2048c28d417f829605fc5b240778296169c150802906020b5c16d823103522e5403b8c8700ce03cc2928247049e189c6228c091fce022c0e582710442011c2f4837d0ade28c4657853b194506a62c0857d0bae15642b781230a361d640bfc7d31cc9048e3358021222500a600c802915b6048c6138c17027e11fc5bc412382ae305a014c0190052048c0b3814315c9059e00c819d15f601bc3bb4123833a00a40a0806f027e03e63bb8c7280df17542634029846200a407c806f0246055c5c2860b029a055c5ac412382ae2c92037c0f900520a84118806f0afa16143c8807702960bca037c06f08fa0a4a07cc06f005200642be8585054208c43b28ac915e62b0c179860b158e053c2408afa80df00a400c823100de03e45648ac30c162b1c0a780fb88fe2bea07cc57d0b020a8c2b7842b07f61474041802107a501de59b8b950c162d92037c0190afa161415182a104620bcc3b28b25170a182c5ac804f222100a60148247003245045648adf05ea2b32014c56f03f2093c00c806f0e5200a41df406f8afa160429085a715aa2c0c5798aff0a121e3435b894d087635ca014c5d50bae0a8c036804d1cca052c21b82c521c23e3200cc0f901ae01dc15085a7060201bc16c82d7058600641238029007e08c40fc91250bfe18045bb8fc30c9603ec5a5820304ee14040e4881903d6311c28384eb189630f461d84331dfd03ee5bc8817174903e603b82a10b4e0c0403782d701f60b0c00c8247005200fc5e78bcb10323f0c2ff879a80df03ec15085a700ee0c041618029007e01bc0a1814f01f22d145b880f30f3903e6091807700de050c07c8b8904e2035c014808b007e07e484d40f981ae00a409181cb0542169c03b830100de053c161803f0b3a08c40b38b5d04e207e45b391250bfe180432d8b770c96412409281e903d60c1407c901f09c217bc33d416781ae00a415085a700ee0c04161803f0f4e1492091c2a10b4e01dc180806f0286053c07d82c30032091c014803f16fa2d445e787ab0a4901be07d82a10b4e01dc18082c30032091c014803f00de059c13080190b4e0a8403b80fb0052091c180806f02ce0b0c11881cb02fe2f6c5b88123173905fe00c85a7054201dc07d8029048e0c04037816702fd048e091881682ff006403a80fb02b616ac00b86b102de00a401f8af482cf0b0c09a82db168a2d445ae8b4d01ae09c45a5406f81f60a842d3807706020b0c00c8247005201d4085815b21b601bc16d82c50f122fa46228c2701ae09bc5a540fb8542169c03b83010032091c047857d0b0a0a8c14d813b01f606c418e8fab05ee10e47e540fb80ee05540a380fb0eee2d92091c6271fce1c5a07dc0770b4e0a8409d815506020b0c00c8247005200fc03282310eee31145ca808b039603cc09286271fce17a407d8dcb032e2efc38b8c8681f70df42d485ab01420f04648837f0702326484a8ca280ef16ac00b801900ee03ec123802905360a841188c3503962d640b3816f03522ebc07a8b1518ca1c5c0918b1c82cf01dc00c808f05460a6c1508167043e06543d141678b56005c00c807701f600a403a82a305360a840af84c5038a065c5d787bd003e3e3207dc17f0d6101de5eb80d7005200641238c35039600fc15182910462425c2ff86010cb60c2432581eb03d2105c0b7837102162ebc38b807706b61a8c33e901f057a03ec0b3437180ea058c1b885a90b560ffc1dc441797220dc663484eb18ed09865d48b7d179e035c439401983f215642eb802903c6098400b85ab0546) (ReplayFast.packedGroup 6 0x4ec03f83d91a65009600780151a960a2c69b82871a720a0469d82dd0a02145a00ac025001e005469d827d1a6e01a4698808902fa416c0b38d3d196e035c11d40259a62003c00a8d3b04fe34fc13d8d39060e03c47e0816c802b003c0658107020a00cc5858b09002a34dc0128d4306c20782012c0151a6e0b740b38cb71a7a34c4044817d00620b6c108850102fe3da200ac2dd001e34c4044817d002a32dc1a682931a6601a416e90230cf20b1469c82850e2234fa006c00d1a9100560348d31011205f47ee800f019600cc0128d4303520052012c1e11e3214041ed901a801f003c6a1802b004a000c13c80cd006610fc570400f8716352c0158025000609e406680cf04e234dc0be8509001d0e2e13c838b1a7e041c0828b0b16122184280850d1a8600ac012800304f2033406782711a6e05f4007c1a9001d09e61e482791a7202e41c58d3f04e234dc0be802b085606846a18d4b0a120b121e4c271020e0f2421484b10856352c28f8d370856350c284893684f334c4044817d04e234dc034906b1f7a03c4018827902d90e2e698810501e200c419784fb1f7a0e2a28bc17d05890e2e0b68307071514460258d4289f7196c698808902fa09c469b806920d60f26012802b0006033c807438b845234e21a6c5051a9108a61178fcf045109c61a6827086c3144428c859a84f30c0c1174271806208320bec36104ca00c4106836104e2352c13c817c84e310b41b08265004a00ac0188003019a0e2c1178d3904e234fc10786570c4d0e2e0158265004a0d84019801d00622c2c5848f450716083c051c50f01450e2e1b08265020e34bc395856a86e33f3c359831e86c334dc012827584ee352c001842d0a4909ce2ce8d3284c316c4104851c847704ec69942038866000c14081f90c1507fe140900e8183035c03c40098cb23f0c35c85ff0792002403e400383fe34ec0608cb7000634dc05a826104e6351c13a8d2f040612046a183fb0c1e08ea101cd49018232dc0018d37016a141c1018d430042444213ac0c102ce32da139c0c10e7109860608cb704c219641398d49018232dc0018d37016a1ca404182750042080a13ac0c1196e07fc69d82730cba1bb46a48d4106c20fa42984273818232dc20283fb1a8e11f46a141ff9a92030465b82931a66000c69b826901b607fc1ed83fb1a86141c00742038a02141c77d8d4283ff35240608cb7016a1ca404183591a820d8401090af12420f7c3358d42818335240018d3704e6035c6998195032e34bc6988d3f058e03040ff862d1e2e001c7c186050406140450f4273800634dc1b88d430a0e0f9c007827504e634fa1b8c3711a8a02340018d3701920e2c6a585171a8e13ec8458b931a8113ee0018d3700d217fc27d8b9a8a2f000c69b83ef00fe3ea47448d3f033211fc6974371800634dc33083db07e63504020800d1a960dc427dc2690e890dc60018d3700d207a47e9400d84ee0032175c5ff00fd0b7606d80d91a660a4c65b4273833218ca101c07d07da0f9c6a08f011a8503060ca82eb1a5d000e00180c1196e0d343b640c18182000c0ca8d3301ae01940cc8d3f212e3ea4101842f0bca34e211dc56f1a95080e1a680028183000c06380c101762c2c584803f008234d46a081cf041e08342d882e5025a105a001c203000505f61828d3e800734bc001817c8407080c16e417d9a66065c69f817d0eca196a0becd33032e34fc69880c9018e030405d8b0703b2073c0eb8d351a720c7c1839073035e211447e817d0c8218fc2e586a70476231483b82588007000c6a5871f0ec9000e65b80d706e21dc40018005007e17c469a826d04e6145c69d84fb1a711dc606b837110e634c21fec0c9016a0ff4662808285bb1db41498b0b1612057416982dd09c2351c69784811a851db6063820d03b61d666a1876d1a5e34f40ab87588edb050423e8d468ecb36346a180c7041a04ac319437d87f219821b8c2c3016a031c106842f0426073c69c8d35011609cc28b837d06e232da3acc4811a8d145e3a48d4b090e11fc6a18d470a2e0fe4787474f96ee0baa3a4c5e11a7d1d162b78d3a89f740b41a38f088717019413b85051e3d0df60cb8fd51a650dc60eb81cf0512136401a802d003e0a4c04187451a860dc41e683f71a922d1c27d836102ba0e2c5a1837c8e8b0824018869d0c651ce61018cb68e3f1c7c395c5170e2d1c7e01a804b0e2f121c6a1470584ce03bc69d469d833204ba336c42f1a7103ae075821e88af01c4172859b071e041c22784568ccb0fec6db8efa87a70f6c1f683d30712350232dc5e11a95195e32b80e9196d195e28b8d431a92033c01f83e700f2181c07786791a76192e1338233052918ce2438d2e873f121c1cf46279a7a3f3469a460f9f8a0d6469a460b80da039c06645ef84d63f1a2f2c08b04e23f722cec13b1a79160e0a18d3c8a4b09a41378d3b20ce34e2270c3950cd510c669e82db1a6d105e1c78c96878334f416d8d2e877f141c6a4439f825e34ba1c5c1d7039e096400f911283b7073c69a81db003e44421becd391a6a34ec12c8233119d076e0ed81d71a72078c05c80e71a760964119837d07ee352427d8361119d0df601a8f1886e30ff478c80b901050d3616d8d3c862b25f4041431384e61992182c2d71a790bd63308d4285d7205c69842c5811640c2102c2050e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc144827087930d2c74943c1892a1712101c4cb04050efe35082c887530cdc4b7439f855e30a21c5c5710b750d3600a851c86273ce4004431183e607dc2ac9062860f111c2fc42b38b2e0ad41598d4f2019025604a82351b0d0c161ca8f1885eb26c4175c3a713590b767b982dd0742248216ec3a71ee50b1e17c8f90858b13ac03e86ad07510afe1f582979d0e3fcc060429381ea1882141c08d1f1109ee0328af884f302c405d81c484eb0f44430831680cf0c9c033427380aa27a212ec39507a908ee2aa85511309081e2ac8b3a840b169477b4203874e1dca100c32b031907fe74a8e75060e3842003c0071b2a35fc1198d8e83f3176c1b941eb86420dd20f4c2a106e50036038800c839309bc16241a9855a152c0f3831104321eec0ba82be82ff1554769417d876211cc2ca900c82db156c27e416788fe0b2a059c219061501ce24689ce80cf156489540158b2e1624177400f851a3c82004c32906ed001e0038e6f047238e2003c23d046a38ca002cf9b004228c2001c0030586003c69b800500121c143364003800634bc00a8cb70012033c0338d3b000e350c6a483e700fe1d3c2ff400f801200140598274800f00141358d3f04ce34e41368d4b04d234dc182843c800b001c69b81e9000634bc00480cf002a32dc0328fd3000a00fc2f88d350586003a003c1e90012033c05c8015196e01947e38fdd1fa617fc801800700fe08041ed83c70a020f5c6a1400f839e002405b820c801b073c20b4003801e000c0978431001a350c1df80671a7609a400a8cb7001a350c00480cf035217d2033c0ef001100362c1800f000604bc1618009019e02e400a8cb716162c2407680ef02c634ec16d82df05aa34dc86182690a020812004c1671a8601cc00480671a6e09a400a8cb705ba0194001842b001a352400880cd050e34e40458fdd058a3ea42808b7f1e023502006c16d1a8a02340be81671a8600342808e6082fb00240338d3704d2005465b82dd00ca3c7a006cd4b0012019c69b8015196e0b74006416d80ce00246a58d37002a32dc16e816d001b0f6c006416d85ea059e0338d37077e005465b800904d20b740bf8d4880cf019c004816704ca0a0c69c83db05ba005465b82eb01160b7400a8cb700ca3f1a0b3c067050634e41458d4b00120b7400a8cb71a92059c69a865f0c9614ec33a8d451f5243945bf8d4082cf00240338d49002a32dc13280cb00e20b7400781cf02ce1bec6a08b7f0c0e19e414a82311ec6104a0b3c1cf0012005465b8067050634e41458d4b04ca032c05e8071001e351429d816716fe350402f80370712350c1f3892480cf01c40018b191a8a05b40338d4282db01c4001842b03f20332033c0711a92002400a8cb700060044066842d1a96140c1368718801334ec0048d48804b14ec1894009801e000c00880091a6e07fc21582071a8500260048011000614142838d4b1a860a0412e400980121e14004807300e23322004c0671a96004400a8003004a34dc0be9035019a34e4004827f01163f8c69f90031d1100960e480671a96004400a8cb700063f2c0128d4307ce10a46a2838302da1ae430481eb205a34d401f807c83d7005465b838302da1ae430483e7002216c40f5807c804b09f400880248393004400181c91a6e09f411d820284e33d7c107423b801e000c103c48707820e7a0e4c0671a96004400a8cb7000609dc0be9035019a34e40048fe31f8617fc0e4817f1a85072600a8cb707a607220bec2770022005465b8003019605f40bf8203886a350a0bfc3e70be905f600a8cb702fe05f2033c0110006019a0f5c015196e003c5858b09008200fc6a08d35205a073c20b82e50c6507260e4801581d2352410380151a960044036800303d6019c69d41eb9a6e00546a58d49002201b4001900f1a92080c6a18507002a352c1498d33050e0a3469c8d3f03d63f8a103c0151a963524008806d00060a2c074900e840703a400a8d4b040634ec2198d4900220a4c699806d00060334132828b050e0a3469b8d391a7e07340ed8501040207ae80186750e21076e0748664802b1d6421581eb1a6e076c2f080151a7d07ae3a48d4900220a4c699800303d634ec13f860a83ff000c0e5c0ef1f9505fe06b827282fb34bc00882dd1a76000c03a8009086a1c5a004ccb705ba34ec140827d04f6352c69b8d390a0a3f8c0be8d4307ce00220beccb701ae34cc2ce8d2f05ba34ec13e8d3704fe34fc16382811a96141413d8d391fc63f0c2ff86551e2e0494002807d07b60fb481f8d4082db0f9c6424167800617fc03280111f9634ec16e8b9a80cf03bc0ff401585120c14106400f801e005438b8d2e802b005469b802b001e34bc0b382c71a7e05f40b6850100ce000c0bf84351a7505fe16e816d0a02003c6978167058e072c69f406784fe0a1469d8d3905ba0b1200ac1670586003c697806700621c0c217820d1a7634e414482dd1a7e005479983310cf20a5a0b6c0331469059e21580331e320f6c0b68f170c0a0fec65b81671a760b7403f416d801e34bc078812482cf003c69780f102ce0a0413e827f04f6352c69b8d3f1a72352428282071f0618b45b64167805600960018434802b34c4078816d001e34bc045806702fa3ec2007c033002a352c0128511001e00546a582811a760a3469f82dd02fa34f409f8cb702fe) (ReplayFast.packedGroup 6 0x8de110848d13e908864bb8a250d7a16ec776870d0e161c5434986870d5228d4157830b221e0b240e6826f046e10c483e8a2106b6067c7998ee509523ed411044318b3e108452042378b761c543548eed0e1a29a444a8a471bf641f41ad8537046e067c2184a35944e288c2a88dfa944b40bc4fc4977923e1ab44bb8921144a12242ce4a2594d6246a4bbc6bd146a25dc5128a4f148a294c244811d182a29c2529c16f1441293e3568976944b25dc3568a2492ef247c52786bd146a25dc5298a4106da29ae2dd870d0d9601ca529c4bb02de06e48208a21855e16ec27d8f970e1a1c5434986a906160c348238267144125de25d8a47136206e482085bb0f6a382c386871502161a4c3548201066225da527ca27144615445f34a3593f227dc356855117ce27d2510c0db1af9287e0df8008943b0cdc15785bb17a21c3438587150d261a1c354830b0592411c06d81c88d7b1af44f286bd066e28522a2c6a1083a15124b7c0ed12dd286e31981dc93df02dc7834865870634aa416c8651c091026223840880c7018c416481180c620423fec0630ff9115603184548f0b018c3c2480580c62012052c0630149195603186548eb3018c3ac479580c61e5232fc0630cbd1e2603187888a33018c28c42b380c60aca377c0630ddd0c4e031831293db018c58c441780c6105a007c063001d27a6031915693bf018c87949db80c62f8a4e8c063227d273e031912c9367018c80b429980c60a624d6c06317451bb603186ec932f018c839498580c62c324bec063175525ce0318fec92df018c4cb496d80c63d124b5c0631f0924b60318d4e9247018c81a490780c62f62480c0631e71033603180cc806f018c01b444f80c6113a271c0631dd113762a981e70fc9108622382af09c6108426e84e70df5138e22388670b6e1c34365839f09c64012370c8e711321b8454145278a4e248a47ec38d0955231653783a714fd22fe16b842e91770ca47f248a3986e3fda44dc4b5181d0cc6198896b1dcd225e0c6857f03112246195825a910f1534431442188421f0a3bdc5511be9018e031877a90eb154443140638876018a439c4871be121c64038de690df078c6284613924e2524294894c8b27165c2c685930b32148430981e481cb03940a9856108ed217e2ab849d1849211624d817c907b13540e784f890730ab433e86c31852078c2648e6a906f013c041483590be2382212c5d9084a332a17ac2f5074226ea308c1730c2120ce1198d7a905b0b943fe8456903b021c0468d6490330c8c18b47fb839e1fec873805103ee331c0f8855b0ae520560458087011a362a408c44f08e9201e243847f1d6d20163ac84728ffb171c2cd845588aa1ff2100c1b9097608023fec453006d1fee39481cf00a207dc26891148f0b16543c247f59aee1c8c27e477f85fa16bc3bf47ef80ae07da3f6c3c704391f662a88bb681871ce406187d88fcb16940888da6800309a406c80011ffd02962ee80a506f6070400745718ae216da3f1ced11cf214ec76547db9d5e434472947d9807a035c84b47d58116099c7ee47958ab61e5436f8d4e8fa311f423f8de48f7b16342cb851c8c5b0cac3ea88a50646222443887d111761f6422382ad0f7a18b23ecc48b116a10ec44d47d783c61b0a3e8c55106561f54452844710e20c8c44482ad0b4a1f4477947d586562eec45747d18656133445f47cf856a18aa3dec54d117d1eee0f187cc877f0efc1ae47ab81ca0d623d3d0dd11c91e8e180815c8f3b1c7c21947958f2a13da090c033004204823cdc86f12291e565f181ef09fd1e2636f8f608c3b1e2430e479182ea18423c4c3330f111e3679587228f130cdc43a478582121bba3bcc59704e1088629b82208eef24142a5890889f713ec2dd4773a076297a3b8c8e7110e0444516476d82e2193a082c1050d391d962cf90988eb3045c08f80368b0712d42c1451981da146215fc041057d1d3e2e491308e93036403f466587f219922f8c49b0be109762c0825c862b039c18a418b8542062a3a2c03b1dad1ce60b8906c80e301c483f472b85f243aa33ac02f0ce906962ac81a48e4b021c6ac416b832e03b42e38dc90a3200442e48fad0ba2023c2e6912d04be3dbc0b58c488e3f038c5c847198b1e161c28d83fb0a3a17247e485c71ffa004c5d383f90c6a11fc2f9406d80da348a38bc559173d1c160e88b2a8df7168c6bc46ed864a3e1236dc327149d1ace2d18f108d5b12ec4b646a78b4a1b6a350c5530f7507ee2e481fa8ceb006c4e841a5864e06922a1c4b70a8519b629690848ccb10ac1ec465f86423e1232dc1f303ee07447a3465981be2e4232bc59f0b4a271232ac05b1e9d025e0698096813b08d404e443d84ee10f2023c3df008d09762c485970b1e0972325c49b180118ce2ac8b5e8c5b168c77987c3099242da313c20f1e62135427c46219bfa42cc307c573205a182e88e851e8bf315641508311034917d62d690531fb61c4c14587b6858f0ca416345f1823e0ecc23945e5904e04ba2cec4bb1f15160e62c90e517b914962d490068a3310b400743c1894612e426383c11ae2051c68645178a9225ca288c4b914f514362d58c6289f740dc32741e9864e07a224ac11108c910f628487248867098c12c83231ccd10c60458c4287b3131439343d3973235da144c42f04260a2418b427185e2)) (q (ReplayFast.packedGroup 6 0xff622a84b0869b12cc2ef4117822e066c21d811705cd03ae1b9837505da0a7407542e79ae624f2163c0c90ad507e684e85f8833719b4293866d124106460fc8572822f00442d8811705f2066c21d84410872070c40880cd068604ac39582c703221ddc2b7851b092e0ff4570812102b1066e08b82f90b3e0044173855d0ade15a439589ad20160de4197819a85cf045c17c834d06820d0c38c851f0b62146c2ca82e700220dc437785b5094e1ddc0e0836b13da10c425586e08eef05740b0804f20f51c660088435085615cc06685db12dd0d3608b82f90e320d32393c90511fd1c6608b8e9b0dde10dc4d08fb68ddf045c17c859f00221bbc19787190aba14642f1900b12ee1cb238cc1170dde0d0c1a082f900221c64066890101da20b41bd4719822e0044377837113e51bbe08b82f900221bbc38c856f0ad20de439589ac8e330be41a6c34d08861c9c0778378869b0be41a6820b002228840d78d248ddf10a421b88368bf325fc77245f1a28a24a2287c011120244f406644e18a96234a26bc86d11bd0eae19385f886e30d0c1a08a2086c316ac2e3844d0b350d7e0ad82d902c5066e4bb89fe822f066c4fc835f022e126c2c1843b0aba0cbc2cf85e30e5a1cc435541178e320d840958197093616ac2d8801106e20b8416b816102ba138404081170dde146a1b8c49b0022147428f859509b2135c1f9880486c3126c1b0801114410d862d88011041609fc28e843106c10d7e0cd89f906be15a424d80111442160c20a812b00260dc471882090a1e17c422783ab144917c624d80810766101a1b8c3cb007244ec2cc85f112e50d7e0cd89f9144e04ac52082090b6200441af81e50a36165426b85f10eb21e121afc19b13f2289c21d812b1482082424d801107960fec1f9875902b6201462c8477033a1664218837105220d7c2cf85e10e623bdc52a47318a9a2a7a1afc9130e621ddc1af4a418b62004428e87bd0b2a0bdc2f881290ddd289e2d880111442082c28e851f0f7a0d342ca82f7026a289a51ac02108250eae1d5839a944f3c941f98472944b16ac22789de869b16c41a64a21886e285621f80cc93f3066c44ac89508763b944d8854d09ce2aba4fbc54d1dc9225621d897e8c87190c177488b8ab215ca416c5db0ae50d1e1a283470199114e15882ef05e60d145a3430588a6104c257419b93ee0ac415488950ace1574182819b0f3620b42448eed0dc20ccc70284b51116385c0858e2093ef22542ae8305033616ac2d8882d09123bb4370832f0b8e113405190fa86c313641b04895860a066c44a89f38dc210a47024895860a066c2d888950a36135c2098836912b198441bce050dc120b60cd8305105a1b821b0c59509ae1d6423843058336125c0cd84b90022131c1828569036226b2182c4b90872110426385b1002227dc10581b10199066e0cd855d05b60d841828eec8dc329c41e7c52d12790c1616d85bb0e1a1b2c4f98ae7060a14b485c892a860b0b6c2da8a711f320c121b0c19b0aba0b6c77689f30b761c3436585690ace004422080cd21ea0d84296892b05ba3cb21b0c5b5060b3b944d8854d0dc1066e2da819b094e0b6c2d883cf13ee0b8417382d718ea37846398305090e3a82182c661072a0c141b0866b017203240af81611e163e640e243cf83360f3a3f7c25b0fde097a1e7c5b5094e0b6c1dc89f885b722540e5c48d1235066e2d889f704160b6c0cd84d70a360e4c1e781cb1916285417082d7069e0d8441b83fd014d28562d884d70a3627dc1e781cb0cc20ee4009839505a60b7471b419b8b6227dc10582db0f36066c19782d7106e12242dd87150d520d6c14885730ab2275241bc011088210e406681b102ba20dc0b0419b8b6227dc1058ae103ca0b6c0cd82f085b700440958441087203320cdc5b113ee082c00882db142a05542208439033603324f9c79b066627ca50ac3b90022110421c80cd229212cc66a89f985ba38ba4fbc51f0a3a135c57049058a5a24124f9c88b0eee22ca326c5db0c99072e00885d30ae6072c4f2c0171f4d275684e859f205526c62a6892e9343225448f4977a13a1aaa44ac52d092224aa32ac65508e9222e4ce852d1341220e215830489cf3b9427390d683d70cec0f548118682082c1bc85b104fe0a041a644a9856a27ca210c4a10b390e7e104809e8233046440843999e0a0d6a19bc34301990c2e1558b22855f042c6ab88e6844308845dd891c844323bc11088ff14420abc19b859f07321a240b342378aa2172a110c8ef044225dc11b830b073e40bc53b439f8b761c34157870b0d0e0cdc16481fd0b3e12a421084b3095e12b433084450b1616541cf85210996133454044218b3e108453244a98cfa29a47d989b0861725dc11088ef046e16ec386867d14463ecc4ce42378b761c3444a8883066e3bb42ae8e9b09522172110c221046e2eec5384237846e1af42cf888b09120c2c4ea8d891485275625c848918362892185c4b9142a306c1858a2691172eec52184b920fa125c60d423793f227544f282371dc608dc24484b9111627d660d864e9117167c1cc86a2846f13ec0ce895913ed088611082371fde122435e89f514420db4244888b144b11fc7a64a21891a29a24fac59f144e2854185888b833a15442cf86ab1dee1cb414890750a6f131c2ae84318bb215ca185c5511115) (ReplayFast.packedGroup 6 0x246a38ec0630e391cae246872a8e6b19ec3438f2e8e570b6c6fe839d1cd91c7646e87b511e11bb64768eec89cf1ed44ae42db85b63edc27386ef0a021bb432a46ef864e1932273c52d09ce246a376c79b0b761c2c19a87150d521a1c386867d11c61e04713905920fa1bdc1ad465580c623da326c55900223a6c37782a10ad21eac1bb81af135918d603188ef0a5a23da104c4d1002226a427b8c1d0412031230cc32b0a4914d629a89b8825b3dfc09645f380ae016c0c945eb89a23f6c1c48c1c895f15542a68974818b0ebc0624457899241a2229c2151fb50e2e3948162868b156c3c442e5816e2e42096c20f04fa096a08bc2d305ca057a062c4d1076e2892031c0630876018c08b85570022031425c89a9032204b436f82f1889e0ace3ac8abc832300741db81910eed04b603185b5022e009c2ab80c5097204b4159839d215e2e640c842b38b3e07544248427118d06464d485a9002213dc2ca858f0b121952096c557135216c46fe90b309a2440a062c063032216d408b8027018a155c21c812d0ae60a9c0f782b3073a42240e58e6c8567155c00884f70b12276c43081290e390a9e36f879d09fd04b60318439088206442da8117004e031415385570dbe0dc42d480110522241c15981ef06b209348858045164e1a6c1eb81cb025a1e3486d412d822e004427b85970b12276c0968ff11dda16ec5248715167e1862159c063087200440c889070b6a045c01380c52112155c27f8801073a1ca402e81b121b6122473642a785f21bba062c1170aae0e3436f85a9002216c46fe90b309a21e3402f820b106e30b41c48c8b1fb6358c06287fb0ace0a9c220871f019a3d1c12f84ab0ba2115c64482d303620562153c1171bfa0e242b78d628323045c2ab82b3032107562cf852b11a2109c4294191822e155c03185b5004e43c441b84d506e216242cb82a700220d142b9844103420bbc2c783d50322045c2ab838d0b5242bc0f181d503960bc21a2c34503230e740e58190868b045c03185b5004e43c441b82a707aa42bc0f1865d03960d14178c14305e10d1608b806321e220dc153855709aa0dc4008801504fe0bce2208439168d072e24781ca85e3292477282f312ba42b4088885c854f155c26a83710b12165c17882f70bd60d9c13f8441054d0ace01a802103e22002036c011125a276c27b406380da018c08b82b307623362159c2b303c601b408b80630022114c3ca81ef00662fdc1c590f50dda0d14510438b92fe27041c5890288a725fc4a842f39dca420c4ae42b3822e018c036855705e613e42ca80110566262a1b8c20f21ce2642179c557002213fc4c3892c80db018c08b855700da087e1d8849b0f0901b64bf806c81d74014542406d80c610dc036839d1cda24a2052c54d150d01b60318011022e01b43ca812900660bcc159855709ee165438c8109029e052c6d6406d822e018c17980a501d6087c036428f8b761c3433e85f30af221b4772406d8b9200442ab85a909ee42bc2ca858909a62e640368dad028610fc1a3871c81d703ac10fc39d03233b94095d0d7215903ae08b90af03c616ec772870d12ba42b433e8bf90d86155442d40a5814a045c03182f30022155c07583b50c6a39ac1e9843f08020ffc0b1815f13de087a075c2f3022e155c0088063014a13dc85785950b12134c26a841303c610fc0758453068e193444f40eb896216ec772870d12ba19f4361888517f242b2052c2f300c6045c17c81910762018c21b80eb0b6a045c03182f305f206441da85570c6a39ac39586ef025641741d68011087e03344808341051e029451884af204d03ae031843701d504ae17c834302560bb2075c7350b160be4377811700c6155c1798191076a18d4735872b075a0e74008841306e203ac2ee84ab150a111c85387c28e6b0bcc031811705f206441da85570c6a39ac395801105660dc4177463580221c6409489da83230044159855709ee162426a83710321100e08a90e8841716c42b4820b0a390bce031873505e61234201452f87ee1fec7ed44038b62045c00882b30b5213442ab8d51076a1b7c3fe8dd115090bce08b80630aae354400882b30b6216a426883b50e6a1b7c3fe8dd10f1204a420190b3075a0bcc48289df0a5e18d2179c12905e61fec31a883d8202057a39ac11700c642cc2ab8d51076a16c40f8883d07e63f6a2f9c5bb1dca1c3439a90ac8807018c08b8dd10aae35441da84d10b62004415985a90912100c1fa8fdb041224b43fe81290be63224482c445073a16ec3868735150923fe2a688e68be717cc243862e90bb155442e486d8576257241bc557201a2bf427c406380c618ac48f4811954e097a38ec5570b2e1c723d5c32f06ce30c23c2c9a9002213dc2ca84d510091c662cb87188eef004427f84f9076e276a0e9c59703a5105e2d4801113b6105c806464da1ce19320c8c2ef041e439c14e81908e57155c41e90e71d3607c238ec4d505ee439c79885728e33162417841d383a613e20aec15f0f560572377d00b0022149e74d851903d10bc6179852705e11b8626a87588cdb09f4891462b8a5624fa293c83d21ed018e2da8117004e155c6fe90b300be13442d8801100c626a460e8973041200dc22787590c55018e02f84d10b6216a400890ab07760e342538fef07123f6c3fd863519121c7403182d302bd))) (q (q (ReplayFast.packedGroup 6 0x15740598063086e026c430801d0dd9090e04d825f0dbe018c05980eb00221e540198437082610ec2da8301016a0844121829b120e25fc147903d21bd0a3e1ed90af1e020ffc7508ea71d5a39444328e3e816b02d436f85a9087615641ed80630a0213446fe90b3042a1ca41ff859309c60a3c2b780a312fe3a846878e8316de3942147c55900c6183a12fc8950165090e445809a83cb399c3f741a981563bb2000c0011a1103ae059843f01d610dc05941978a9a2aba086c3270ab220440c540eb813602cc00881970f2a06a4086843b04860074197886112fe018c00880b3013616d418087950066078436f821101d63bb42188aad153a14142818e4c803b0c8c019801d12d503ae4bf80110166026c2dd870d0d961e54019801d12da07e485781e5073a03aa121c0630166026c21d85b506020d2c00887950066078436f8211015644a454e81e580221e5400e86df08aa00cc7fc410d816610ec0cb90b303c637f4059809b00221e54019801d1f1a16d403181a9060215640f283231fbe07e412f842f04460434066855d024e3f3c197800f1fa2042c2f1872d0cfa1b2c160853483f30c8c6a941e58b6a0c046fe83ff12fe18820d4c0110f2a00cc00e86df0ab20c9c1508e9b1f1a097c73389850cbd065e059819708760b9a0cbc0b3087607e4059809b03ca156400881a9032e241c06682230ca9065e059809b03ca07e40d480630b6a25fc180828f0486213c87f8199032e383c0b08e2302e602047c68d9a851f026c4bf85bb0e163bac2ae85e3065e24cc57390930961090e0d48063013602cc1fc81ba835325fc2da80630602026c2ac80b3015606a4776855d04860a44792842f04b6073c3f74243815625fc2dd87150d520d6c3b985f883f302cc04d81e5087625fc32641e580c616d4193832308760c04055834b12fe3bb474985bb0aba1c5441686a9052209341ff835b1c763a34275891483ab16142c941bb83ca147c217831c8353018c05583c8832342548728406813702cc21d81a9013602cc0c8848905ce3e1c1d8817d09aa1be485741a992fe064677289f70aaa234a087c54d10a902d62c780a70e52403204dc0b3087602cc087809b1ba202d40ee8063069616d40f980ab060220d471d40b58166043c04d81dd00c6004405a8329097a336408e81b70a26064a0bfc5570b523cd2087c0b3087625fc0fc90b31bfa078c1ce828e816b02dc05a80b903760d4c189410d8aae134410a851e8157018c476409b8a0202cc0c88dd1086e37f485986c7073a0ed405581e307a607c482e81c7102a018c04d810d021e435c4aa410f8b3e435c8568c20821b258c246828e8137136c05983db00c614c437481a90b3e075447388410eb6237404d817f0006102c086810f0bd107562cf8e270d0a3cec0ea871d10aa153c38041d5a15a172a0d4c84311ae1c744784191a13a3b9424481910352167c41f88c10e020aac79d82bd0926042c4648c15119506a603188c28323018c0c885b5060202cc05481d50486238c21d81a88487018c0c885b5060202cc05481d51326088621d88e083ab07cc031884311ae23dc0f3809b1af506460c880b3087623840d4c993127906460c8859f0b961a6433787011e76018c42188d711ee079c0d48243057623ac10b82a919a1064603188fa816702cc3d3819105b6109c11089250a9a247c25c859f0e021b5c79d85951c4e078c735419181661e9c05985b50dde0b6c00881d50ab2139c25c8191084d139e059862a83ab02cc27383e903a9139e29580b312961cac46842db89ce0b6a377c02703350b6e05986ef05b64222377c0b30f4d0b6e16d884904422494155854d09251956408825a85b70b6c273c5b5004e109e059819a85b702cc3d380b3211202cc031852b092223e42dd870d0cfa3ecc429422180c623ba0aec8ff1dc902ce059822109a20b6c36f8011202a113c2ad89a90566057448f40df81be097a1e7c7892141088603182db02ba02cc2da855904420c8c2e4850d123d02ce0ae82db079e18d485981e31bfa0edc1ce85570b6a009c03180b3084e139c25c860f0aba07c40e785eb0b16167c38d86d71dd641d44d244e78c6a139a213c063084d02ce1e7815d05b618d485981e31bfa0e742ab85ab00c6167c32a84b91b761bbc38d85cb0d221a1471388e712a602cc4ce46ef8b6a009c213c59f084d19562da83cf004e057431a90b303c637f41ce80630b3e139c21346358aaa15344bc44e78b3e172c3428e27135d109e4b0842710ed0f3e0ae86351242231c4c988da82bb0b6c00884e70ab2057425c83cf03231b7c4d4819105e118861a588ed1d250f3e16d84e702ba14043bb83ce8a5b0f8c68943cf8a5a16ac25c89bd0caa1c9c3cd848f14390576273855905b600441e784d10dbe26a480a86ef02ba3f7c0318323002200dc22787590ec22ad20aec4e7079e1bbc36f82db09a240540088559135200dc22790b31bfa1c1431085670ad2018c1a58df70aba16d4180855913521b7c00887590f0a1494234815d024e241c066878981c6097a3c2c5dd08e21224376462180c6156431046ef89ce123c37747778a220b6a273c48f0eee42cc0f184e70eee37f42da839d004e018c2cf88c3084e210a273c4e71dc91dde247852d119e251c471872b8a9e22ca38ec09b0222000a16dc2db2166078c395871d091e) (ReplayFast.packedGroup 6 0xc9c12d8535034a08bc1b4833b06ed0b8e0e182f906f107ee3c6810f0882158429d841503f60be42d481c306f205641a082e305d22d5c179c01b05e514ee2b0878d021e16a417c85c703860de40ac834105c60ba45ab801b168e10a43cc4535864e098c32c837a848f0be4087c10f0a6a091c0c5d0b30a76062a29ac5e3000214d443145e3821e12dc12385c702fd167e01280268a773a6c24ac42d07a112462ab85a92086432a087c0ab0a7626c4246810e82bb044424a410f82ba043c00090b10921125683085b689233f5c365849510850576087815d0922266421d899a821f2f9c47f80ab00020aac7ac8111021d14ee2cf853b000216e438681f71281167e29d88e08b2700042c8d0a710c514ee288807286d30c9c32c836902da165c18c42e58d7a0f1c079422f8db60b94117453790ce14d62aa854d131114c622f90ac8a5718d424890ac8a4f12cc25640078122004404780072119145e2a690cc850b156405b829b050a1952287c447113913ae1d3877a89cf25fc4a144e5874e2a3a271c40b118912f62d08a1888af115c55c4411871e1042014c6c10051126e75883e31d65124e24588a488ef0f7c746445b9d7e0f7c75b4457947e08644ca4395872a3c54861445381964202228cec31d760f9c68c44278a0a140c72c439b8b1616241cd441b8b8e3fa2209c707189a1f0c36e845a87e30fc435d85b6881f14dc2fe440b87460e8454a43d393ce0ccc19a89d6879728c425843c99d7a39dc29d8ec0869b171c1a643b38bee20aa1c5c5c717990d4e65e83e504390b165248da3209a0b12198ce8b1c2a39fc75f8dd30f2236820b9c21d197a0f846b08003066205cc6d843319b7e0f846e043138aae135427e42db85b6402a188c3110a0a141c75243119c9a140c72a4227850e089a16dcd5b0a4d0af616d87e307c20af2173c24521690b6e6948d050a7634b2162cda31a3d0af676e8ed50a7639ea121c0cb200103967528e550a0e3aba039c0e501561524039826113e2091c43e88e7000216e4386867d0d261c5435482af13c2172436585b50aaa2594191850d060227f408888b10836090a157c9690eda407a123c26100e6039400086ad13fa12342db870d0d9642e421d89fa81cb0984507807384c2239c00082ab1eb201cc0728855022224ba039c26100e6239c00082c50b721c3438a867d0d261aa412382af057a16a428b80aa858b0984039800121da25d215ec26100e6263405542b993aa16e2157c073213a02aa039c0010b721c3433e826111ce0394157826100e62152072c15f000216e4386867d04c2239c6ab810b1b5e0aac2da87df157a111407280010b721c342cf80ab1852139455142af9f6624ba100ce6504c5057e1308940823315440554073800216e4386807304c219f4157820080e701cc2ad8119000216e438682610b3e12340af88e680e700042dc870d0d9604641308073155d046613082b7151a0cac2da8d5502310ade130800110c61544557428f9cca33d2141c43b004d09ee3ca802684e7123c51140e5881e0c04072425f86463a7c139875882bf0aac12f40e58972125c23b815f01ca0e2a0afc4971ace058c0af8451036204ba139c2b7044a3c72130c001110d097e3658447200a115c614425983ee1c32123ce2711a60cc44844119897a009c012879507621b7c0f7811884872b9c754421f85721d820fbc5a5211d07962e48a1a83b3169477a419b8336184a04ec0d10139075e26c82608393022440e410585c604120e3c0651fa506ee2a586c4807f00fc16241a980d60a0a093c0d904f503de07b87c0823f0c9c38b40eb87ce447a06ec27d0c4d0256148809481ab036c2f740b58b4a2232059cf81136502ae00088628137042c44d4001813602cc05a8559043e02cc21d800105cd00961d890ae800302cc04d80b500020cac25e80250b221e82012c5591eb5000607580b3087e02d404d85591b26000419382a11d36079400f8f8d0755000607580b30136140411883db00c616d418080ab0696000414d856f1d2e0094724851f01aa0fec71d8d09207a09146cb8e7101a20722012c42f041a39c401a81c71462009474840d59d2e182c7248e8d09d61ada000c06301d6026c1a580b50ab202cc6c980ab0b6a0c0421f850104620f6c74080dd154e365c06a80010bba20b4124855d1ce206a41338489023e07dc0e381cf1582392208fc3b300b611da000caa71d0215641188655062210bc028800081bb018c075809b069602d42ac80b3015616d41808e81087e140411883db01ba1774416855d0352122408f857f086609646cb81c703ae035472482691581047e00f83b3086609cc23b40dd9d0208c432a8263085e0374000c0011c9103ae0598437087e10ec05a809b0b92047c50d80ea823f1564008850f130a06bc85240eb813602cc05a80630b6a00441808127053615bc0dd80eb07960fe488e83fb0f7a0c740fc8247044a047c2278804823f047c0304127864610dc21f85591b26004432a8223044a07640fb805100b6049a0ecc0110ab210fc21b826304e60374093c49b0d1e058a08ac12721b103ae217820d03b20c7205ac0eb013615640598063002210fc21b825f0f2a1b7c05a8e9b036e04548528861051a0684268820d13a6114a05ac0b30876026c12f80630b6a0c0405a824312fe02cc04d80110f2a)) (q (ReplayFast.packedGroup 6 0x376a0e3c41d1c9d00ee0778e4704da03a467a80e31b0600ec04380cf038d143e5b48b670bbd0bee2d285cb0d321f340f1820515d60a4410b82fa8a1b2f342ef45099d3610b443043ab837e12ec19481a50be60eaa27ec33511dd0e2e3e8887085f7156444842f785ae194a106c2f712bd01160f988a11815003e0008eee8017008401780350b92002c17d820d0c2e01a465480130c6201141a58f6d0486180c046861b06aa33fc3a78f6304623fd40078ffb1ef508362e6870320a2083217dc5c9010602e47b5838a83d716bc17d81eb1ea113be26885ad183a1edc065828b1e32414a123c6cb0cfa091c6fd44eb83c604020f4c1c103d112a62d885a90b9203141588b56892300046d7444f88fa121c6f7443d8d521a1434c82ae884b07bc4f44413949a0ccc51441c186020704852440383de07b401b43a98752259a1e5c96d063d0ef61968709063d0ebe2ab8386872b398c23f8dde870f41bc5184383929a249c3f6885681470a2c89180a305a607521bcc06b011a3f72115c1dd045507d61bc84bb20be17241928c3f03ea06e42f9437983ba417a1bbc34b002509a62d28da681d7036413480ea861716841854373870e11ca1b6ca6f02e622921a2c55b0b62354438984d10a5e100c1a2436986d20d8c5de436b9efe43dc18b43698ab613540f684fc86c7165480a844e81bf037c32a42f18972125c178844f075e11ba1a1c5571f0e21144d486e0867716c46fe90b30bd6017c880431384ba3d9427b430b8b4616944dd4307822224c217bc981022221a2179c5a108250bb62d084ea85c7122c16341eb85620cec76681ea858f111c37d42b9818e0b1a159cf9d06e90a9e2c3901c84e707cc080422f9d72142472f40b5899602d2104c30b032f0824031886304e6001c117819684e7153413985c90a9208bc00388ff213a22e45f683230a1a2a4a139c54d041209cc031822f000e16e447f88b904e309c451e4273845e04040038a6284e31c3438a867d0d261aa4157424782220b0427688b0845f043c104c10100e5062e6c9820882db176c212412d8b4213ba095c55b054d0436150810c823f02ec1fe403f87da00fa080c0010202047c1508559036e429419790251ddd047e08f8875000e065c43141298aa214fa08fc101034a356c0e190a5088210e47c68985003e047a087c06310e904060008007057102a60db8008814b007c10840618652106a012c48d04e5001e0038061004a0ef43ca8e6b021e165c2ca898a804b00942c940618202001a012c0070b6a0a0a00ac54d091e29e2003c001002a009400388630a9a2eec2478a72800f001c00a800117761cc44334007802a018400085a9097226f44318015097200040038bbb092e16dc38a86a90a9a295c4fa8a3680c3000400a8e6b00c2429c433406189a613542ca82b31baa218a00ac001002a0184431848d21450186000801500c2428c4334061800216e438686cb2162401200ac0150ab6001c00085a900c216e438a86a9015204a40528489096604ac4fa843b04e504ae21d836c82530c8c1a680a5814a218a054c48d00c300542ad81290646018477280a500023b942db870d0d964014054839d09fa132447f85b70e16057428781d880c3018485740a9860e15343b8406182521774000812b002a04a419180010b6e1c54354800710ce01840968015208e0a4438f8d1d015104b62a68a2c82570e742db870d0d96387c22f4129a15e00042db870d0b5200542ad834d1dca1b2c1ce9005014902a60008f4111b901862a688e7111e05745284015a15e0e74000812b10c5001e8598061004a001c0db810f05f20184210832907b60b0c00085a90aae39ac0c5843f215e261c00a841b06e204b433f858f0b2e16242698513076a12a40c4892d1e2a0e5409b85f710c23b647708e691dbe0e0c21e400780c200940b6800706c604a42ab8e6b0152165426983cb097d07ee2ca858f0ef1001e087816d00c20d041a18007144105b6859810f05f200562ab8e6b130e0dc400a41298876018609482a10b261444030852b015504a62da8027021e05b4859812882db05b4288859282db16d40308fef021e018424482e903861774263406180c204062da802680c342cc030407b82021fd2030c061054207ec03082a1215e05b4123822f21561e34030910706aa043c16185b5054a0a742b0820f21de0dac176813d1ca2383c739807b1d2508be12390ab00c2043c14e820f045e0d8c00a8e6a845f155c00085a9069a14da0b6c061021e31f478690ab0625018685985b500c2167c087822f025304a417c855b064e096c0f485350626180a094c55b064e098c09485890e3e05b2117c06103f714448538ee4815316a461984f880c316d4013810f00c2156c193825b05f2261c0f4833b0c0501862da810f048e07ec4c3822d00c2129c0548615119907ee190833b06e504b638c84f8825331f4112855b06420cec158812d0f660bdc09d90a480c308bc2ab81fb021e16a427e858f09aa0da4030832704b63c6c30184c306ed01862d4810f03f613f42cb85890b1e16541238271025207ec27e858f0b1216a42ca810f0b2e091c13884d509a600040e182e30e760d042ee80a908820bcc0308137098d0bce179808280c3018401b8dd510cd0da61908a9085d30be439d41fb83f608be194849083f7155c855810f03f6) (q (ReplayFast.packedGroup 6 0x6e418f832c81ff16242628f3e81cb155c07284a3184903b62c1838711f9039600390b301da03944e240ed898610e4182852681cb2aac2d281c3129a29642af84cf0a9a17f45e1832f066622dc10b84f1147103562d48557069a10e4261850c80fb01f410e40d181a20fbc1f28eb881a314b468b40cf889e3b6205bc33f1fd502b624480ad0e1a16ec4e240ad85620aa42448693134e267c18689c510d626dc03184fb02e243e204ece951c22389473a8e850c223672023c301008d025e18887da80fb25341e3892680f30744794405d91422fea023c03b008e253202ac94d13c600fa024c05d008f4344072403fa2523a5201ec0b70502455201dc03b00f2392a01dc09d07b601546e3805d19ea00f401d860100f900ee02a8dc70092394422e805d19ea011c72783811ca600fc715803b1f1e10746c18aa702de025c55f4049813a0fe4024409d8092027478c802100f2392c0238e4f0076305c60c841d019e360a04ec42b009101e688e804880bb1ca472580471c9e01241fd8e6508d90126726859f0092386c09e81608093011c72780551b8e0344725804900ba02b404e83db080a0fe467a8e4d01ae01e47d48378819f328456b8f8d0afe432a04ec05d01a2392c0238e4f011a033c6c180d5013a33d403281491fb9035606b828e819f03447258047038d027605680471c9e39946c18141013902b672880d11c9601546e38e0701ea05c455f86230e71017601d80ad19ea033c02e8dc51c99033e1fd84050b3e3932056c0ad04ca034472580cf01da035472640ed87b600ec1fc842b1ca2394c23f80111bb6051406640cf81a2392c06780d100ea099402a8e4b033a00ec0768e4d08562b8401780cd028a0562076c0ad078a03565b984871bb60354723856f0622394a06ac03b04d6099c1368e491c86395404881a081a303443948cf51ca60f9c11a40d181a201546e380ff007a0a5a068c0551b8e05bc0bb871f1b05025e07a8e06809b1c4406a8670808f011c70d813306fa0132023c0551b8e03b47258049026600ec60b8c1901a2360c214866507b239341ed84051ca6025c72a8121008d025e214856d1102025a090c16519e9034609980ed02a60342076c133024210a41ff80ec828b01546e381950a6e386a099ce5108fa4254726412187ea1982076c04d07b2386a068c0551b8e381c0ba8cf501a203d472582931ca20df43e587450bfe0c240b4409d81da376c88e8f70812f28d47c6404d80aa371c70380f502e219140ce8e4d009a33d406b80551b8e381c0b881a2809b381c21480550076101422184c1012e360c02688971f19025e02a8dc701ea05d423e8e51098a386c322809680bb11f424381911ca101560998e4d0856061478c81331c9a051404e805500ba0e4c6308120830b10ec02e40c1808203020a2d11d1c9a04ce2cf809d8a5602740998ae31c9504ce0998d830a6a071a099c03b00aa2c8204ec4a100b9015660c8c1700ba02746c1803b00aa228a07fc72919e9027670381451c3604cc67a80ff1c96025c3238fa90e8a0f6c0c2809d1ca106162358bb3026e0e240b0cf711bb5051602e841f098a11fc728413381fe392c01d814d080204cc0a2816081ff03fc06880d30a7633d207fc05d01fe39440a6816f19ea131470d81a30c8e05267d4908b1ca503fe07f8ddb08ce381c1f587450c0a192404b81311c3503fe2408e4d00ba1074727843b0cc1017620a805d1c3605242e284e71ca1017672982571b0603fc0b781851c9601741ed85931c9a0dfc2e08e51029a33d43a286ff0bfe08c43578c851caa15bc0fa8e468b8312242e2841509cd164e0b783f907f6394415f8cf484af095c07fc41501fe048451840ff8b82360c20a859301fe17046c1825780aa32845698c171832095a07fc0ff0d6117060c281c71c95164e6ed85c10b2639422e0c05d07f23dc20c2c05d07e639341ff859e80bb170402e81491c35017602e85c1082a048409b8ddb15c23dc202ec19d0bb600ec60c805d030a061c1038ac480bb01747258d830076107485f8a6113da393a2edc5c1082a129a2e6c2ab0e6a355a2e0ce51082a3fbc728803b0b9a11f43318e4d07aa0f5c2e08021019216bc0418b008b9b04c42c9c47f1bb5017602e8e4d0b26167e23e8e508b2704dc6ed8f7100bb105402e8aca82c315840b04467826633d220ac4671c961054727803b023a2c84236c41d1b05105601d842908863e94233848918b21052233d0e508d611b42338e5300021714255893a846b447472641f5846a08f472181f51c5514ee0a28e1a8a6f421c70345338a020004299441f8262376a0c8c1411bb500ee07180e91b0633d43b380e919ea00ec20f911d0321107e67a8e4d07ce394a0c8ce4b019f0fb4729409d87de394a01dc09d01d200ec0c880ef1c8e03a467a803b013a3ea403280cf083e1f54721441f81723ff48728de918b2392c16e855b221500ee0718d831c9e00ec726841f07e603b201dc5ff0d5e00ec72a911b0a0218da20fc441123d027604e841f1c9d03b620e8e4a813b03bc72380e31b0603b470d80e919ea00ec72a809d1b8e14d61be852a883f03b470d803b1caa03bc72380e31b0603a467a809d1b8e14ac1fc8dc70912038c6c1841d083e392c626844108d6299a04ec6010c1a05dc3128b8b013a38ac1188bad1c8514ae7268487026e) (ReplayFast.packedGroup 6 0x2be2a686c4807f02bc00788e1007e0c04730810d141a2974095849d10be078c1a588070ce504ae506800f14ba240c2ad88e10b4a24a422388390d461cb467185730522411a086c00f11c239840578913025624a4481891f0ab6398486788f5069604cc2d284c90aea39ac27b883903c60e7434486c3021a1a0c24489828267111c17181d9073a19ec3eb8fe0825723848678903015e003c01f8301093a217c0f1834b0d8619ec343810d0243283c2af8970821b201c16540af801e244c19a88f480b3283419a8a5c807f1b7c108855b00e6250c2e285bf0b1a162473584f7015e016401f80291032042612284950ae501661a58453064609d402c403f807e24fa057c3f50625003e16d800f05fe250a007cd5b015e3a6c2ae8109214a0cbc0074109835e2742057c5b505420424090850901520a8474d812b03de1b7c6ad83270ab62814850810d0f2a0a1c01985e7015e14941fe84be82430b6c2da8509038104261508d5b0ab60d0c850850903d1041617c82da81ff079c266854f055a086436181df0d02103437a854481db018c2dc40e583c6065a067cf57015b198c2ab8dfd0bea0fd41c484ef0e25027619382a1079d01f664d83e11925017e21e85ca802710ec00984b30aae017c1d784aa80e3257c4c0820d0891017e226838c80b726141a3807280b307e42b94013887601f40098587092e155c2c484f7215603441ce84f903c616a40f88c3700b21224000876511ce22b47df8a8680b316a400985870aae162427c807d092e10ec27b90ab01a207c461b84a3073a078c24489c510ae3efc54440578aae014e2c48c5a802710ec2ab807d092e01c402b84f909ee034485583bb0026014c8058f6280a7017c17c800a802701f421d855700ae13dc27c805900263f342f5849701a20eec1c4838d0946014c02d853d0c5e185c00085071551016e2d4859b05a20c02009c07d092e10ec2ab805700b230b4009838d0b52166c03e84a30602155c27c84970876009c0f1893b0552122400085b70e1a19f415d80ac80b3155c02b84f700fa125c21d80d11e5642ac61684f9094601c42d480590026009c6bb81f100b630fc12a824d049204e404e80010c59016e260807c80b3155c02b84f700fa125c21d84f9071a128c21d8f2b00a601c42d482831aee029c0ac81050b35015e03e84970876155c2c784d500ae200402c84bb0c3207c202cc05900b5017e24b8557100216a40f883270d35016603e84970aae10ec02b880109aa01c40a7805900fa053c09b85a900ae134402f81fb00e5017e03e810b092e155c21d880103c6128c24490fd00be3eec544405f80fa128c4e2405b80fa125c2ab843b00ae20040f1858f0b52165c5ab84d104ba135426984c9071a128c244805300e2016c02f80370f9e01cc06789b5140a05cc45740cf94ea28140b9836d10fe0e8415582e280bf134412e85970022033c2db870d0cfa1ee4008809100be15c4160831d01ab1ebc3a040cf811e200c0b9875480bf3754459882080b7163c2cb855710021354269838d00b600dc20b8d5b1baa218c410405b8212050c02cd00b03e1015e03e84a300b2155c27f805b00ae0a0c21d805300e2134412e891d02e6213202cc07d094610ec013807d0946017c02c84d30876125c5d98071000e134412e838280fb155c06780d10b123cfc2ab80cf01a210ec01084d107aa01c426384b90976035400390af0e3e2ecc03e88ae81ab155c06780d10876008426883d500a607bc02f82c50c6a02ac49340d1a18213e2067c43b0aae01c426384b90976173c22080530b52200406784f701aa155c06784f700e2131c25c843b07760e2479590ab1002110425d8f8d070e014c33185c51e7e209c1b882ff0f1a16340f881bd0bca1a7406382b91f9e08a407680e50c3a03442288ebf0792397428288bc81db1af46af889281ab0eec85581f10f1a056c0b180d506020b7c16a838e81cb0d4c1e140cf80e210ec02984c7097612e42ab88010b12134c79f84d107aa13cc16280cf124d03566ad8e9b03424292067c00104c2033a029c43b00e2155c2d480d509f242bc2c785970b12014c4ac8b5681ab10ec02884410105033e4738ef914da057444c40a38abe239a038c4c50aae10ec261838701da028c03880cf0aba146419780ff00223bbc41040cf8aae130c2d4838701461744038836501ca11042b9824d1b85028e2ab85a91e0603540b581b50ae501c60518071038606e42ab85dd087603b407f80e50b52033c0f789bd0dbe092449d806303fe3aac01287dd05e1033e03c83bc814703fc2ab85dd087603b40e18073127501c62ab85dd087603b40908147027606c41b780e502a2177421c843b03020ebc00984410b52033c2688dfd0bd6017c88e81cf00e2146c0f8856f13a2028c4de801104360cc422c813319ca11fc89041338a0214e41c2838a819f048409d836f01ca03fc2ab80cf1e6209343998300819f155c21d8e6106de10e407f85730ad60a2c18081470276094c6b380ce8243051c09d81b106de03942ee843b075e03fc2ab858b0b1212ac6b384f70266017c88e8573077600bc4e885b3019f24ec0e58063019d03fe07285570b5203fc27b8439098a130c88e86630b8a3cfc2c385af054e412c099857307a22184090813b137a0516476838a8243163409041338b1a0b9c1268b530243))))) (q (q (q (ReplayFast.packedGroup 6 0x7b41b180c50b9e33342cd419580c6221c3f340c5800e07b42ad81e302f203b4386867d00c60d8c06280151bfa26a4656846b0f9e100a0c2c5b502fa009a062c4d10b5216c406281850b3506460be833a830b1664154879708e905f6268817d1cae0e740bc8007206603b4386867d03c60aec2bc86cb002a117c0c0c013125105f60be817901da1c3433e800703c60aec2bc86cb002a37f41ce8531116505f6076870d0cfa001c0f181790582042c6c985d90c9505e605788e680f707bc003404d8b5201ea002c005009905c600286f6824f00140934139800a426a092c0051f71041e002861e81e300147e3406d800a3de2006c4d1201a16c42df85b101e2018c859852f014e004400684d1075a0ed44b98c8909ea04e403685a90ffa041c2508aa0801b0f3407880110b6216a426883f5216614bc05383ad076a25cc6448107125a075c00682ef051a21640cc8a1481e3134473584d102e2027c751812507b614043fd8d11085a37f470c8ea922361ae430480f1011e1d146ce40f182e23a8c1ed8501024a10b46fe8e191d52446c35a8f17076a0eb4268813918f216a449680f113bd05c6268817107ea40320b8cdfd07623aac2e1801309cd04962688d6307e64032083c107107903c616180f1020e04946f141638a2a083a07bc17101ed05061d182ea80a3399402841039f6604444bd40a983ce0bca04ac5b90e1a19f43618885012a28aa04dc0010b721c3433e86c303ee28da04ac1110a45023619281028117361c04a82391c690226074808b01123a8a045c08300423c642b08e9d1cca3674214841d1d51022623e8eab0282121c6f14087860e23a2042c5a30b9500160468005105e004c4124005800a02141aa80af00e50216002816301361c3404280a90112019c3c086f10cd2021c0458c1302fa1e92044c6930c720224046c1190009022604480870f7e02344048bc90e96199c2a140a9800a0464409408d8f7e38043f0408582f2023404280a9000a001c00985570302092c04e418195ce0722054c0050002001c0448087087e2a9c6b44085800a0a842da80850152009c19e833f14410236002855715ce023403c8006811b0014000808d011639f20bcc18100261c343498e0111c1026e00280730fe2004c3f980050fee304c379870f01d9001604d8757010e022c0bc819d0efa001431e840d00261e040bec6a10ebd00160028089010e05f43ba8bc90ebd05f60be84a318d905e60028089010e05e40c287630c763cec0c881e31c4e1d7a0c8c63b1e7606143b1800502fa1d7c7d98f3d0eea217c3c04005800a1cda04dc1910136203a0c8c09b1036004c04d808d01163e7c40941859eae05f20bfc5a1046d033e2598ac481371e2c0bf809b019e0614044808b0f5a0c3c3d84185819e05fc046808b1c0206147cf87e0830b05fc0678e010303004c48140cf82fe06040be808d01161a5434b86f50c7e304c2a387870322061406787e083231efc0c5c01311c106160be85ad0112021c5e48185101235c441141858112022c2ad871303c62ec20c0c00501120234045873f0ea206042ac86950dea304c2a3874b0f0e1c4c0f18bb10e790606002809b0112022c39f830f0e8505fe191817d067205fc8ac84b3104905fe191854d02fa001419c8089010e456425984b50e8e24a462988e082fb20a400988310b4200143a9808b0f8a05f477887a882fb1f140be880b0b56207c25980131062022404589bd0fb21fa20bec0050ea605f43e2417b97ee09ea002c78f0136319c0bd81dd02fe001417e8089011a38320bfc005011202341a587f102fe1f2419a8e1282ff00143f8834b011202341998e12800b05ec002822b045a032c6ec400582f60014392417b8656156482a880e8137026c3c781478946273204dc80f0112021c04d85a7139a2384252849d0ffe24a433380610e8e2f247a190b88137171c04d8753096e1f1441d81470fd2380434a86f5182605fc41841478136272c3a9409b8f8a022404385a503021ea40c285cb0e42314c32086c9101605ec0a3809a830b15543d4418182fa019c405417d8112021c629854d1075051e1ce808d028d05d61a0833682d305a447041738b920dda0b5d06304c5056e01b896d226900260d58008823b2d645ad85de80a3098c028865a81570ca48634015823a005428880ab091e00042dc854d023a00540b587f9149612bc0ad8adc82d7005408e88e7097216ac2a880130d5a22e484e89bd04e1047608c848d023a0984549411d802600564bf8001002a042c08e80e50a46238200ac2b709120004431817d002905a680f890282cb1a142bb4163800216e20b0c5a5040a1f342e5829103c61a64767825a82bb152c055415b87620da20a4c2b51315051e2aa895a81830fac060413989b20e7a099c5b1031504ae251859c824304ac0908c67123d04ae48f8133121a2124090876b0ede209c47784fd11b604e448d81111f66413c2e6867b0cfa067c77586a320ea0d6c13b8f7909ba04aa09cc8db02662434090882711de128c25c81391836413a09cc1210946042c60a891c8267048409984a3123d04ce4e681208257004c4904121924e0984492410da18a10c2057c063110d00fe007855b015e00fc6fe90b30bea0e2427740af920623847a585890b5a39ac0f1810d015e04844f540af815e2502086ca0d1566) (ReplayFast.packedGroup 6 0x108c139803c808b005409085a90b560ee403a802d00f9010e1f783eb192500fe64883ed195500b6016811315e500b61ef83e715d9005600a801b8bae161474f808f003602440168e99221a090417c801b012200b40478e99221a16a46de8101008500560778047008a011c00a85a713ca00fc00b8793166a3f2c1cb8769129900fe00b803e808f10ec2d482b6807b175c17c8043053e0a640ba81af06e9005601e801500020fe4655403d807a011621d8045008e16a42d38017114216ac470892915622adc272844a808f169c45a40458b52169c00b88a103e610ec14e81dd04562fd422b85ed00860d9c17c8bff156e0ea407f8a3a807b03bc02289e50b0215f42c285d7019a248c13f803d062e169c2d5801711a901164f280cb0869010e2d485a703e6017201fc5a90b4e0112005c17300163f2420c403982fa172a017c5c9011a0772015c5a10d561a24265875d09062ff2013c1570111008e6c3808b1066364200cc24f0201003600c8a09001a42ec17f80570b7d00667ab8013001a00645988557015a00640068fa7153244343c985b509b60f6c2528f4b00f630942c48f631732034427b8b8700f21bf409784010716009c0798023004a00a623e8872804f30947b183ca804b140c22740238bc2367c69380231db9006600c800d0aae15cc7ab80ad085a074c1e88861063d006600685571eae02b400c82ff141242ec02985be803300347ab834b0aae15cc0098019094a3d2c61285891732085415c80248033155c2b9842d00260062012c12f00520e2a00cca610ad5003601280131eae00fa003c0130322004c012803b0dbe156c003800d06c6238451d8f930f9a042c0f1913309fe0edc3e789da801b009400780130ab6238451d819120261aac2e58f930d461a1434c8019055e0ccc3168160800f001c05f80b10171001e003802f017e078436f802b0036058c009800f04f202f405d803b004a003472b85970b12009c203834f0c85009e05e80bb069e43ea006c0110126023c015809107620ecc39183ff1cd23b646d08e7f1c2a38a476f8dd301a6010c13781cd01ea06a2003c03b004a1b7c009855b0b5213446fe90b3000e16c4068839d03c6003404f851d0bd60fdc1fa85671b2644dc01380950072166425840278ab6364c1ed84d10416004c118816f004e023c00883b321a5009e4cb8344801b003c2ad86df004a00ec00685b109a2082c6fe85a905a60b5c01384371b26011c0258fa302f5012e6fb859b0822086c08a8a20808f009401d8007002642cc0f18dfd073a156c26880d10b621b7c2d48046804f003416990b309a2078c6fe839d01a216c400380130b52009c023caa100731ff41b083b3008d003626880d10b62082c00390b31bfa004c2d4800d0bd6009c3fd804b154200e474a82e1069e02ec3fe40399a222a8420985e11d5e00e475190e507ca3814884404b814e00342d884d10b52004409984a7009a045c3fe8aa0807700ec0f7800f004a0c0403986df00260d2c4f18e951542004422a83af096100ee0078025060201cc36f90b322660844269803b129a0d2c4f180551d2a012c2828e96808f1f1c4068fbf0ea900960078013004a395c023805b013217ac2d685b100e6250a04cc025008e016c72b839d0ab613e40f183230b92003c0098313013201cc06e80b3135203f46618109021a0c5c14d858d1e7e038406280d481fb0c042538fef20322532059c3230ab6034427c8109016503760078099008e320422980b98026110a04cc02505620c742ad810909f1016e19186df00b60844158836a80b7156c0688e5706461b7c02d8cb5085e0c5c059838903a9016e2ad80d11cae1b7c04c84a8808f009472b83ad0ab6034427c8ae706461b7c007804700b6109408f8285144203f41a8405b808e00940098f8702d5011e012855b09f20c8c72b83ad01a2003c33a896d0f2a3c74125822321be2882012c5971f9e003c02384530b2a2b9c7ab805b0962009202dc3230b2e3a7c2ca802702921e52012c5a9137a0c8c2cb8e9f002600941a184be804b16a42688047001e114c7ab89bd01720cbc2698ae70026156c1ea805b0912129c23490a1215e0a440128109030a2a84538839900c60af452f405b8192003c05c8013038a16a44de845309a6165c2ad842d0ae600941af825f097d011e2cb84d10b1217242d490c309a20c8c2cb82751d3e162400780130ab615cc15180dd120e0d1c02d90bf1e96011a06ac4890302062c7df80d48323153455b41858ade156c0c28013214106161a18d930d7d05ae2d484bf1379025600981e302d6018c04a88e082d7004c55041058caa399c00f8f8d02d5003e0828013001d05f619a82ab0d521a142fd835b06ba389c0b88f2e82f3018c43140e1802629740f180130522283426f88e0818b03141ce8557004a038400988ed03ca0c9478e82a90b1a3cfc2448181088e1bec2678940818b155c01280e109ee163c2cb80c50bba0c5c47640e19cc2155c89c8013024215bc228893f084e08ba062c5570c322e1c06240d58026213a062c4230ae501ee58280e10a2613fa012c65d0ca213fa003c1850d9a064485981ed09a201ec003817d02f203b4386867d0d8600942d485b10d960aec1608579055203543fe8dfd073a117c515400782fa0cec0bc80ed0e1a19f4268800703c61b0c0ca85a90b62)) (q (ReplayFast.packedGroup 6 0x14e001841a809b000c61b404b800619b2023c00311010116001869a8077000c2ef4001807a00ec00080130b2100ee01e85b50075010e18d82408083411c1198a16807b01cc139803d02320104021819703c6124450540438006156403080108083000c02084bb21c601040df83270086042c5bd8019014222ec50f859d091232843d54043800216e4386867d007a046483889dd09d641e2020c03d023200040cb81e31b5e221c509403d8232238a016c0130335004601e80430056004450489288023010409083a108b200ac0088329036e0bfc1bd802d07720a840f9893509ae38f2021c02b02560042020c02b217600f648888df007a010401a8551007900d62d28034808300ac7ab88f2807b00ac0068a9b0056319c008402d801a00ae49c82611275005e25e816502fd00460168013126a237c0168017007a004449d8827094623cc331802b126d00f6008803d005a1544020403d801a154449a401b874a0482008c03d00220984551401180860044076801b008a1c34123815d150d011601e801101da1c3402181291151004601680130021010e01681190085006e08c802d008600b4009802d0972000c00880ed0e1a19f4016819703c605e4361823b137a006a021c013138501060098aa4807f000c4de403d802600b6470802d001a24f40168f570aa2005c2d28a01006b00ac01c4017802e2442016c01711c22a840398a9f04b203b2008c01700220464501401b802628ca00bc035005a005c00d893b01da1c3433e819703c60aec04d82a9064231f40e88878806b00b400b801b127603b438786571e6e255a016c017215200b400789c3003624ec0878016805b006c49d80e50135006e8048017805a006c00b811914060004104402d805a005e00b893a805b006c009819703c600046d78a008037005c4e281190316270a00bc9cd0946282485d812111c2229c50081031251005634f86d5020e049403482ce80230b0c039400581b601b2001c02d000a004400a800302a2055c2ea84c70ff6006c2d385ab07f6139c00b401580060014202801b0022001400a85a90bae169c2e9803d007e302400b88a104b610bc45f815105f200d448c403f8fa6000a01ec00307f6001200bcc27195616042be85a71932148400b4003800a00542eb85d3007a0804001403da29e0012001c0051cca0014008814b02ae00f4090801b0baa175c2d385ab032600fc0018041178e2c5c60481770925010600d85a90b4e2282001c01516922d5411e8002807f04842d385ab130208342458b64807b00440a88004803700440028151003500d600a8c8718ba0d5c5f4401b8036001401a840507f600f4655847d193500f6008803d0b56157400280150b52175c2d38063023204fc4e487a31dfa3bb201ec14b000900d600d800501d210b4221401b802200142ea8157098d004600280110036101407c401b98ee00442d381210b56006c63583e30069006e00885a7024216ac00d8c6907d200d62538c72803700142d485ab115500462d485a70b5610ec0908c77077231a4000840a800b16a42d5801b002204840028035077240e201ac0050022048400d911d008600fa002c0110b5216ac1dc80050022006c01a85ab0b520b7201ac15517be2ed4061814f16c10046002801b00220fe41ed8143029e055401a803d0e92181430386eb0a6601045c78b6317c203dc5dc40418e92181c33c8fa901b20194075848716f22dc438887d517120bdc5be403d807a326a01ac01518ae121c5c040118fa600441ed801b00ca005462e8c8701b209ac07885ff0e9100b600a85d30ae50046016843f000a00542e980110ae6326c01a803d890e2e5a008c02d087e00542e980110ae6068401e8b95090e326201ec02d08fe11f45c7402d80360fcc016803d171a11fc648403d807a32ac23f8b96807b005401e8041002a174c2b98b7f0bfe2ddc3e98b95177e205c09382c300de309a01ecb8108fe3172016c0150ba615cc21f8005005a00d616c8da9034100b600d8005087e10ec00a85d30ae600b401a813b17b500d600d8005087e10ec00a85d30ae600b401a801b002a0f6c002803d02762f4a01ec04101b209ac09c403587e604ec5ef402d87e60f6c00a80d7005a452c62a8011034201fc63f91170c0d00b600a802d18ba32ac0088b7f0342181c88b8c86805b00542ea85d70b56174c06082bf1252238430281110c92069c09a8b5506ae143c5ae80110341001600d8035005a2f5c01e843f002a313c03285d30ae631dc00881a1000a319201ec01b0b5216ac01e402d803600d42d485ab027a31cc016813d18e617542eb85d3087604c408e847d18d64474634845d212a1e7a01acb85003611fc2438c7318d60fe488e8034807b0ee401ac1210f0631a2016c3b902420fac634401b80362b2407d801b159200b41fc8076805b169c2d584a7005a16ac2d385a907722bb4271812109120f1400083f0805b16a42d5843b02420ee40168afe80372b942ea85a70b56050c09d813515f6131c563892908fa11747f78af307e62bb200bc507129900562b7801b002a04842d485a7002e066c57f80e70ca2020c649802107aa326c1ee874d1955005e00d80150b52169c1cb803515fe000400b81f311422b5201ac0e71b89006e022801b002a16a42c0857d15c239842158035002e15bc28e827d0e06) (ReplayFast.packedGroup 6 0xbfc4e6848911ba238c80286cf0dba3e5447280650405007e00c814105e900767ca8000803328240004017842608440638031025d004e00e80008023198c000400f8b8a0002004c00d000301b4000400780ba0142000c07900020024011808f0026014c01240018002238403b8001000e003c01187cd20261c6c348853f0d460ab4020808a800f0004003801f0161001e0008007004601d48488098801f0004008800f01610046008806100ed0046494800180ee404c011801101220004046800f0112006402f4001802202440098001000e008c027401180f2008c3598077002e0c0c0039013004601c435580570e42172c35186910da20044088805900c50046231844500520042038c013000205bc36181e7010a018e15686a90d32193c8238a1701b6099c14a86770345005e0098001002e007c03d4017800e008c848801700fa079c0078070809f079c00b4007800e01da012c0af04d1001e003807480330ccc01182fa800f01e4012801f004600642ac839d074e000427f87bb00fe001a00cc025003e013c000801b0876008c00c4025873a009403a806300e5016603e8059055a0102031c06300e901ce47080990116008c26e87e50002078c8574025a026008c00780250102022402fc05f00e5018601180251f2600942ac802300c1020600780250ab2008c03d8f9300c30444199809f02c1001e003806104f501be2308df302d101663618059058101b602e802b0021019e15583be807f3a3401f8e8e80b301f40888088803f016425d800f003e1664008401f89760c9418c8879003e3e6c0c781ad12f9016600781dc80a714440298147010e026a029c4bb021606fc194818c80a300ac026404f8026023a016c04f005a02ca027c02d009e01441ff89cd00a6244c47080558aa200d2029c00d005a24f2028c02d00a2019449f4051801a24f2027c77f005a23d2024c05d005611c2016c43b078200b2022c8f900ca23da01fc3e1024100ee1e38120802312b40084037896e0042015c4b5002100a62598010804f16942bd4025801e002404a8093066600942ae855903163604011801111c2015477b829110590096004809503163604011800f01260ccc2fe40238a9a01b200ec023007e00747ab8729001a00942ae802700523cfc2e2858b029611cc48b894511f2234418583350aa617f2014c4a3127d009e0068029080a009c25181210a5224f2014c03f03b600942e2813f005210b4430838a80533d5c0118f3f0b161634216803f11da09d447685dd15ce0132012c023007e076c7ab8037008a3cfc2e2858d027e00ac0248029004a00ec6f64029805237b423f8eda8093373c4168288808b076c074840502ae020c0528048807f198c0ab8f94806f00dc21d893e806f008c0748917003a23447ab88f9066a00344a285530b42076c3948121127e128c638803702a2370c207403780ce3afc75c83dd1d69008e00e8f5701d2273420281570242020c1ac8e6509463e5400f81db042200dc0138021001a15bc1138023127e14a44674037939a055c7ab80e9080a020c00f8f950422076c0a9832106f615bc2518021812e24fa00ec01d05b6055c4e6401d8e523d5c00e840502ae3e540ed8559227203a41ac802106463994131856f0b9201142218453012e0164029401d81d217143948f570ab2198c0ed8021007e0c8c2e4800d027e0074028856f006e110c229838b0242198c89c8059078e37b4764803b872a11fc2828ed8806f033c008401d9eae17143318f3f0b1a052c394858b00420c8c74f81db0ab210dc040801d006e09d42b98a99043e056a01bcf3f0cc6076c3948ae707350076191858d1d3e0c5c00e822515ce0e6c01b4021804210142e2813f07f63d5c015c34b028900867ab8729001a03a404183591cca007c010804f0cd600ec2b7831500de0dcc015406f8a3e0d2c013815700a60c44079402b862a147c1a585c5005604fc1c5406789360fa422d40538242009c0ab84771d1d00ee2ac84330ae500ae09082e507a60944091401991c2240c41a87cc800f0034003400f811e15641918055005500262ac8327001200646ad82a11d36415c21c8441050e03340d980b70209002601d800f001202b400082a10ab201b403784cd1d360274850855d042e038c2a0886f034900ee033801080133a6c02983270542156421b8861214a00241e880de80130c9c01e803b0012060c4e78f4680a710ec05c8053014102e62ac843f1d3615a46ad8437019a0a841938105035e02da059cbbb01410006000894880a7000402940078002001a058c0011475021e000808680e3000403840af80022282056c00109c502860008aa0813f0004316409b8002215a04cc0011169025600089aa812700044d14091800226fa047c001128502360008980811700044c74089800228ba03fc0010fd501f6000888880f700044854079800223a203bc001123101d6000893080e70004452406f8002003c28b406d8002253a032c5290241018e0008013074e2522030cbf70021017622680108003000402e8119015e251a02ec01302bd01362558010807b171c0084019837e12ec194812b0a221084007804d09c600f41748019031d013600784210a220ee402683ab1cca18a202dc48b0241014e0b7805280af169438d40538c5a156402940038006220a02ac0030699))) (q (q (ReplayFast.packedGroup 5 0x122000c00100d200fc01984cb055616942b1833500622ff400286a3090630a2000c03f00660aac2d2856300023cbc01486890d1619f471384e90e01000601982ab0002001c03080198036132c02d82c6800f00cc000806509960aac2d2803b0a161b8c3738c290bf61114166802b08f600640178ed8800300cc26582ab0b4a0b0c2af85010aba00b400e8a07000e02d461486d90d121b8c166850b0902080c03080750b1601bc0158e6908de00041ce85730a9204b2003c44700c201bc02480070042011c76c847b1bd5011e24284791bdd007616486890d1a30a4372850b090a111c23c801d00c237bc0108048805b00cc26582ab0b4a17841648689185211140168041888e0182016c50100de00ac016846e807f264c019c0090abe251a018c68b0d4a00161ae800506b500a626582ab066a019c164868d0d161b94352850b06b601ac002400180960002010c13500010076039806f1251005e2a58034801f210402f805510a1000600f800f00820074000800f002e00a4018803f006615bc010403f801e00a4017800900fd00ce0078029000204f409b818901c6081c850403187aa0f5c01980c9025d004e2a980a88003007400780410026013400080090106011c018803f05ba20d471e403f83ca017403e8e61007d00c60048031001d011e00480a702de08c42ac863300f60ee416e8d0b008e061c04040479a16029c0b789d902b2011c6cc4083809a004c00480a703e600de01b807a810327646cc404d801e00bc0048001009a01fe03f800f0912008c49e801b189a11942a586d30d0a23846ab88fa80ff0004011884f02222382026c041001d00fe01f8d0880331984026400b8032002a000cc71000101f600c88ec80f730e40004079952e000203bcf4b000101d62de800080e7127c00040718b5a0002037c4990001018e00c891480c30064487405f8032211a02ec0190695016600c8a5a80af006446c40538032297a028c0191225013e00c891680870d240004041894a0002018c02f0771001e00086630722001a017c49d000100a62518000804b2a2c000402391ba003400c890f00aa23c400fcf5700010036000800d1255006600082ff000200a400c8147003e27342448023004900a60008019028e27342448023125223d422381eb00dd009642589288047014c011801f003217c2011c0010652402416d85bf0b1a010c0a380ab036e0dec13f82a503ba090c5a38001065206dc1bd82db054a008c4e6815902363fdc01b90d48047000419481b706f60a94055827f20120b6c01189cd1cca0534646816d005e0aca011d0bb0001007e00090bb00020034000801f0032) (ReplayFast.packedGroup 4 0x647d9867b1dd6000c83a401980020072007c01f001e21ea006c06d0002008c00b885311f20444003400b80a2009402780018016006400b800d0012000400f88f680030024031800120ea1cb433e8fb3002a2142005c019002e1694000800900c6233c00f88f700162fbc7a4823f0bf90036036800d003301b4011801909b6140400f8027008a0bb2013c01f087623d200cc0190996005c22380270876014200cc01705560062013c0010d4e1cba00bc06d0012088446e88e300b6102200ac03d006d002e031833511ed001e19a8d570b9a19ec33e8eeb0d0e1a8c83a835b06ba000413680db02e200540dd85648007001c000855d002e01c4008802500ee002c244802f061600a4013800311c1009e030801b088e40143688057004e13340294029802e0094008802f061601c403b800b000e00042ae8059138e000e19a8071055600e42a4857305220d6c352868b1e5e07f428f87bd0005005e0008945000e0004472804f002e252a010c8e5009e23442a98034803b28440128a0a800f000447c8005804a23d2000c01f0002157c47d40018146178415580070d120b2c24180010066001c15586890996169405a86a70cf6355c15d810b000a13b4380400582ce1bec0028060800f00cc00082ab0b4a132c614867d1aae042c0208005805e)) (q (ReplayFast.packedGroup 2 0x3e00b85a50002138401c400d803a002c00b8025003e152c01a8022800f00044a28003003e000447c80150041000e0058003003e003c003800c804b01b4497402380da23c200ec06d1255003e0368022800f007c001800700e201e44274007802e002c0888025000e23d2001c06d0046002c00b801f001e) (q (ReplayFast.packedGroup 1 0xe00480050006007c4a380170032002c2d280010072153c4674003802a000a002c003002a003400d80070022122400b8013000e002c007801f0009) (ReplayFast.packedGroup 0 0x18043000a000449f40058876)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30802 : (runProg 6 (evenMask 217) (s30802,get4 s30802 0) p30802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h46 h47 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u48 := (R u63 (R u47 (R u43 Z2407 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2413 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2418 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2420 43) 47) 63)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),(R (R Z5481 u45 45) u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1857 104),Z6368,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3352,(R Z7303 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z182 76),Z4966,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1165 71),(R Z5698 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2198 43),Z6572,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3568,(R Z7688 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5107 u20 20) u45 45) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6024 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2613,Z6820,Z2613,Z2613⟩,Z3833⟩,⟨⟨Z692,Z5275,Z692,Z692⟩,⟨(R u1 Z1666 1),Z6190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2951 121),Z6959,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4644 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5519,Z1046,Z1046⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6424,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3413,(R Z7446 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z290,Z5016,Z290,Z290⟩,⟨(R u120 Z1223 120),(R (R Z5821 u45 45) u48 48),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2286 76),Z6652,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3614,(R Z7750 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5132 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1530 126),Z6056,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2663 u116 116),Z6863,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3876⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5334 u90 90),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u38 Z1723 38),(R Z6238 u77 77),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7032 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4233⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1100 u30 30),Z5588,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6470,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5950,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u104 Z2491 104),Z6724,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3668,Z7793,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1584,(R Z6106 u77 77),Z1584,Z1584⟩,⟨(R Z2741 u61 61),Z6893,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4068⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1763 u102 102),(R (R Z6286 u77 77) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z3120 u128 128),Z7075,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4929 u45 45),Z87,Z87⟩,⟨Z1127,(R Z5636 u48 48),Z1127,Z1127⟩,⟨(R Z2159 u46 46),(R Z6528 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3522,Z7612,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5984,Z1378,Z1378⟩,⟨Z2564,Z6758,Z2564,Z2564⟩,⟨Z3783,(R Z7851 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z597 76),Z5210,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1633,Z6138,Z1633,Z1633⟩,⟨(R u63 Z2840 63),(R Z6924 u77 77),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z859,(R Z5427 u117 117),Z859,Z859⟩,⟨Z1822,Z6322,Z1822,Z1822⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7253 u28 28),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4567,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5486 u45 45),Z958,Z958⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨Z3359,(R Z7323 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4977,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5766 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨Z3574,(R Z7716 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1464,Z6030,Z1464,Z1464⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,Z3854⟩,⟨⟨(R Z699 u77 77),(R (R Z5288 u45 45) u117 117),(R Z699 u77 77),(R Z699 u77 77)⟩,⟨(R u65 Z1689 65),Z6198,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4667 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),Z5530,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6436,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3425,(R Z7484 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z297 u102 102),(R Z5030 u45 45),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,(R Z5830 u45 45),Z1235,Z1235⟩,⟨Z2326,Z6672,Z2326,Z2326⟩,⟨Z3619,(R (R Z7757 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5150 u20 20) u48 48) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1542 126),Z6066,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2669,(R Z6872 u116 116),Z2669,Z2669⟩,Z3880⟩,⟨⟨(R u76 Z785 76),(R (R Z5345 u48 48) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1736,(R Z6246 u77 77),Z1736,Z1736⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7055 u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4909 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5593,Z1107,Z1107⟩,⟨(R u57 Z2091 57),(R Z6488 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3472,(R Z7588 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5063 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5962,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3677,Z7802,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5181 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1600,Z6114,Z1600,Z1600⟩,⟨Z2772,(R Z6899 u116 116),Z2772,Z2772⟩,(R Z4096 u48 48)⟩,⟨⟨(R u1 Z814 1),(R (R Z5401 u48 48) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),Z6296,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7145,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4315⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5666,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z6538 u28 28),Z2173,Z2173⟩,⟨Z3528,(R Z7628 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1386,Z5994,Z1386,Z1386⟩,⟨Z2573,(R Z6764 u77 77),Z2573,Z2573⟩,Z3794⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z5227 u45 45),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1638,(R Z6164 u116 116),Z1638,Z1638⟩,⟨(R u120 Z2858 120),(R (R Z6930 u77 77) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5435 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1832,Z6334,Z1832,Z1832⟩,⟨Z3319,(R Z7270 u116 116),Z3319,Z3319⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4624 u45 45) u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z5494,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u102 102),Z6402,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3376,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4989,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5774,Z1182,Z1182⟩,⟨Z2256,Z6614,Z2256,Z2256⟩,⟨Z3589,(R Z7735 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z459,(R (R (R Z5119 u20 20) u45 45) u84 84),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6040 u77 77),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2655,(R (R Z6846 u28 28) u116 116),Z2655,Z2655⟩,Z3861⟩,⟨⟨(R Z703 u77 77),Z5298,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R u65 Z1698 65),Z6208,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2959 121),(R Z6982 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4687,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5559 u45 45) u48 48),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z6448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,Z7508,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z318 71),(R Z5036 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5841 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2347 u77 77) u111 111),Z6700,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5155 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1554,Z6076,Z1554,Z1554⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6885 u77 77),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3886⟩,⟨⟨(R u76 Z791 76),(R Z5357 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1752,(R (R Z6256 u28 28) u77 77),Z1752,Z1752⟩,⟨(R u121 Z3059 121),(R Z7060 u77 77),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4915 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,(R Z5613 u117 117),Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R Z6496 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R Z7593 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5068 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,Z5970,Z1368,Z1368⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,(R Z7817 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z589 76),(R Z5194 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1604 u127 127),Z6122,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6907 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5410 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),Z6304,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z3199 126),(R Z7156 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5680 u45 45) u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z6548 u28 28),Z2185,Z2185⟩,⟨Z3545,(R Z7643 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z387,(R (R Z5092 u20 20) u84 84),Z387,Z387⟩,⟨Z1390,Z6001,Z1390,Z1390⟩,⟨Z2585,Z6799,Z2585,Z2585⟩,Z3803⟩,⟨⟨Z653,(R Z5239 u45 45),Z653,Z653⟩,⟨Z1649,Z6174,Z1649,Z1649⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6938,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5439 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1843 u40 40),Z6350,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3324,Z7289,Z3324,Z3324⟩,(R Z4443 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4632 u45 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5513 u45 45),Z1032,Z1032⟩,⟨(R Z1923 u117 117),(R Z6412 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3385,Z7404,Z3385,Z3385⟩⟩,⟨⟨(R u38 Z265 38),(R Z4998 u117 117),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1210,(R Z5784 u117 117),Z1210,Z1210⟩,⟨Z2282,Z6638,Z2282,Z2282⟩,⟨Z3596,(R Z7741 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z473,(R (R Z5125 u20 20) u84 84),Z473,Z473⟩,⟨(R Z1496 u77 77),Z6048,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2659,Z6855,Z2659,Z2659⟩,Z3868⟩,⟨⟨(R u71 Z748 71),(R Z5315 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z6228 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2963 121),(R Z6993 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4216⟩⟩,⟨⟨⟨Z35,Z4704,Z35,Z35⟩,⟨Z1082,(R Z5564 u45 45),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6460,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3452,(R Z7520 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z322 71),(R Z5043 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z5858 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),Z6714,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3651,(R Z7780 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R (R Z5168 u20 20) u45 45) u84 84) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1574 u15 15),(R Z6094 u116 116),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2729,Z6889,Z2729,Z2729⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u76 Z797 76),(R (R Z5375 u48 48) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1759 u102 102),(R Z6266 u77 77),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7070,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩,(R (R Z4284 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4921 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,(R Z5630 u45 45),Z1123,Z1123⟩,⟨Z2136,Z6508,Z2136,Z2136⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,Z5977,Z1373,Z1373⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R Z7828 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5201 u48 48) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z6130 u28 28),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6920 u77 77),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5423 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R Z6312 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z3207 126),(R Z7200 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4376⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4956,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),(R (R Z5689 u48 48) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2191 43),(R (R Z6564 u28 28) u116 116),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3550,(R Z7665 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5097 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u76 Z1426 76),Z6008,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2608 u116 116),Z6811,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3823⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5254 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),Z6182,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4160 u20 20) u45 45) u84 84)⟩,⟨⟨(R Z915 u90 90),Z5448,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1849 104),Z6360,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3337,(R Z7298 u77 77),Z3337,Z3337⟩,(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4508,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u20 20),(R Z5482 u45 45),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1859,Z6370,Z1859,Z1859⟩,⟨Z3353,(R Z7308 u77 77),Z3353,Z3353⟩⟩,⟨⟨(R Z190 u84 84),Z4967,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5703 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u47 (R u43 Z2202 43) 47),Z6576,(R u47 (R u43 Z2202 43) 47),(R u47 (R u43 Z2202 43) 47)⟩,⟨Z3569,(R Z7693 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5108 u20 20) u48 48) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6026,Z1447,Z1447⟩,⟨Z2619,Z6822,Z2619,Z2619⟩,Z3835⟩,⟨⟨Z693,(R (R Z5285 u45 45) u48 48),Z693,Z693⟩,⟨(R u1 Z1672 1),Z6192,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2952 121),(R Z6961 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4651 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,Z5522,Z1051,Z1051⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6426,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3415,(R Z7449 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z294,(R Z5017 u117 117),Z294,Z294⟩,⟨(R u120 Z1224 120),(R (R Z5824 u45 45) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2287 76),Z6658,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3615,(R (R Z7752 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z493,(R (R Z5133 u20 20) u84 84),Z493,Z493⟩,⟨(R u126 Z1535 126),Z6060,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2664 u116 116),Z6865,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3877⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R Z5338 u90 90),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨(R u38 Z1724 38),(R Z6240 u77 77),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7037 u77 77),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4906 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R Z5590 u45 45),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6472,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3469,(R Z7568 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5058 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5954,Z1341,Z1341⟩,⟨(R u104 Z2495 104),(R Z6732 u77 77),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3670,(R Z7796 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5176 u20 20) u48 48) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1585,(R Z6108 u77 77),Z1585,Z1585⟩,⟨(R Z2743 u61 61),Z6894,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4071⟩,⟨⟨(R u76 Z803 76),(R (R Z5391 u45 45) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1764 u102 102),(R (R Z6288 u77 77) u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z3121 u116 116),Z7076,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z88,Z4931,Z88,Z88⟩,⟨Z1128,(R Z5639 u117 117),Z1128,Z1128⟩,⟨(R Z2161 u46 46),Z6532,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3524,Z7614,Z3524,Z3524⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1379,Z5988,Z1379,Z1379⟩,⟨Z2566,Z6760,Z2566,Z2566⟩,Z3786⟩,⟨⟨(R u76 Z598 76),Z5212,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1634,Z6142,Z1634,Z1634⟩,⟨(R u63 Z2843 63),(R Z6925 u77 77),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z864,Z5429,Z864,Z864⟩,⟨Z1826,Z6324,Z1826,Z1826⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z7255 u28 28) u116 116),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4583,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z961,(R Z5488 u48 48),Z961,Z961⟩,⟨(R u38 Z1877 38),(R Z6394 u116 116),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3372,(R Z7332 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4983 u45 45),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5768 u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2244 43),(R Z6596 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3575,(R Z7728 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z440,(R (R Z5113 u20 20) u84 84),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z6032,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2637 u59 59),(R Z6840 u28 28),(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3858⟩,⟨⟨(R Z700 u77 77),(R Z5290 u45 45),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R u65 Z1692 65),Z6200,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4668 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1073 u117 117),(R Z5543 u45 45),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6442 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z298 u102 102),(R Z5031 u45 45),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 Z1239 57),(R (R Z5833 u45 45) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u111 111),(R Z6694 u116 116),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3620,(R (R Z7764 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5151 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1546 126),Z6068,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2674,(R Z6879 u116 116),Z2674,Z2674⟩,Z3881⟩,⟨⟨Z787,(R Z5350 u90 90),Z787,Z787⟩,⟨Z1740,(R Z6248 u77 77),Z1740,Z1740⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7056 u77 77),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4911 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5594 u117 117),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6490,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3489,(R Z7589 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5065 u20 20) u45 45) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u28 28) u59 59),Z5964,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u57 Z2509 57),Z6744,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,(R Z7806 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1601 u127 127),Z6116,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2777 62),Z6900,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4099⟩,⟨⟨(R u1 Z817 1),(R Z5403 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z6298,Z1794,Z1794⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7148,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4944 u45 45) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5667,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z6542 u28 28),Z2177,Z2177⟩,⟨Z3531,(R Z7633 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5088 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1387,Z5996,Z1387,Z1387⟩,⟨Z2576,(R Z6770 u77 77),Z2576,Z2576⟩,Z3799⟩,⟨⟨(R (R Z623 u15 15) u45 45),(R Z5228 u48 48),(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨Z1640,Z6166,Z1640,Z1640⟩,⟨(R (R Z2877 u117 117) u127 127),Z6934,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4141 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R Z5436 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R Z6342 u116 116),Z1833,Z1833⟩,⟨Z3320,(R Z7276 u116 116),Z3320,Z3320⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4627 u45 45),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z5495 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6404,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3378,(R Z7364 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4994 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5775 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2279,(R Z6622 u116 116),Z2279,Z2279⟩,⟨Z3591,(R Z7737 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5120 u20 20) u48 48) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1475,Z6042,Z1475,Z1475⟩,⟨Z2656,Z6849,Z2656,Z2656⟩,Z3863⟩,⟨⟨Z704,(R Z5299 u117 117),Z704,Z704⟩,⟨(R u65 Z1700 65),Z6212,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2960 121),Z6988,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R Z5560 u45 45),Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6452,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3445,(R Z7510 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5038 u48 48) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5843 u48 48) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z6710 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3645,Z7772,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R (R Z5165 u20 20) u45 45) u48 48) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1557 63),Z6078,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6886,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3966⟩,⟨⟨Z794,(R Z5358 u90 90),Z794,Z794⟩,⟨Z1753,(R Z6260 u77 77),Z1753,Z1753⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7061 u77 77),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4916 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5615,Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6500,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3501,(R (R Z7595 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z5972,Z1369,Z1369⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7819,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z590 76),(R Z5196 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1605 u127 127),Z6124,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2790 62),Z6909,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4115⟩,⟨⟨(R u65 Z845 65),(R (R Z5413 u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6306,Z1814,Z1814⟩,⟨(R u126 Z3204 126),(R Z7168 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5683 u45 45) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z6554 u28 28),Z2186,Z2186⟩,⟨Z3546,(R Z7648 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5094 u20 20) u45 45) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z6002,Z1391,Z1391⟩,⟨Z2596,Z6806,Z2596,Z2596⟩,Z3805⟩,⟨⟨Z654,(R Z5240 u48 48),Z654,Z654⟩,⟨(R Z1654 u128 128),Z6176,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6939,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5441,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z6352,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3325,(R Z7294 u77 77),Z3325,Z3325⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4635 u45 45) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R Z5514 u48 48),Z1038,Z1038⟩,⟨(R u38 Z1930 38),Z6416,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u38 Z267 38),Z5000,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1212 120),(R (R Z5817 u45 45) u48 48),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2283 76),(R Z6646 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3609,(R Z7744 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z5128 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1497 u77 77),Z6050,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2660 u116 116),Z6856,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3873⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z5320 u48 48) u90 90),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1706,Z6232,Z1706,Z1706⟩,⟨(R u121 Z2964 121),(R Z6997 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4224 u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4715 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R Z5570 u48 48),Z1083,Z1083⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6462,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3454,(R Z7522 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z324 71),Z5045,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5886,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z6715 u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3658,Z7781,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5170 u20 20) u45 45) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1580,(R Z6096 u116 116),Z1580,Z1580⟩,⟨Z2735,Z6890,Z2735,Z2735⟩,Z4056⟩,⟨⟨Z798,(R Z5376 u90 90),Z798,Z798⟩,⟨(R Z1760 u102 102),(R Z6268 u77 77),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z7072 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩,(R (R Z4287 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R Z5632 u48 48),Z1124,Z1124⟩,⟨Z2145,Z6512,Z2145,Z2145⟩,⟨Z3517,Z7599,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z5978,Z1375,Z1375⟩,⟨Z2560,Z6755,Z2560,Z2560⟩,⟨Z3778,Z7829,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z594 76),(R Z5202 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6132 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2816 126),(R Z6921 u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4125 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5424 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6314,Z1818,Z1818⟩,⟨(R u126 Z3208 126),(R Z7217 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4384⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4960,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5691 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2193 43),(R Z6566 u28 28),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3563,(R Z7671 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,Z6014,Z1427,Z1427⟩,⟨(R Z2610 u116 116),Z6812,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3824⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5271,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1658 u128 128),Z6184,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6949 u28 28),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,(R (R (R Z4162 u20 20) u48 48) u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5450 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R Z6362 u28 28),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3339,(R Z7299 u77 77),Z3339,Z3339⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4560 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u20 20),(R Z5483 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1862 104),Z6374,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3355,(R Z7309 u77 77),Z3355,Z3355⟩⟩,⟨⟨Z194,(R Z4971 u45 45),Z194,Z194⟩,⟨(R u71 Z1169 71),(R (R Z5761 u45 45) u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2204 43),Z6580,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3570,(R (R Z7695 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5109 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,Z6028,Z1458,Z1458⟩,⟨Z2620,(R Z6827 u116 116),Z2620,Z2620⟩,Z3837⟩,⟨⟨Z695,(R Z5286 u45 45),Z695,Z695⟩,⟨(R u1 Z1677 1),(R Z6194 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2953 121),Z6962,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4659 u48 48) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R Z5525 u48 48),Z1054,Z1054⟩,⟨(R (R u38 Z1949 38) u46 46),Z6428,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3422,(R (R Z7451 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z295 u102 102),Z5019,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1228 120),(R Z5826 u45 45),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2288 76),(R Z6666 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3616,(R Z7753 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u126 Z1536 126),(R Z6062 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2665,(R Z6867 u116 116),Z2665,Z2665⟩,Z3878⟩,⟨⟨(R (R Z782 u15 15) u48 48),(R Z5340 u90 90),(R (R Z782 u15 15) u48 48),(R (R Z782 u15 15) u48 48)⟩,⟨Z1726,(R Z6242 u77 77),Z1726,Z1726⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7046,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4907 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5591 u48 48),Z1103,Z1103⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨Z3470,Z7569,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5059 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨(R u104 Z2498 104),Z6733,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3674,Z7799,Z3674,Z3674⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5178 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1590,Z6110,Z1590,Z1590⟩,⟨(R Z2744 u61 61),Z6895,(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4092 u45 45)⟩,⟨⟨Z808,(R (R Z5395 u45 45) u90 90),Z808,Z808⟩,⟨Z1765,(R Z6292 u77 77),Z1765,Z1765⟩,⟨(R (R Z3123 u116 116) u128 128),Z7078,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5664 u45 45),Z1129,Z1129⟩,⟨(R Z2162 u46 46),(R Z6534 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3525,(R Z7616 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1381,(R Z5990 u28 28),Z1381,Z1381⟩,⟨Z2567,(R Z6762 u116 116),Z2567,Z2567⟩,Z3789⟩,⟨⟨Z605,(R Z5218 u117 117),Z605,Z605⟩,⟨Z1635,Z6154,Z1635,Z1635⟩,⟨(R (R Z2848 u39 39) u56 56),(R Z6926 u77 77),(R (R Z2848 u39 39) u56 56),(R (R Z2848 u39 39) u56 56)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z873,Z5431,Z873,Z873⟩,⟨Z1827,Z6326,Z1827,Z1827⟩,⟨Z3317,Z7258,Z3317,Z3317⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4584,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z5489 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1897 u39 39) u45 45),Z6398,(R (R Z1897 u39 39) u45 45),(R (R Z1897 u39 39) u45 45)⟩,⟨Z3373,(R (R Z7356 u28 28) u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4985,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5770 u48 48) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2245 43),Z6600,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3577,(R Z7733 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z447,(R (R Z5115 u20 20) u84 84),Z447,Z447⟩,⟨(R (R Z1470 u30 30) u61 61),Z6036,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2651,(R Z6841 u28 28),Z2651,Z2651⟩,Z3859⟩,⟨⟨(R Z701 u77 77),(R (R Z5294 u48 48) u117 117),(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u65 Z1694 65),Z6202,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2957 121),Z6978,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4676,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u117 117),(R Z5547 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6444 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3428,Z7492,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z5032 u45 45) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),(R Z5838 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6696 u116 116),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3633,(R Z7765 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z531,(R (R Z5152 u20 20) u84 84),Z531,Z531⟩,⟨(R Z1547 u90 90),Z6070,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2680,(R Z6883 u116 116),Z2680,Z2680⟩,Z3882⟩,⟨⟨Z788,(R Z5353 u90 90),Z788,Z788⟩,⟨Z1741,(R Z6252 u77 77),Z1741,Z1741⟩,⟨(R u121 Z3046 121),(R (R Z7058 u28 28) u77 77),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4913 u20 20) u45 45) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z5596,Z1113,Z1113⟩,⟨(R u121 Z2115 121),Z6492,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3491,(R Z7590 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5066 u20 20) u48 48) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5966 u77 77),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u57 Z2512 57),(R Z6746 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z7813 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5185 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1602 u127 127),Z6118,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6901 u77 77),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z4100⟩,⟨⟨(R u1 Z823 1),(R (R Z5404 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z6300,Z1797,Z1797⟩,⟨(R u126 Z3197 126),(R Z7150 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4340 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5668 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z6544 u28 28),Z2180,Z2180⟩,⟨Z3533,Z7639,Z3533,Z3533⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5089 u20 20) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1388,Z5998,Z1388,Z1388⟩,⟨Z2579,(R Z6772 u77 77),Z2579,Z2579⟩,Z3800⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z5231 u117 117),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1643,Z6168,Z1643,Z1643⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6936 u28 28),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z897,Z5437,Z897,Z897⟩,⟨Z1834,(R Z6344 u116 116),Z1834,Z1834⟩,⟨Z3322,Z7277,Z3322,Z3322⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4628 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,Z5509,Z969,Z969⟩,⟨(R (R Z1921 u102 102) u117 117),Z6408,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3382,(R (R Z7393 u77 77) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z247,Z4996,Z247,Z247⟩,⟨(R (R Z1205 u20 20) u56 56),Z5777,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2280,Z6626,Z2280,Z2280⟩,⟨Z3594,(R (R Z7739 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5121 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1484,Z6044,Z1484,Z1484⟩,⟨Z2657,Z6850,Z2657,Z2657⟩,Z3864⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z6218,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2961 121),(R Z6990 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4694 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5561 u45 45),Z1079,Z1079⟩,⟨(R u104 Z2061 104),(R Z6454 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3446,(R Z7512 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z320 71),(R Z5040 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5845 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R Z6712 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3647,(R Z7774 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5166 u20 20) u45 45) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1560 63),Z6080,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6887,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u76 Z795 76),(R Z5361 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1754,(R Z6262 u77 77),Z1754,Z1754⟩,⟨Z3071,(R Z7062 u77 77),Z3071,Z3071⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R (R Z5625 u45 45) u48 48),Z1119,Z1119⟩,⟨(R u121 Z2128 121),Z6502,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3503,(R Z7596 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5071 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,Z5974,Z1370,Z1370⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,(R Z7821 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z591 76),(R Z5198 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1606,Z6126,Z1606,Z1606⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6918 u77 77),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z4116⟩,⟨⟨(R u65 Z847 65),Z5419,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u107 107),Z6308,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z3205 126),(R Z7173 u77 77),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z141,Z4953,Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5685 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6556 u28 28),Z2187,Z2187⟩,⟨Z3547,(R (R Z7650 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5095 u20 20) u48 48) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z6004,Z1392,Z1392⟩,⟨Z2605,(R Z6808 u28 28),Z2605,Z2605⟩,Z3806⟩,⟨⟨Z657,(R Z5243 u117 117),Z657,Z657⟩,⟨(R Z1655 u128 128),Z6178,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2945 57),Z6940,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),Z5444,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,Z6354,Z1846,Z1846⟩,⟨Z3326,(R Z7295 u77 77),Z3326,Z3326⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4636 u45 45) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z5515,Z1041,Z1041⟩,⟨(R u38 Z1931 38),Z6420,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3388,Z7416,Z3388,Z3388⟩⟩,⟨⟨Z268,(R Z5013 u45 45),Z268,Z268⟩,⟨(R u120 Z1217 120),(R (R Z5818 u45 45) u48 48),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2284 76),(R Z6648 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3610,(R (R Z7746 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5130 u20 20) u45 45) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1498 u77 77),Z6052,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2661 u116 116),Z6859,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3874⟩,⟨⟨Z758,(R Z5328 u90 90),Z758,Z758⟩,⟨Z1712,(R Z6234 u77 77),Z1712,Z1712⟩,⟨Z2965,(R (R Z6999 u28 28) u116 116),Z2965,Z2965⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4716 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5573 u117 117),Z1088,Z1088⟩,⟨(R u104 Z2074 104),Z6466,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3455,(R Z7523 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z325 71),(R Z5047 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5910,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z6716,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,Z7783,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1581,Z6098,Z1581,Z1581⟩,⟨Z2738,(R Z6891 u28 28),Z2738,Z2738⟩,(R Z4059 u90 90)⟩,⟨⟨Z799,(R (R Z5378 u90 90) u117 117),Z799,Z799⟩,⟨(R Z1761 u102 102),(R Z6272 u77 77),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7073,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4288 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4925,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z5633 u48 48),Z1125,Z1125⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨Z3519,Z7601,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,Z5980,Z1376,Z1376⟩,⟨Z2561,Z6756,Z2561,Z2561⟩,⟨Z3780,(R Z7832 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5204 u90 90) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6134,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R (R Z6922 u28 28) u77 77),Z2825,Z2825⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5425,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6316,Z1820,Z1820⟩,⟨(R u126 Z3209 126),Z7218,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4392 u45 45)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4962 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),(R Z5694 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u47 (R u43 Z2194 43) 47),(R Z6568 u28 28),(R u47 (R u43 Z2194 43) 47),(R u47 (R u43 Z2194 43) 47)⟩,⟨Z3564,(R Z7676 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5102 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u76 Z1430 76),Z6016,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2611,Z6817,Z2611,Z2611⟩,Z3825⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5272,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z6186,Z1659,Z1659⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4163 u20 20) u48 48) u84 84)⟩,⟨⟨Z917,(R Z5469 u117 117),Z917,Z917⟩,⟨Z1853,(R Z6364 u28 28),Z1853,Z1853⟩,⟨Z3341,(R Z7300 u77 77),Z3341,Z3341⟩,(R Z4484 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4564 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5484 u45 45) u117 117),Z943,Z943⟩,⟨(R Z1868 u116 116),Z6378,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3357,(R (R Z7322 u28 28) u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5764 u45 45) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u47 (R u43 Z2207 43) 47),Z6586,(R u47 (R u43 Z2207 43) 47),(R u47 (R u43 Z2207 43) 47)⟩,⟨Z3572,Z7714,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5110 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z6029,Z1461,Z1461⟩,⟨Z2623,Z6830,Z2623,Z2623⟩,Z3840⟩,⟨⟨Z696,(R Z5287 u45 45),Z696,Z696⟩,⟨(R u1 Z1678 1),(R Z6196 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2954 121),(R Z6972 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4660 u48 48) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,Z5526,Z1070,Z1070⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6434,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3424,Z7461,Z3424,Z3424⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5029 u45 45) u48 48),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1229 u84 84),(R (R Z5828 u45 45) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2289 u107 107),Z6670,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3618,(R Z7755 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5136 u20 20) u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1541 126),(R Z6064 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2668,Z6868,Z2668,Z2668⟩,Z3879⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u48 48),(R (R Z5344 u45 45) u90 90),(R (R (R Z783 u12 12) u15 15) u48 48),(R (R (R Z783 u12 12) u15 15) u48 48)⟩,⟨(R u38 Z1729 38),(R Z6244 u77 77),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7049,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4908 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,Z5592,Z1105,Z1105⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6486 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3471,(R Z7578 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5061 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5958,Z1358,Z1358⟩,⟨(R (R Z2503 u111 111) u128 128),Z6740,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3675,(R Z7801 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1591,Z6112,Z1591,Z1591⟩,⟨(R Z2745 u61 61),Z6897,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4095 u48 48)⟩,⟨⟨Z811,(R (R Z5397 u48 48) u90 90),Z811,Z811⟩,⟨(R u43 Z1773 43),Z6294,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5665 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z6536 u28 28),Z2171,Z2171⟩,⟨Z3527,Z7622,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,(R Z5992 u28 28),Z1384,Z1384⟩,⟨Z2572,Z6763,Z2572,Z2572⟩,Z3792⟩,⟨⟨(R Z620 u15 15),Z5220,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1637,(R Z6162 u116 116),Z1637,Z1637⟩,⟨(R u120 Z2857 120),(R Z6928 u77 77),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z882,Z5433,Z882,Z882⟩,⟨Z1828,Z6328,Z1828,Z1828⟩,⟨Z3318,Z7261,Z3318,Z3318⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4623 u45 45) u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z5490 u48 48) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1908,Z6400,Z1908,Z1908⟩,⟨Z3375,(R (R Z7358 u28 28) u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R Z5772 u48 48),Z1177,Z1177⟩,⟨(R u43 Z2250 43),Z6602,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3579,(R Z7734 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z458,(R (R Z5117 u20 20) u84 84),Z458,Z458⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6038 u77 77),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2652,(R Z6844 u28 28),Z2652,Z2652⟩,Z3860⟩,⟨⟨(R Z702 u77 77),(R Z5296 u48 48),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u65 Z1695 65),Z6206,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2958 121),(R Z6980 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4679 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u117 117),Z5549,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2016 71),Z6446,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3441,(R Z7502 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u39 39),(R Z5034 u45 45),(R (R (R u7 Z317 7) u15 15) u39 39),(R (R (R u7 Z317 7) u15 15) u39 39)⟩,⟨(R u57 Z1248 57),(R (R Z5839 u48 48) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2345 u77 77) u111 111),Z6698,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3642,(R (R Z7768 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨(R Z2687 u56 56),Z6884,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3883⟩,⟨⟨(R u76 Z790 76),(R (R Z5356 u48 48) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1746,(R (R Z6254 u28 28) u77 77),Z1746,Z1746⟩,⟨(R u121 Z3048 121),(R Z7059 u77 77),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4914 u20 20) u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z5610 u48 48),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z6494 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z334,(R (R Z5067 u20 20) u84 84),Z334,Z334⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z5968 u77 77),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u57 Z2518 57),(R Z6748 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z7814,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1603 u127 127),Z6120,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2781 62),Z6905,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4104⟩,⟨⟨(R u65 Z840 65),(R Z5406 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6302,Z1803,Z1803⟩,⟨(R u126 Z3198 126),Z7154,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4948 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),Z5670,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z6546 u28 28),Z2183,Z2183⟩,⟨Z3534,(R Z7641 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5090 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1389,Z6000,Z1389,Z1389⟩,⟨Z2581,Z6793,Z2581,Z2581⟩,Z3801⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1644,(R Z6172 u77 77),Z1644,Z1644⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6937,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4143 u20 20) u84 84)⟩,⟨⟨Z909,Z5438,Z909,Z909⟩,⟨Z1838,Z6348,Z1838,Z1838⟩,⟨Z3323,(R Z7288 u116 116),Z3323,Z3323⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4630 u45 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5511,Z1023,Z1023⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6410 u28 28),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩,⟨⟨Z261,Z4997,Z261,Z261⟩,⟨(R (R Z1207 u20 20) u56 56),Z5781,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u76 Z2281 76),Z6628,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3595,(R Z7740 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5122 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1495,Z6046,Z1495,Z1495⟩,⟨Z2658,(R Z6854 u116 116),Z2658,Z2658⟩,Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5308 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),(R Z6226 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2962 121),(R Z6992 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4696 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1080,(R (R Z5562 u45 45) u117 117),Z1080,Z1080⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6456 u28 28),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3447,Z7518,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z321 71),Z5042,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5848 u48 48) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),Z6713,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3649,Z7778,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5167 u20 20) u45 45) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1566 63),Z6086,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2723,Z6888,Z2723,Z2723⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u76 Z796 76),(R (R Z5374 u45 45) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1758,(R Z6264 u77 77),Z1758,Z1758⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7064 u77 77),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,(R (R Z4283 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4919 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z5628 u45 45) u117 117),Z1121,Z1121⟩,⟨(R Z2131 u107 107),Z6506,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,Z5976,Z1372,Z1372⟩,⟨(R u121 Z2547 121),Z6752,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z7822,Z3763,Z3763⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5200 u45 45) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1614,Z6128,Z1614,Z1614⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6919 u77 77),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5421,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R Z6310 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z3206 126),Z7195,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4954,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1148 7),(R Z5687 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R (R Z6562 u28 28) u116 116),Z2188,Z2188⟩,⟨Z3548,Z7656,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5096 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z6006,Z1393,Z1393⟩,⟨(R Z2607 u116 116),Z6809,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3808⟩,⟨⟨Z663,Z5252,Z663,Z663⟩,⟨(R Z1656 u128 128),Z6180,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2946 57),Z6942,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5447 u48 48),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,Z6356,Z1848,Z1848⟩,⟨Z3333,(R (R Z7297 u28 28) u77 77),Z3333,Z3333⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4643 u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,Z5516,Z1044,Z1044⟩,⟨(R u38 Z1934 38),Z6422,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3390,Z7437,Z3390,Z3390⟩⟩,⟨⟨Z287,Z5015,Z287,Z287⟩,⟨Z1222,(R (R (R Z5819 u45 45) u48 48) u117 117),Z1222,Z1222⟩,⟨Z2285,Z6650,Z2285,Z2285⟩,⟨Z3613,(R Z7747 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1499 u77 77),Z6054,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2662 u116 116),(R Z6861 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3875⟩,⟨⟨Z772,(R (R Z5332 u45 45) u90 90),Z772,Z772⟩,⟨(R u38 Z1713 38),(R Z6236 u77 77),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7021,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4904 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,Z5575,Z1089,Z1089⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6468,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3456,(R Z7527 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z326 71),(R Z5052 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),Z5918,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2396 u102 102),Z6722,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3666,(R Z7792 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1582,Z6100,Z1582,Z1582⟩,⟨(R Z2740 u61 61),Z6892,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4067⟩,⟨⟨Z800,(R Z5380 u90 90),Z800,Z800⟩,⟨Z1762,(R Z6278 u77 77),Z1762,Z1762⟩,⟨(R (R Z3119 u116 116) u128 128),Z7074,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4927,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R (R Z5634 u48 48) u117 117),Z1126,Z1126⟩,⟨(R Z2157 u46 46),Z6520,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3521,(R Z7603 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5080 u20 20) u45 45) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,Z5982,Z1377,Z1377⟩,⟨Z2563,Z6757,Z2563,Z2563⟩,⟨Z3782,(R Z7838 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z596 76),(R Z5206 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6136,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2836 63),(R Z6923 u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5426,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6318,Z1821,Z1821⟩,⟨(R (R u126 Z3210 126) u128 128),Z7220,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4396 u48 48)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4964,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1163 71),Z5696,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u47 (R u43 Z2196 43) 47),Z6570,(R u47 (R u43 Z2196 43) 47),(R u47 (R u43 Z2196 43) 47)⟩,⟨Z3566,(R Z7683 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5103 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),(R Z6022 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2612 u116 116),Z6818,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3830⟩,⟨⟨Z689,(R Z5273 u117 117),Z689,Z689⟩,⟨(R u1 Z1663 1),Z6188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2950 121),(R Z6957 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4164 u20 20) u48 48) u84 84)⟩,⟨⟨(R Z938 u20 20),Z5471,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1855 104),Z6366,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3351,(R Z7301 u77 77),Z3351,Z3351⟩,(R Z4487 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30802 ok30802)
