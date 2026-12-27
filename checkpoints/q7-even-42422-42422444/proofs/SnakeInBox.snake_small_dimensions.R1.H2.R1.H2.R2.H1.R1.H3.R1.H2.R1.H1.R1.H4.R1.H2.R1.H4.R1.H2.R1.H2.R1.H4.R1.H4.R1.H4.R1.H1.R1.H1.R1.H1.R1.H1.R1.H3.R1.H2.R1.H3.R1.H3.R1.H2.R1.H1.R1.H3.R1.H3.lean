import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37226 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85767947091996) (lf 747687700647411744) (lf 155653)) (node (lf 95119232770189) (lf 8486367065097252634678) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1130480481410842632) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 7305577260705321746440) (lf 3178765) (lf 3178765))) (node (node (lf 774704907278172292) (lf 1116978477548617756) (lf 891813892295540772) (lf 774704907278172292)) (node (lf 135802102669463) (lf 954865382698156090) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620439) (lf 1103478675661520916) (lf 8523620439) (lf 8523620439)) (node (lf 3547567) (lf 7674737322161552801800) (lf 3547567) (lf 3547567))) (node (node (lf 14564139157) (lf 109956934729768) (lf 882806693846089776) (lf 14564139157)) (node (lf 175926222913568) (lf 1035933474525855808) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040009) (lf 134703462531104) (lf 2040009) (lf 2040009)) (node (lf 3416479) (lf 7674638245168773726220) (lf 3416479) (lf 3416479))) (node (node (lf 15235113123) (lf 8486367059599694495788) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1035944470984310868) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007253) (lf 1103489672657010736) (lf 2007253) (lf 2007253)) (node (lf 102263910219834) (lf 7674737328758622568468) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 1597587) (lf 6863008536317934354460) (lf 972870983906312224) (lf 1597587)) (node (lf 516145) (lf 954863183674900534) (lf 516145) (lf 516145)) (node (lf 121510599237829) (lf 134702523547656) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244315) (lf 747672307484590088) (lf 3244315) (lf 3244315))) (node (node (lf 14027202705) (lf 1035913683316555804) (lf 828755801064947750) (lf 14027202705)) (node (lf 136352328261814) (lf 8486511182484352008250) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 1130493676490096662) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 7305577262904345001996) (lf 3391829) (lf 3391829))) (node (node (lf 102815008776339) (lf 123151745466408) (lf 7969930285327948841008) (lf 102815008776339)) (node (lf 14161584323) (lf 1026930672914841672) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 1103486373316771876) (lf 7315693613) (lf 7315693613)) (node (lf 837755301926486044) (lf 6051225691885624573972) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 125355399856260) (lf 8412670155297269645356) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399365) (lf 125351439925334) (lf 14027399365) (lf 14027399365)) (node (lf 2039929) (lf 134704134553680) (lf 2039929) (lf 2039929)) (node (lf 109960491647048) (lf 828752501456273430) (lf 109960491647048) (lf 109960491647048)))) (node (node (node (lf 13221568645) (lf 837755299711893532) (lf 891820483057057824) (lf 13221568645)) (node (lf 105564995944592) (lf 8412724203990356328502) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511405016791359471638) (lf 1103464381473275916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260711) (lf 7010510420318724866056) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 94566456066088) (lf 1071957877524906022) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 8412616123096857378880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 59930162274341) (lf 1103512760656707606) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391845) (lf 7305604284502109274124) (lf 3391845) (lf 3391845))) (node (node (lf 121506572230805) (lf 123153758814248) (lf 936859785516154954) (lf 121506572230805)) (node (lf 117111478853827) (lf 1026930673317609544) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906513073) (lf 138001058676774) (lf 15906513073) (lf 15906513073)) (node (lf 109960223064104) (lf 936830091722489876) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 22542605918217) (lf 94566456442924) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432453) (lf 1117018059967332442) (lf 5436432453) (lf 5436432453)) (node (lf 25502367852) (lf 1130514570298343492) (lf 25502367852) (lf 25502367852)) (node (lf 9060434006) (lf 7674701301061115166742) (lf 9060434006) (lf 9060434006)))) (node (node (node (lf 145140367032329) (lf 8486403079600620503068) (lf 6494019616045590200356) (lf 145140367032329)) (node (lf 169328146415636) (lf 8265006138411358617658) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101272277) (lf 1130514566540247052) (lf 15101272277) (lf 15101272277)) (node (lf 3359031) (lf 855785093397463048) (lf 3359031) (lf 3359031))) (node (node (lf 152837887811602) (lf 102260621656104) (lf 7969786166841337839658) (lf 152837887811602)) (node (lf 4228341815) (lf 105561572687936) (lf 4228341815) (lf 4228341815)) (node (lf 13208400238163494748198) (lf 1130512368456482842) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 7231862344203410636812) (lf 3359091) (lf 3359091))) (node (node (lf 158333969637404) (lf 8486322023603420708908) (lf 7969930296323065118788) (lf 158333969637404)) (node (lf 1468229559387742274) (lf 1026937269984641108) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2007267) (lf 138001058709546) (lf 2007267) (lf 2007267)) (node (lf 1008900883859898412) (lf 7969759133148945661972) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 1417261) (lf 7379535399074901999670) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 123153758896224) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 1130534362313244752) (lf 3195139) (lf 3195139)) (node (lf 1117015862219309152) (lf 6272631660065350516762) (lf 1117015862219309152) (lf 1117015862219309152))))) (node (node (node (node (lf 1161964990027153412) (lf 1116978477548240924) (lf 891802890870751264) (lf 1161964990027153412)) (node (lf 103915728511117) (lf 900819986804178998) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1103466580228128776) (lf 14295916691) (lf 14295916691)) (node (lf 3178773) (lf 675614713043927048) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 85769021243420) (lf 7305766427282834440228) (lf 1695889)) (node (lf 105015642742935) (lf 1008908577555529786) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 1103486372243030036) (lf 6510288929) (lf 6510288929)) (node (lf 3342663) (lf 7969930263337716285448) (lf 3342663) (lf 3342663))) (node (node (lf 118759605059732) (lf 109958276907048) (lf 972878686393663536) (lf 118759605059732)) (node (lf 869299194305118384) (lf 105561572851776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801099) (lf 138002668584992) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539325) (lf 936849886958714892) (lf 3539325) (lf 3539325))) (node (node (lf 6778298403) (lf 7822320301741961707564) (lf 6778298403) (lf 6778298403)) (node (lf 12101460473106039078920) (lf 123151745499222) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479)) (node (lf 1035930178205564986) (lf 7969930269934786052116) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 872488965) (lf 819740899860201500) (lf 936845484885409824) (lf 872488965)) (node (lf 909355) (lf 1008906378532274230) (lf 909355) (lf 909355)) (node (lf 9003002018649834406036) (lf 1130511267736879112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3440925) (lf 936823494652723208) (lf 3440925) (lf 3440925))) (node (node (lf 1812111379) (lf 1116978477951549468) (lf 828759099599880230) (lf 1812111379)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024035) (lf 1130496975025029142) (lf 6913024035) (lf 6913024035)) (node (lf 3539285) (lf 8781316788803793485836) (lf 3539285) (lf 3539285))) (node (node (lf 837755303000948874) (lf 136347495612456) (lf 936853188446388286) (lf 837755303000948874)) (node (lf 15235342531) (lf 109959619199048) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 1103492970386636836) (lf 15906676909) (lf 15906676909)) (node (lf 85770967367708) (lf 7010456383720266088468) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 3691323431) (lf 954857687458938924) (lf 3691323431) (lf 3691323431)) (node (lf 13490495625) (lf 1117019159478976598) (lf 13490495625) (lf 13490495625)) (node (lf 25233924184) (lf 134706147819630) (lf 25233924184) (lf 25233924184)) (node (lf 109960223342664) (lf 7305658333195195957270) (lf 109960223342664) (lf 109960223342664)))) (node (node (node (lf 11074183301) (lf 7822284264148849655836) (lf 972886377069330464) (lf 11074183301)) (node (lf 417811) (lf 1008906380545622070) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 134699569905676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 7674593206973476683784) (lf 3457321) (lf 3457321))) (node (node (lf 5704491029) (lf 954863182198259752) (lf 7674728331454972461094) (lf 5704491029)) (node (lf 12685107373) (lf 954868680159297600) (lf 12685107373) (lf 12685107373)) (node (lf 13134568224772871192612) (lf 1103472078994309146) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3539301) (lf 747674506507845644) (lf 3539301) (lf 3539301))) (node (node (lf 121506572181645) (lf 125352782102568) (lf 1071975470918910040) (lf 121506572181645)) (node (lf 125908377182341) (lf 1035937873914544200) (lf 125908377182341) (lf 125908377182341)) (node (lf 974947) (lf 1103490771497566246) (lf 974947) (lf 974947)) (node (lf 123154362794024) (lf 828752501322055700) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 1333088032240467976) (lf 9150593961442522431532) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7315480589) (lf 126452293746778) (lf 7315480589) (lf 7315480589)) (node (lf 2007277) (lf 1130514570432561222) (lf 2007277) (lf 2007277)) (node (lf 136348770959446) (lf 7674737329858134196246) (lf 136348770959446) (lf 136348770959446)))) (node (node (node (lf 1269899) (lf 954848888681562140) (lf 7453250307880231714852) (lf 1269899)) (node (lf 34638307581975) (lf 9150449853951027707962) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1130534357749841932) (lf 15101272265) (lf 15101272265)) (node (lf 3522871) (lf 936849886690279432) (lf 3522871) (lf 3522871))) (node (node (lf 10671546515) (lf 1116994970222805032) (lf 909828291207708714) (lf 10671546515)) (node (lf 106115691405471) (lf 105560230543424) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911015) (lf 1130522264061280282) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619))) (node (node (lf 158336117375009) (lf 7379535393577343860780) (lf 8781587036667273412678) (lf 158336117375009)) (node (lf 1035941177416278150) (lf 116556688998484) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023651) (lf 1130512369530224682) (lf 2023651) (lf 2023651)) (node (lf 94567329153068) (lf 7969786154746709934100) (lf 94567329153068) (lf 94567329153068))) (node (node (lf 24741897609229) (lf 8264979114614571089974) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223433) (lf 1035953267077333092) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 5682227753418909384712) (lf 3293443) (lf 3293443)) (node (lf 125353654730852) (lf 828753601236353050) (lf 125353654730852) (lf 125353654730852))))) (node (node (node (node (lf 1335429) (lf 7379472334386467536924) (lf 101166210138144) (lf 1335429)) (node (lf 6936768500368374268044) (lf 900819988146356278) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734814781461) (lf 1103472077786349576) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 828744803935240200) (lf 3162391) (lf 3162391))) (node (node (lf 1695879) (lf 8486511165991677591580) (lf 7969876235535350530084) (lf 1695879)) (node (lf 9076653869361651925142) (lf 102263037804602) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890961617) (lf 1103492969312894996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457357) (lf 666609712812425228) (lf 3457357) (lf 3457357))) (node (node (lf 50031738724379) (lf 116554273030184) (lf 7305793455477668479024) (lf 50031738724379)) (node (lf 106115490054320) (lf 8265096218100487585864) (lf 106115490054320) (lf 106115490054320)) (node (lf 109412288176133265261412394) (lf 1130494776941264932) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441023) (lf 7674728317161321299980) (lf 3441023) (lf 3441023))) (node (node (lf 6778363941) (lf 8412616112101741101100) (lf 6778363941) (lf 6778363941)) (node (lf 110514274869385) (lf 136347495645270) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523800631) (lf 1130534360165761072) (lf 8523800631) (lf 8523800631)) (node (lf 1026926277217255488) (lf 747680004065984534) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 1409392645) (lf 8486322014807327686684) (lf 108863999754272) (lf 1409392645)) (node (lf 1450033) (lf 1116992771199778870) (lf 1450033) (lf 1450033)) (node (lf 5973401671) (lf 1103496267042521096) (lf 5973401671) (lf 5973401671)) (node (lf 3211553) (lf 7010501413119470108680) (lf 3211553) (lf 3211553))) (node (node (lf 10403094675) (lf 954857684640038952) (lf 7674638259462424887334) (lf 10403094675)) (node (lf 105016045559979) (lf 9150620990736868098106) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789635) (lf 1103486372377247766) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 7674521151578461880332) (lf 3359067) (lf 3359067))) (node (node (lf 18143888236557) (lf 126450683035688) (lf 909834889216999492) (lf 18143888236557)) (node (lf 1613893) (lf 1117002666804461640) (lf 1613893) (lf 1613893)) (node (lf 8523735143) (lf 1103512761596231716) (lf 8523735143) (lf 8523735143)) (node (lf 85771235967004) (lf 7969687075554907602964) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 6912663591) (lf 94565114232876) (lf 6912663591) (lf 6912663591)) (node (lf 14564270217) (lf 136347898544214) (lf 14564270217) (lf 14564270217)) (node (lf 1121531563521802424) (lf 1130514569895690302) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 116557292945492) (lf 7305703369191469744150) (lf 116557292945492) (lf 116557292945492)))) (node (node (node (lf 1122439) (lf 8486367050803601473564) (lf 6494001601647080685604) (lf 1122439)) (node (lf 12282388643) (lf 1035927978309894198) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522861) (lf 7453250292487068925960) (lf 3522861) (lf 3522861))) (node (node (lf 117108525670547) (lf 1026920777309929512) (lf 7969885243834116915238) (lf 117108525670547)) (node (lf 12684992669) (lf 954868681233039424) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 1130496975293464602) (lf 15906676933) (lf 15906676933)) (node (lf 3457383) (lf 882782497342226444) (lf 3457383) (lf 3457383))) (node (node (lf 990895282651873420) (lf 8456585256) (lf 7674737351848366751806) (lf 990895282651873420)) (node (lf 8412670170696942895236) (lf 116554273046612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007699) (lf 1103496269055787046) (lf 1007699) (lf 1007699)) (node (lf 136348770959400) (lf 6494001592850987663380) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 7181017131) (lf 9150611975841031946284) (lf 7181017131) (lf 7181017131)) (node (lf 1495254455284219972) (lf 8486529217773582450784) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1941693) (lf 1103512763877933126) (lf 1941693) (lf 1941693)) (node (lf 9329000538) (lf 765696601867157530) (lf 9329000538) (lf 9329000538)))) (node (node (node (lf 3020136461) (lf 954848890023739420) (lf 7010555471708161441828) (lf 3020136461)) (node (lf 11437512780695877238806) (lf 8265042167208377647162) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107521051) (lf 1130488178797658132) (lf 6107521051) (lf 6107521051)) (node (lf 3473723) (lf 7305766411889671651336) (lf 3473723) (lf 3473723))) (node (node (lf 10134659209) (lf 105559156588584) (lf 7969849217236121141290) (lf 10134659209)) (node (lf 105565935583414) (lf 8486511185782886891584) (lf 105565935583414) (lf 105565935583414)) (node (lf 9076870067985174806694) (lf 137999849668640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 7674593209172499939340) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 8486340038001930223660) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 9150593983432754987092) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 1130517867088445482) (lf 2056403) (lf 2056403)) (node (lf 100064886964278) (lf 936849887495585812) (lf 100064886964278) (lf 100064886964278))) (node (node (lf 59926672416781) (lf 9150422830154240180278) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206735) (lf 126452293779558) (lf 15101206735) (lf 15101206735)) (node (lf 3547567) (lf 5534689829625983565832) (lf 3547567) (lf 3547567)) (node (lf 9329164394) (lf 7969759136447480545306) (lf 9329164394) (lf 9329164394))))) (node (node (node (node (lf 1597575) (lf 8412490002516081475612) (lf 972868784883023904) (lf 1597575)) (node (lf 8707709974640019669132) (lf 954863182601158710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531270608053633044) (lf 1103475376321282056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293463) (lf 7969669054559328321544) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 8486529180390187106332) (lf 8781541981979301953572) (lf 11879456909)) (node (lf 12953526455) (lf 102261695660090) (lf 12953526455) (lf 12953526455)) (node (lf 15101264080) (lf 1130488178931875862) (lf 15101264080) (lf 15101264080)) (node (lf 3244369) (lf 6493920523659648335884) (lf 3244369) (lf 3244369))) (node (node (lf 1270064576834265106) (lf 116555346772008) (lf 7674737344151785357360) (lf 1270064576834265106)) (node (lf 5033746499) (lf 9150539933640156676168) (lf 5033746499) (lf 5033746499)) (node (lf 7315742821) (lf 1130500274499485732) (lf 7315742821) (lf 7315742821)) (node (lf 85771235426332) (lf 7674755338759085572108) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 125905692565637) (lf 900814491930394668) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 123152416637014) (lf 14564270279) (lf 14564270279)) (node (lf 16712130791) (lf 134703463465030) (lf 16712130791) (lf 16712130791)) (node (lf 105562176995392) (lf 936831191234117654) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 4630814725) (lf 7084387479601361141788) (lf 130854232637472) (lf 4630814725)) (node (lf 106114751766673) (lf 1035927976699183158) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 1103512759717183496) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178789) (lf 7674584199774221926408) (lf 3178789) (lf 3178789))) (node (node (lf 12013723795) (lf 1026915279751708712) (lf 891813892429758502) (lf 12013723795)) (node (lf 105015911211163) (lf 1116994970625966138) (lf 105015911211163) (lf 105015911211163)) (node (lf 1035953273856082082) (lf 1130514567211335702) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440993) (lf 6493947545257412608012) (lf 3440993) (lf 3440993))) (node (node (lf 1279038238836817932) (lf 1026943867054456872) (lf 909835988728627270) (lf 1279038238836817932)) (node (lf 6778593349) (lf 1008916274808094792) (lf 6778593349) (lf 6778593349)) (node (lf 1958065) (lf 1103478676869480486) (lf 1958065) (lf 1958065)) (node (lf 100064618266664) (lf 101165002129428) (lf 100064618266664) (lf 100064618266664))) (node (node (lf 126455045701766) (lf 1026915279752085548) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263322349706) (lf 1117015860944044122) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007707) (lf 1103512763341062206) (lf 1007707) (lf 1007707)) (node (lf 1026937272333533268) (lf 909828289865531414) (lf 1026937272333533268) (lf 1026937272333533268)))) (node (node (node (lf 1122313) (lf 7822320292945868685340) (lf 7305658340891777351716) (lf 1122313)) (node (lf 837769598262853778) (lf 7379562422871689527354) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691792317210438565960) (lf 138001058463756) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3424565) (lf 7305703361494888349704) (lf 3424565) (lf 3424565))) (node (node (lf 954848892909928580) (lf 100064014286888) (lf 8781623047872106397734) (lf 954848892909928580)) (node (lf 69823350956091) (lf 1008911876090413120) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 1103486372645683226) (lf 1892455) (lf 1892455)) (node (lf 3457387) (lf 6125057699778824273932) (lf 3457387) (lf 3457387))) (node (node (lf 12819095707) (lf 819749695953223724) (lf 7969885260326791331908) (lf 12819095707)) (node (lf 47833655337027) (lf 116555346788436) (lf 47833655337027) (lf 47833655337027)) (node (lf 679987) (lf 1130534359494672422) (lf 679987) (lf 679987)) (node (lf 900814492802809900) (lf 7674593213570546450452) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 94569476931722) (lf 1035922480751755308) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 1035951066711900256) (lf 14027448523) (lf 14027448523)) (node (lf 8523735103) (lf 1130522267282505802) (lf 8523735103) (lf 8523735103)) (node (lf 1026943869403299936) (lf 891797393312579610) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 6346382602072256233604) (lf 1008892084881113116) (lf 7674638258362913259556) (lf 6346382602072256233604)) (node (lf 105015777091735) (lf 900822188511789114) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 1130493676355878932) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 7674728314962298044424) (lf 3408193) (lf 3408193))) (node (node (lf 14563860617) (lf 105560230330408) (lf 8781541985277836836906) (lf 14563860617)) (node (lf 1581121) (lf 8486529200181396406336) (lf 1581121) (lf 1581121)) (node (lf 2040039) (lf 16443179040) (lf 2040039) (lf 2040039)) (node (lf 3187075) (lf 828759097855049740) (lf 3187075) (lf 3187075))) (node (node (lf 11476983971) (lf 864785692227010604) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 134702523875376) (lf 1728691) (lf 1728691)) (node (lf 100064887128118) (lf 7453367392674450538516) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 11068532859376786243596) (lf 864791189785149494) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206673) (lf 134701181263908) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 6124985639985762959368) (lf 3227913) (lf 3227913)) (node (lf 837755296490520604) (lf 936849887898239002) (lf 837755296490520604) (lf 837755296490520604)))))) (node (node (node (node (node (lf 286725) (lf 1008892084880736284) (lf 765702099425329184) (lf 286725)) (node (lf 103915728511141) (lf 864791191127326774) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1103463281693196296) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7674512142180183867400) (lf 3195149) (lf 3195149))) (node (node (lf 1187979) (lf 85770363387932) (lf 936849888569327652) (lf 1187979)) (node (lf 105015642841255) (lf 9150539925943575281722) (lf 105015642841255) (lf 105015642841255)) (node (lf 8523571287) (lf 1130500273425743892) (lf 8523571287) (lf 8523571287)) (node (lf 3162439) (lf 7969885227341442498568) (lf 3162439) (lf 3162439))) (node (node (lf 14564139145) (lf 109957203165224) (lf 891813893100847152) (lf 14564139145)) (node (lf 106115691421881) (lf 9150620994035402981440) (lf 106115691421881) (lf 106115691421881)) (node (lf 136354878750920) (lf 134703730999328) (lf 136354878750920) (lf 136354878750920)) (node (lf 3441021) (lf 7969786150348663422988) (lf 3441021) (lf 3441021))) (node (node (lf 8338730055520019054755) (lf 864785693569187884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039095364) (lf 1117009263874359380) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2023543) (lf 1103490772168654896) (lf 2023543) (lf 2023543)) (node (lf 102263910252602) (lf 7969885233938512265236) (lf 102263910252602) (lf 102263910252602)))) (node (node (node (lf 1597603) (lf 7084369465202851627036) (lf 101166881308704) (lf 1597603)) (node (lf 909361) (lf 9150539923744552026166) (lf 909361) (lf 909361)) (node (lf 119311307415701) (lf 138001058430984) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 792708304429383688) (lf 3277083) (lf 3277083))) (node (node (lf 936845489248239752) (lf 1035913684658733084) (lf 7305676356389798494246) (lf 936845489248239752)) (node (lf 1531963) (lf 1008908578226700346) (lf 1531963) (lf 1531963)) (node (lf 6778806339) (lf 1103473178237517846) (lf 6778806339) (lf 6778806339)) (node (lf 3424597) (lf 7453151215494289850380) (lf 3424597) (lf 3424597))) (node (node (lf 6862900449933387776138) (lf 125351037157416) (lf 882809992917844030) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1035937872303800392) (lf 15235326147) (lf 15235326147)) (node (lf 892973) (lf 1130507971080994852) (lf 892973) (lf 892973)) (node (lf 900805696441352220) (lf 6125012668180596998164) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 1026915284114751620) (lf 8486457131592242069548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 1117018059967332438) (lf 114912455598217) (lf 114912455598217)) (node (lf 206716307161176) (lf 138002669437008) (lf 206716307161176) (lf 206716307161176)) (node (lf 1008916276754251848) (lf 7674584207470803320854) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 10000375941) (lf 9150422815860589019164) (lf 936856480001851424) (lf 10000375941)) (node (lf 1466419) (lf 8486511180285328752694) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130485979237498892) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7231871349203642138632) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 837769590141796392) (lf 7305766428382346068006) (lf 1220629)) (node (lf 9224218816401005428890) (lf 900825485704495168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1603340847750594628) (lf 1130534358420930582) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3424613) (lf 7674539165976971395084) (lf 3424613) (lf 3424613))) (node (node (lf 103914386186381) (lf 1035953265466703912) (lf 972888582535184458) (lf 103914386186381)) (node (lf 125908377182403) (lf 9150611991234194735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 1712305) (lf 1103486373450989606) (lf 1712305) (lf 1712305)) (node (lf 116557292929064) (lf 972858889278324756) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 26940786663433) (lf 8412724198492798189612) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436432397) (lf 125352782102618) (lf 5436432397) (lf 5436432397)) (node (lf 2056429) (lf 1103496271069052996) (lf 2056429) (lf 2056429)) (node (lf 123154362794070) (lf 7969849206241004863510) (lf 123154362794070) (lf 123154362794070)))) (node (node (node (lf 13490004101) (lf 900805694495195164) (lf 828755800930730020) (lf 13490004101)) (node (lf 20669825044) (lf 8412580091001303466042) (lf 20669825044) (lf 20669825044)) (node (lf 136903762026697) (lf 1103496267310956556) (lf 136903762026697) (lf 136903762026697)) (node (lf 3408183) (lf 882806691161735176) (lf 3408183) (lf 3408183))) (node (node (lf 1252047979033059346) (lf 1008908577555300392) (lf 855785095679164458) (lf 1252047979033059346)) (node (lf 69823216705591) (lf 1008911876090445888) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563297027211302) (lf 1130514567479771162) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391859) (lf 7305649320498383061004) (lf 3391859) (lf 3391859))) (node (node (lf 158336117121052) (lf 819749697295401004) (lf 8781587035567761784900) (lf 158336117121052)) (node (lf 927851487757353094) (lf 1035944469373599828) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007251) (lf 1130507971483648042) (lf 2007251) (lf 2007251)) (node (lf 1035922481624170540) (lf 7231916391796985692180) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 26941055131685) (lf 7822257256844736544822) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1117015861346893920) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 1103512765085892696) (lf 3219847) (lf 3219847)) (node (lf 123154363039840) (lf 6493992588950267789338) (lf 123154363039840) (lf 123154363039840))))) (node (node (node (node (lf 1106053) (lf 85770363011100) (lf 936838887815544864) (lf 1106053)) (node (lf 130304007577741) (lf 8265042165009354391606) (lf 130304007577741) (lf 130304007577741)) (node (lf 116562394103954) (lf 1130488177992351752) (lf 116562394103954) (lf 116562394103954)) (node (lf 3195157) (lf 6051207670890045292552) (lf 3195157) (lf 3195157))) (node (node (lf 1302667) (lf 1116978477548650524) (lf 7969849213937586257956) (lf 1302667)) (node (lf 135802505322647) (lf 1035930175722405946) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510223393) (lf 1130507970007253012) (lf 6510223393) (lf 6510223393)) (node (lf 3408201) (lf 8781587002582412951560) (lf 3408201) (lf 3408201))) (node (node (lf 118759605059720) (lf 1117002666804314152) (lf 1071957878195994672) (lf 118759605059720)) (node (lf 106115624304824) (lf 1116998269160849472) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030076604459) (lf 134704670638112) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 972878683977744396) (lf 3359103) (lf 3359103))) (node (node (lf 3020234789) (lf 900814489246040108) (lf 3020234789) (lf 3020234789)) (node (lf 114912455614661) (lf 125351037190230) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147447) (lf 1103500667773452336) (lf 8121147447) (lf 8121147447)) (node (lf 102263910383674) (lf 693636808134836246) (lf 102263910383674) (lf 102263910383674)))) (node (node (node (lf 1409359877) (lf 819740900128636956) (lf 972874282441244704) (lf 1409359877)) (node (lf 516135) (lf 1026920777310191670) (lf 516135) (lf 516135)) (node (lf 9002984002601856041108) (lf 1103490769484300296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3490077) (lf 972852292208558088) (lf 3490077) (lf 3490077))) (node (node (lf 5570207763) (lf 819749693805658152) (lf 7231916401692590342182) (lf 5570207763)) (node (lf 11585104751532957909034) (lf 1026922976736215098) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181459523) (lf 1103478675795738646) (lf 7181459523) (lf 7181459523)) (node (lf 3359063) (lf 5682272791614206427148) (lf 3359063) (lf 3359063))) (node (node (lf 837756402512576650) (lf 8456421416) (lf 972881985465417790) (lf 837756402512576650)) (node (lf 14161633475) (lf 1008916274136957000) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 1130514568150859812) (lf 1957999) (lf 1957999)) (node (lf 1008892087498440732) (lf 7231817312605183361044) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 6912548903) (lf 94564040491052) (lf 6912548903) (lf 6912548903)) (node (lf 14564335817) (lf 126452293746774) (lf 14564335817) (lf 14564335817)) (node (lf 16712130777) (lf 138004682702958) (lf 16712130777) (lf 16712130777)) (node (lf 109960491778120) (lf 7674593214670058078230) (lf 109960491778120) (lf 109960491778120)))) (node (node (node (lf 13221666949) (lf 864776896133988380) (lf 972891874627551264) (lf 13221666949)) (node (lf 3959873587) (lf 8486529194683838267446) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 137998104789004) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522857) (lf 7969741112153366380552) (lf 3522857) (lf 3522857))) (node (node (lf 10182981046450943836164) (lf 100061329932328) (lf 7969876236634862157862) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 8265096213702441074752) (lf 12685107357) (lf 12685107357)) (node (lf 1603340847750348836) (lf 1130493676758532122) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3359079) (lf 765688905285763084) (lf 3359079) (lf 3359079))) (node (node (lf 846763051944411276) (lf 126450951569448) (lf 7305793463174249873470) (lf 846763051944411276)) (node (lf 1026937276696404162) (lf 1117002666804592712) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974931) (lf 1130512369261789222) (lf 974931) (lf 974931)) (node (lf 125353654517800) (lf 7231862348601457147924) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 1333091880732491784) (lf 1008900882987483180) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7315529797) (lf 136347495776346) (lf 7315529797) (lf 7315529797)) (node (lf 2007261) (lf 1103496271203270726) (lf 2007261) (lf 2007261)) (node (lf 9060728918) (lf 7969930271034297679894) (lf 9060728918) (lf 9060728918)))) (node (node (node (lf 1400971) (lf 954848888949997596) (lf 7969759141945038684196) (lf 1400971)) (node (lf 65424633159703) (lf 7822320309438543102010) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 1103464382010146836) (lf 16711950553) (lf 16711950553)) (node (lf 3359035) (lf 972878683709308936) (lf 3359035) (lf 3359035))) (node (node (lf 12282159251) (lf 102263037575208) (lf 936849888971980842) (lf 12282159251)) (node (lf 106115691372703) (lf 1116998268757950528) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577781927) (lf 1130534358689366042) (lf 16577781927) (lf 16577781927)) (node (lf 3375481) (lf 828753600296828940) (lf 3375481) (lf 3375481))) (node (node (lf 1335331) (lf 837764094731173932) (lf 8781623065464292442182) (lf 1335331)) (node (lf 1035941177349128326) (lf 8412724220483030745172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 909820591472197674) (lf 2023635) (lf 2023635)) (node (lf 837769595577647158) (lf 855785094202769428) (lf 837769595577647158) (lf 837769595577647158))) (node (node (lf 59926403964965) (lf 8412553067204515938358) (lf 59926403964965) (lf 59926403964965)) (node (lf 184724396580936) (lf 1117018059967381604) (lf 184724396580936) (lf 184724396580936)) (node (lf 3416479) (lf 630578716770140168) (lf 3416479) (lf 3416479)) (node (lf 126453166194790) (lf 6494019610548032061466) (lf 126453166194790) (lf 126453166194790))))) (node (node (node (node (lf 1597573) (lf 7822194192156302082076) (lf 882796790993436704) (lf 1597573)) (node (lf 8707709976289488486564) (lf 9150485880549023481910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 1130493675550572552) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 7231799291609604079624) (lf 3211543) (lf 3211543))) (node (node (lf 1695903) (lf 1008892085552283676) (lf 8781532974780047196196) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1008908577555562554) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709823844560) (lf 1130514567077117972) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490125) (lf 6051198665889813790732) (lf 3490125) (lf 3490125))) (node (node (lf 50031738707987) (lf 1008922871206674472) (lf 7674728336952530599984) (lf 50031738707987)) (node (lf 1597507) (lf 8412670170690432434248) (lf 1597507) (lf 1597507)) (node (lf 109412288167125515646877738) (lf 1103475378200330276) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473791) (lf 7969876222341210996748) (lf 3473791) (lf 3473791))) (node (node (lf 6778298373) (lf 8486403088396713525292) (lf 6778298373) (lf 6778298373)) (node (lf 119311039013063) (lf 8456454230) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798679) (lf 134702926594110) (lf 7986798679) (lf 7986798679)) (node (lf 1035933476472012864) (lf 792716001010778134) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 2483134469) (lf 819740901202378780) (lf 111063023042592) (lf 2483134469)) (node (lf 4362477609) (lf 100064014549046) (lf 4362477609) (lf 4362477609)) (node (lf 5973401623) (lf 1130517864806744072) (lf 5973401623) (lf 5973401623)) (node (lf 3244321) (lf 7231862342004387381256) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 94563771711528) (lf 7969786164642314584102) (lf 12013707411)) (node (lf 103916399583387) (lf 1035930177333149754) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 6051225687487578062860) (lf 3391835) (lf 3391835))) (node (node (lf 15944730714125) (lf 7114276904) (lf 936856486981271620) (lf 15944730714125)) (node (lf 4899512387) (lf 109959619231816) (lf 4899512387) (lf 4899512387)) (node (lf 16040902862) (lf 1130534359360454692) (lf 16040902862) (lf 16040902862)) (node (lf 1116978478555529244) (lf 738671705165398036) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 10847144912192706764834) (lf 1116987273641639980) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7969930299079227113608) (lf 1026943867054456922) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2056315) (lf 1103496270666399806) (lf 2056315) (lf 2056315)) (node (lf 116557561380948) (lf 7674638250666331865110) (lf 116557561380948) (lf 116557561380948)))) (node (node (node (lf 1237127) (lf 864776897476165660) (lf 828753601907441700) (lf 1237127)) (node (lf 12282388627) (lf 1116992771199942710) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1130496974353940492) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 7969759126551875895304) (lf 3244337) (lf 3244337))) (node (node (lf 10537312389) (lf 1035927976698888232) (lf 8781541983078813581350) (lf 10537312389)) (node (lf 1564735) (lf 9150539929242110165056) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1130500273828397082) (lf 15906676901) (lf 15906676901)) (node (lf 3359083) (lf 891789696731185164) (lf 3359083) (lf 3359083))) (node (node (lf 8117414155484147122316) (lf 136347898544168) (lf 7969885257028256448574) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 1008922871206690900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007667) (lf 1130517866820010022) (lf 1007667) (lf 1007667)) (node (lf 819749699509993516) (lf 828753600833699860) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 58827831877675) (lf 1026915281496997932) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495254455284219916) (lf 1026943867457142880) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1810621) (lf 1130534361642156102) (lf 1810621) (lf 1810621)) (node (lf 136348770959450) (lf 101165404782618) (lf 136348770959450) (lf 136348770959450)))) (node (node (node (lf 1206988891270258692) (lf 9150539909450900865052) (lf 7231916400593078714404) (lf 1206988891270258692)) (node (lf 105015777091763) (lf 8412616119798322495546) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388194831515674) (lf 134700106776596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522875) (lf 7674701293364533772296) (lf 3522875) (lf 3522875))) (node (node (lf 12416376981) (lf 1008911876090232872) (lf 7453367404769078444074) (lf 12416376981)) (node (lf 105565935583390) (lf 1008911876761583680) (lf 105565935583390) (lf 105565935583390)) (node (lf 1892581) (lf 134701583253536) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 828755799320117260) (lf 3473785) (lf 3473785))) (node (node (lf 11476967587) (lf 837764095804915756) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1008922873220038740) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 1103500667370799146) (lf 2056371) (lf 2056371)) (node (lf 100064886997046) (lf 1071957876316946452) (lf 100064886997046) (lf 100064886997046))) (node (node (lf 59926403915789) (lf 837769594705231926) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 1117019159881777254) (lf 15101206729) (lf 15101206729)) (node (lf 3383707) (lf 5682263782215928414216) (lf 3383707) (lf 3383707)) (node (lf 136348771008632) (lf 855785094605422618) (lf 136348771008632) (lf 136348771008632))))) (node (node (node (node (lf 1204363) (lf 774704904928591900) (lf 101166478606368) (lf 1204363)) (node (lf 8707709976289488437388) (lf 8265096208204882935862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531272257522401300) (lf 1130496974085505032) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326231) (lf 693629111553441800) (lf 3326231) (lf 3326231))) (node (node (lf 14026940557) (lf 1026906484061798428) (lf 8781559996377811468324) (lf 14026940557)) (node (lf 136902151184567) (lf 1116994970223067194) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709823844560) (lf 134700240994326) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260753) (lf 828743704692031500) (lf 3260753) (lf 3260753))) (node (node (lf 87421711769747) (lf 1117009263874179112) (lf 7969885249331675054128) (lf 87421711769747)) (node (lf 5570617411) (lf 954873080621727816) (lf 5570617411) (lf 5570617411)) (node (lf 893035) (lf 134702523777060) (lf 893035) (lf 893035)) (node (lf 774704906874748956) (lf 7969930265536739541004) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 94569074278532) (lf 954857684774584364) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 1117015860944044118) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130743) (lf 138001998348358) (lf 16712130743) (lf 16712130743)) (node (lf 954873081225707592) (lf 6125057705276382412822) (lf 954873081225707592) (lf 954873081225707592)))) (node (node (node (lf 9463472261) (lf 7379535384781250838556) (lf 891817184522125344) (lf 9463472261)) (node (lf 12953460909) (lf 100062672404534) (lf 12953460909) (lf 12953460909)) (node (lf 5839052823) (lf 1130534357481406472) (lf 5839052823) (lf 5839052823)) (node (lf 3195173) (lf 7969732104954111623176) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 1035922479140667432) (lf 909828290939273254) (lf 14161207443)) (node (lf 102816351084699) (lf 7822320312737077985344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 1103496267982045206) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 828747003226963980) (lf 3490145) (lf 3490145))) (node (node (lf 1279039888305586188) (lf 1035951066443415592) (lf 936857586492899398) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 9150593976835685220424) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040730801) (lf 1130500274633703462) (lf 16040730801) (lf 16040730801)) (node (lf 100064886702120) (lf 855765297221861396) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 1035927981061849222) (lf 1035922479141044268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13826089098) (lf 123153758814298) (lf 13826089098) (lf 13826089098)) (node (lf 1007675) (lf 1130534361105285182) (lf 1007675) (lf 1007675)) (node (lf 1035944471588290644) (lf 936849887629803542) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 145138219294724) (lf 900805693153017884) (lf 7453232293481722200100) (lf 145138219294724)) (node (lf 3422855189) (lf 7822284280641524072506) (lf 3422855189) (lf 3422855189)) (node (lf 12691900407449987498056) (lf 1130507969470382092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3473717) (lf 7453277314084833198088) (lf 3473717) (lf 3473717))) (node (node (lf 1237015) (lf 864793387331960872) (lf 828759099868315690) (lf 1237015)) (node (lf 4362592311) (lf 1026926274868330560) (lf 4362592311) (lf 4362592311)) (node (lf 61029808136231) (lf 1130507970409906202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506539) (lf 6272631652368769122316) (lf 3506539) (lf 3506539))) (node (node (lf 12819095703) (lf 819749696221659180) (lf 8781541999571487998020) (lf 12819095703)) (node (lf 56630687899719) (lf 1117009263874195540) (lf 56630687899719) (lf 56630687899719)) (node (lf 13651140118577370775602) (lf 1103478677137915946) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 954857688331354156) (lf 7969741118750436147220) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 102266125508746) (lf 1116987273641803820) (lf 102266125508746) (lf 102266125508746)) (node (lf 14027448519) (lf 9150621011627589025888) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529086) (lf 1130534361910591562) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 1035951068658057312) (lf 936833390257373210) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 702640716170477700) (lf 1026906483659030556) (lf 7969786163542802956324) (lf 702640716170477700)) (node (lf 135802505339063) (lf 954865381355978810) (lf 135802505339063) (lf 135802505339063)) (node (lf 123160135106716) (lf 1103473178103300116) (lf 123160135106716) (lf 123160135106716)) (node (lf 3440961) (lf 7969876220142187741192) (lf 3440961) (lf 3440961))) (node (node (lf 14564139159) (lf 1116998268757737512) (lf 7674755355251759988778) (lf 14564139159)) (node (lf 35738356162593) (lf 1026926275271098432) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892553) (lf 134702925594656) (lf 1892553) (lf 1892553)) (node (lf 3219847) (lf 7010555458514021908492) (lf 3219847) (lf 3219847))) (node (node (lf 12013854883) (lf 864785692495446060) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 1026937271729553492) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224480056518695862450) (lf 138001058758704) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1116992772475125814) (lf 7674728321559367811092) (lf 1116992772475125814) (lf 1116992772475125814))) (node (node (lf 97318390292645) (lf 864791190053584950) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 16443179131) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 6493920521460625080328) (lf 3260681) (lf 3260681)) (node (lf 864776894657396764) (lf 7674728324857902694426) (lf 864776894657396764) (lf 864776894657396764)))))) (node (node (node (node (node (lf 548869) (lf 1026906483658653724) (lf 792723697592205344) (lf 548869)) (node (lf 97318390243469) (lf 9150449851752004452406) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1103464381204840456) (lf 5839151171) (lf 5839151171)) (node (lf 3244301) (lf 7969660047360073564168) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 1008892084881145884) (lf 972878685588357156) (lf 1187975)) (node (lf 105015642841239) (lf 954865384040333370) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 134702523645972) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 8781541966586139164680) (lf 3227975) (lf 3227975))) (node (node (lf 101165137297544) (lf 1008916274136809512) (lf 909828291610361904) (lf 101165137297544)) (node (lf 106115691389105) (lf 1035933475868033088) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030211084363) (lf 138002265882656) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473789) (lf 882806691430170636) (lf 3473789) (lf 3473789))) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 12101460469257547055112) (lf 116556689129556) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523817079) (lf 1130512369932877872) (lf 8523817079) (lf 8523817079)) (node (lf 1008908580441292858) (lf 8781541973183208931348) (lf 1008908580441292858) (lf 1008908580441292858)))) (node (node (node (lf 7158066364012550996100) (lf 7379517370382741323804) (lf 882802288551657504) (lf 7158066364012550996100)) (node (lf 352295) (lf 954863185017077814) (lf 352295) (lf 352295)) (node (lf 121510330671253) (lf 1103486371437723656) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326235) (lf 101164196823048) (lf 3326235) (lf 3326235))) (node (node (lf 1204243) (lf 1116978477548781596) (lf 7453250308979743342630) (lf 1204243)) (node (lf 34638576115755) (lf 9150593969139103825978) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 7674512144379207122956) (lf 3473749) (lf 3473749))) (node (node (lf 711654513434574986) (lf 126450683002920) (lf 891817192172601406) (lf 711654513434574986)) (node (lf 13624729795) (lf 109958277021768) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 1103489671851704356) (lf 1941733) (lf 1941733)) (node (lf 900805696709787676) (lf 6272586620770541846548) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 125355869642884) (lf 954857686116761644) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270277) (lf 125352782102614) (lf 14564270277) (lf 14564270277)) (node (lf 25233924214) (lf 134704671424600) (lf 25233924214) (lf 25233924214)) (node (lf 1026930675263766600) (lf 6494001593950499291158) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 11074117765) (lf 837755301054070812) (lf 972885277557686304) (lf 11074117765)) (node (lf 450611) (lf 1008906379203444790) (lf 450611) (lf 450611)) (node (lf 53332287348821) (lf 1103466580496564236) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408169) (lf 7305658325498614562824) (lf 3408169) (lf 3408169))) (node (node (lf 1946329107) (lf 864791188308672552) (lf 7969849215037097885734) (lf 1946329107)) (node (lf 9224227823600260169882) (lf 9150485886046581620800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1603340847750594596) (lf 134700509429786) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457381) (lf 7969687071156861091852) (lf 3457381) (lf 3457381))) (node (node (lf 121506572230797) (lf 125351439925288) (lf 972891881070067792) (lf 121506572230797)) (node (lf 125908377215173) (lf 1026930674659786824) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857723101360) (lf 1130507971215212582) (lf 130857723101360) (lf 130857723101360)) (node (lf 9060401192) (lf 6125057704176870785044) (lf 9060401192) (lf 9060401192))) (node (node (lf 26940786647049) (lf 8486511174787770613804) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315480645) (lf 126450951569498) (lf 7315480645) (lf 7315480645)) (node (lf 2056413) (lf 1103500669115629636) (lf 2056413) (lf 2056413)) (node (lf 123154631229526) (lf 7305793441184017317910) (lf 123154631229526) (lf 123154631229526)))) (node (node (node (lf 900799099506311300) (lf 9150485866255372320796) (lf 7010528450110397169700) (lf 900799099506311300)) (node (lf 1499191) (lf 8486367067296275890234) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1103500665357533196) (lf 14564368585) (lf 14564368585)) (node (lf 3424567) (lf 891813890416492552) (lf 3424567) (lf 3424567))) (node (node (lf 152837888065559) (lf 1026922976333217832) (lf 882806693443436586) (lf 152837888065559)) (node (lf 8523341883) (lf 1026926274868363328) (lf 8523341883) (lf 8523341883)) (node (lf 15504007335) (lf 1130517866014703642) (lf 15504007335) (lf 15504007335)) (node (lf 3424627) (lf 7453223273088327909388) (lf 3424627) (lf 3424627))) (node (node (lf 1297089473536073756) (lf 9150404810258172526636) (lf 8781560015069509140550) (lf 1297089473536073756)) (node (lf 8486430125394151096454) (lf 116555346821204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007219) (lf 1130511270018580522) (lf 2007219) (lf 2007219)) (node (lf 94567328989228) (lf 7305703368091958116372) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 26941055131661) (lf 837769592020877366) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074416656582) (lf 1035953265735155812) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907)) (node (lf 125353654567012) (lf 7969732114849716273178) (lf 125353654567012) (lf 125353654567012))))) (node (node (node (node (lf 1138821) (lf 6715389547731715719196) (lf 972867685371379744) (lf 1138821)) (node (lf 103915460010125) (lf 8412616117599299239990) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 134699301470216) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 6124994647185017716744) (lf 3227925) (lf 3227925))) (node (node (lf 1695883) (lf 85770363420700) (lf 7305793448880598712356) (lf 1695883)) (node (lf 7010591510958326464662) (lf 102261695627322) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287299617) (lf 1103489670777962516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457353) (lf 5534689831825006821388) (lf 3457353) (lf 3457353))) (node (node (lf 118759605043336) (lf 109959619084328) (lf 7305766433879904206896) (lf 118759605043336)) (node (lf 106115624304816) (lf 954873077937373256) (lf 106115624304816) (lf 106115624304816)) (node (lf 109412288176133265261609034) (lf 138004682096672) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3383707) (lf 1071957875780075532) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 900814489514475564) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125765) (lf 126450683035734) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523800679) (lf 1130522265537675312) (lf 8523800679) (lf 8523800679)) (node (lf 1116994971498381370) (lf 6051225692985136201750) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 2483101701) (lf 8264961085922410414108) (lf 104465953177632) (lf 2483101701)) (node (lf 909351) (lf 1035927976699150390) (lf 909351) (lf 909351)) (node (lf 9003002017000365523092) (lf 1130512367248523272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522845) (lf 6272631650169745866760) (lf 3522845) (lf 3522845))) (node (node (lf 1812127763) (lf 837764092583575592) (lf 7305703377987562766374) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1026922978078392378) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181459491) (lf 1130500273559961622) (lf 7181459491) (lf 7181459491)) (node (lf 3178841) (lf 6051207673089068548108) (lf 3178841) (lf 3178841))) (node (node (lf 1286173) (lf 123151745499176) (lf 1071961177267748926) (lf 1286173)) (node (lf 15235375299) (lf 1026930672914874440) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324327) (lf 1103496268921569316) (lf 69826438324327) (lf 69826438324327)) (node (lf 1026906486276390940) (lf 7305604288900155785236) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 56628540153895) (lf 1008900880974135340) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311039013001) (lf 136347495776342) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712130745) (lf 1103490773108179006) (lf 16712130745) (lf 16712130745)) (node (lf 1117002667811340360) (lf 7453250300183650320406) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 13221798021) (lf 864776896402423836) (lf 1071975465952673824) (lf 13221798021)) (node (lf 3691405347) (lf 1026920777712959542) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391789) (lf 828755799051681800) (lf 3391789) (lf 3391789))) (node (node (lf 10537312403) (lf 100061598367784) (lf 7453376409769309945894) (lf 10537312403)) (node (lf 12953559213) (lf 8412670166292385923136) (lf 12953559213) (lf 12953559213)) (node (lf 15369789637) (lf 1130494776270176282) (lf 15369789637) (lf 15369789637)) (node (lf 3408231) (lf 101164465258508) (lf 3408231) (lf 3408231))) (node (node (lf 990878240020267148) (lf 126452293746728) (lf 7674728344649111994430) (lf 990878240020267148)) (node (lf 954873085387358340) (lf 109959619362888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974899) (lf 1103492970520854566) (lf 974899) (lf 974899)) (node (lf 9329000488) (lf 7674584206371291693076) (lf 9329000488) (lf 9329000488))) (node (node (lf 1400875) (lf 8486529189186280128556) (lf 1400875) (lf 1400875)) (node (lf 5436383245) (lf 8456585306) (lf 5436383245) (lf 5436383245)) (node (lf 2007229) (lf 1130517868967493702) (lf 2007229) (lf 2007229)) (node (lf 123154631229530) (lf 738675003700281370) (lf 123154631229530) (lf 123154631229530)))) (node (node (node (lf 1663115) (lf 8265096193911231774748) (lf 8781415881189735350308) (lf 1663115)) (node (lf 11437512784544503578662) (lf 900822185827434554) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1130485979774369812) (lf 16711885001) (lf 16711885001)) (node (lf 3391803) (lf 1071957875511640072) (lf 3391803) (lf 3391803))) (node (node (lf 12282224791) (lf 954868679756480552) (lf 972878685991010346) (lf 12282224791)) (node (lf 105015911309471) (lf 105561572720704) (lf 105015911309471) (lf 105015911309471)) (node (lf 15503777959) (lf 134701180551200) (lf 15503777959) (lf 15503777959)) (node (lf 3408249) (lf 7231871351402665394188) (lf 3408249) (lf 3408249))) (node (node (lf 2617548835) (lf 8264979109117012951084) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8486511196778003169364) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 1130514568553513002) (lf 2023603) (lf 2023603)) (node (lf 900819990092513334) (lf 882806691967041556) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 26941055082509) (lf 8486340043499488362550) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 125352782151780) (lf 123709085573321) (lf 123709085573321)) (node (lf 3449251) (lf 7305541231908302716936) (lf 3449251) (lf 3449251)) (node (lf 136348770959466) (lf 7453250302382673575962) (lf 136348770959466) (lf 136348770959466))))) (node (node (node (node (lf 1204359) (lf 774704903586414620) (lf 891803990382395424) (lf 1204359)) (node (lf 8707655931444491223180) (lf 900819989488533558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531272257522516036) (lf 1103473177297993736) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 927828394321723526) (lf 9150593952646429409308) (lf 7674737337554715590692) (lf 927828394321723526)) (node (lf 9076653869361651826838) (lf 1026922976333479994) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101296856) (lf 1103496267847827476) (lf 15101296856) (lf 15101296856)) (node (lf 3178833) (lf 6124985642184786214924) (lf 3178833) (lf 3178833))) (node (node (lf 1270046982634954770) (lf 1026937269984591912) (lf 7969876242132420296752) (lf 1270046982634954770)) (node (lf 4765294659) (lf 8486457146985404858440) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176132714901618730) (lf 1130496975964553252) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539327) (lf 7674737324360576057356) (lf 3539327) (lf 3539327))) (node (node (lf 88255274378863047984037892) (lf 900814490588217388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 1026943867054456918) (lf 14027399367) (lf 14027399367)) (node (lf 7986798647) (lf 138001461477438) (lf 7986798647) (lf 7986798647)) (node (lf 105562445267008) (lf 101165136347158) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 2483200005) (lf 9150404801462079504412) (lf 114361557975072) (lf 2483200005)) (node (lf 35737416605737) (lf 1008906378532306998) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 1103500665089097736) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 7305649318299359805448) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 94564040146984) (lf 855785095410728998) (lf 14161191059)) (node (lf 105015911276715) (lf 1116994970223198266) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 6125012663782550487052) (lf 3490139) (lf 3490139))) (node (node (lf 18143888187405) (lf 136347495645224) (lf 972885284000301124) (lf 18143888187405)) (node (lf 6778560579) (lf 8412724213885960978504) (lf 6778560579) (lf 6778560579)) (node (lf 1958125) (lf 1103475378334548006) (lf 1958125) (lf 1958125)) (node (lf 1116978478823964700) (lf 747678904554356756) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 127005875298467) (lf 94566456410156) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1035951066443415642) (lf 1663051) (lf 1663051)) (node (lf 1040507) (lf 1130517868430622782) (lf 1040507) (lf 1040507)) (node (lf 1008922873824018516) (lf 882806692101259286) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 1368199) (lf 9150449837458353291292) (lf 7010510435711887654948) (lf 1368199)) (node (lf 12550824099) (lf 100064014712886) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 1130500272888872972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375413) (lf 828759097586614280) (lf 3375413) (lf 3375413))) (node (node (lf 14295474325) (lf 100062672109608) (lf 8781559997477323096102) (lf 14295474325)) (node (lf 35738356244535) (lf 954868682575216704) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369543845) (lf 134702523695130) (lf 15369543845) (lf 15369543845)) (node (lf 3391851) (lf 936825693675978764) (lf 3391851) (lf 3391851))) (node (node (lf 990895282651824268) (lf 7379517379178834346028) (lf 7969930293024530235454) (lf 990895282651824268)) (node (lf 1026937276696404100) (lf 1026937269984608340) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 811091) (lf 1103500667102363686) (lf 811091) (lf 811091)) (node (lf 837764098019508268) (lf 7231871355800711905300) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 7181131819) (lf 1035922479409578028) (lf 7181131819) (lf 7181131819)) (node (lf 1495254454881517580) (lf 9150612004428334268512) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1126034063100707004) (lf 1103496271471706186) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 9060728922) (lf 855768595756744730) (lf 9060728922) (lf 9060728922)))) (node (node (node (lf 95118293082253) (lf 954848891365916700) (lf 7305703376888051138596) (lf 95118293082253)) (node (lf 101717107957927) (lf 8486403096093294919738) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 137998641659924) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7969849198544423469064) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 1026926274868150312) (lf 7453376411968333201450) (lf 14563860629)) (node (lf 105565935550622) (lf 9150593972437638709312) (lf 105565935550622) (lf 105565935550622)) (node (lf 16711999717) (lf 138000118136864) (lf 16711999717) (lf 16711999717)) (node (lf 3506553) (lf 7453250294686092181516) (lf 3506553) (lf 3506553))) (node (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8486529211176512684116) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859795) (lf 1103512761998884906) (lf 1859795) (lf 1859795)) (node (lf 1008906381418037302) (lf 7231979442191768993812) (lf 1008906381418037302) (lf 1008906381418037302))) (node (node (lf 11068532859376786292772) (lf 7379562420672666271798) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085524113) (lf 136347898544234) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178761) (lf 666607513789169672) (lf 3178761) (lf 3178761)) (node (lf 774704900767809564) (lf 882806692369694746) (lf 774704900767809564) (lf 774704900767809564))))) (node (node (node (node (lf 1335435) (lf 9150359765465805717532) (lf 891806189405683744) (lf 1335435)) (node (lf 401451) (lf 8412670160794827784246) (lf 401451) (lf 401451)) (node (lf 119311307530437) (lf 1103478674856214536) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162395) (lf 828747002958528520) (lf 3162395) (lf 3162395))) (node (node (lf 11879456905) (lf 9150611967044938924060) (lf 7969930278730879074340) (lf 11879456905)) (node (lf 16711622839) (lf 102263037837370) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 137998775877654) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7010429357724455305228) (lf 3342673) (lf 3342673))) (node (node (lf 102815008792731) (lf 116556688949288) (lf 8781541988576371720240) (lf 102815008792731)) (node (lf 13356277955) (lf 109957203279944) (lf 13356277955) (lf 13356277955)) (node (lf 7315742765) (lf 101166076616740) (lf 7315742765) (lf 7315742765)) (node (lf 774704907143184412) (lf 5682272796012252938260) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 125355869642914) (lf 954857685043019820) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 123153758814294) (lf 13490512009) (lf 13490512009)) (node (lf 16577781943) (lf 134703731900490) (lf 16577781943) (lf 16577781943)) (node (lf 109960223178824) (lf 6272631657866327261206) (lf 109960223178824) (lf 109960223178824)))) (node (node (node (lf 10000343173) (lf 837755298369716252) (lf 936853181466918944) (lf 10000343173)) (node (lf 11879686289) (lf 1116992771199811638) (lf 11879686289) (lf 11879686289)) (node (lf 7986667543) (lf 1103463281961631756) (lf 7986667543) (lf 7986667543)) (node (lf 3309861) (lf 8781388844198808289288) (lf 3309861) (lf 3309861))) (node (node (lf 12013756563) (lf 94565113888808) (lf 936849888703545382) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 900825484630753344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162520101) (lf 1130517865746268182) (lf 59930162520101) (lf 59930162520101)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 123152416636968) (lf 972886383511928902) (lf 86322065875085)) (node (lf 46734143692805) (lf 1008916276150272072) (lf 46734143692805) (lf 46734143692805)) (node (lf 1941713) (lf 134702523793446) (lf 1941713) (lf 1941713)) (node (lf 102263909990440) (lf 882786895388737556) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 126456052375686) (lf 94565114265644) (lf 126456052375686) (lf 126456052375686)) (node (lf 13624688778) (lf 1035953265466703962) (lf 13624688778) (lf 13624688778)) (node (lf 2056379) (lf 1103490773510832196) (lf 2056379) (lf 2056379)) (node (lf 1117009264881107028) (lf 972878684648833046) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 145140366778372) (lf 8265042150715703230492) (lf 7674593222366639472676) (lf 145140366778372)) (node (lf 20669939748) (lf 864793388808405050) (lf 20669939748) (lf 20669939748)) (node (lf 123709622493385) (lf 1103489670241091596) (lf 123709622493385) (lf 123709622493385)) (node (lf 3506485) (lf 7674638242969750470664) (lf 3506485) (lf 3506485))) (node (node (lf 47832446984211) (lf 954865381221548072) (lf 7305703380186586021930) (lf 47832446984211)) (node (lf 69823350956087) (lf 105560230510656) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219142) (lf 1103489671180615706) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391))) (node (node (lf 104464276209814) (lf 8264961094718503436332) (lf 7674755369545411149892) (lf 104464276209814)) (node (lf 1468220762355195970) (lf 116556688965716) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2023669) (lf 1130500274902138922) (lf 2023669) (lf 2023669)) (node (lf 94567328858156) (lf 828755799856988180) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 837764100167843978) (lf 94566456573996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040730831) (lf 1035951068054077536) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 1103500669920936016) (lf 3162371) (lf 3162371)) (node (lf 123154631311456) (lf 972862187813208090) (lf 123154631311456) (lf 123154631311456)))) (node (node (node (lf 774698310208405636) (lf 1035913683047989276) (lf 855785095276511268) (lf 774698310208405636)) (node (lf 101717107859607) (lf 954865381624414266) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305367) (lf 1130494775867523092) (lf 6510305367) (lf 6510305367)) (node (lf 3506497) (lf 8781532959386884407304) (lf 3506497) (lf 3506497))) (node (node (lf 12416360585) (lf 105561572507688) (lf 7969903260431649685546) (lf 12416360585)) (node (lf 175926223028272) (lf 9150611986836148224064) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 138001460477984) (lf 2040037) (lf 2040037)) (node (lf 3375485) (lf 7231916387398939181068) (lf 3375485) (lf 3375485))) (node (node (lf 15235080355) (lf 8265006130714777223212) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 1035944469642133588) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040053) (lf 1103486374122078256) (lf 2040053) (lf 2040053)) (node (lf 900822189115768890) (lf 7969876226739257507860) (lf 900822189115768890) (lf 900822189115768890))) (node (node (lf 103915728511147) (lf 8265006136212335362102) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 134704670924888) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 828743704423596040) (lf 3293449) (lf 3293449)) (node (lf 954848888546983964) (lf 7674737332057157451802) (lf 954848888546983964) (lf 954848888546983964)))))) (node (node (node (node (node (lf 548883) (lf 85769020833820) (lf 101166075904032) (lf 548883)) (node (lf 130304007577765) (lf 7822320307239519846454) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 1130485978969063432) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 5682272789415183171592) (lf 3260685) (lf 3260685))) (node (node (lf 1302673) (lf 1026906483659063324) (lf 1071957877390688292) (lf 1302673)) (node (lf 100617327796375) (lf 102260621885498) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288977) (lf 138001058529300) (lf 6510288977) (lf 6510288977)) (node (lf 3260743) (lf 7674755336560062316552) (lf 3260743) (lf 3260743))) (node (node (lf 118757323341960) (lf 1026930672914726952) (lf 936849889374634032) (lf 118757323341960)) (node (lf 106115557171377) (lf 1116998268758081600) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030211084331) (lf 134704133701664) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506557) (lf 909828289194442764) (lf 3506557) (lf 3506557))) (node (node (lf 2751766563) (lf 864785694911365164) (lf 2751766563) (lf 2751766563)) (node (lf 12101460473106039095304) (lf 1117009264277127252) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8121147495) (lf 1130514568956166192) (lf 8121147495) (lf 8121147495)) (node (lf 1026922978950807610) (lf 7674755343157132083220) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1089541) (lf 7822239228152575868956) (lf 891809487940616224) (lf 1089541)) (node (lf 516139) (lf 100061598629942) (lf 516139) (lf 516139)) (node (lf 9003002018649834406084) (lf 1103489669972656136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3391773) (lf 891787497707929608) (lf 3391773) (lf 3391773))) (node (node (lf 1543675923) (lf 85770363551772) (lf 7969759143044550311974) (lf 1543675923)) (node (lf 34638576050203) (lf 1008908579568877626) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 1103475377260806166) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 7969660049559096819724) (lf 3490133) (lf 3490133))) (node (node (lf 837756402579759242) (lf 7114244136) (lf 909831590682116158) (lf 837756402579759242)) (node (lf 14161600707) (lf 1117002666804428872) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 1103490771363348516) (lf 1941677) (lf 1941677)) (node (lf 954848891969896476) (lf 828747003763834900) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 126450951569494) (lf 119310502109321) (lf 119310502109321)) (node (lf 206716307161176) (lf 138003206307928) (lf 206716307161176) (lf 206716307161176)) (node (lf 1035937874518523976) (lf 828753600967917590) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 13221601413) (lf 7379562406379015110684) (lf 936857579513495584) (lf 13221601413)) (node (lf 483379) (lf 9150593966940080570422) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 1130488178260787212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424553) (lf 7453232278088559411208) (lf 3424553) (lf 3424553))) (node (node (lf 5704425491) (lf 900819985864507432) (lf 7305793449980110340134) (lf 5704425491)) (node (lf 12953559227) (lf 900825487046672448) (lf 12953559227) (lf 12953559227)) (node (lf 1603336999258325028) (lf 137999044313114) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 738667307118886924) (lf 3506533) (lf 3506533))) (node (node (lf 103914386137229) (lf 1117018059967332392) (lf 1071971072872398928) (lf 103914386137229)) (node (lf 117111478853765) (lf 9150620998433449492552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1007735) (lf 1103489671985922086) (lf 1007735) (lf 1007735)) (node (lf 9328869416) (lf 6493992585651732906004) (lf 9328869416) (lf 9328869416))) (node (node (lf 1333091880732508196) (lf 1008900881645305900) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5033730061) (lf 1117019159478976602) (lf 5033730061) (lf 5033730061)) (node (lf 2056381) (lf 1103512763743715396) (lf 2056381) (lf 2056381)) (node (lf 9329000534) (lf 7674728322658879438870) (lf 9329000534) (lf 9329000534)))) (node (node (node (lf 1155211) (lf 900805695837372444) (lf 7231889378995314442276) (lf 1155211)) (node (lf 30239992635415) (lf 864793390150582330) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 1103512759985618956) (lf 16711885013) (lf 16711885013)) (node (lf 3473719) (lf 909828288926007304) (lf 3473719) (lf 3473719))) (node (node (lf 1252047979033059346) (lf 102261695397928) (lf 891813892698193962) (lf 1252047979033059346)) (node (lf 106115691405495) (lf 1035933474257322048) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040911047) (lf 1103500666297057306) (lf 16040911047) (lf 16040911047)) (node (lf 3506547) (lf 7674584201973245181964) (lf 3506547) (lf 3506547))) (node (node (lf 1297089473536073756) (lf 819749698637578284) (lf 7969930297422576746566) (lf 1297089473536073756)) (node (lf 1035937878814244998) (lf 1117009263874228308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056439) (lf 1103490771766001706) (lf 2056439) (lf 2056439)) (node (lf 1116987274916986924) (lf 7674638249566820237332) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 59926672416811) (lf 837769592289312822) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 5534653800828964536328) (lf 3260675) (lf 3260675)) (node (lf 1117018061242564708) (lf 8781388854094412939290) (lf 1117018061242564708) (lf 1117018061242564708))))) (node (node (node (node (lf 1204357) (lf 6862963500321660567580) (lf 792724797103849504) (lf 1204357)) (node (lf 130303739076749) (lf 8486403093894271664182) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 137997836353544) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277077) (lf 6493929528659879837704) (lf 3277077) (lf 3277077))) (node (node (lf 1302663) (lf 8412724189696705167388) (lf 7674728330355460833316) (lf 1302663)) (node (lf 9076653869361651925158) (lf 1116994970223034426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401054597152) (lf 1103490770289606676) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490121) (lf 5682263784414951669772) (lf 3490121) (lf 3490121))) (node (node (lf 1269787) (lf 116554004594728) (lf 7969849220534656024624) (lf 1269787)) (node (lf 106115624272048) (lf 954873078205808712) (lf 106115624272048) (lf 106115624272048)) (node (lf 109412288176133265261609002) (lf 1103473179177041956) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408255) (lf 7305793435686459179020) (lf 3408255) (lf 3408255))) (node (node (lf 6778331173) (lf 8265042159511796252716) (lf 6778331173) (lf 6778331173)) (node (lf 13490512069) (lf 7114276950) (lf 13490512069) (lf 13490512069)) (node (lf 8523800663) (lf 1103512762401538096) (lf 8523800663) (lf 8523800663)) (node (lf 900825487650652224) (lf 828747003898052630) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 4630585349) (lf 8412535038512355262492) (lf 107764488110112) (lf 4630585349)) (node (lf 909375) (lf 100062672371766) (lf 909375) (lf 909375)) (node (lf 9003002018649834291348) (lf 1130514566271811592) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178785) (lf 828752500516749320) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 864785690750451752) (lf 7453277330577507614758) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1035930175990972474) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504023779) (lf 134702523662358) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 7231799293808627335180) (lf 3277145) (lf 3277145))) (node (node (lf 18143888236565) (lf 125351037190184) (lf 891820490707484740) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 109958277054536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735147) (lf 1103500666968145956) (lf 8523735147) (lf 8523735147)) (node (lf 1035913685262712860) (lf 7674539170375017906196) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 3691307043) (lf 1026915279752052780) (lf 3691307043) (lf 3691307043)) (node (lf 14027399305) (lf 8456585302) (lf 14027399305) (lf 14027399305)) (node (lf 16711884985) (lf 1130512370872401982) (lf 16711884985) (lf 16711884985)) (node (lf 109960223506504) (lf 7231916392896497319958) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 7231862348606289805445) (lf 8412580074508629049372) (lf 6272640672762163413028) (lf 7231862348606289805445)) (node (lf 12550856883) (lf 1026920779055136822) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 1103473177566429196) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457325) (lf 7305676339897124077576) (lf 3457325) (lf 3457325))) (node (node (lf 14295408787) (lf 1008906378532012072) (lf 7674737338654227218470) (lf 14295408787)) (node (lf 12953559197) (lf 8486457142587358347328) (lf 12953559197) (lf 12953559197)) (node (lf 15369789605) (lf 1103475377529241626) (lf 15369789605) (lf 15369789605)) (node (lf 3424615) (lf 855760899175350284) (lf 3424615) (lf 3424615))) (node (node (lf 990895282651873428) (lf 136347495776296) (lf 7969876249829001691198) (lf 990895282651873428)) (node (lf 1026930679425286276) (lf 1117002667207360584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007715) (lf 1130514568285077542) (lf 1007715) (lf 1007715)) (node (lf 136348502523944) (lf 7969732111551181389844) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 3959791659) (lf 1026915280154820652) (lf 3959791659) (lf 3959791659)) (node (lf 7315431437) (lf 136347898544218) (lf 7315431437) (lf 7315431437)) (node (lf 1941725) (lf 1103500669249847366) (lf 1941725) (lf 1941725)) (node (lf 126453166162010) (lf 747682203089240090) (lf 126453166162010) (lf 126453166162010)))) (node (node (node (lf 1155085) (lf 8486457122796149047324) (lf 828759099465662500) (lf 1155085)) (node (lf 11437512784544503578646) (lf 900822186095870010) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 1103466581033435156) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440955) (lf 7231979435594699227144) (lf 3440955) (lf 3440955))) (node (node (lf 819742003734659206) (lf 105558888153128) (lf 7453340383171314171946) (lf 819742003734659206)) (node (lf 864796144299327646) (lf 8412724209487914467392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143297191) (lf 137999715434528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 7305658327697637818380) (lf 3424633) (lf 3424633))) (node (node (lf 2885984291) (lf 8412553061706957799468) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1008922871877861460) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056419) (lf 1103496269324222506) (lf 2056419) (lf 2056419)) (node (lf 100064618528822) (lf 891813891221798932) (lf 100064618528822) (lf 100064618528822))) (node (node (lf 59926672416805) (lf 837769593363054646) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 1117018060370149476) (lf 14027448521) (lf 14027448521)) (node (lf 3514795) (lf 7674476113383164837896) (lf 3514795) (lf 3514795)) (node (lf 9060728938) (lf 7674611231267590848538) (lf 9060728938) (lf 9060728938))))) (node (node (node (node (lf 1335431) (lf 774704903854850076) (lf 936839987327189024) (lf 1335431)) (node (lf 8707709976289488486540) (lf 954863182332723254) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522515988) (lf 1130494775062216712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 7674521149379438624776) (lf 3277079) (lf 3277079))) (node (node (lf 9731940489) (lf 1008892086894460956) (lf 7969885242734605287460) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1035930175722438714) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101296848) (lf 1103500665894404116) (lf 15101296848) (lf 15101296848)) (node (lf 3211601) (lf 6272559594774731063308) (lf 3211601) (lf 3211601))) (node (node (lf 1270064574820999186) (lf 1035944469373550632) (lf 7453376415266868084784) (lf 1270064574820999186)) (node (lf 5033730115) (lf 954873079279550536) (lf 5033730115) (lf 5033730115)) (node (lf 1941613) (lf 1103478676735262756) (lf 1941613) (lf 1941613)) (node (lf 85770966990876) (lf 7969885229540465754124) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 1035951066443415638) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986667575) (lf 134703329247300) (lf 7986667575) (lf 7986667575)) (node (lf 1116998269764829248) (lf 891795194289324054) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 4630683653) (lf 819740902544556060) (lf 118759604551712) (lf 4630683653)) (node (lf 1369129474381414440) (lf 1026920777310224438) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839151175) (lf 1130522262853320712) (lf 5839151175) (lf 5839151175)) (node (lf 3326241) (lf 7453223270889304653832) (lf 3326241) (lf 3326241))) (node (node (lf 10403111059) (lf 1008900880973791272) (lf 882806693175001126) (lf 10403111059)) (node (lf 105015911276699) (lf 102263037968442) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 1103490770423824406) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 8456454184) (lf 1071964475802632260) (lf 1279039888305635340)) (node (lf 5704851525) (lf 8486511190180933402696) (lf 5704851525) (lf 5704851525)) (node (lf 1958097) (lf 1130496976098770982) (lf 1958097) (lf 1958097)) (node (lf 85771236130844) (lf 765693303332274196) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 100066766635142) (lf 1008900880974168108) (lf 100066766635142) (lf 100066766635142)) (node (lf 7181393995) (lf 123152416637018) (lf 7181393995) (lf 7181393995)) (node (lf 1007723) (lf 1103500668712976446) (lf 1007723) (lf 1007723)) (node (lf 1008922874092453972) (lf 891813891356016662) (lf 1008922874092453972) (lf 1008922874092453972)))) (node (node (node (lf 1630343) (lf 864776898818342940) (lf 7231871364596804927524) (lf 1630343)) (node (lf 12550824083) (lf 1116992771602710582) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 134702523580428) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391797) (lf 7231916385199915925512) (lf 3391797) (lf 3391797))) (node (node (lf 14295408773) (lf 1116992771199516712) (lf 7969930279830390702118) (lf 14295408773)) (node (lf 4362592315) (lf 105559156768832) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 138001058578458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3441003) (lf 972854491231813644) (lf 3441003) (lf 3441003))) (node (node (lf 10671579287) (lf 7822239236948668891180) (lf 7674737355146901635140) (lf 10671579287)) (node (lf 1630279) (lf 1035944469373567060) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 1103512761730449446) (lf 811059) (lf 811059)) (node (lf 900814492534374444) (lf 7305658332095684329492) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 102815948431523) (lf 9150620983040286703660) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495254455284170764) (lf 1026943868799320160) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 8523800687) (lf 1130517869235929162) (lf 8523800687) (lf 8523800687)) (node (lf 9329164378) (lf 882790193923620890) (lf 9329164378) (lf 9329164378)))) (node (node (node (lf 95118293049477) (lf 85767947468828) (lf 7453277329477995986980) (lf 95118293049477)) (node (lf 105015777091751) (lf 9150485882748046737466) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1103472078591655956) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 7305793433487435923464) (lf 3375425) (lf 3375425))) (node (node (lf 12416376969) (lf 1035933474257109032) (lf 7674737340853250474026) (lf 12416376969)) (node (lf 105015844192414) (lf 1008911878103760960) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504023753) (lf 138000520839200) (lf 15504023753) (lf 15504023753)) (node (lf 3539321) (lf 7969759128750899150860) (lf 3539321) (lf 3539321))) (node (node (lf 15235063971) (lf 837764097147093036) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 1026937270387376212) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 1130534359763107882) (lf 1859763) (lf 1859763)) (node (lf 100064618692662) (lf 7305793440084505690132) (lf 100064618692662) (lf 100064618692662))) (node (node (lf 11068532859376786292748) (lf 7822284278442500816950) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027399313) (lf 16442679328) (lf 14027399313) (lf 14027399313)) (node (lf 3211529) (lf 6051198663690790535176) (lf 3211529) (lf 3211529)) (node (lf 819740897712603164) (lf 891813891624452122) (lf 819740897712603164) (lf 819740897712603164))))) (node (node (node (node (lf 1335443) (lf 774704906270769180) (lf 909820588183601184) (lf 1335443)) (node (lf 401447) (lf 8486457137089800208438) (lf 401447) (lf 401447)) (node (lf 117112149942421) (lf 1130500272620437512) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 738665108095631368) (lf 3195163) (lf 3195163))) (node (node (lf 14026940553) (lf 1026906485403975708) (lf 8781623046772594769956) (lf 14026940553)) (node (lf 16711688377) (lf 8412724206189379584058) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 1103472078725873686) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 7231790286609372577804) (lf 3375445) (lf 3375445))) (node (node (lf 102814874558611) (lf 6040502312) (lf 7969903263730184568880) (lf 102814874558611)) (node (lf 13624713411) (lf 1008916274136924232) (lf 13624713411) (lf 13624713411)) (node (lf 893029) (lf 138001058660388) (lf 893029) (lf 893029)) (node (lf 819740903416971292) (lf 7674521155976508391444) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1035953265466703958) (lf 119311039013061) (lf 119311039013061)) (node (lf 136356019617974) (lf 138002266783818) (lf 136356019617974) (lf 136356019617974)) (node (lf 109960223211592) (lf 6493992586751244533782) (lf 109960223211592) (lf 109960223211592)))) (node (node (node (lf 11074084997) (lf 837755298638151708) (lf 972881979022753824) (lf 11074084997)) (node (lf 12953460881) (lf 100064014581814) (lf 12953460881) (lf 12953460881)) (node (lf 65426780905495) (lf 1130484879725854732) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 828753600028393480) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 1116987273641295912) (lf 972878685722574886) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 8265042170506912530496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 55531981545509) (lf 1103500666028621846) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375461) (lf 7231817308207136849932) (lf 3375461) (lf 3375461))) (node (node (lf 103914386186389) (lf 1117015860944044072) (lf 1071965575314260038) (lf 103914386186389)) (node (lf 6778691653) (lf 8486529204579442917448) (lf 6778691653) (lf 6778691653)) (node (lf 1941681) (lf 101166210834470) (lf 1941681) (lf 1941681)) (node (lf 105562176487464) (lf 891794094777696276) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 26940786663461) (lf 1116987273641672748) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 125351439925338) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007725) (lf 1103492972534120516) (lf 1007725) (lf 1007725)) (node (lf 1117009265149542484) (lf 7305766419586253045782) (lf 1117009265149542484) (lf 1117009265149542484)))) (node (node (node (lf 1188989886728839172) (lf 8412616103305648078876) (lf 7969741127546529169444) (lf 1188989886728839172)) (node (lf 20669939732) (lf 864793389076840506) (lf 20669939732) (lf 20669939732)) (node (lf 136904298930389) (lf 1103490769752735756) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522869) (lf 7969786148149640167432) (lf 3522869) (lf 3522869))) (node (node (lf 152835740327954) (lf 102260353220648) (lf 7453277332776530870314) (lf 152835740327954)) (node (lf 8523358271) (lf 1116998268757917760) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219110) (lf 1130511268944838682) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 7010501415318493364236) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 8412535047308448284716) (lf 7969903274725300846660) (lf 53330676293661)) (node (lf 1468229558448218178) (lf 1008922871206723668) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2056437) (lf 134702523826218) (lf 2056437) (lf 2056437)) (node (lf 1008900883591462956) (lf 7453250299084138692628) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 102266058326154) (lf 1116987274044571692) (lf 102266058326154) (lf 102266058326154)) (node (lf 13893198023) (lf 1117015860944126048) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1103512764549021776) (lf 3187075) (lf 3187075)) (node (lf 1117015861950873696) (lf 6125057707475405668378) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 774704907479523466) (lf 85769021210652) (lf 882806693040783396) (lf 774704907479523466)) (node (lf 135802102669479) (lf 8265096210403906191418) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620443) (lf 1103475377126588436) (lf 8523620443) (lf 8523620443)) (node (lf 3522881) (lf 7453376393276635529224) (lf 3522881) (lf 3522881))) (node (node (lf 14563844233) (lf 954873077803057192) (lf 855785096081817648) (lf 14563844233)) (node (lf 175926223028256) (lf 1026926276613275712) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876169) (lf 134703328296992) (lf 1876169) (lf 1876169)) (node (lf 3391869) (lf 7305703363693911605260) (lf 3391869) (lf 3391869))) (node (node (lf 12013887651) (lf 8412580083304722071596) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 9150621005030519259220) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 1130507971886301232) (lf 2007269) (lf 2007269)) (node (lf 900822189384204346) (lf 8781532965983954173972) (lf 900822189384204346) (lf 900822189384204346))) (node (node (lf 97318390292621) (lf 8412580088802280210486) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1103458883646619656) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 7231790284410349322248) (lf 3326217) (lf 3326217)) (node (lf 85767678656540) (lf 7969930273233320935450) (lf 85767678656540) (lf 85767678656540)))))))
set_option maxRecDepth 524288 in
private def p37226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a493480e6a4ef025c93b522b816248ea0d2c21f251e0b4c2e385c525424a7c04981590a6648ac0a780d3244e03f4947929f012614cc0d281c509d2305a0d2d29f012614cc9538d1109e60692953d29f254b024c951c4e90a6548ae29585b32546021c04592a524564a9c954813109d233c2954c4e919994a9e2748c50a457021c045922aa54b01fc63acc75254a30fc0978c46a54b04d40988c7098eb31d4663813318954a7e2de929ea547207c8c1881ca54316f414f829d05e14a7e17b829905e54a36123928ca53b037c05680a718e14a6e2c59282a53335b48de8d68a52f06fc0e18c12a52b16f40ad827905ed4a4e31992918dd217e293fc1c324fd4a3e11185dea51302940569288a51b09748f082aca5171c343355289a4763332943c09305ed4a1603683baa50709748ffd1ff0b494a06033807ca4ff00ac02d527d8cae097293dc6fb0c05464e2ad85c123261b8293cc04500f149de033803b00f149d6078814ea4e30f6493852738dd21a12938c067077549be2e385bd0ae6159c149831105e149b600f81dea4d7361c8de8d84a45b01a49165269814a02b491d8cd09b57177c1118daaa4cf016c00080dea4bb00fc8d34dab8bbe36ac92e8d7aa4c701b41ec8094a4bb494c91980550b8e17142de827705ee06dc045809302b2008c0b88151077e088c67b8cd318aa34646ae8d87026211c40f488169b5701546d5817124ba498c2ef52658dd21852931c2231af5490637c86109b5736ac0338c690bbe08a4920526189f60192073c43b01cd497e02a925d84ee06da920c055036e09dc6b046238dba188a6d5c5c70b86019c63482131b5548662e385bd010e48626d5c01100ce170c2a2809b00f931a62de925c8bbf171c2e185bd2482177c0338c69246a36ac109925d82f2077a6d5d235249a36aa92dc38b069d49560c78b94a49b16f4182827705e148d66ac924d1b2249042ef81ff044a35da634c5df248208041028d77043a364231fc06700f5187e37c863e8bc70a6418845df8bbe022c91a45df98d234342e385c524aa35dc92d9235011e056c0ac8cc319d6054409880ad044a35640db826501be184430985df0bc618bc30f8163022e045423f81d5114d48d692092530b7a48d4179525ba48249546bb85c70b8608640b882251ab1496637d861ea4ab31a492092531a1a07842de81fb03be34cc00f8023006648ec675813100e618042ef861d24aa0bcc049815b077e330c6ed80ad24af11c408b5255a48248d4929c5c70b8616f410b821b249f01ac92752518436493e0b981dea49b087c6ac524b8df21a0a920d2411b5549263178162a48f16f4922c069024d48a62b9856700a601541499228a48316f49208d91060a0bcc921c08704814906919821d1aed48fe0b18117247b11f4070523b82b2484291cc6110df217d291bc6310c171bec3055235860a36aa919c5bd246301ac0ed46d58e021b52916c5bd245906760ce8011034948be034922d816e04aa915c04300f148a62de808f05ed489e46088b5090622ca912c5bd2447021c17b522180aa487e0b881b6a437014490d521d80aa05c40dc521b8b8e16f40328103010e027490cc31105e547de2c291f70bb5485e02b831d06cd485600980230335484e020919a8e1716342f9c5db0e1617cc37ec6fd0b8148462de920f80d204aa906c44f1369460e2c29182a41716f4299866981260bca2f8c5f10cd14826156866b0be61bac2d251e1a3c219aa903c17b02fa15ea902c4f9139917be2f786f4a3ef47dc38552038b0e168a900c0c3020d47668ec866aa3ff1bb48fec7010cad47ee37685a68bdb17b437785a2a3f31bbc2f6867b05f947de2f986eb0b4d47d619b8414a3e715f414e85b0a3e3166c2be829b0b6147be0bb80248cef17cc33b51ed8d46105a8f5c6770cc31c3433051e982be0bfa8f3c0d5029d196632c82ff23cb17b433d51e38e1647863868654a3bf097c8d6c5c1235a19628eec44b06b645aa372c6e50ab51a8e37886a2a3b70c142a285cf0b5e126a34fc69f0d631c3435851d98e1a1baa355c70d0d55475e2de82bf058209540ec51d58de219628e9c23f012914d629a85d4a3a30b3c2ea51cf8dde1bc435c51cd8b220b7413651cb888e47261ff8414a38f003c010834ca38b3c4c0f69114a38705d40b991baa38346ec8dfc06b02e607628dec06d07be0c941df42c38b7a0b2416151bb8b7a0b0a8dcc05706c546de002800106ea10d41ae80e1236b1a1c8d9c6dd0c2d46c626591af8b821b0c8d6c6f10e0505de0ba81770af546ae02b83df06c546a605a840aa34f01441d78064a34b16f455b51a380a2027403251a180a20ea4032519f88e230ba1dcc06d063e0ee28cec3db00ae0e2c18e8364a337014404f83a300c9466602883db072e0d921dcc3d90771465e2e082fd0dfe1c0433c45eb8e0617b432c86ff0bd61bb48bc51958b821ac48c9c70d0df946462dc851b076e14428c7c5a5098a463637686c18e021b028c5c5b90a4607d48c4c5c10c9e1b7c38251878b720edc23943ed87da0fd404a51858b0a16d4278852b230716942ed86eb23031c3438540bf817e04928bfc4570b5145f62c585a6a2f7101c2048024a2f3169c8bbc54d04b945d62dd824b05aa0aaa8b9c44b07d245b28b8d1711412115c5145171889a113c505516f835a071a8b6c35b0705) (ReplayFast.packedGroup 6 0xa9615292d0824f31b409391e502364afc0d0922d0ae6159c16b808f02b20a5c27981b885af31b408d8059241248b42b9856705ae4a7c14b42d7a58a046c63682df05ae016490482990cda4b4437687010cae169c37986df0c92069c11981c68b4f16f49588a66824f0b7c636922d024e0b5c034811b258a01642e385730ace170c33692090b0a487c14b81a718d2086410992270462041c22185a7054b4bd4379412785ae0b7c636811b258a0164960866d24120a6490f92af1a2a16f469192c3024e346411a92d114ce1bb4152927d8e0249f2093c0690b8e17142de8241010e026409392cda42202c40aa52c198da046c8f2819b257f48b42b98567003e05c491d8296a56f08d418051e580d2171c2e285bd001e012402292e88c8f479432342df85be19b2377c2d905f919de2e385c30b7a077c10c466d85ae046c636805924120a7414c92c50b6616f45838ab505b219da16fd2c5038a046c636805924120a6416b85bd25a219b437782470de2299c33d82de8cdb4b1408d8c6d00b2482416b92d10dde1bc433d86ed0e0219b40e28299256e0b7e16f82fca56f16cc2de8a67055e089c15642d78b664b1408d8c6d00b248242de8ab705322c2416b8677848e4a3415681c50ced487e0ac929ea41348b42b98567020a48ac1484cef8e0219b2674c16101be31c6932863298db31b46388ce92412302a674d2c5023631b46388ce9198e334c0e18cd7199a0a6408080f304ee326466d8cef05f62b72904c0fd19ad33a66368c71243e03fc0788ce9198e32642e29208a43f302c90f92bd243e046c2b98567256e4b3295dc23b03354ade90f8c6d25b631c290fd21f18da31c40808cd6a43f33a490f836d07020de41bf8ce519c2337c959c05707b60c741b1521f99d2487c02e85f90dd21a642a18ce507d61234663521f805200b46238ccb234b0264102824099df10cc6744c6d98da334c2e385c50186053c66b811b053233bc63a87771996019c8d28cdb243e31a493cc22719a1487e08d8cd705324b1466692bf038203dc60551a598da334c2e385c50186053c66b811b053233bc63a809904ee333412081ff233f08946684cef8b6616f442988a71082091c16c92b698db171c2e280c3029e331c08d8cd705324b142d985bd18da214c42082fb251a336c0df8277199931b666385c70b8a030c0a7811b19ae0a642af857118ea019c677842918da0bec66d8279020e00ec04b807a99df046c66b92c50206302c0e18ccd04ee088466d4c6d81922b423bbc0670132081493c466ba59619ea08dc5c70b8a4b3c08d814f234a19ac97382e3114e2f34638855f0ae203245c2842908c22f8423e92e282374b1433591a5259e33bc972922d0b8e4acc96082d3061a1ddc17192bb0236329490f92ed1941046e91692bb233e021c17180690b8e4acc96082d3061a1ddc2e285bd035a2fc408d812902aa31b465092f9038200ec6034c6d80d2171c95992c105a60c34022820500f9046e043922d18da01a4007811b25f2229c09a8c43040a01e28cfd22d25760b8c03485c725664b04169830d0eee17142de81272422055400f800f013206dc65281ad17e2467c97ccca10382063c6038bed09ee019297bc5a525e7170437687010dfd4aee134824b0b8e4acc96082d3061a08c497992bb0316097432d92f58dbe19240e352f3a56608ec96052f18cb64bbe36f864899df19ac8d2877725664b0416992c50b8e4b9c171830d198e48b464e826919e2487c67792ed831608ec4ee52eb801e00ec974c15502514b9e33591a525cb0b9452a52cf8cd64b3c8d252e3945e0b8c5d752cf8b8e4acc96082d3061617140808495259e0b8c970cbcd0fdf2ebc23e8be08eef1fbc1718776a5bf091c96a825ea5bb47fc12f52db8b8e03cc18552d9853e0c2a96ac65f0d021bdc96845ef8bde1a9a335c66b234b16f454c92d523494b5e2de830505e14b562418a8c8cd719ac96752d18b0a16928cfc0690b7a04ac09385c70b8a007c00780b1233e066a904c489086612545cc519f840a0552359c7010d6519ae904859104964b142d9919f055a19ac337870d0de21954332825d04da063c0d692d3256a13d45e28483174d4ad65df84831741467e2c885b30b4a1bb4380866d233d482612585b3256a2fd42c59208a56b4ad458485bd053e36549568cd6a56b4b142d992cf04960ab4335870d0caa1bac96892d3256a09740c784fd17d94ad62d9824b055a19bc37886650cd61c3432a92c5256a47340df825ca5a72fd45e5848317594b462c585a4a59f295451d8483145d4b3614c8290a5971bc437752c985320c2a963c3f309354b1649989510906249a350c7010d414ae6123825ea5670be42de92b925664692960c5bd25814b0e2de897313ba0b644c152c1a572299a95dc5bd257625ca95fcccd19b615cc2b385bd19320a5c13492b913dd4af61828cd6a57727741718962a5734ae416a82e316114ae652a82d914054ade33b82aca56b467c33bc2fd0cee19aa959c2dd13dd4ac6123825ca55f01a42de81daa55b056417b45eb8bd61702916c1572459489e03485bd244d322e03485bd005200ac62d8c8b244f02c409e8128a33f092c17182ac930f33442858ce292f3467c60541a5834a08c42e3831112f208cc9134979930e25ec2418978a5570f7404a52a9843a4a9e10f8d36a4d3)) (q (ReplayFast.packedGroup 6 0x467a913ccbd244e177c0ad8003257e08a4654928988762e3c2978b92a44f369c65e8003257e467e6b182291b75369e65e80031ab34afc6714d338126021c04583bb00f611c46304d2389e6068268ac5bd153a2a44238843b197134260938987930e33aa67bc087011601ea671c2271a451a1634c86e90d0a0d7c1898319044e0efc6b64ccba5221a62661c0031986332c6bf92a51b55332e00192bf1986089c6ae4ca1a57e3282661c003257e32f46d58ca0997b4a940014ca1a5fe322e1108d628007322c001815b194208ac10f85391afd3286645800302b6351411085391a75322e001815b1897312c116822f1a89312e6ac822b1b75000e0018ca5189608b46614c4b8006180c64c808b012616f46258ca903be008c1df8cb908e232940b98ca10382171410f8cad0a76327465e8497091624b2625c003044a3292371c23b2465190e38086e30ab5000e32180031916341410f8225045a33dc67a8d0d259e312c29d83c31a11322e049808b0b7a0efc01181df044a33d262dc2d91185314624283ea8c87000c67846418b7a4bd416a82dd153917f62de89fb15da0b8c52f40038c82190c00185fd18a2099496b8d4098a317f4320864300064a243018ccd05be33a430881310df2314431792cf02d234dc24582291aa614ec6ac45fd8c86190400180931a764a3c2fe85328c330c74211834c8bfb171429b84e709f6354c24b8d4b091610ec1bb8b1e8007000c2fe821f0c3117f60018603038231f42fa85f90df21ba4308863302d217f410f8cd28bfb02b4070836388fa120449b4003800609943018093011e4b5c66b80ad0bfa347c016816d18fa17d42fc86f90dd217743088633001203840b48313087610cc2458d9b1b4e368c1c983628bfb487c1128d608007180c10f80030bfa334c665921f233d000e10f80ad05be33a4308812d02621be400185f518fa18641828c5a98fb0704016805a98b731643bb8d1e98ab08ec18646418b7a0be4320826505e2190e06d860302b9190617c8603010e316c0018ccd05be184437c86010bea1904688802d00b6071469d8241258a07846718c508c83021c045864100b6009c0148c510eee01e469d8201255119063018ccd05f2021c1198d3b0eee090462881e10052338a001c6030126022c10f800319a6049c2fe8ccb243e14e467583bb130d17f63018093038205b42fe822d0d6e33ac3218d328007087c63e82df0c221be42fa800318aa186401481c100b5000e16f86170dba190430886f90bea024c1128d1500b608b4001802d191634ce0d984d90a6534560e0822d0a72322a671c13100e5322e6bb921f1a6531f664582df0c22185c37c86dd0bea190467181c30382186496791a5044a345262dc2f918b6171c2e2860302a2322c16f86150dd21884056812d24ae31f2671c09300b6087c112822d000600b468c81b3259e13642998d769917180c10f822519a64b3c6684c7d8c0631f436e861705be039467191bd0876338263ec5fb18fa19042e385c50c060544049808b077600b40018d2b244e070c6455227812606cc115822d09b236c4299923498fb171c2e2860302a2016c0e181c118fa34ac645d1a51b0d31f6049808b0775316e301812d0126022c66680ad05be18543748621022e11c41dd8d4e8c07022c2b985670b7a48b40ac8c5b1916180c97e82971a8a33c497492f91a6e4abc0ef81e1003e04a40968c7d05f64bd469d92ed259e1b74628860700e531f6974816119d218d496086dd18fa181c913807318a14bf695f8c8b02b24bf46b192bf19ea024c2e285bd045e08846bb8d5d0a6614ec27784971ae235a4245843b173a0b9454452fd82b24bf497fc227043a35fa97ecc8b021e049c0ac80930b8a16f4113822903aa33f46dd85330a7613bc24b8db51b5e4bee245843b1511499e27785328c07316c0ac808b0b7a499c6a28cf125d24be469b92af03be078400f8129025a4bec37d860300e6314496782211a754bee31882db02c14be662d8159044e3512974c029005631449138c7ca4cf4afc0ac92671ac608a49528dbaa4cf4afc11392a51a4708bc6bb4cb389160faa645d22d18b6329495f8ca9021e049c049808b254a330c28583bb1971316e0ac922d1966322c62d81c3038218661128d188bfb17f430c92669917348c62dc22b18b648b40ac85730ace069c14b808b0b7a322c67e805b0bea17e42fd86f90dd21b74308863325da037c0728a3f014a120497452f58b7a28fc16c89e6a5db18d430b808b0b7a037c07280a508fa4ba6094812d02c5348e0e0822b02b2348c90f82251ac5316e087812702b24bb41348c5b038607046bf8d23243e358c049808b0a7236ec28592e8a5db05649168cb3845632ca62dc159011616f41348c8b00b617dc37d8603043e08946bf8d63255e4b3c0ef81e118b6007c039812d02514ba61dd8db0a5cf16f495652e5815a0a9c134811505be493e93286209a3316f468c924f1ab94b8e13c92d6a43f05cc90f52db82e6085a344c6750d114b169678d3704524b12967c0670b7a07fc0ed52c58a723562961c045040205cc0cd52c18152029c666922d19494a762de929d01be01a40528128a57f01ac634525f8132090290fc5bd00d607ec0ee51e5a5260582336c23b042d195e0b8925e8c9301cc02e85a7a522181216fc0ad01bd0b5e2de815905e5) (q (ReplayFast.packedGroup 6 0x25404c81548c83492c2fa46178226000c2de8cdb1ac601a4936812a8bfb11a424942378c8217f2089c6850c2e044c6d586528227044c10e8113046e14dc6b8806b18d2087c6a9461782261a146508c58855301541ca8cc2822708dc3428113000616f46c486830c2e36446d58d3b150e361493583db251e35742858a99179a24cc15481c11af64a845e592d504b92a1e6d58d3b1b22171c2b785670b8616f41ab84db09e22f1454b8931038234640e6850b03a6361c4dd9271042d1a0e3428d7f0c2e08bc6c846178d0a08dc29b8d88846f0f9c34285c30a8a08dc00185bd0d060bdc30b92a304ee366a30bc685150e312c10f86171a95312e1f1821f1a952a1e6c283e30c2d1a0e11b8685150e328411b8a870d0608dc1108a86951b190c3664a878d0a35fc6c283e324ce467a11bc3e70d0a170c2a2823706ee044c2d9852b150e0b4c29984fb09f22ccc8c18b30950f08dc9518c588d07087c6a2423787ce1a142e1854507c208dc95f83770d0a044c00185bd0d060bdc1328289151a08746258b8f03aa2a1a625c43b19592a361ab8d6d19520c64934843b0c361a241ae46838d0a4bfc11b92bf151908de1f386850b8608dc2a2465398964a6491a42378d0a08dc0e685f9a552089469d42378b7a000c62c82f305f20f8404683770d0a338c0ef81db02d605cc0f08683043e344401681c500be17e43748653046d1a0e3428d3b1b0e346418c802d0382017c2fa86f90d0617741ae8009087610c40548cad1b1a03d46414ce3a54e357262cc68518b232f66a28c8b843e35fa62cc685233d2a3634287cd99163572342c685151a4afc02a8231000616f43e6922905e60bdc17c82650512316465e85df0452000c6b88cf519520284056809519d2019c0988c5298b3338c1148c591bc20f6c6e94ce39ae20f6c6b44c5987ba0f8c6e647cd8d0a2a340899229249a4bd42ef928924522a3400185bd05ee0a2495f822919511a163428daf000616f417992ed07ce044c2e284972606345411d87d103a61d72342d2ed151a338c54692bf19d62a3495f81130d0a0b9467e4685951a4bb429984d9257e0ddc1f381130b8a125c62c848b19661f3434252ed951a4afc914924d25da366c2ef82291ac1366e1f18d9a9b5f2a349268daea5db48a454680030b7a0bdc14483e70b8a125c95f811325da4c0c0ea9307979a4c165db8481171d4c0e2de8a9d152612045435301815a4bf621d80e0a5f308ec03e52ed87ce171424b8cf51952122c21d8b88a4532a34678d2bf0a7233aa172c3e70b8a122c24b82e498b333f41138cf485cb16f45498bbb176e07541728d62951b4abc2de800305e60c14914811318b233c49768d5301422a3429d80951a9e177c03587d10a1634da976d2af0226316467892f90bbe16f400182f3060a48a49768d9b1b4646f40508d9f012a01ac3e8850b1ac14be62de800305e60c1497ac53b1b454bb66788c59255e16f400182f3060a48a4089856f0ace0d5c29c85df09e2136c6d187cf01420252678cc590b7a4abc00182f3022617141f3849725da33c424587cd1a294bb6169822d0a7236ea62ccc59255e177c2de800305e60c141168d4098b3000c95785bd05e60c141ee8da3255e16f400182f3060a350495783e10b7a000c1798305044a367c2de800305e60c141e18d61259e3162974c0a1258b01ac04a52c1847a0252957c53918954a9614482f6877f01b41df5299844608b469d529580aa02528cfc221045634ea30bc4e70a65044e30b8113252a08a46dd4a8d80da2a32695c3d925092a361ec80a125320efa30bc113000616f494a8dbb1a564afc30b8d6305ee0bcc132828905f232a467a80ad087633a40888a8d0a5e2a42695d2a51a5601b42de919e9b77177c6dd52a5822635dc1168d36a52b044c6ac811305a6312a8cfc1df00460ef2695c11308e2376c69582291ad934ae08984711a56376a6e4cdd70b8a16f424b8d0509162a9a695c06b18d208b46a74c6186321fe61bb835e822714dc630928518c2044c8cf87f908e2000c2e285bd1b62375c1798d2b1a2a125c682848b0f0934ae10e8d869a2b474c182922898c3044c8cf84710b8a16f41f183e11b924a546b28d15087611fc24b8a888ff311c43fc9285000616f46d88d6d05e601ac63481db1a9e08ec10f8d868ff3043c2e385c50b7a02341f08d6d18d2077c6a781731a56070410f8d87259e3184682815102621fe2947c5bd00d6077c00b928ea33f089c8cf528f8b8e170c2de806b03b6077c04a8173251d4a6600c809482270eec089522783c60692089d22708e24a640898111000616f46b28db105ee0bcc13282f919d2341294cc471244e0eec94acdb1252a367a947c09b0435489e153919f88e20eec6b6806b18d2467a1ddc06d07c20eea8cfc22b1a9d330e2768368997b499c6c2853b1b99180e002805c8007000c95f8cbd0126180c67185df0452330c9268d609b5f4afc6b04da78b7a0a9c2ec8a9c9acb11c465c4ce399c6089c1148daf24ce36ea671d2bf1ac635a49338ce299d7338c8cf461788e24a62301c60300064afc65e861719d608a46684617a44e369c65e860300064afc0ae85df0452185c0568ca88c2f000c95f86030126022c0ae85df045232a421d847101c235b430b83bf0dba0c4c18f868706ba0dcc6b24da79b4e32f400192bf02b6) (ReplayFast.packedGroup 6 0x1b2a33ac6750d3918f635b863c8d5f1b7435746358dba18d22f0c6fb0bc118ee37d863a8b831c242e047038e0e170237fc6ff0b811b9e38285c08dc31c0c2e0455b8dce156a2f4c6e10ab500262f480088bcf179c00445e58bca00222f0c5e1001117762ee8008985b11e48f342a987b60aa2040c067010106de02a81b6877b01b41de41bb80aa06ea0dcc055037106f602a81bc83bf01ac0ef41d980d607620eec06b03b90afe2de82be88531604214436580ae0d92077c05301dd01e6033807880ff019c03f44d78afe135a217c581085d10ae2c0842a884f1604213442d8b0210b2032c05100c916c62be85b0858b16f416242c18b7a0b0215ec5bd057902fe03480be824b01a4092412380d2048a094c06902510d9e02b836686d3015c1b4407b876a01ea614c06b1915307e19291aa983700fc8d14c17813e4972609c003186d303e0018c329817000c6174c07800630b2600c003185120fe0018c1e9043000c60d47cd8006305a371c00318251a160018c0e8d07000c603464f8006300230ec0031815185e258832e8c2b479402d461183c2066a2d9c0a9025e04522afc12f23ca49fa29dc65b06d71b7c327414d859a084a0a5c14d0ba6052a144c28918e20582144c26905bd08de23e816280fb019c0f0807c83ab015c1b541d1a17609a47dc407b824e15cc2b3807b245a1a0a03dc1270b7a01ec17886e300f6074409392d703aa308a0e8c1d118da171c2e28151046e11c45e6888918ea03fc24a9304846f000c4bc861483ab00ec09385bd05ee022c178922525f10746093807b25ae335c03d85c5024e11c496b85bd05e2358428592350a76125c11d930303a627044db812b890226aa03dc1270ae6159c2de807b0526056c17986e303a2159c2b9807b052604ac0ea8c6d0b8e17140a880f1046d04ae2b3857305260274033803b0b8e171409541d583aa0a24623853b078633920eac4710ace15cc03d829303a2171c2e281510b7a35840788c7503aa20fa0e8cc2300f709942e385c503a2157c636807b243e4b3c919815103c2184407e823798ea11c4444407b84ca157c2de8127060a0bcc043808b0b8e171430b8237007603f40a7807a846f16f4093830505e6021c1208c6d04620b4c2e385c50b66170c0a88219007e03f463a8853111208dc69946178006305c1128c1a8c2b000c6078c6d0b8e17140a88c01026222222afc1d1024e16f418282f30116171c2e2855f243e4b3c9198c8b02a20784008861101fa4a7463a86150dd2188430b8821188d185e05683b7022d18460018c0b181e25e46098c01015a00cc0988073022e1804307c6f90c39157e09385c50abe183c112850b03aa333491a84710a76125c981460f824e34dc11692350a76185c2de8127060a0bcc2e385c50c1e1a122afc0031875074609392e3194a074409392e3060a32646b28c9d04620b4c2e385c50b664b3c0a88c430262213411bc3c9232d07461128ca8824f08dc6cf81d1195a08dc08785730ace48b4148811b0b8e0c240938d94846f32b43e68cad197a074491685730ace0a5c2e38cad061a000c2e2855f0ae208dc6178d4f1b0e341465c8c6901fa09a417d8c931986040c30884291bb21be44fb862f082605a46e0848d2336375a11bc1d1195a48b42b98567052e171c1868237021e0edc08d4cc3814e037a61dcc1b0a72142c61d4cad99e24aba650c02106a5322e2de81de9847000c6114c8380060edc6174c69807a01a42e385c50b7a4baa629c18f231d20e628082a083a320e40e892bf24f2336a625c171152f015454b465382e20682172c0eb0181074641c87cd10724afc0e88db108e233ac67e92bf0a760b946da41d190724afc0e88d6d054e194c6ed85d90a863722329cd050b8a16f429d84971bae37242458a9309062a220e8c8390a724afc2a1865303a235c2329c5c5092e11c40e88d770ca633d2543c3e324cd20e641c92af1979261e028803f00c9076e03585c70b8616f492881da90734abc8cf48218006302c1e383c319be466c6724685807633da0e8c4711b4e0742329c5d909162eea30bcd710786314a307c0fd029d17e600b80110bbf0e7403243bb90420b7441c41d18b8a125c0e88de08513261c63641d18b7a0a9c6d38a9309163432095d27500f5049e1db823682271b7430740038c2e044c2fc8003077636aa001c617022617e400185bd05ee0a2413282f305f24afc0368127248e04ac329812d014a0f8434282290bbd049e0018617189617e2089c6170bf2000c2de82f7051209dc95f85bd0226000c30b82f700b24822089c5bd0c2e000c1798113024e2a1c668821d03aa0744669853b18d2345411d875498d333946638c990b8a16f41f1849725f63382625c5bd05ee09dc0898cd68d070b5c9738305052517e630b80030ae6159c2de82f305ee0be4132868300d248b4923812b052604b400f80a5060a077c2fc86848d0716f430b800305e6044c666821f257a334a30bc6830c2e312c3e68d449897185c3418c8a8f9b4afc3e646838d0635646254c5985f60582341c6832546312e30b919e8d07185c00185bd011a1a0c095801f03be1f3254bc4e903711f3697f87cc8d07044c1108cd28c2f14e43418dbb04521a0c30b46538b8e17142de8652950f044c6844685995233a467a46838a723564957465380d2491c09580150162)))) (q (q (ReplayFast.packedGroup 6 0xce447f530da3fa1a040f982628e1716d428e852d0e15060628e81d30dfa4a2c155417f82fe06042bd530b8e120b4431f530982da1772982c09903fe4a02981c1590572048a97fc58d0bb54bee89a837d22894be61f18368a5eb07ec976c17303b94bae8c685a4a5cf128426452e3a58a025403491baa5af0cfc19b87a4a5ab0f0c1e08e9ea59f4bcc8be4d9f9b3e0d7295ec0ad0229169e0f2927f0b4e01ca957c0a7015a3a3a956c52725014aae2f085f6a553013426a81a0896b12d4953c59d0af54a8e04481b900220192950c157016e03ba927c3df249d4a760ac82b905dd4a6628782d3039a0af2947c09925014a368ea867aa5130b9c93cc24f057949d623a8494a4db06b485a526b893e1312934c3ff088a105a933c46b24c311dc24a525d88ea1752928c475084d493e1928364827318b409c524d8d7a1b5a924c5250ba9491e2be923f85a2149c2ea43558b6a1b9a1a5c34b00260d5291ac04d06a948b62b785d4a453011c18f834ca44b091432f825ca43f1a9c38152098192106a8fbc5570985479635086c10986155420a51ab8a3a144637e86b70a21468e12282dd04dd144e37386d10a25468633791d52571467e96585a4a33711248c1c41721fb1a9c37a85a2a1f716142d150f385921752877d2cb22f9437e2308492a1ab110c852c0d50851407e2248dda9f731b443734fad8202053a7afc5c10a8e168a728c23b0a890abe12382ae9bc34b2c36b4ddba5e6168a09bc15f026d376625085129baf10042394dd385724ab26e6c00f0335372618e838d23712a3654684de9b83011c31f4dbb809206826dac0311b62330c92086009b6304d40394daf8afe06826d5c47702a9369e017837306be367e320805c9b37055c05b81229b2b11a424c4d1180e634440b14d8d813a361e02091a09ad70bec30a4d6384d2037a6aec3b100c934160239280897312e42bd4c9984121752251c4790ba9101619483270af507460e8912684d70f6c1b242379aba32646c38d8d1b3e43a47f68305046e070483491a50a863bd487d802904d63d7c0248d9b079a43cc26a819d03420784011864906da0e041a8842321f909ae1828237038241a48d28ef50052150c87d8fed026609ac7d68d630c42496480f92910c6201741f4816284d708dc0e09069060a469477a8fed026602a46ca81a905bd08de1698fed1ad608c46d382371dea00a402d85f724f6366c03985231a0a407a11bcf5f01e63eb405683051ad602648d2804320d205b40168c7d0df617d42fb85fb04d6099c920860f0bba18ec31a80e1080a08dc096807903c2065412f84a318d9369e015805b0bea183c7f68da71b563eb46b1cd63203e0a8c2d94dab8056016c2fd86350bea183c92080a901c208de08b8237203d369e097901e9b3f361c877822b1ab9366e098901e9b2b00a430991b324f6182c2fd8073019601740f08337033a13548794d8d9b0e3fb47288d8d21d1364631a923e9b1b03f47af901f025e03dc7d680ad0206329487e4d898a7607d26c3c2251ab93616029815b012935fe18385d49af70e0402e8d778bfe35c633a83ea9adb14fc2ea4d6980864a026b2d2412491358e0ad830504f20bba6a5c2f305ea0b2c6a54d61876204226aecc991aba42922a0c5410ba93576114853921a93566005863e9aa7010c31f4d378132011469b4d4f85ea352e12791ba9a8b0b4429382189a770ba404a4d37840a4a02699c31506b9346605780ee9a2b056c02992aa9a2349ec3184d0d85160a142bd4d09a526058a682c5fb0c6a465c0b04701a5221834932870100b933f6014805a99ef091c1554cf584ca0bba678c09f234d1866025861899d70f6c8dc462f8c5e0584672c25d19c747f433c82fc99c312340b14cdf89ce075266dc0e12366179a66bc3db07f5334e29e85d4841f051c2ea420d841e08342ea4cd18136052431f4ccda5161bf2663c31d237132f613282a099730c741a64cad80460d3a654c57d0ba93296244843302c631c40704c9d81960384920860899333264857822521bd326610e821f2149324e070924f022d322e00b819a98eb011431f4c6d8bd21952634c03b0c7d085633f85c0842308542e88210988f0c741c78350988746bc2644c3b89aa0d4261bc36d07f530ce022809b0c7d30be05686050c02181c932860f0c6a037c08a816104ca0a8c17c82ee92f300a403986052522016a386c12f00561852384c09b25011c1e18e83508e0b010c04047018196111c07043238b8219fc17f432186460c842bd46ff83c201e237dc05b0df348e416f46f1825a18fa14ac40123e90a36146856d05291ba62da91828dcb014493045df80ae177a36fc5bb25191b7600189788db301240cd46d38b6a47da28ac5b70a2914462db85108a2716dc289450f8b6e143a286c5b70a190aae2dd82aa88e716e423942af8b760aba156c5bb0559176e2da85da8d9f1bc437246c38de21b3a332c6f10cc91af637886c28d031c0437f464d8e021932313c7010c4d179637485e48c1b1ba430645dd8df2177233fc6810cfd19ce34086728cbf1a0432f46518d021942325c6810c9518b6340862c8d771af435d46b58d7a1ad2353c6bd0d4d1a4e35e86928d1f1af4347462b8d7a18aa368c6df0db11b2e36f86d08d231b7c348468d8dbe1a32362c6df0d8917a638685e88d6f1c34369469d8e1a) (ReplayFast.packedGroup 6 0x1d4e291833726291c7e11881f88e3b1c7c3b9871d0ee91c7e09c87730e5a1c7c08887830ea519b623585b085c304e433682e10eb61dec38f87730f8f04443c1c06700d201c475d477ba66e04e4336858b0a4616ec2e086810cbe1bb495c85a30186110c084475b8e5a1d6c3ba455b8ab61dc635384148ec3074c1db90e88eb7092c2dd806700d2052c061825f0e43197c3bd42e185c21dcc38ec47d0ee10b86336858b0b76148c34086ed0b4611343e3824b05c24c4a336c1390ea619b43ad87210e3a019c00d800d00d20364064873b9e723c9c0988e9a8e43162c396876108a6168c37686a10f0519b63a98139266e019c00e80690eba06dc390866d0ea64cdc045806902223e3c7f4826905ee3fca390c75d049616ec03484790e3a04443c08f8f1fd2170413493208cdb1c74167873a82730a7c33681390e421c643a9858b0b761e0497b478d8dda16923c2c65f0dee168a3c1c06700d2052c06187510eb91e0628d87648ef3019c0358217042214a4995474d88ba109a3a5c4c50e8f1b1432d472182721d5438cc2cd00ce01ac11d93308607091412f4139853e19b49949337003a04e43b581b706061cb43c287210e321bb239dc0d502a51cb6167931a8e331c6439643038e320c0c3c287210dda1cb634085b70f151c868be844d0f011c6628e878a86071c8418193230e7a0784006801d00e2066c0c5806700d23acc749812f1d8d0c0e39e81e100ce003400e858108ea1e0c38c85d506060c1c0cd818b0e963b7c0388ead04d23b6238cc73d03c201b4033800d003a14943c58787033e063403883b71dc9142679981311d2504e699b806700d601a478e81390a121cb438c8747022201c475b472d803a0784006819b031600740db8083001a01ac827873b20c2070c3968e2c8e7701a40358fe1003a06dc1828fea8e5b13fc032450982721f9478e801d03c200340cf873b0a121d34396450983c20074006819f0a121c643a6cf250e9701ac0348c6f1fc11426290806b00da173c00e81b701060034034818d1fc241a4827906d1f3a142426286c90ca207d411881c31c5a469c2a2473b83c20074006819f02724cdc14f866d1e3a022c035852b0e761d2c37482f70fd20634832474b83c20074006819f05a63c9400e81b700d601a47f58fe08e77078400e800d033e06dc2dd806b0e761d2c1258521199a0aac1698f250f1904e699b8f1d003a06dc0e9874d060a16ec3bc87311f3a1fac061852300e204e42e047eb80ce01a47558ece8e9b074c78e801d036e07840068f8d198a3e2c0cf86d90ef21d343989335035a13cc3f54f8d9e3a3e327f6c5231bb53bee0f481e31df531160c587e7a35a4ac23f2d3371e3a0784994800d003a066c7f687e70fca3e3400e81b700d631142928f2520c2087c8274fed8fce1f947c6801d036e01ac1828c450a4a3c947f5c78d18de1c7a7c6c1d31f393cde2d18eb98dda47f495847e58fce3ae40e981e100ce003400e8069188a1494398874d033e41543f24eb98fce0784036806700d601a46678eb71fda1fcc7f081ed1fd615041e18fee8fcf019c0358069060e4c743f38f8d198b019c03481e903c63ae23f3c303060e3cdc08887e72006331298ec303060e3cdc0f0800d003a066c7c5811118de1f9c801c2a71d9d3cde0f0800d003a066c0db806700d61c7c38c818b1f161e341538edf9dbe079483847e783c2003400e819b060e0c0c0db80fd0ee61f9c3a34f25831606443a54edb89421312765c1d30fa133160358f25198a04c40998f36998b3c94033806b1d2e04bc7654c6f80ce01ac76d813120053116006806b003a175498e8daf198a31143e88c6f0e8d3316006801d1b5e01ac38c873118df062c0e98d12988b019c0348111188a31bc09a8cc4a653022c03682f7024d4156038818d1d653e7699487309e3b019c034814b01864ae432f85bb0ef538c61db850c8fcf01ac0c58f8b0f1a0a9c82a8e31038641c23c6d0651f3a09a4827477b8a4617023a8c401082d19b699b878d0ef619b439a81110fa519b63a88f1d0fce19b43b347e780ce007403481e10db2052a3a8c7e70ece1d443e9806d00d61fb40c581d3076e41a299cc4171fc7097c7efc65f0d513e3675b81ed1fd53e2e033806b00d23acc7f081e51fc53c76167806700d205423f3c2cf00ce01ac03482190b9e05423bdc77b0fce1d440c586de8ef71f9c3bd801d00d23e2c0db875103163c727c5c1e10fe7003400e819a8fcf1dec3b387e705c61fca78ecfdf04d23e32755d33504d23c747c581351d551f9e166806700d61d4436f8185031e086429487e6a66f022c00d80eea66b019c0348fcf1e4604d475a53339b5e0862998c527042d19c636886709fa31b9c36284c29e4b019c03580691d6e3f4409a8f24a65f1f5c1718772a65b0864995c00d003a06827dccfb90a1d19b62e985cf00ce01ac336532982221f42993c5bb0d014c4e2dd81809d9f019c0348ebd9d9e3af279dc58b264d3b3e9898f3b02663b3a7eaccef0cc53af675e8fd4a64b4c94137532784de168c992c5f10ded4c8e00d800d01b14c8633982aca63f091c8ef531d803600342c080d8a637019c034847702a13b0e09a812f1d854c662298401262f47b43705315a43e1052794c5d306213af679481351d794c4e09781311d393b5e0998ed6a62305e40dc530f922a)) (q (ReplayFast.packedGroup 6 0x2146bf8c990481386670c8f8580aa015c7ab821f045a3d9429c8f849c3338649a8c10118154cfe1b6934f26914cf60478015241e0b2c0924e1986da00640058e1906993e0e32f82629c33302c21191f69bff006400584210699302e605836d003200540058e1908ee11d41a68dff01b23e0a827c5890b453fce19b85ef8bde10526ffc0150016036402b80511bfe38041bf8f769bff0de41b88dfe9c334d2470c4f8380ae01447028f8306e63df27f5c15f091d38666058057002e3fac24c8e1926ea413c7f9916720920df4245935122b13fce1b6805700a63fcc1bf838122ae3f2421284330f61386624c836d00a238647f9837906ea10c41b887b1084a39e270cc05500a6005c70c837306ee458486b8fcb267e10ec84e911b83821d12605cc0b26ae446c9b5933d0926386299ed36b00a20dd4218849326794dae02b805100a63a047418e15090e10cc24987c2a237015c029937b209e446c1c08fc9223210cc9b5511b80ae413c10f911aa6f70154029837906ee435c7e5912126df10ec9b5c1c30e894d5e24a934986da3b3a605cc0b0a863fae02b8feb26923e0c1c08f80a6930de41bb8f889fd7015c02893491c01302e02880171816150c9b5849326de3fac9ba8e1908620dd499ec7c3091238a27f5c05500a63fac1bc83771f964cf421d87449fd70c1c0428057209e4d5c0e082410e8a1cfc3a482d108963faa9b5c05726d64dec1bc937d86ee45129bdd13d26cf0e0489d4c0b86da015c605935f26ce150c9bc837706e60de48b053799b960df46de4c0b981635b270cc05300a238ac7448e1926ef122c21d87c2a6eb015c02980511c4e3a0c2448e1508661f0a9b9c5210322098c9b8c74709954ca699485d4a6df080c36c536d8462070c82e536b80ae01447328e6b06ea39a29b4c2c902454d56042800b26a94d9e02b8051186a30ac1b88c26a6cb47fc18143898d1a0e229afc019001616042bf8350a5af0db49af5227a44e2082605c09100aa014400c83bf00f701ec60547b9a5ae0ce43dc47858f0a4ae29b1c05521924d748475361a0820ddc821535f8032002c1a6535d9a1231f29adc1c121051d7e168875ea6b3153412f5351a67e4d449ab504f80ae0154868904f219d4d5e84b838121294d569858cd2a6a7070c3a4535183821d229a7c01900164d36230834ca697168c2f486eaa69338141ba8e02a68f196c97781c8a68b128428c84c4a6871a3c37a5341893e130a99fc4d51b754cf699e81c1038a435c2a190b2a67b417c84e81c30a8641ea99dd1fd04c54ce689d933786e644ca61dc019001630ea792c05700aa42e42a18f24a66b032c206846e9fb313547794d59810a3562760cec11fb204cc7694ec1826a04bc76053338afe4922998c2090481386e93e86ec9be7063c9584deb9bd237d46f281311be537a66f48deb0266386a6f4c135025e37a2997c1910a42132a994c4d1069d4c8e116821f1cda14e472a532186da16bc02b80510032002c23387c309f213f43ed835106b64c768748e64a6370b3411d8310a5131e6c0648722a3ef014c0288104a34f015c8d3837706fa3dda8d3c05700a238041b78dfea1d30ddc1be912ea0fb14a42ea4ce5848a3392834c4351f35369e18a8da6a0bb015c02a80511c8a415682c81c52159413e02b805500a20dd41c08e44a00701540288e4920ba07148584ff39fe61e8c22387c29fe71114228879c9cbf06fc0e08e5e9fdf1d1c12e4feb8e2e057c8244fe185a60a5a133c26719c93e8617e867f0e293e762ea8f8f88f20d327c6c2c706190f4e1db83d29f173f7c95c4f39838607048374f2780ae014473281c121013c9602b80511cca3c760e191029de7002c00b81a09db313f40d04ecf812202141fd4ecb812200641df4ead8b9a4cca301c5fb0d0e0ddc301835c830715d42bc81829d57077c0ec8e2d849e35a616482be999b0c541b8835c998b0f8c1b24ca189da4872649c0890a6531be18f83be8fe3481c0db411988e2046205dc0bb01dd1fb6056812f19251fae04b80648fd31b9c368850c8fcb1adc32a47dd858e4a223ebc05300a2041a3e9c0550372007404a47d18b7a0b1c2ea477b8a3e1dea3e7c55704c11f1e19d87898942130a3c3c54b0a9a4ce23c1c477092d1dee19c84c28eeb15342d24773867647923b5c5d10b9e05446b4814e8ed3127c28f84c307a21d9e34986c68ecb1b9c34883d68ec7475435e91f704bd1d860078ca08ebb14840c6823503f11d5616e82fe8103011c040473da26e39b41b9913e8e6b38fc85b837321711cc637091d504b91cb623385b08e3b019c034814a83a3115c6ed4139827207443aa876b266e003400e81b70e7a1c740d6878909e61e1c0cf818d1f421dac045826905ee41f238ec75500da019c006806b003a428477590bb03ca07a485490530a86067c26a90bd05c30f0485b41d182721c740e882e10e5a11ac2d88765011a022c2cc87630a660bdc3b4852d05c644b2396c1390e5a022c03587350e62074c17b873705c6438a39ac1390f8e04e49978ecb011601ac17b90e285c3074439682e102721d9c39a80710eba074c3f6475d80ce01ac77941d185c204e4036806b03a21d9c3e987610fd91d6e0f68ef283a304e43ad871d09f24cdc045806d05ee07443b983b70eba1f5c997870b0f9d1dce3ee87d108fe1fc23adc01d036d) (q (ReplayFast.packedGroup 6 0x358c63e90888e670db421e844106fa080c144862f00ae0064005834d0456452a317c05700a2301c1b680550032002c6a4862f218d1aae02b8051180e014c00c800b196e3f14317cf8f1ad9183e015805719d2058430a82690c6607048a5860d2112032c2068c3a88831c0402a8057219e14e41169168851308c42d382030e0210f460580c300ae01540298051020a041c6ac8441219e3f247fe860f257a0a8c31782f9060a0a248a8462f80a6015c7e48055219e00ac047862f0bea49041158cf5198518be02980571f920154867808f010a31f484a8241040a4bd40f08f1521ee01cc9728c2f22a1183e05386210c1e4a449328c7d1ac6330c122862e8883110c21e8c0b00560db41be8fb5090a118423587270e521ccc1ff858902c6168c31986eb25224994355805b0882330c0d48ee29ab310f41b68d5906fa36b4771c05700a2301c02a8d491dc6431a6d6c01500ae08ac6d693030a723c926d6c05700a2301c6d6914b1dc737fc6b64d59802a015c02a90cf045608948a8930321ed169e3808c0b010a015c02a800b025a04d409785a7219e3c547fe80791ab207fc11290f69ab3015c02a8ee3219d169e0968c0b026a015c04280550016169c31f8eee8b4f302c096843d06fa169c1c081350406015c0288c0706da35647878c5f1e2e37fc6b68ee380ae005410f822b044a443498190dc8b4f04b402b8085001618fc76042038e02174c24b8701087a302c01580c30e36169c793806f026a052c82e83e900aa015c86787171dc6070c645820322313c9e380871b0b4e302c06180571e4e052c7608f151f6b0fa43954f278b4e174c2e685d1087a015c0288c0718163ed477183e90e9238546bf8e4e9dc700ac047805700aa014c8678fc91ffa425409781c10c2a1c5c37d82f90596099413482ef22a1169e21e805700aa3e142d38f151dde0fa477193531dfd3b8e02a80571dde174c2e685d100a2301c0428d7f0e9209040e082031dc51c6e60580c323ed169e60581350ba210f4015808f00ae005482e83e90b4e048c16482b30e363c9c87b45a780aa015c8678085002e0b2c16882cf03ba43dc2d38241223133d667a91508b4f04d401585a6a0bb0214688872b1eaa07841678241191638527c2c08f010a0054005814326d201e2793c1e503d23c9a380c36d0122021438083fa997b32f46da4f278ba6173402b8051180e322c99190749e4b08b411290f89c9f02149984e15a6da015c82e8daf838241d2380c43d18163c9c3198e4f1c2a4a44015805700a2301c02a80531b5e3ea46a480a70e023c948684daf80ae014460380c300a631f46d781071e4b12449aa4daf80ae002c00b8daf1a4d393e60583e70186014c0288f251b56393c083844308c211ac39387290e6616242d186f30d1a0cdc1c14f25887a302c01586332522016c318927b00ae014460385d10b9a174c7c28db103c23c949918c8b26da417463e90749917002c6455323810a35fc1204f8580ae0154777927f0a863bfa793c48502c6393e047812d002a015c6058e15024a3b0270ac12d1ab110f602b8051181610f47138f27090a014402b80531c2a029c07092650c66393a793c05100ae014c70a8c0b087a389c05380e124ca18cc1b68ecf1d020fa4727c163025a04d46f6805100ae3e147938e4e9f0b014402b8055044a3912793c085001601e402a805700a239140ff821f1cb110f6028805706da10f47938e811f0a3a0c1bd8e77234e126a908c0cb0c1a18828d3c019001611d41a64f85887a11847c24fb58016005c106819a9f0b014402b80551c8a0db400c800b069a39dc3dc84f3066e1eec0d587429e4f10f402880571856301c60580c306da024400c800b0fae1244230834d26aa39dc6f683bf078e39fa70cc053020d10f61b68091010a0fec21e4df18aea10b261bc51d1bb510f602880571cca014c70a84331d0616bc02880571d02014c70a84331c4e122c21e80551c8a1f7c61b83390fb213cc3ed81ab0e9130de2d193430709302e1b68091010a302c1fd8c371be2015c0288e191cca398c1b78e689c3337c461b93511f0938061b78e489beb395c1b78e5c981737d461b8c0b00a24c8a605cc371816015c0288e190202380270ccc0b1be230dc7da8f271c313ed624881011f093d3602980511c260dbc70b47b986da1ee270ccc3718163d347b18df51c3217527c2c051234e380a7b1c091011e014c0288019002a1a0c1df921108761b743e04f4d80a204046014f278b9e14f424b4e198ba6125c10f854300a204046fd4df5986e302c02a80511c7e04046fc4c379816015c02a8df5186e42e40808f56986f38640178df50006302c02b8f4d1ec630dc24284911f6a3e147b78d990baa3c9c88dc0150016118406c4f278016005c09682d11eaa066c7934f8582023e127dac0571e7e04048184c3781223d8c0428c369ec738641be8df51816015c89d81011f013d56684805a9e9b38641be8df51e9a4d4402b853d1f013d3670c837d1be2015c29e93389c3337d46f88c0b00ae44bc0808f769beb302c6f8837306ee37d4080837706e637c402b805500a64ce47da90b726de150c8804df580aa3dec7aa8543043e3d8a6f8cc0b06da0064005834d08460d3c70c8091010a014c02884d508c20fec7a68df11bea4ddc7014f4d80aa014c1bb8f1f1eb23d3421d911a9933) (ReplayFast.packedGroup 6 0x301421e83590d06044c1b693490406385c6ff83e91ada383c028805300aa38341b6801900160d3c26a8e0b037e1d2221ec3590006044c1b68091010a10f4198837307f63d3221ec71b06b2014c02880030226302c1b68091010a10f47048e130b4e0fec70b45a780a2000c029871b18160fa47ec8e0b0b4e383c3048de71f0a183470382d1025e1caa304c3e9181604d40f6875f1f69169e2e985cd0ba2014c028868319324c8c6f382d1026a1caa21ec5d30b9a174402980510d06015401583772692080c7d58fd91f463e6463e85f724f610f47d98c9926463ac40f08db0887b014c02a821f1f550d8609a843c86b3000c38d811318160db41ac836106e618242e885a68c131814248805300a21a0c669460580a64d7c65a45a780a601542d38f910a86087c7c945a786e60db42d3808500a6002c985934f1d5d169e2e6802b0922121402980510d06015409a81631a2218cc0f0929100b64c8c64585a7038607147cd45a786e60db4029934f1f5d0d86001835900a2014c02a8e0d0a86087c707435986da044c001934f0407014c7a6837306ee3f1a0d7c421265101ce2008414800718f4039836d0032002c9a6800282c347e42d440039816044c38d863d000601cc765816106da006400583e90f860d6c3ed84f3069d0586053836d00aa014400c800b02c200c499f8e871c9238a418c8135069a10340658609248217740d78cc282c30db4101836d00a237bc0b08e5d1bfe0d649af860482c3014402a821f1c9101ce765863d000601cc0b08c0b010a002c1b0930b06da0244042805500a20fec23085a71c86087c72b45a7a67a169a305c19b09ad169e06180511bd2052c19b872686c31c6c31e800300e60db4048808507f60d64248846119a601442bf87b9184d0d66047929f024d01ce089800300e601440b0821f1be9058608980510006150c29c8161045a01ca133d1b506c10586745836f1cf901ce02a80511c02390a001c0730006044c1b9863d06da01540b08203202505860018543000618f499f81608407024404280190016169a0b0c07302260dcc60580a7204a0c1c93f40738006044c1b98c0b0c7a0db4048808500e6087c1fd80a70032002c242846102c20d3405392fd24ca18cc0b181350a863bf2039c00302260dcc605863d014e0db4767846100e6058697e8485010a002c93286330de2058a039c4851816029c089805525ae3bb409a8d6525f9000e089837706e6302c01580030c7a1c6c1b6805519d21bfc38b872900e60584864820300b618147ec900284070ddc1b98055040643220b0c36d06e60ddc6748003043e058413382030c0a444a133c00318fa181483c420386da00ac053820282c30db41b9837719d2000c7ec8605043e444a039c37306ee099c0398fd91e2101ce1bb837300aa01cc7ec90c880e704d40c2802b0016005c0b0805b06b2184c93d861100e50d660d48cc284cf029c133837700aa3bc47738c7d060f17d492092fc84cf16bc1b6837306ee33a40158003014e04d4183826700b617dc305933484cf099c80143078b5e0db41b9837719d200ac00180a706b2058493f907904cf35b429f83072646078465e4161826a17d42fd92410c6a087c1158cc304ce0582394c37306ee00ac053805700aa4d8480b8fd920160d660b6872918fa0d64955472998fa17d492080e08e2f18f41b68dff02260dcc1bb80552192087c11691130a72458a37fc37706e60db4048808f0032005437f91a708ee04941df90431ff6457421d84710fd91bfe230848506da0dcc1bb8ce900061ccc38b86ff25ae410c6b687291c9e3bcc788813526c51ca60428d6d09e6090416887bb01921ca41ad872e8f771ec41ad87ba8dff00ac04280550032002c814911321620d4461d84bb20f2070463e816d1eaa17dc09681350c763c0437f81948e2f33a400180550e2e30bc88990b11876070483c4ce9a6be370a617c3071ad91c5e17c802b00061d0c06487170c2a0b3c6838d6d20511cce230805525ae0ddc1b9821f21911c06205857a8d5704d40978ec48c7b302c06187d68c5f304c2ea460f8c7a06522d3d34d07f5080e2fb860b010a0064005863f069a04b4101443d83da01ca144c33b088e4562089c43d1816015c02a81132062405414490270b4e1834105820520120704042800b0c7e015c6808051180e0db40488c9908ee0fec3a483e9208d1836042800b2501181629f8c988b4f015c0298f97014e015480a802b06da00640058ed30b4e1834302807303c2322c8048c7d02da17dc2f0860b0666032c820840d069918362d3805700a63e5c0538055202a00ac1b692910c1a31f40659009081a30ec2a1904106fa411a2d3c05700aa40540968ec10b4e08ac81d45a7802a015c981901d00aa015c11290148513015c0898055043e4052089c7010b4e044c02b80550512433c220c21f22310a2621e8c0b00560db402b805500a60df41f481630c664a44306805b1c2a110493f8fa90512431a220c05700a644447d882899876029c101c40d0195044e38d844107d210f41c0837d0512169c1018c0b00560db402b801900161aac0538113060a058c319860d24ca032c661840d04ca0d34150915908d64c82089c203051210f4220837d0c5e302c1b686ab014e169c01580c300ae183c17c8733081a11e406581550c12044c8d292410bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x4cd29eac19127a7091412e53d1882636b29e7c33f0a361c0c3708e090d261af41ea81e90f714f360c8833f26da0f5413086910aa61b9a9e5d3ab139e277419f85b50e061a9c20c83ff13613e0e7c185c0a793277c9dd89d6a78f14749e2c6e70da24eea9e1d3bd077d48162db851b0dce1b441da93b513a627449dd9204a78311242298b94a77f0644131460b8046004c30553bd81124ea29ddc4a50a5a14329dcc07107a94ede28d93b5867e4ece25085b71fa1489691285c0a763064419f91b0a75f277452a819125494eb6163824f05ce0afa9d5c51f0a46273a9d4c2411ee54e9e2918e068c170cb418f860aa74b135c27f834ca747114c9d0c0c90f0d4e7e001876ca73b11344345389848a4e229cdc15f06454e660c78952a72f128470ac33f035d1e1e3c38e14a72b06fc17e53938b0a114c2db8dda8cb30b7432c539188a64e3e28d8e00a71b128419f81af231a43ea9c5c52d0fd14e260c2825c90c3129443053878b0a41527b9c3d91ee54e160c7926aa70716d49c0c58526ff147c97b476987d21da29bdc0c926c94dde173937585320c229b7c3d9077d4db632e865f0d4e17042a88418a6d7384c20c50278b6e409a7d8c51b1f61409e28d9026a43f487c20d536987fe4c5a90cd21917a94d8e5d08efb11354d8628d8ddaa6bf0cfc8e45357867e147c98a44b58b7a093c25a535586560efa9a9c5b726a3146c340534f8a5a4bfa6a7c1251a9d4d36122840323254d262248878a68715fc879533f80061e8a99cc2a102094cd62db84a10a324cc68d784c4a653091470d47e98b6e128428c87e8a6472edc990c44d171d4c7e7d785a2a61701b48bd842708520c7c0688024a1e716f4879530381260bd297dc48117154b9618f92e48bdb19bc2c285eca5cf1b5c35e8788a5cb119c21352d788ae113c5cc52bd80061eba956c0030f591e3e001878ea55716246f452a5848a098293fc44d16a948fe0e68e089bb314646ec5219888a2e8a8f6ce0917dd47867048bc0a3bb043c6eb51d98b220b742ed51c1a3c233da8cfc5bb263d3b8e2db84a50b1a3b8a8cdc2d925a2476467b510d8d4e1b1a87ec44908aa2c9287cc45308aa2ce287bc449173142c61228c6d0605422616982dd1d56294a83cd1e30bb541de148905d82ae02dc092505588a6376a70ac5a30dda47f43508e14a08f3f7c20b5043830a0cc426b50419c3616a232cc659060540ee2da8ed6a04f144c370855523d93e4e7c98bf4a04b467c36b501d8dda16a2809c6810dc21bb48ea93590b4940262418b98a007057c09d4ffda43e10627eec5af1c493f662be85bd0af635a42cd82f49f6b195412e4fb388fe12045a84fb1894a144a586c44d08ae2c327d7d33b0dd91a7e2008dd70d3e10527d5c0c91111393e58c8b7f1c9e2d6a7d4c483172d3e8e5e78f9988fa2ec27cbd1e50dd93e4e23f8bca9f230c0433585a49df70ffc77d4f8fa5f639aa7c2c01303413dce1f085448fdb1fb40854f6b802e077a11cc23904350abe15791e125613b8e7718f4c9ec70d6c26e4f4d894a14b428a4f2782e6135a78bc0c924d13c5619d91ca9e23110c2d84efb81923bea77ed0fd08293bee2c4919a9de71aa432f83029ddf066426b4eed9ed617647b94ee7a3aa097a771c6cf0dad3b7e37091d506053b5e3408ed38dda4b42289c5b70a251b7e16c86de9d9f11442298b429d8b11442298b4a9d5f16148c74ead81923ab2391c0030e453ab620d8fdf04c53a1e001879a9cfb05e40ef4e5b88a2114c2228b269c9f14b48ee4df5890e37d2704c5b70a32382271bcf4309163e2270ac4171c27156412f4e098942144a65ec6d11979381e2da85851bb5380697985a89bff16246ed4df58916342a288c5b70a2137be1508da49bd311346ed4de78b923ab26f0cefb1dbd1da619c87688f7314643dc47c78a321f1a6d8c09b255936be0188db08c9300a4324474d88ea1d32101c099040536b628c92e69adb056c9524d6b81364c2a2efc09d0bbd301e04c921889cb014402b8f63180d0d8627283608f03148c3c047eb80761faa668c04319a1356604492849a03340471b81c320ed34060df81c11cb533d60e2899c99d303542164cbd8b761b9a22ec45d09251936127828e83ef19340fb4c99831a14849354c8b803e003c0d04c6982e206ea61dcde10b4530be2bc8292981748e402e499d805635aa3f6cd1902191f0e04d807e8f77012406c47b9867e4b9a3dac52313391aae3558ed71fb91d7e23a84288e67164c2c4858f17e51cbe05084988e5716741b34729a37607ec8e04727870212341f5471b812e31a238bc819067e204a0cfc173033d1bfe17b82f5058e46ea378c4e7198918f60bc81d88c2341540e18dae8c1b359416f46098c12062c0c788188c131fd40c888048c0b11dc91f45a782b60bd221ec2cf06150d862b485610ade15d41acd2070371080e0ff8079808e01e20d7c51f0985044e08987b5089a1ec2089c45308921f0a048c245232501f628f918e800718f402980510006044c1ac843d00fa382402980510d060db404880850032002c1b9860507f6080c0d7834c80fb10f41ac80030226302c2d3836d06e618141bb802b00a601443418091010a015400c800b07f6080c7d5834d069e108425d84d51ada3e8c7d981c102da31f42fb927b0c760d840ca807d1d61169e028800300a6) (ReplayFast.packedGroup 6 0x1afc36386b70d264eec1e8899307d227127d8c9cb13321da44ec4c378a020b1c28d8c3715fa1acc23f8bd08d6710042db84a50a5a16349dd86b30dae1c3c36793cd0bb530de5eb8b4512922fa4527833707d206b486445d78a2215f47ba83b5059243cc94283bd01260f641f0802109fa394427c85d708ee353c0e68e091f6222622ebc2c9076a4a141de809307b20f84010831f1ca213e428085d7276e16dc28d8afd08fe4f145e84afd97662cb48b18bbc8baf2bf461b45118bae14447a6d089113b15fc69582c921e611dc94283bd01260f847b98021065a0c7c7288d4f03f6135a288c5d71a563dd428883b51e9a480c3c1889d1039480e28d84990886381a40bc81727fe221a7a6c783113e4f5c40f45118a223d326a5c4a1031e1312288c3b5250a0ef404983d907c23dcc01082311ca20b249ed92030a3616dc3818d4b0a21480ea038bc09e9b175c94283d90a363d349da8bee9e9b146c2db86810dda16a4769c44309312bf628d85b715fa1c0c6a5c1cd0d6a353c6eb810f1a960b0261bd3b7178514561da85b70a2a30dc23f89c9278e2f6a61bc5b7137e4f1c5e34515876a16dc28a8c371da6147437386d127763ea2769c585138a3b4c359c4a5080216dc35986d50c86375ca088f4ca32b043c0e691ba986f16dc4db93c71769145623f8453186e16144bd89bb094a14b42d186ed0dd61b548c0851523b2176c0e6895b05a649e2813c5871bb5175e2eb85b7076a409c8ca92030a3613cc37e93ed17b5480e94283bd07b20f8418f84f309fe11fc5e38b3122c714b419b83e922c546569cc84ff0a364fbc70350278bae16dc27f9027169e2f3c5f1851b066e114482ac4012629409e1de831f065a135c0c284ff0b6e409c59e851b08aa17aa813c4530b6e0ef4196831f09ae386e0c28c3b8a3617aa2f7c3370bde480a2ebc5b7076a409ca0f94211876504c28c84a11c36100482a847f1bae043c9d687e90dfa291c2eb82450bd1415628c85b72329386e9ff89be98770ed42c290551c36100423f93d7187611244d64c3b894216dc61d895d269709149a54e1b8b0a0ed49c68e1b08922e2270dc9b7032230ec70d8a34a71b114c9c65427867e479282ad05508fe50962418b94a0ab16142db8bb320aa26e2a10c3b5284a507420085b7077a146c01181d90fba43bc9eb9421139543be5eb90ef149d50965e19423a7ae2702a10c45327c30cfc9f086a50829507e8138f7526c6146c9da9419a076504a9b1d285077a008c0ec80930a3616dc03683b528321bf4358941d1bae4d8c08782cb1a96475aa0ecbef27fe277aa0ccbc327fe2702902cf732509409e9029026a79b0b4c12182bca40b0ed49ed9205280e2f52902d40724094e66229851b1c0d409e2db83b5204e2fbc28d86e10d7a4e643dc502785924f345eb8bbb0802409c9f5c44917394f369d793cb9c1208a43f453af97864e4623e8ba4a6c716dc9c88896a04f146419f84150d4a1b1434886d10f720f546ec818500de073410c4f759eea409c844c60b0779409e7ba902726c642229c0cbcd17da27749d785b927d54d8e06483b5283216d41de93ab2796008c37081d923aa1f7418193cd149942267ba8fd9a77a4a1232cc15f0cb13dd609682c9250a0ef404983d907c20084196831f1ca2353c7ba84d71eff07ec7b94f75825a0b241de8021250a024c1ec83e11ca2353c813801301b2049418f832d0656008ca0c80c926c63dcc11890891fb20ad495a833f1efe17647ba50898b6a2fac583851f2112465a9b1d027025a50642da938126c5506e28f8680a8332f345f685b90802032428f833f1ff950460e69410a6334cd40c788bf09f222ea8eec0c90b6e4c6428e86e10dfa47543588303277e293c5e191dd27594c662db89d31382272c28c9318a82f26fc23f89c8a8272f54902c47f1781409e06485b7025a4a141de809307b2008c0108125204e182c0ec851b0dc2475496586a3277a0b1c8dd82430aca09843e8847b0932110c20b854b0802168c9028191031624ba813c3bd063e0cb4010928507c20f6404980c9025a0ed41648e511a9e073470494131ee608c40fd84d70a2213e42808fb1204e2e7c2238b3e95fb38247d88be88a2338242db851b23da2bf428885d9232d504e1da812d250a0f641f08e51077a008404982c91a9e073418f832d019216dc7b981fb09ae504ca0ac51b1dad504e70487871f6211545f484fb1689504608782432375353e0928d4f0581503e21d8ea0a81b062c48a489da7fe2272a05c1cd1bb150261f98d94a79b03249e653cb81924f2a7f1cfe30835501e29787e8a80b093c3ee82e70b360a6c31e828ea807063c4605401802206da9ffc5b7279d4ff61ad844f27f9411e22383ff208d4ff62d186f30d9613729fdc49f0b0e463a9fcc2450b2a17a29fbc1ad06b642b27b1c4a50a5a3d8a93fd27f16d530de2da8c36a7eb1d1c131485d88aa114c42e4ef39de649a29f9c3ff27e3411c18153ef8892115458f53ed8d6e4eea994d32922f930ee61d87dc9c37091470d85a2986f161461b4c3b839a30ec6ec53eb8a4246b29f4c63d0c9943be370845321dd415628e9054a7cf1d2c9e953e5848a4f8e9f1865b04b94f8e25086c509894f0e30593c2a79b01c49e653e18d8a1e229efc5870b494f762db92f6a7b7146c2db8ed6a7b326a45bd93d78322)) (q (ReplayFast.packedGroup 6 0x4f260d193c9077a0cac18f9398a793144c1de8021250a024c09282a50a36008c0ec832d07c246f41da8e51058e1f747a693f50b6e1b9c36893d72791501e51e8aeb05ba2f3a9ffc19124494fd65e08bef27db11fc5ea44b78b3a12dc2bd53e1813215129ecc191031e22fa9e7c48308fe2e6a9e6c51b25ed4f2e26b93c783f615129ccc47919d13d367a6902583b246ea289c1a30a260ef4011831f0656004c765902508f24c2c21684430186146c2db8ee6a04b48fc94283d907c23f641de802303b20cb40108093058e46f409293ad237615b445083d907c23f6428d85b7076a4ef49eb9399266a40949e1c18f11754ef637092cb25a216942c38be8a63f064498f45138346144c1de831f065611e42db851b26b1144e1de8021250a024c2db83b51ca20b246a781cd0a36144c2a492f6a76f064445a53a98a3212849d453b58b0e16245d553598dc24754213842d0886030c9ac8ddaa7531614629892c9f23057c7c84e51877a008c94281d90042024c0448d4f0ba24ea2264c6e123aa1af41308e5109914ec68c685a2a73316dc37092cb27ae4f7c4ec5393867245da9c6c04b069d4e1e0618302a6c7272c0c589409dcf376c370854d1dcd263e4c7844f13594d5e2278b94a5d7062c49c51f9a7ea36b2877c5190a3a2062728c331018610b26f0cbe327762f6a6a5c46508511d560af875495fb0134024842c8c1711345ac41a3877a2bf40d182a58a4a182a0d1c2a503462bf44d2852316ca0ef4196832b0b722ddc0c88d4b170649e49128a209a97068c1528afd134a148c5b285b91a952bf615281a316ca0ef4196832b250a0f841ec85b90a4e39446f08b77170a2bf423f8b6e9bc3149c7288ad10a3e352c5c192790a8a2e14510823105ba465a6a5c6e125964b445c247e9846a465a0d1c7e9054a13f40d1928507c213e41ec8fd909fa146c1da85b727b24f145ba93d71345068e94287e901260ef4195832d24f20bd427c80130042008c04482a5076a43bc94093bd0346146c8fc853f0b6e1b8497586bd1a964f5c6f08b7b05ba2b32877c51b24f213e4049857d076a149c16490f31ee608c428090ef08ee353c0e692eaa1df146c2db90ef26ae1b848cb91d505ba4f4c5bd818f12394d5e5678acd15761da456552eb9c12144c2528b74a4f315f42de824f0b3615ea793cf2703b148fe2929285077a0f641f08e510c15352e4d088b10a32352a901c58b23b947e650e93d712ad477628d93dca1df289450c847f14353f662938e50913b47e42d247e98fd20a9429283bd0c1613cc27f889d1fb23fce5b38b8708fe2dc27ecc5b7282a2dfe2db8b7317022c6c28d858703a11fa67ec82a51fe62e1c1da87e90a5a43bc5bf4ff39fb20a947f950258b0a146481293ba9fb30a947ec51db849e0b12672c2dd19c945de28c92eb0f11458e2018b5a9fe73fcc877c5190b6e1b9c36284fb266a1e240c7930e9fe714647f9903b17013fce28c85b70b0e4bda7eccb7b27b62de257ec525113a2bf23e3c33b0f8e1dc63b886c6986f0ffc5c84afd8a4a4f0a4e2c191031e22ba359c1450431145691f8218896b03bc08542a5854a4a141ec85cf092e0a9429385250a2e0ed425a84f90a2a1acc40b85b5067e26344e389d50ed214044ca498d832246c240bcff3177d1ace28091628a2b0a941de928507c212d427c852700460764292831f07b2174428b83b50a2a205c28093ff131a1acc23f89c4931b26dc4dd87691319205e2db850115fa10043598bd1167e0cdc22893148a2b149c29284f9076a144428093ff1f6114469d78bd6896b0a9429285270a2e12d440b85b5186e11fc4e393b117a512d61da82a50a2e17442938525250a0f841de802303b214442db80930b92506425a87dd0a2a4f3ca0b45158b6e161428a840108fe4f3c7bac4a10b6e02444ae4515a7264ffc4db44b580460764196832b237a145425a82f5057a3d362b688a1836e13c2288c3b5250a024c1de80210046076428885b726c61f749e590ef17dd14460968d4f23ba5072152d1db1e9a476c69582a50a223dd48de91771fb250143c19285077a206c44d83e10046004c18f8191067e06dc0d184f9211a424c82b84db114145de8ed82a50afa14447ba90f308ee22242dc9176a3b70a9427e8511054a0ed427c850122c642248ebcbbf176e2f143b48b2ea2c72fb45f08bf10ed22d32152c2a51e9a3dd428882a51a56458c2da8d2b0f0645de44d88070a3e0cfc0c791b0a2c71e0c4534f2789663c9a844c47f201130de2da89bd177e2f2c5db8521270d17ae5e689dd17ea2f842dc85210322114c2f549938cbe45da40bd3ab179a2fb45fa8be10b7210042298816854b14444c99285077a3dcc196831f09e608c427f84d70bde061461b8bcb12662f140d582a4932714444c98bbf17da3fce23f8bd2986f100423f8bdf167243e47f992d08bdf2f345fa8bf1169a100487c85ee9327264c61b908927062f7a844c47f132530de9c18bca93272f345fa8be10b7210042299356902f0cfc98a45d788a20cec20a45118a223dd403683b50bae42244c98d2b1fb20b1c3c19285077a146c04983e10046008427c81d9024a475c8dd91db0ada16c42218c3727c2100440b4c37913e221c359889893270ed494283bd0a360f641f093bd00460c7c27c940503b206e42808c3709424f5c7d8833f035e) (q (ReplayFast.packedGroup 6 0x517e9e9940b8316241a34fc3b7067e01cc34f86a5021e1b44a0591baa8bb0644a1d54458a364eaaa1dc5b7235e1ee2985c33722c2457c1e18f12a493024c1fd52378ab24c7a8c9c3370ab5461e17a82bea087163459146b5803e008c20541d189fa0742257c337239512b69e78be283a313fc0e844aba59e381c52441158b721b848ea93d3006a091438186b5012212b42dc86cf230e12ac054811483a312bc0e84dd788020edc228833707d210541e88b378d221a923dac54b1bb514be2c592f683a349240e887b520aa2cdca0985c10dfa197c35b8dd7166228f45e589bf179e114419b83e9048a4c543b2855504ba07a4297850e9baf375c22885ee9baf11fc5a74b37a0aa114c59b8517283a4e2c2c28dd71fe7148c28d89629baf100412285a30dda47f4350864304ba01cc24e9042966f114c82a92cf166e381c51f4b3788a64b3c7f7833708fe28523dad24903a204b45bf905505461c0c34986a70d6a1ed45238b3b17c650f45dc8bdf1bae091419b859123260edc1ea943b095a12ac01880c7022b045431185e68f6b41543da8ff308aa43e459583b7261613cc59b4ff38e061a9c9678a0b052a28d20e8d0551bc23c9c7f98b69161e2d9c2c281d09fe73c9ca2e8ff308ae48dc58d4ff3a0aa4b3c23f8a249e4f148c28d89a49bc32dc45b99453207517be19b8fee895f17bc2574dd7a87a2ee48c38bde895f49247f99413049e0b2c6f084af1bae40940088023069a14947934dd7a8521c0c35a86a7021e375c598833723962e42257d41328521c0c35a824f0b7a46ec15e810f05a6375c5989445066e114425783fd2629375e23f8dd7076e2fd26f0d41328521bf435b8bb917be0edc2798de0a8bb11fc5c3545b8022008c1a6544f8d421a042dc85510b6e513c20a54598b7216dc5db52a78a964c52257c57f095d48de703845708fe2c3a257c4af254d41562db90548f6b2cf45dd945108aa3fba2f7c7b509e617ba7afcf5f0cbe48dc12e45efa8ae50742f785b70b821a0432f86ed0eea16a42299362a8af40ec5bf945588fe4e2e28d938a96ff146c29189c68f6b49242798b7f20761ed423f94538a362dba5bfcb7f170925ee23f897aa8a30cdc59e47758eea0972a27c337165d3bf62ac854d1df951362dc85b716c9512e2c58587143d51265b984571635511e5238451142551165e78bcb137e1c2c5e35443848a162c1364abb95762b2aa20c9130316267aa1fc23505f950f65dc840116e150ee20c8b709577115c55d543794361154505516b96762f8c5ef8b9b17b60d6c296916a9c9f11bc5b88b871c9e2e0a9f7c3ff2629396e1f28094961b4fbc72d8b0d286d50e6a1682bca7df50ec9f79438a8772d4c5b8844f162150e659d8447173550de5ad844b163150d62c2858b0b0e2942a19c2bf058201aca16543180d201ac160542f8912121c81e503fa07e122c8aa542d84aa095c012415380d2019c0a9542ba07e43149ae8e74a85316e42db8bcaa84316e42db8a3a9ebf1bdc7af52378aa615346ed40cb819648dc0b1541f8dfa1ac48c3541d8a36148c4ee51d788f2475aa0cc44d08ae2ca2a0ace0708ae2c7294cc4a50a5a4a6497f54138a36148c4ed524988f20b2c2bf85bd24914fa623c80d508ca10ba9e4c0d502a94e2e29189bca703120456b53598b12113c6ed4fa19f42176a98fc18b04b94c2e2da93c4a507476416e8fa09dcf0b4c77351e1830a4a0a773c59b049e0b2c77351d788ce504282ac5b50b722f32804c18b27a53fbe2dc90549eff1a047a6c679060104ee0af938b02753b9e15e863d27913b2e3ee82e727d11da60f682628a270c7c1de432d8b0a162c52a432ba31e1bb42ab927c854b15347f7407d8346478428983b500fa1da403e8513054a144c1958bcd27062efa195c513077a0cb419581a30b0216f42dc847f17da147c97b85830b1615ec1278a549ca3147c57d42a5976e2f4c2dc851f25ee16145f0407d80fa068c94283e107b23f641de831f0a4e0cb426b80211efe0b2429380930b0216f42518d4e80fb0ef428983b5054a01f43b4cbc51f2613e428091d708fa2e845d3876916492f165db900917c101f628983bd054a008c94281d9065a00841f08093237a068c72882c70fba4c7c76581251e9a3b9c5e689bd177e2f142c28191093e01f2773c47d08fe2eba765c3bd004607643ee82a527560c7c19580131d9611e4985842d0886030c9c085b51dcd4c7e9d58bb7138e2f4c52285b927fd394628983bd054a068c72893ab077a0c7c195801300463b2c23c930b085a110c06193590b72151c4de931f177d504606a842ea7db149c879538b8c5218b48ea85c10aa6097a98cc199032e0092972c44d08ae2c927d8c89b0a42206a28ac5211c0d144e0d185130a2a11d422f8d2b0925145628981a3250a0ef40448023002613f427c92e50b9e174c23c863f0342140427e83b50a223ec41da851527ae16841da938b26313ec69eb85151f61144628893cb27d94b960d18513077a0cac97253ed972a120c5d944c9832213229e5c47f25f54f2614e864ca3db06440c788b68a27068c28991e188ea34ac86f4513877a0c7c19581a327324a141f083d927923f6416483bd0042024c28983b51a9e07349e58e0923c24fb48f653cba50a0f841ec93c91fb2024c1de80210592353c293831f065a4f2a3e7d1d50f9d) (ReplayFast.packedGroup 6 0x11f43e554498296041c0ab80eb241d034623c917b004a0344214541f88a229da8bcc6a90d4e197c37a9178a82b507ca0a9448a91b4104a464fa39f462f8aa4bd495021940de85f9037210a39ac8a2848b26b95256150949381da041aa47d48f1505524697f8bc708fe2f6aa47c33714ed52365a78337170d522e07f814aa9134ac454254879cd625e478554858af20a3a536ca6f090629b2a2ec2d905ba2792a12d44714452aee55d8ac515a6114457a4abb957611542298abea83f2d3c5c3845117c5505622a84531679501616c82aa96a72d4c2418b5e9cab42a479c8e54a6474e0499153ff84b20c829faca5b05c627da9f1caeb08fe2bd253eca7b090629f205ac6650e2102ce05980b50af54f5e485891b088e24a28e0d2b105b247029e8d3d313e54ed675c92d0a3c7478c8ec53ab835a47329d4d04117c54d362cf857aa1fb11fc773cb6721fa2cc2496cee712594c8e571848315b143f61f490fca5cf24fc0d68bdaa5c7014c04782f305194a6e2c4892aa44b169496893b4a41b161c5d551c585b21ba28b1c8db11da23bc2dd901ea1fb0cdc2289160a1ab11dc2ea4f9982b63e4e23781069eeb002c00c805100ae0d4c1d94999a41a26624c4c98908aa11244c549899336113c4c44edba1fa2c5c2278b58961f2c3c22a844916392c3e5a8844f161d37fe19d93b29bd3096c20c4dada6e209725e2c0030ead27762c68ba89357021c17a499f87e20fe4971450d8942143234fc2dd05f917ae23492c68a2b3f7c03944c98e224762239d1c5212107462009162822b11cc0e88115176612aea128bd6822b11cc08a81d109562fac264844d174113260e8847309562e840e8811508e612ac5f5858928d64eac6ed44ab88e60744255851d0256274a255cf990b6e11cc0e892ab171611fc5d24473822a11cc121824f099212ac5ef89c7148a064494d44ab88e615e428a847921aa12ac2f545158a2a3e4c2648473049e146434f899f12ba26dc2c584011ee91a7e28c85b70d3e4ffc50d45159f2612ae2648473049e14642db84aa899311cc2bc84c908f243544d544c9899211cc1278f930a2a114c76d8a21170a26942da93fe8a2b11cc1278f93099214544de847f13b9145682a852127fe145452a49a9a3a60c42264cbc508f217ac25085190b6e11cc12782430af226a42648de9088637fa5e2c5eb0a3211cc127824313522f149e88de8978b14649f145eb822a128428c85b708e6093c2f589651366165c9a689be8bd711cc2bc8f930486064423c825d0cb61b146d6833119d111ce2f58473178912b62db941e854b0a9426244738a3212b425084730b0a314c2f593a91dcf120c49044738bd60b2c23944ad8bd604542568bb88d3f14642db81910dc2475435e8ee68bd71a7c23f85eb1f3226ac2268bae8bd71a7c23f85191356110c34f85eb1bff11e42dc82cb01aa30b4214810f07fa507a4d5c9ab0d3e3e640e885b925ce26c49d58dfe93573e644d5869f1f3214642dc93230a324892991cdff136937a62dc8dff259e25624d5c5191c0d1a7e7cc89ab0b0a1a7c4de8519094237a234fc1910a424f5c4d585b51f321b8435e8e07089a4c8ca0a869f1b594f5e7cc89ab0b0a16d49fa93d7137a14646ed53d7a7ae4fd6226845316a14f5e2908ddaa7a31134229899a9bd3314c45a49aba7163e6482a92ab172526a64d493d128da37a44d553d1a5ce11349918a270b6e4ffa7ccd3d108fe4f4408a8f98a7a304545c88481022a2f3a636c51918d926a62c4858b144d1a7e19893e88bd73e4c08a82cb20aa26a422985eb0a321704373865f0d8a1a7c9e889c0935326a49eb8b849f273e4c08a81d127e93e4e08a8f93139206445ef948328765012367c2450b221b3a7c9c1151f26277c24089b29f2704547c9811529065174a0254838a4214644ed548185720a5aa02c115134e4f5c5c153d18a4206449df93d11ebd4d2e200918ca5cf1484912c1911ebd46569739470a31b162c9a54ee79b5a104c1314edb8a4214644d24c6d8b46463476d47b98b22165c5ce46b18d92192c8b7411583a21ee43588bd3138616dc28e8115280a290412286e123aa4c7c49c41158f7207443588bd3138614742db8aef022a24e411a8ee7232d045635887b903a2270c5e9851d025a0a8c5208bb3172a16dc12291df0806165c08a46b18f722f143dc82cb18da093c23985190b6e1bf437391810d6e1b1494c86b1090626b40c88dad0672140458f46b189f22ed2239c5190b6e2eec5ce84030dfa0edc358847298db1ee46369195136e120c4d651958f7214646368191232a16dc912947f890628a28cac5190b6e51fa636cbbb18da272a239c473232a3822636c4a10b6e29246368b9ca8ff4ffc51a4c6d83220914201859718da4f4aa01c191280551f623f8bbea76f063c9db547b821e053a347c68f0d8d51e6222935ea723062c11a918a8f7307443dc942327964e42a11d3cb17851ee63dc847f284651de23e89b4a8474f5c23e8bae8f73074482a94230256511437386c509022e3c0c887b91b5a2d4419891d6a847508c5e65475a7022bb2095c47f0255478e8f193d2a70311fc9c054738a5a2602a38c4a10a1d51be0c793e4a8db16e42db89bca7c706449f1546b8b7216dc5df5469835a137aa33c419221a1e22a32c66104dd518e2dc8b2e87a30edc1e85461a3aa)))) (q (q (ReplayFast.packedGroup 6 0x1b543658e3d12e207ac16985d9034e0a840dd8eed1caa26720d3c1a701f6089c47e41eba5a21bb467785850dd2409c4ec8cf703d6062c8b141a785a6176414b81a709be2c0457389810a3a38c24b8c7eb12e20bc415081bb0e7a40b24b8c7eb00ce25c408280ed01291cf62ec82d90e7a29b24b8d2d10dee19fc82a80fb12e21ba411182fc92e34b4437986cb0b0a0b4c2ec82d9052e29f40d384df155e2a2c4b8851d203d38f682285d921263f9c84d8e3d213241b42388373054e29ba822d2d10dda47f437492b1204f29f48138523289d40b673090b526ba40b2820c28f1ed703ec14b45058e12125a11bd28f13bd079e11b8e0725a21bdc33f82fd0dda47f437485051ed650fc0f3919b11cd3dae95890269dfb16448d1497d92fa393e02284b509e6149462dc70925022ade04c94aa92fb12d462d8ab70ecb1d94a5d818b12f725ec4be4ab7896a497c29282d709e612d426b84b318b604b455b4e19a2d611fc5a94ab783ba1fac70c854501360fec04982f303722c3455b85d908de52d4845812b285538662958b0d156f415455b94130dfa4604a4882d920352ade369846f0fc62adc82282fb2229316e25a84f312ef505482a8977283a38049c84c3785b20bfa52dd43f251a4ac23eace5d22260dcc88c450797762dcca288072896b0b5c3f585250afe0b4425a90d50ade135c10082051042087441f44b5961a12d426790f1096a0ef4259807505a213cc3f580670a4a15fc0ef82130a8614e47b58361029211bc1b383e51c320254a4a87d4896b2c3429282d709ae065c87884f30afe49c41b382050402061403784b5186e0ff42838a5b1df930de03784b50fd611bc60983bd00ee0b44033857b0b3e296c956802518b6482c72781d11dfa141a0e8c1d1186d316e0a489ca94b7410403a8c5a896b12d452d9304a4e3149416b84d7030a43c42798367048601bc283904103a230dc5b350f185a20b5c27987eb0a4a15fc25884d7264a43c486a8c230ae211dc01082a12752126c1f8927106d20cba9d4c5671f5a03ec91d921d052d43c6586852505ae13cc25884d7030a080410290f0a60b526c5e78b8717c6375c5fa51c189b6369a878c07500de4814982832f07fa141c62d8fa31dfb091c80d4c5b88de296c3f18efd156e1ba4295854507f6024c179910f043a43c255bc33718b5296e2a690551bb6091c55b450788de415425a87652082097432e865f0d4e170452d852b293245ac8e084810a0e2eb252dca5b267310543f153258a4a12c416b84d7040a13cc2bf920505a215cc86a857900ea0cbc982d2f919ae1512533c9351bae242a52dd48f25620b6432a918129211d969f192d10dda47f49588a5b14b2298452f8dd714cd12d69d4948d20821d9216bc5250afe0b5c2de82cb094612d23cfc79d08fa1e7a25ac4f309693aae5038a0b08a6284a25ac2d70b7a14942bf82cb21aa12d408a45a78b7a0a84127846f06420a0408344b5808e0d348e382d700ea16f4292857f059643543f584d50b4e334c2a183fb0292051410980931d5616f425a83211ad2461c896c28b020912d623784b4a073161499290fa933b442c8968e6d133a40e2755c0230b7a0a84127846f1d560c84145810682bb047417680ed02b940de0a4810c8b4f011c1a6802324520b2c3f590370a8a4c147b58149028a0b0c160824f0b4e4ce272dc2a104f63aac08e8e5aa06f011c1a68023238e48a42de82cb21aa1fac096920b03720514299809308de12d46b48321230e09ec5869036896b093c15084b4a97723cc23f88f085af13cc16b54b98a362e12a4ec2d913c1406e5528481151d3d76015805c99eb148c0fc4c5ba93a0b6453648fda0c6436c726901b19ea3d7246dc8d911d60b5447e42af83160aba462c8db18b6231272ace551c5e3ce48295391a51e2c2c4a99391179d3b160c581c68e171144762870b168d507e55d82d92962507c55254b788ae29aaa5ad10f2116078c87854b383164ac2a58cad305b22a0aa57d281295b021c17954ab99261512a51c18b129e074c474528f97ea074c55c42d7808e0b5c94794a2a95311bc08654a7a86a376aa50c25129414b8e02a92e2a417482c2ea54a385ae529429294a30a8952960238708a8e7265c4e48451134d409e4b8852d12e526664cc89de93b351cc4c1497792ee277c4ec941d0b76409aa51c2d7008e51de64992809f3b0a844e5c0eb020d27064e59477138139567ce8e5485af135416b54a184a600929b0cbb126c22eba46dc2dd05c6236aa4fc0030e81482e9058126a93b4e0455f549b969a2d3c28d8f5ea92f152c20a476597ea2d3ca14876485af144c16b448f87d2123a7b5c1b900f617525a9c48117211f8e7d98b528fab42fc116914885af0b44292857f0faa11e406a85d5024e0b5c0a747d585a214943ea8213008e1f8c3f5857f069a008c0dc854300f643542ea8149008e0d3418e801900ea1fac03383e5012a11bca4b47d5808e0b44292857f1ed6024c3ea81de9ed73dac03a87eb00ce527423c80d5293e10a4230804700ea07fc3f185252935527e06a841d292e025255bc51b156d5276023834d0046077aa4dc3fb0a89526655a852d15611d9628d83e90ec9375e28d8dd69f3b07140df8e3e8fc70b4429287e30a72084a3f1c5250afe14cc0ef809307c21f5601182f3024e3e723e5c7e30faa) (q (ReplayFast.packedGroup 6 0x7ac0c09416834f2c340d3470d96fe40eca398bdf154a095ea1e8bdb1772074c12382568c3b114c793903a834f050c0d38525059e051430ad055283a38042afcb870abe2f8a0d3c299034d07de00880232749069e2928143059e05140d381d10a2a187416b41d183a207aea2a8e0683a316d4a0b81d1030311fc54d81811795074623f8a9b05c628f20d3c52502860b3c0a2811482cf029c07041458476086a0a1c14302ce051498d81ea828b059c0a185250afe1f440a293ad059e069c0fb830509e611e42de90d5022a01dc10982b503a20d342cf83208abf2fd45a78dd7179d096ea1e8bdb1772095e1db8ee283a3050c16781670afe14943e88145034e07dc2de90d5022a01d4279814908f21fac03384d7093a12c42379055275a0c140de82d305f204b408380db161a0d9c12b81d104b63e8ca1a85a30dd619842af861484b72c3470c9055025a50d487d87e30dd6185412d90390bd210041ff8a268c2b3df47ad8f431ed2381401c81bf0c29074658680db05a614ac68a870d1f4607443cf93cf1dcd1e7e5b88a47287a2cec122919284af095c7a7470d8dd250d42d186ed0dd61a8433085071c6e095c2afc25b0bd209bc5198403147d095e71d907b20be40342af8fe483ef149415f830d0aee08ec04c8d0509ad069e0b381430a4a15fc3e88145275a052423c82cf0b7a43543f592c323760b041748f9304ae03ba0b3c143059e1fac292857f02ce11e42ea856f034e135c023923f024e07dc3718479059e0c1441f899d0dfe08348f341f7a636301c94041a7828615fc29282cf02ce11e42ea91e70ae211e409e84d50859059e0a182cf0a4a069c279816708ee05240a281f7008e0d3401186ff0a4a529455b8d0483ef149427987eb09ae12cc37f81f729511bfe11d86dd83be084a0fbc7eb00de07740fb830503ba15dc37f854501361b741fd46ff8a661b7604982990dfd07de24e830d0a860d840fb8f928d0b507482a94a68d07246c533894e8c3b27240c5893e8bdf11fc4b5451596fe381a0fbc29904620be406d80fb0a2a17bca0a861d0d06504ca1294730b22091413794a303ee198a341d415286a4b444c086eb048a519230ec61d16fe510481d944705c62a922f7c5ef1fe2394c85390211ec2070438645efa0aa1a0c342941329463b9c4d385ef132d1a1682a94a71e4e4e2c9a58ff28d072dfca5394a31391145658685148c3b43f44c0845308ae0b8c5354515a0d6089c84541678a4a0b3c17c87eb025a15fc2ea856f1846135c91486850f3e053c30e80f30d0602b428a848502ce18c492c86dd022d267691892268f3f48a409391c72475069e0a182cf0fd614942bf92c3034e4354611882109e60a6463482250f99069e0a182cf0fd614942bf81a702921754611851582022c3460941a789e6050c16787eb034e08ec186931b05323e6417b4505a3fa1a849588a85153a0a5453c42d796e22cec5dc8aa5066e145495841a78a4a069a106c023003e483c91d8093077e049a0f3d3cf1dce2ee20d3c04518b5050e16b8143034e11e42bf85250b7a0b2c86a81eb00ee019c4ce819719d245ec001879f267d050e0d3847905ae149406a842d028615d426b4143808a15fc0a181a708f20b5c2168571041a14120a1c1a705ae050c4ce81e70af24e624cec4790a4a15fc91684d683cf069c23c82d700ce01144ce819703ce04f4216840922f6023c907499d808a069c16b819b003e05c40f384790fd604f4907842d085e05640ab856b133a04120f3c1a7185a050e0d3847905ae13cc2928143028e0b44216842f0ad615d42bc84070812079c26b473da79e2e442408bb883cf01141b3947703ce52bc39e4181848e060239ec045033605c496187eb133a0a3c8d2873d280e4f3c11b8b4f21ca39341b990e68e7b43fc10e90e283cf0114a5784430b521bb48fe8045033605c4961818506ce1fac4ce8105051e03bc04983bf03ce4ac49e841e7a6461cf40f3499d9ed60a824c0d43708ae3aaa4bec235126912d655f83371595069e0d385bd0a4a15fc16590d5161a069c2de85250afe0b2c86a84b519a611bc0a2814905961fac81b82a1020e093c13c82be896b069c16b81eb0b7a14942bf82cb21aa13cc25a84d70aee12c4259846f00ee1fac033897d255a009408f82c303fe4c444c08f8f1caa242a4c0c0cd1f3925f603b87eb12fa04340a490f292fb1fac03382a112fa030c06680250f0e3a1a4bec9cb020e014c01244b5834e0b5c0f585bd0a4a15fc16590d509e611bc25a49718b521bb48fe8260896b080416587eb12e212d40864971840a08043f5813d12e20b0c2d4824f054231a47358f8f221242fc0e1890a92e31bb48fe8201030a030c09e82c30486098247ece6b2212070c85f44b58542041c1278279057907ae2de85250afe0b2c86a8114834f25f40d3844324c1069e4be84b505ae13cc292857f1c9e135c2b784b1096643540ee8143028e069c0f543d3937a14b44dd41eb83d6277c4a98b87169e08dc0c5833720cd07aea0e90551c01069e1b385690aee127423b8485025a1e0c24a83e707e20fe429b85431a561c2400581a683a31ccc4ee41a7a0aa01bc0d394130dce1a440e88aeb07a62c1a0e8d05528261a0438785c10cfe074417e82230bb64bfc3998ba883a352c416c81d1291e4c520d3c1dd0fd6161496886ed0de6) (ReplayFast.packedGroup 6 0x3c2c8a183c72269047e012811f28650f260c0801908ee0b440a18525025a11bc58684d5057f078410c821b26223634140ce6b210a521c0e090be803311dc0c082d1028625b400c80d3030a0a0496886ed23fa0afc958870a857f069c23b801902860604168896d01a60614140852525a21bb43508197054211bc0ae8c1b0fc6512406184170ab225c2140d4150a0905760ef821681a7149410c84d70966077a00cc96d08ee050c29290550032505406984b109ae0614237873326c245e46ed807d0a0e057423e896a82bb3c4c1e4915e81a7069c00c92bd054225b40c081430a4a25dc4cc401983020b440d382a1049e26744b68477028614942bf84b501a6006425884d708de2c34912807d02ba1bb452d86a107fa15ac1938281042e0afc06184170fc50afe23b92250dda1a8499c931100fa0afc342814b049e11dc15c829701ee299c17d892d2032070c7154a678da639d486291c122a51a163f1847f09020cdc58e42bfa22a3c0c1e3911e8503150c29c83e52581034e25a85850302069c150824f12da11dc2e281430a4a15fc069846f0502133c2bd840b2352047c0a54281849e0b44140827b057e050408f810700a22662069c24f05a2086410d84d701a64c44118856900a63f8444e44b58302069c150896d08ee0b440a185250afe2aec3c790fb12ee266425884d700fa296c1fe8685270212d252dc5c5049e15ec197827b06d20f8c1ed93c705792666168824f133a4c640694977823e03340a540d385a2093c4ce821909ae075c98885750ad2034c012811f019a0b92069c24f01a6013c07b948102951416282901c92db25dc0c082d1028614944b6802309aa1caa4b6c97703020b440a1896c92ef471c0d381810a4a15fc2d389768e671ccc90645a78542093c23b85c505a2004c190827b057e05042d3921300ca08f4a554977869a0ef4008800b0332133438ac40b0e2925b6292834d00220664395c1df04311c560c081430a4a0b4410d823d0432069c150824f133a17142bf857b0a8614e43958e5a8d0b1bb4350841504af2b2c23f8ac8830313cc0c0421585b241e495841f583a607d20c0c257042a0604221849484af045410a8257133225dca0c8bdd0d0a193e2c391fe84af04540d3821508860604327941104ad193e08a81a7042a193c12b8349068608540a1871501aa052a38ac44300d24cf438a801f01a11c56221813f241e021c0ab8065020d193e08a81a7042a06040a193c904af095c55d421589e608521e9c461092908560d3857f0a4a0f4c5138215283a25d47008b0b13be254c55c8237046a062c6c494b2842b069c1e9857f0a4a289c3279413042a1c523f2c1d329661f942874215842a16d45838b0314d22bac0e9852d076e46aa327c1a707a615fc2928a2702864e9c87d86ed19de193c4b693db12e5193e9ed8982834b20fc0d2864e8ecb091c3b2496da5be091c4b68764944f16f416590d493bb0d6c5d849818a461fa24bdc1e305f90f4e1e9811512ea50744bd89df12a6311455c497b822a50744ba8e0092ef254c55c818b0a461f9e2dd87e68d0b1a1455349758b7216ec54e43d389e604542da81a707a61c544bb9413042b16d410a85b5156a23a454d818b076e25d21e9c115034e4e9c1e9897a842b085416c943f048e26022f7c1e319ed0f4e2f782d90da60f4c23f851492ef29a44c289770e424ac24ecc5230dc1275e0e68cf6933b01a403591ba92eb25d428e86fd0dc21adc8ea93bb25622ac24bac94f156a0b6452d471592ea261445f89d713b60b642c684a50a5a176c38787110e2a47f4361867f25624e5426f498191d2253c16c931292ef062c47d41f78a4a07da4b6c10f0186052a3add0db0eb6418a410d1230bb244da3cfc79f21c23c0c0f4907a8f3f1e7c0f181ed1ded1e7e77481e520d51d9616c82ac8bdf17bc4b646d9907e049c4ce86e28d0b4d8c958461d8106090216bc5d5259a0542106c0872491060623c820d034e11dc27989770eca060412bc257283e0b6481d861d16fd06060c082d928ae504c541948f1fde2a6a12dc2350395083623b811483a3022412041a7828614942bf82cf034e11dc86a815102aa07449158c54834f0b3c0a185250afe069c23c85d5041a149423c81d0834b48cc0d281e5104107462bf82cf0baa15bc3e8879f03a2135a106c23b24a50746167815102aa083436c41a7834e050c12d81d1059e149411d8217032e077a0e8cb0d03a107ae0ac920e83a3096c0d38185059e13cc0e8830b05a607aa0e8c29903a21a142af41d183a22dfc81d82d68d07007c6e6425b834e0b3c0a18525022a08ec98d8217061a195c15c814b0186040458682e7034e061412d855f09e650d42d186ed0d4225c42ac8417048a289212dc143059e149411d821705ce0b4c0e681a7030a260427984d504b61a0c29b90fc84b72f7c523824504b51a0e341847f17962f1c51e852d035a43624ddcb91076e2eb24c0c58521f61bb437586a12302176c27989710ab2091420b8a1f0a5a28824b5cb33066e2da23cfc4e502a20554034820d016248ac0258127063e0092386d38b20751c2e30e8a7108aa29fa30ec453296d18561de84b1063e135a0d3c52502860b3c0a284f3034e0c2c169811503d6505412bc70d0c3a51cc23f870b16cd07ae30a818183022dfc7038bdf154a095c4e44181a0aa))) (q (ReplayFast.packedGroup 6 0x1aac7184d4580ce01ac6a24f21830a0842284c5091e413b1e7638fcd02663cca7bfc15f1efd3b260358069049e0b0a760c1331d9138167608e04a03f0234299501d8262058a806d34704c13ebe0c78faf25a10966011802104b13fce2938ca89fe31464a374eef8b124ec43af43498a520d247774249813218fa062c249018a097a7f7c3771a4d3f9e1bb8dce9fcb32dc6d38cb48eeb4b2c3ba4fe1a4fa155c2634cab9976150c6554fd79a5a150c68b41b382da07040d94fd38afa16045864f6b96f2063c48d4f2d8b1647fc9e94f13a3da4bac4e14bf7831e20221ebcf6b01920f5c3ff8f2d1e261d9e0c78f9287af030c7b584130b9615fc2e6857d02aa01bc3b3845312522e8c0c7851f07ae46c42468bf68ecf030c2e584431ed6104c2bf857d0ece3e647e98f6b0826063c28f93b3124d3e6692a89208ecf17342e5815500de3e6422185cb0afe15f43b38fd3974611549638b208ecf110c2e5849b07ce0f5e28f83d70ece132a7ccc57f0afa2e545cd8f938a3e0a927c7c55704b93dae2bf857d0b022d6c5aa8f6b054a14645ac4f7d826a18227b5c57f0b02243c0c78b549ed315fc01f81a102e606742e685c90fd6306c10b4a8b8afe16045b5818f122519063208a8a9ddb14847764f6186fe0e046e14f5b845a087c6c74f4f888637d42448d069e9b0e3c6134f43893e3f42789c57f1e253cd628c93b29e63172c24a4f2d8afa16045ad80c911012dc644a80c916e13b3e2bf857d0b022cd47678b128e0f01043834f238afe16043834f13819221ea785c0c910053c0e1a58c2687eb172c1fa849a9def1654a344ec5a5e23b1203ac0750435128e2c082d109453bb60c882a49dd347948fd4ee783ae0b0a771ce3906f24252656c01119593b460c782a48f9706b43e54ecd8046007400b8011059650e26ddc1711b753afe230842e8197029c0654ebb88ee049275ac5cf0ba6085a55dc4791575068e01d81a29d57011438448ad92de063c4564e538096109a6ebc2e304960aaa6e6ce531b9a375a72dc5cd0b96053a729c1351bad2c1609a812f1d6929962b5948494032c1453282e314011f662ca81ad0fb1393e1ed83689c9b3934099812f1da1393675f81351fad38167028ea09be337c474a4e3d99d638de00980649c633a9c79881311e85386679581311e79381679f81311e5937c679181311e69375e766812f1d7537360998fd29b3f063c0c5895e9b13142c3d54d4b805a017268ac0ad01c133a60bb8dba82a30b3c0a84c5b82f22a5a62ac17f03b931162a1830e985b10d422c4c1387164aca014c02900b9302e2c585891411301e23a83d297eb11d486f4be7801e2f9a156c24b05592f9e010834e97b7008c01093fe9723484c24d4b3ba85e40fa581c82d100606b44484b0182f206da565cbd116ea114c5f34ac987be0c940ea4abf86c2487426b432b970a11845f0414d8a4e0532152c32b0a920a92195c32b0b49117623a83f308b92aee8bd8426956b0a641874ab1859a31523e8c5270fa1179e2388fe88303147c5f54039862e00e42f340a9805602a4097811703020172557c43519992a2e18c835c935312240b144e38c7e004c1df427189c626a4138468b8d421a2a53ed0bf04d244aa536d2b91fbe49a2533c5890f09296e661802b181526a621c85e89333014c028810a92ef030c9b2497580061e724b8c479214925b6064830292d711e406a8d4a925b091c15647cb849609b23e0c7490f96120423f87c08fc710d482f40b5a3b202d48e647df80aa014c3edc5770ad20a4a3dec5bb048e17a23d1ce3f09b639923a4c7490f7a1f7c00185010f451f6612582d504d91da628c86c10daa49ac3ed87688f7b000c3d184ff0f7a1f623edc185039a084a3dec7bd0fb6127c2c3851f18a51ef600184fb0f451e266f884d68227044c3de84450fbd143628c850c8ed31464a38475f8a321e2238ac5b512e919b62cd829d0cd91c2e1be802f00b9180e30183772366038400380011b3d1a1651381148c5f18bc0f8c5bf03e24c347a6462f8d021b8433c91d50ed20c022d3c6ed0d4212ba2afc0c92571141e8e989a90ba21512282c04b06990f2637b93de857f11843af4281a1f22c5c22b8b6e847301d411c41e784f615ea0d3c0eb0525068e04b9280830349642fb415d859e36aa0a1c3d907f5034e204920e8033050c0c082d1003211e49e4401989e6060416881430a4a034c10b821b02e6057429280190afe289c39e855e81a7060416881430a4a15fc0d181a701a60afc3428c1b03020b4429283c881a714942bf90f301a5069e23b80190abe068c2a1846f03cd068e26a818105a2050c292857f034643cc28241a3834614940c0814305a213340fb872a834706040d1852502860b4410c81d708ee4c448e38019255a07840d3812d0afe13346c6846f161a0a042d38714879315fc2378b0d0c5d00660c082d1028614942bf80190792141c342d0d51b56054416b80cd03d6024c33bd285024d141e0a1818105a200641e48505032e14942bf846f161a057410b8c1b0c5d057697a815c8a0b034c292821900d615fc26681f70cee17521e4c01903020afe29293428033060416881e102861494096847700320f242378b0d1e160afc0cb815d183639ac32484d50a863e3a15fc525057e034a25ac4b303ed0f2600c847702860f240d1846f161a) (q (ReplayFast.packedGroup 6 0x1be66318649026a341a312c57f0afa16041b685430a72140c3128ddf045a3544276863b9b960dcc83646258afa15fc1b685030a720ddc312837706fa0db42bf858107860d2c6df8c1f1b7918966338c5f09da08b4627462387c20efa183c3071b85187e2a18c62897b121c6bd41b380860362074c54301d206cc1b684bd040a34946968f231fdd12f61b690631b860ddc82241b381d2150c2bf8581047606cc6968dc3234a07ec026906b06a506ce07480b70b0207840d984bd0c3e33fc62e8649025a04d43dd8c8c8c3f07ec835857f0b02177e0268352897b16046768d25189a1924096813518ee0c5e02580d8836703a42bf8581040a349402381b3063e0d4a0d9c0e9040a34940238ced016e15fc2c08d2903660174000802b18ee036409e812d19920d2c18b862524ad0c5e33a8727074a34ba0d9c57f0b0217fc33a87271a5e0e941a540e98a8608ec01780e903660814696837d00ba17fc10283171a5906ce11d854301d200bc0d98c6306fa017419ac5ff062f19d465941b3816e07840d9837d06e6372c8de8307878e37520d9c1b3079a34b20d9c5810c9204b409a87bb079a3252074cced1a0e46941e68c4881c731ac6d78c40819b15fc2e6823d0a4e4b049628067265902de2bf857d047608c464580cd016e02bc05880e90542040413280e31a5e327c66482df236617ec7eb857f0b020e043b0904281c715fc2c08761019a08ec2be80e90542099405b80b1015e0c5c0718cdd196a0b7c8d985fb0a863d846a540e3847615f407482a104ca02dc08080b1015e033405285cb062e0dfc6a585f50bfe490433a81b3258e2a2c0718c9b04621c9c65541b3860e06ca18bc23b0afa03a41508265016e040405880af019a339c86c8cbf0df2352a183c5cb06fe150c24d818f1d9d06ce01681b30a86172c2c0849b1ec2187c47f8453120906ce67386fb197d03a605b80af195e02c466a857f1916346c066801f060e365c07481b30bea05b49208d3d05be09940db43078afe16043b041b3819a02dc057857f1916346c657802d014a03a42fa92410bba4bf418b8d99237a3672074c70b0a863682060d1b30c46364205bc5430afa436c2e58581092e11bc00f80b70aca158c07480c102b2157411d857d019a016408282a1052e13ec0dc40b7a1b6177c066857f1916007c2be8581036603ac07d80b7036e33e472d8cd51a362fec6428d3d025e070440287fd0ffe20243fb83ff0b2e376c25e918c836702942bf8c8b019a436c00a801b2582437c010800f036634b463b8c9f00560cd41b6839900ba0c1c69343358afe15f42c083511a4a0df431d870a836715942b180c1047602942bf80cd21b6005400d92c10042003c00f858121c20cd41a881b28c7717fc33a8c5108dd06ce2bf857d0a72140c31d81b30bea352c63e870b06ee351c2768dbc836715f42bf850309b249040d98cc107be13b46a683c11a8d33062b0855d1142099406f461f8afe15f45a1818f121506ce30f92411ac606cc116822504ca36e494e8d748c7713646608fe509da08b46514335819a00b40528021001e007c2bf858103c20db41cc805d0bea17dc92083530a7213ec0dc8335198232dc65184db1fc90cd619a92fd1a910cd631d802d038205b40ca92fd1b7a0cd42f050e1819a029486d801500364b0486f8021001e32ec87085f52482438c1cc92fd1b95438e2bf857d0b020d446e185390a06377c26c8da71b9613b41168d50a1c30334010800f0afe15f42c08d4b18fa0db46a883510a0613b46e183731b95437e2be858107de0fc423750db8bbe03342bf8c8b014a08ec697802d1bde09940758cbf01be46cc2fd805d21b30334010800f0afe16041b683510a8637141be8ddc9bdf15f46f745df8886033402c8015003608f411d85df218a02540748106a18b15f42c083ef07e22c322efc4430b96126c02c85dea14f346c6428f9d95160f5a2efc4430afe322c2be90a715163e7468d40cd801e007c11e80cd00ca150c29c85df09f60ec40dc90a50afe322c2e580fd01ee17ac7b590b59bc608b46aa4f6ba14e2a2c64f84351a4d2a2e2bf857d1ed62a2c2248bd5031e24fa7b5c57f0afa1604222844d1ed5429e2bf83d718ee32546398f99891a3e62852cda9045a34f26e7ccb71b9e323c84dc43307ad42561f181d4819b0334613c54318610336007857f004215f42c080cd06da0d442818539184e30e41b78c2b09da422e1168c14819b08f4066908aa12715f41508c20819b0334010800f0afe16041a9863f184e0f345ff508b847608f46018c0d07ce172c24b8cb309161a6434d92650c6a02940078163025e422c66a8c21016e0194657810925fa0e6c6cc508b8afe322c2be82a104ca03ac6618c9f01922a2a681c3c3026a340a83cd311243a0862836c34b1b8541ae01180131bcd419e1a58c5c9e47011c79150638afe16041a5504598ba36f48de83c31b7d410e6a5870b1a4940fe003835ca0730b0c0ac82bca06f0b6416e89e8817b02f4091502d85ba5272813ca25150a0b5456a4a91952228cc16a8ae0a043271447a4fcd8b1e410a799c29d05193bd604e8eb7808201923e2c01100460d42256c51b09591ede23b85ea8f671ecc22484530f891ece3d9844d0f6d38c61ff8449082d1e2e06491de80d3074c036806700d601a40388ef51d6e0edc088878a8d57) (ReplayFast.packedGroup 6 0x3a5462f8ea118b606e262fc09d1bca0284752843b0c05316e011808903a931462a18e98989f0e7427692a306c9312602c810d04fa09e474a822b1d39310607d8e9a984f087c1128e9925d23a5a612c5391d51306634a8cb29813087410f82231d2e3a5462d8ea88bf317e4044839d004646e25fdcccd24263a7a559c27d1d352ab6a00806494cb09042bc81fb00fa39f474a8e930aea15ac9aa809307c20f7c7548ea109e2136c1798e9d0bb21b944a68a65052e070407b8de494c72c04530c2771d3528060818e9a93db4c4474b48ff81ee3a6a3fed1a112591bc61c786f08ec350fc946931e8e771cec73d837722c11cee1b783731d111c9e6e6873a8dcb280455982d514a11a5e5278aff05aa2ab2329c65313fe0b8c531465385ba0b644f5461f94020b7416c89ec8c2727f41718a608c0f34b469283cd18990d4e1649038860f2b4c064885483ef4b547bd417d82fa3e1c1e38ea482fb0f341e08ea281d303a4830822120c903a610e822720e102de011817d03ee0d4a031c0e900c6303405b8063060e040c07b8c731a16426c64d430780c633e2066cd2f193e349c3938c76816f018c07e8cf880c703a405b857d0b0208f411d806304ca0a8484980cd007a019406c80ff06da04b46f785431b42038e2468ce11ae218da066c543047615f40318265054232140f080cd18ae03a48498da11b5e181c31a8135006215f415085811a2233842428def08de0e9c18340cd847615f403182650542321407490930b9608f410287eb0076346c2f58f9d1aba37ba031c0e90476078407180cd0c3e424c6028063020a300c13b8db5184a2ffc0ff82271831018e06680e90c3e30142a18c31016e194c07185270b9a41e42a1806309f6184a329c581036604f40968c0905be4994319848b02c5187e03185430762184e2e5857d0b02183624b846e819b018c07480f90625018e2a185cb0936183406680e30c2603c46d28fd300c605bc85346138c1a03340718109007a187c2e6823d0a4e1b9483c40cd819a042a306c0e301d2172c2bf857d04760a8413e860d186a041c6dd8c110a86126c6188a8b1f31183607e857d0476038c150827704fa078430686131b6e07fc1138d728c1b03f411d857d054209f42a185cb0afa160424d8b0d00c605bc1ce8f6a82df15fc32940e381d207840718c1502de355469e80fd01ee31ec65183d71b6a10d46278d49073a1faa0b7c1031a79038e07480e302de0334189c0fb18410336029823b01d2424c07680cd0afa16040f08c351e622c34862836d186212341f58c210d2e03cc93d8c031b5e3e745ff8205182105be07180f101ee321407180f91e6203dc6d28f9d1a3607ec1128d5e81c707840b7876101c60c4c0818caf1b6a03fc0818c848627040c62b40e38ec20c4c0b780b7047607843fe854311fe18340718c5f196e36d464740e38c4a1a6434b926524f6038c482c43501c923fe2c080fd007a03640968c57195e36646d0848d236e34423fec55d0aca37bc30980fd05251d86189816f01d215742b2823b03c2424c6028c2b17fe0a4c6da8c03020230d421a80e50c3619d46138625891a0dd41f5431382de03a42e5857d0b0207841898625180a2ffc6da8c03020230d42a1849b18620f347a68b0c8c4b05bc18980fd0206150c0f086130b9617340aa857d0b02126c306848d0c4a3104635813507ae21b422488948c4b172c24d8625187a36341e68c8c8c4b08f40f08f9d1b6a31341ce89868c27319465f8db5192d18366318c951b6a32ea189c0e90aba159411e823b03c20a4c8498c57195e36d4642803d00ca0e5c1c88da1060f0f346cb416f83fe14e418940e98afa08ec18381ff0c4a0a8407482770a7205bc189c225045a35d20b7cd350452355a074c7610c4a183407d80e9044e32c2074c7610c4a183408087fd01d21d840b785650aba08ec2be86250542183407d829700aa09941838067005a02dc2bf80a71986184c8d985e10bf60c4c02e836d0a06150c0da84ed004a011c47f82271b6523fe38583771b791d862b2855d047615f431282a10c1a03ec14b810104ca0c1c0ff80e9005a15fc6538c7f198646cc2fd805d06da140c2a184ed1ade0ddc6b3460d847615f431282a104ca0c1c0ff8059016e16043b088ff020e06cc096813d120a333c6538d7319e6183424685431add2416482822719f5241618380590afa08ec31281ff05421d8447f81070b0202dc0d9813d025a09941138cb119b236dc306848d0a8636ca47fc0f318fe1ff61138c888ec308ec2be862505420c1c0ff80e900b2172c06181072926014c13e80cd0ec23e74862849a8ec335cc1128d548df33f9c6ee4625860e187e0ff8d5f0a7208a46d4430781d200b411d8625060e0f9c02e85f52482187c62b857d05421be41328c3d0ec203ec6618c408ec31be461e85cb18ca0f5c24d8a8a8df315f415082650b9604040798c651882126c3fe461f860e0f341e1861f047618940f08649025a0c1c074802d00ba0f342fa924107ce02dc2e5857d0b020a8413286f90ec2036408080f30096126c6e28cb50ffb2a2c0724761860e0f0c1e68c8d0a26324237cc1351a06144c67f461f9b2e144c6ce43078c4a02dc2c081e10df21d8406c80130096187c2a183bd060d1d8609686490c3d1be637c854319291be631281e10a861be2393c43507ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106a051c0dd0146078408a40a383fa028c06f8483136d037e0fe80a30906028c2b5817901ba089c87d86f70cfe1bac33080df048a11e42ae87d115c6473410f869e81bb05e406f80a30b0615ac06e8a89022e089c75c90fa822f1034096897105c6092c2218f3b0f0a00d40538c9c81bb05e406e856b12e2110c2cc896b27320cc455180191dde2a7a06ec179081a037c051812d0ad6092c1718971088643ec79d86ed01ba120c8fe8cef14ce24b49588117006a4842113c44312e108968d6900882f3028c96886ed0d4207f40bc8483176613dc5af84af165507f60bc84f3172905e62c1878d014616d4a0d40e783a6375a070c2dd287d037e2ce80df1482028c96886ed0d4228a40708a1b01cb11249af40e18ad625ac2ce80df1482160c50593931489037e2cc84f70031028e2b58b9d014616745248583177616e420180df0dda1bac8fe86a1048a17a42798bd727a612fc0398b730ad64e645dd8b9d01be15ac05186ed0d4247f4198807316e616640708bd7068a0062070c59d14924f4c0c7894081bf2e742ce8a490ad645f4051c443089225c45b9405b859e0c3200ac1590295001e384801326dd0006000826501ca0d7c74a4001844e00040038e99002a028a003c0e51d2a037c7468001000e316c74b400783fa3a740728e9501c2037c74682271bca001c02d817901ce3a3c37d8027005a3a4c0fd819a83fb08bc1628ea881cf0ae490740e181c23a54072c21f045a0a9a070c0010106089c6f2805b01c23a7463d8ea501ca329a070ca6101be3a3400082271bca06f49108e93038a3a6405084ed1d4a3a84644860281bf31041138de5000e016c62480ee800b0db460f40018002001410f8e94802b14dc00a400580020014274801584463aa2002c00101c206e2000ce990002314475280151d2a13b400240159d32000402b805b01be4b141f1801481bf089474b40018a86000402d80df1d2e01ac07340df83fa3a8c75082271bca3a941bb800100b6089474a87d301be4a5427d8d891d5107f6000805b00da039e94a8e950a7200561168ea880033a840738c3f187a07f42e785d3000209fc29c85431d523a941168e9506c241e413e84eb09f613cc1588ea304523a5c53280150af50ac61138de518c249cc34c83c11d3e0d2c2108c731d4d09fe11d800084fb2c049108218800314e475482271bca150c75281d1045a3a5474d83051d3a000465341fd987e30f40fe81d10a7e09f20fec53f187e30f429c8ea90baa07f4655427d9afe3a6a02fc37700bd039e65185391d52039c74a84db1d42136413e924f1d460f0490b8e9e84fb0e541c783931d3d039e26c93111d2e14e40734275813e0e5a113c22718123a62113ce9b04ea363474f82271d4a3a441ce839a84eb363474f88ff1d1a040c7538433044e3a94753837b1d22123424c8b1e844f30246284119813e38f2070c179043a3a5a002c00501c1039674d800184ca09f413b827f04ea3a340008e9c81bf13a43e940a5863a1bc200ac2751d35001e003801f036e001c00a8ea9045e039200ac007003e2a5a003c0150036007c02d8e95043e089474c8e97000e4b040ec40079d2a089474b801f03be08b475483e11d460f8c7508319002a001c75282251d2e087c74c822b1d3a0294010800f00360a8ca1682b905623a3c08c862107823a7c3948e9302da17940168d8d1bc9001e1168ea900b60f74613400580462b241b38ea3071e4b52000c001000a17d4925924101be001c1178ea9150e3a843fc822709b227b2002cc3f187a1c2c74f832100ba0db41bb8ea109da0d9a000c005000200b406f8e930c36487434484d90ff23a842778c9087373a841b683b11d4e31ac659439389b22b240be42678736307a02dc05b1d2a0e4c1338ea88727016c1168e94854f309474c417f86de34ca0bdc17f03bd056e1c98e4e80b7016c0ad8e9d194e2acc02d40e594c23a72070c4ed0371016e02d8a0102f5016e7468de501ca0a9c7548a9702e23a4c016805b0bea49040708e9d058b088462f40e182b231fc95780e0854f3794153802d191e3a4a153c0e519621bec747822f02b23a720bdc17b187e30f4084827504fe0a9c2028c4e854f3a9c746817b04ca3a440728ea1086a241430d868909122fec24c892082f7039458081b702f6021c00885f91d420a9c74680651d36040c75384351d22122449083f309310a9e74b815b02ae03e474e8e8f058a3a9c153843111bd03960728e8d11fe298a072c35f01ca298a1afc1bd09d22c0474b80e784523aa2072caaf09b213a42768ea91d42021c6c38e9f04ca039c75283af01c9039e18a836f045e0d7c74e868702b246cc95780e6955f021c0dc81bd0022008c13280650762361c6278ea71d3e3a8448291b5155d298e53181bd1d3609dc6504a6389d23aa4117822914c63a7265bc393183d32c61328b01195708a474b4ca79602089c74b4ca38a863a92650cde51d3a323c74981c51d3214e4648c22f1d51323e6f281711942487475084d91b4e4aa474f4c8988763a3263fc4e900464254a074c5b84523aa410e8e9909d2316a63ec15b01dd298e5318e9698f708841178e991d5202841ee929498e718947484c6b8d3249cc633c4311999099e10f8c5e81cb027c90980651d3e004418a81b90876136413380e4872f0e5c71b919898bf14e474c4c5b844a) (ReplayFast.packedGroup 6 0x5e2938003255a13943d3850327be1bb48fe826325621df4164801925122fec3e0400b811e000c02b829d255a1cfc5e28eed0f4a021412080170016066c02a8741046a414427981ab0f4d015e41c800319ba1eb43b680030016005c3ce8ed9011e16bc001874100ae015402984fd09f21e943d3818f035a41643f18f9a9c7b16e43704e23893e0a9a70fd2391a29384e23483f31c25323e28f8c8e9c2713fc7ba48399072023a66eccdd011d37fe28f8f429bdf11a44cc408f811e266423487c094fb29f47de408fa3ee030c04792ad00a601446f78e870216110c3c34def8e7e1f7c3a491f70006015c02980d50e461e740af8f95087640c23efc05300a2118408547b188c249423cdc79b08aa113c3d8479b8f3a11243cd408f80aa014c047873b0fbe49e4971408f8e7e023c28082f51bde13e46ff82dd257937fe00180550f4e49b43a04def8a024e7a6cec5990b6135be16e926c8f33420482984db210d1e5e1f985448e7f1cfc3cc47938b6e4e3a3c8c1c51c951e3e6ce8fc28e7f1e5c37686c10f1e1f041f984690f1e015c02883b309fe13ec198873f0f2235bc3c947978f1e140496887968edf16242c5876e9bd3161c2c588d29bcb41bc2d7907a9bbf4db412f85530ab23ff26eac479085d3736926850c9b7700f403245099b7614226dfcdbf026604c47a04dbf800204bc76a4dbd910a21e424188969b773b1c09a812f1d6536e62e683109b6b078c76e4db3a41203241304dad807e48740b88d229b530b2415e4d9d887610cc8a94d91819e10aa6c4c477056135fe22484531241214601f81a090931eec18b84d6908f166c14e8f11108e13e442848478b360a74425872d109216c423688470b260d6c27e87fb109e35fc19d849f0d4a1b1434686cb098e0e140e084e08e5b0a742cd872c9aff212423688471e2a212a6bdc045034135ce05f857a9ae30fe42a248238b6a16ec55c42b781923e0a05ec159056e02f21ddc3bb104621126b7c49f031e131a6b3c47f08fa2ca26b1c2c70579079ea5081e6999333240a54d5f8b9e126a0e5d2f103952fae21884331f7d1a2ea4189d10a3a2faa1c1c44723961a2c1c14d5d85a2299e4458881090622a2172c25305c91f6653382fe855b0ab47ea87d89a9b041c032809d013e448269ac06f1e4134a68168a789a330b643354d078a3621c2681c06f026d33fe0e186f099f71154486466b85fe19ac9684cf38a3e298a673c0210026036242bc8570c6533762d082a099ab21140648a84988f013426a8c468777208c1dd4857a4ca3452411ccd51046215a66cd1c7062d208e1718822855b0b541564cd585b20b5441b4ccf8aee2aba61bc33b01b917b62f687649083239428c88e68d2f21040648a808ca704bc61b42619fbe09822b6c6530d2d0f3e1d78544878b0f141e583cf1e3105ee2b685650ae615e40bd40b9817231f206bca3d17962f047f88934819f033c06b8024999b147ca134621805e18820fac51d03e908e616782388d9f16d43674c4f88ea313a64ec56119392ab604e8aac834b494c0d2414d847605321fac46907e91cce2d08732828b149c0a24cc982ae48ba661c09b1b811bfe29386fe823f0b2c08f472b8a4e1caa660c51f287532c62c493fc87a711dc1e94cab8a324f9236cc5bd0db11cce2c28732828b0b340a244b78a324652128c251096d2c7658e8b3309022caa653c19d034205cc75a438b8716335a651c04923dd30be023831f069d1cee2b58c2e81bf037c39d837906ea0dc473c40df81be328c1bf837b1d01328e8ab83811ced037e06f915899434c7489d4c9d8ad215dc2b784ee99230c7492d4c8f867e114c7744c7f867e31fa47fc8ff04353226198917298ff3e5c2d4468f8d1e45ca63dc527094531ce332826c98d7165c1ad849f035a13823e5c5950f9531861698ab098bf0a7c98d4c5b8a4e08ec47f81448ef7127c3bd4c51859e4b22627c45f0851312605d8d19085131062308970987f11dc24d4c3d818651ea14ac4550529309e2bf907c984b145c5134c09893e147c8d7877a97f7160492e4bb58d9a1b043bd40df81be459a08bc2cd022d2d7e038918903f12b26291868084b309642024ac7848e0982559c65f1c252abe1ac8292952f127c70a4a67a3d609b2532c6450391298e0c789ec94c316ec125864294371b0c77b4a01a15a0dc485549f98d4237a432149ed8dce1704362865f1f1e1312482c44d209d034e23c815502960b2c06948ff833a068429392da8ff30a6417b47ef87fe16248c147d380064ab437487ae8f1b091c6d647858a3237fa3b5c4e903791ca603781e50eb51bee20291b88de34c3c3788337120d1bc619f930e8d3f0b541718ac68ce30e5466b462186fe26a4949805c8bf31b842a784c28bcb0cfca3342ab8a1e19c415544f78a3e146c5f644eb8162049225fc4bf09d6119c5d844ef880a0d9a275c4bf08ea13ac233847d179d13ae2338be2897f12fc5e684750fdd12fe82a851b088638021f0d45d13f10e6e291851f13710e5e29189be854f063c153826287270e4c1cb8e230382403a1cbc1c5037e38821c9d0051c3e070c800435f8a4e1daa162c54f231d0ac6168814e854f1d1c263427f831e24da13ec475093509965c684811769089e163830a83fb174c18541798ad615e4148411784760c2206fc73b06fa3a0a06ec0c91f16)) (q (ReplayFast.packedGroup 6 0x2f3240bc51f102e13da7dcc4490e893ed62408b089f634634198849d09ad3ea60c28f2c9f4b14747004f9b894a14b477b4f998f6e0062286c3b70a193e5e8a28543221101d66a2877d00ea02526eccb7b08922e92286c50d045237623c4c5d30ba21e227cac5a117213e3e27f8b0c9ed721a4437835b10b130563f58d8d04352e461508b9084ab0354164899d04aa033a1eac3b707a92e4623a8461172210ba4e7c5b71829095612a81d723760d4c27549738b164f72473d3530dd9023e9e9808f1ed640244b9408f917a023c4734945928a40244e74f8b8a3e2dda7c3cb7712323dd60c793d29ed7162c9e9889d037e510a7b0c4ff00313d460e190fe9e9b16dc7004f47891e271a777ceef113530a629183370e91305628e86808b87075c0c1450f8a5a143a090c367064e109a00dc01b0241152e2de8c14858b114c2a542b58a8e0b1205bc171016d002e0ac800a82f70ad40bd40b9850a02e210cc5c70b8630a410c45c58b8e171401d803d02a93c862db8fb88bcb147c2f240c1815a030237fc2cd0dfd0b162df82c48e5308c439440b7802202da78cd23318a91ed6a1887b492e70b544b9486d90da114c9ce4f0b866e12bc0398b8a9e0f2d642418b649ddf1d144384ee98a4e2fea072ce0101ca51322d3c5a7089e11545ae4ed98dc24bdc35e85490b12162c2618a2a9d83035423c82b09c63042c7188c7c9d23209c22488289bf716d46fd4e31821a02bc08547518ea238c45c9460b88a6182a6f8ce9108a64faa372c51b17a504861648021001e1e6c09080948c3f187c3724b059be22c147608fce9dab4f0493f426584ca11fc7d44ecf8a36201a763d0ef1f613ae62da85b7114d3ad68dd84ad821e12b2741ce8304253aa60648fe2978b16043e849958a46146c4ca47398e722f12753c18b26511d2675187489d4b195433091cc9d47154420a4ea1941a115450e4e9f8b7616dc4b94e9d808a01240aa4e9b8a46146c4c14e9988ee47425c8cb91021937ee2db89509aff35fc6fd42bf8ede033c15f4a7f94fe105274bc3f907e2361274ac34527d13a4e28d8b649b670a6417580ed051929fe2ac840107fe36cc43b4a7b94f6113453f4e9196e611345ae486da69221b2747cb851d1b4e844534e8782be123a741cc75042d39ee23e8bdc9cb7120449243418a360edc9e240d186820342729c2cf279105e60bc83589c97024c2994e4780460772489cf0b12252ce69728b389c83227c03889d298b70b3462d41a580f6069213cc10704f20432551c51b1545384e1f783f7012937ee487844d122537be17680949af7084c6bd82169b23018c9214d3b9ca610a237dc3db0df52d7e12782e720ee4eb21f6c52316bd094e1f6849a844f0b9c11341a784a6069a694d2b1251a1bba66ec5b50be53336175809484c30ffc0648261082d2cd612291e0963f517c4c84b1b8a3e17022d3c5a71635296659a8481164127d658e847f09062c7a42dc85b10b11a7e66689f5199a1a7c52c4ccd9a520b548168a149947417414b4c9988061d0a60acc7b02291db628f876c978b148c4c84b198ede10a255dc47902a9267e4cf8abb07860f047824abba2620f34783499f9e1245041e39132933307ac02d498f866237524c5cbdb069d1e963d2829292f7263c226898a90b72194224885a92eb162497b4905813201fa358c18d193208d435840038006364241cc0031945033e00180ce83cf000c0f347df8006498a3e0c00315751ed600194388a0f000c283411f8006047a3d7c0031a75034600180d08f4f000c4cf47a5800652823cec00328591e6e00194328efb000c96047718006474a04ac00301290fb600183ec804b000c012476f800645ea3b6c51b16810ade2908191056d1d5e22293148e9f1f0c9f0807e8e931ed498a454b867e323c2a4854b0ee206ba3a2cccd23f51d0e0c7849f048a4fe47da474188a63d7a39cc5210a322652391c2cd0621169e2248b2889cb2c6419f8b42887b3854886935e822716dca31400b85724912001c00b00060a7c00187a70f81014e1b990c880071f040018053022626642218def0fbe1d143a187410b12169c2d1411380160a64a4f876f0e7225dc3d740e58a8e15448c14055a27a42fc26d914880a7000c3a74051859e0c42001c055255a014441c80550f36002c0018e870f3a413c37691fd00a626648fb911b018610f495c877d05ce097c122876c80a7413c37686a123fa000c00584e505321db49d090090e461d5c1678477184e03943d240519072015402980510e9225d4089846f120a3a1c37683ff0d42480420b497580aa25d241ccc070f811f8e0648ef28faf401c24590828fa706fc60a47af88d21f5a3d6cf511bf607047a347a9a0b642bc0e28e468ab70ffc2ad47a788d6266239fc6052501128e0e08fa4833714a4251408f85aa25ec8ba4085829e35ac0a540578a3e1312005c00b00ab1f0422e8e12802f0b44109400b80061d04005818f0f4a13cc02b808f053a4ab4001874100161cfc02a80510f4e161c00b8273010a22740e281bf1c8102160018057002e093c3be873f05b21eba00bc05700061d04005818f0f4a15fc0c587570a52061439f805500a6005c16982970ad21f0426b87af234e0b64879877c802f023c02b829d00061e9c3d787d30a5a1ea2005c08f00ae0a74001800b002e13cc3d293350f51) (q (ReplayFast.packedGroup 6 0x38ec434840310d5390e4d389b3088a27225bcd21916f138ee20083ff10ed37fe19f8dfe9c3301c44d949e3a1ee2dba4a2cd7f127e24a4222891a916b22dc45a847d11651f5608882ac83ef1f540fb894493bb27745a7432f86d20cba272c9e309c91c064d3807110e5017e7268e19000100b6016805e86430c843804df98a3e37e253dc49f09bd184e53d844908a62a2216ac2d5206e184a715cc931ae137e629189d29bef4134116901895ef46ec57b84ea99eb076457b4c7396960edc5984af7857a05648dd4aa7888e21ca3dfcaf7154e1efa57bd14b1cde0de48a74aa786fe0dc47384a91a9322ae2197c56b0ad20cba16acaa715ee0b5452445db834605521f0c3e1152116462c885db18e61c421f0c3e105c6517452e426584ca33d26e6c3391439278e19c833716f11f8681393f505b20b744f147c98f02376a3dfce7506e6454a3d9c7b30f7e1f8422287c89acf10042f2426584ca2f2423e8baa99eb09945ee473d8e7a3e8a650c52509ad3096887822b2165302e0388cf48a1314246f54bef8382435a40bc817129d21b65f7886d06e60df48a84befa29a39bc1bb914a979b1ebc0ef41319c0a37ac1b98e4d00022f340988f2a83ef0df41bb911082fb05f40fb8f78979b3cf41b98f3e972337dc0df8df896fb00841a84b2fa52e1f3258ec5250966135a284c50903822c12436ce7106de39ca3d5c86d0f551e863d08e3e95e7004c1b347aba27a4df473547a1a1720ddc85e47918f22397c71d81c320f51e46859879120bd1dfe71d909d06ee425a3acc04b06a11c9649d8e5b129901a63d5877f0eb21c9403487a094ab0dfc1bc912e94773b6c5d68b83088e2d2a4c1c0531305280e718830a93eb07ec8df4983930639224f7c9f5163a359c59e49c79b9a4d124c1ce4306de3912029c05306fa0ddc863405380a6433a4a2ce5706de396247ccba31782120c5f7478599421e1499b8e6890db21b473483751cc921b61bc9366902f0edc49a480783a63c823c5c58f1ec51e16874836f1cc51d965108919035a2df22aac6e70d8a0cec261855526290cb619b838282373f74715408f8f0a0cb428b808f0236280c3c5883314aa4b4437691fd19de1bdc33f865313de16f4403852312c60b245fd8a212742115427f8a108ca71d9432992b8900f023c08d880714991d263a48a2e891f115c24791cf22fd201e28f832d8236023c196942125ed1e2e08d808f0f0a295451783d31442112487d86ed0d4212bc3db8a108f0b046c0478a2f148a1d2623e8a3a8237046c2db851b08c917e62fc86ea88cb4bdc27994348237023c08d84650a3616dc3a48f4d25ee16242a68e910f16285a3a4c7b70a3616dc97b8e011d4216246058785142d119608d84610a3611d42db90130186119421745f9894a1ef2232c3311db10b164f189e9058a27aa08dc08f0a3616dc37092cb0b4a3804a1a84fb22e1023e9018f2d0236062c2c5824525ba023c232880701922462232c2450b164b740618f9508c9046e90182450b16046c96e80c3011e11942d0881b01922e444d2408fa406046c2c588170b4a1bb437586f723fa33bc330867f011e17e423283d30afe30943a44817a406046c4c1852320762c22232c4652406046c2c585a50dda47f437b867f0dd61984677808f1306402447c4465a406046c2fc858b0b4a4b2c12292dd01861bb48fe93d3030a045440b86f50d7621b42918517138e206c9d1815f134a11944ca84571e8d21b62c592030b4a1bb48fe811b0a5e51b480485b91265205e4c185231c7a2ba22fcc11b2406162c2d286ed23fa4b2c4a28eed137a511471e42db8b4a1bb496586c10bf1046e2c58af30b4a1bac33086ed23fa046c901824505b6205c436896d09e624645be93ab170921b6901811b05b6205c2c585a50dda1a8443884ff10c612bc43f48178b16169437691fd06061b04965881712da3e1a40bceef113621c4209851f0bf10b6e16d858b0b4a1bb48fe830301863e5216dcaf324063cb40c2858b0b4a1bb48fe83030dee19fc08d85a105b614a4436881712da2dbc8f48f91096a13cc16a8231054224640dd86971caa0b2427f88898fd6086a40bc8172406046c2c585a50dda21b42df82db0a523cb40c286a1112621c42298fb110fd21b616d85290b162bcc2d286ed23fa480c18180c31e5a061408d8465048a162c2d286eb0cc221b444484f3127a2f649d58be09113162c2d286f50d76057c972848f164a11f4597486d90fe224c23e8888902f0b6c08d920315e62f34297858b0b4a1bb48fe86f50d7621b44b68b6f09fe205a436c86d1f8621c25e6caf324063cb40c2858b0b4a1bb48fe830301860b6c294846502361bd435d92cb1c7a22242978bb7102f057c40b446588ca0d1426b85750855205e972848f02250b6e901811b15e6205c2c585a5259638f4444858b0b4a14bc37b867f28b20b6c8f44af395e6046c90188530b16168412292dd018603245c88ad095e7480c5798fb515b910662aa84188237162c2d286ed179a480c8fe93871b12043c08d86a105a216847e78f990a3e145c5fd87b71f161db414a8bbe9f9f2f341e987498b16169437692030d424b2c3db8edb1c7a2d943a4852f066e044a7d8c3ff1f6247227e1c58b0b4a1bb435092cf0e920cdc27f8112979b2f347dfc5a11ec12f36901858b0b4a4b2c40b8e3d2076) (ReplayFast.packedGroup 6 0x1a8438a8fed1021013e06281c903b201a448280390a4a12d426b81b90a8615dc2b484b11b66069c14983670246126407a80f9009d07260628cd9066207640348905047e3adc38a81c90e663de42d188a310d221142fc88a683b300e43ee81d928b62c72034c4f3007201a40eec2990e4501a603480390a4a031418881dd0b8e0a14187830d03f20a2a186c5c70afe32843c485750aee03d4557428b8afe108c20e8105099a3432142c0690072149406281dd0ad2328421181f9225a0c3a0eec039018a0a149189109043a43b20cac9951e99020607f85da80d3168400c803900d214a41668213053212d408b807f85ce077a034c5a10072031414284b503ba1494034846f0e6601fc2d1879f0dda1a8440880810f3e15fc65085750ade15dc2b48aaf1b3622d41878d6d0f2203c435540818b4200e40628285096a0774034846f01021e7c74f83310e6606542d14285858e0b9c18441f9a4263cf2098c2e7156101a62d08f990a4a07e401c84d709660a1403482cd0db901a62bf803903f2135c2bb85690ade15d40628aaf01d607e426b856f0ad215fc2ba80390aee0314557905d09660a142588ab506220d9c2e9807f1c5601a402780f5092901a603280f9001a3a5c24d404f809e009403487811c0e04c439b4285858e4dda0fcc5a11f321494a2d803903f20b34109937703bd07e666c8525007238ac75b923f0db20a648e3857f061e0414142828b099a0c820e4c58521f6065637686a11379061e2278b9c818b0a6401ccfbf018a13cc01c944b030e47745104187832a00e4062830d032a023c0c381450e3608ec01c84f3018a12d40dd903b09e62e045c281ad16d248fc1db87a8832b13cc0628039289616943758661011e061c28d8194830f00e40628f27030e13cca25830d03f221c44378f47102606b4252865b03164bbc36584ff039213841bc8858861b25cc48c41f989fe031401c81871e4e13cc06284b50376023c2d08a3b131240240c580710cb60dac587923f03f20edc11889b6830f023c0c384f3018a00e4a2585a30dd619843c981958eca3184a21418789e6031401c944b0b461bb48fe81872012273c48c4187a6a626920b2c51b142100e60b2844908aa00e427f8a0882cb00e4279808f02ca05340e693a1106620c4252851b0b0e168c37686d50a1e20da0b2c03909e6059427f878701920cdc412416582ca1bb42d1854d0b0e3aa44184165a3fa1a8490484150fee48dc406403989e6031425a81bb011e065401c858b0b4a1bb48fe824525ba03242d08ecf2012169c11d81450e3613fc42e848e807312142c58245032a169437586610dda47f49e986a125ba031c06485bf09e6031425a81bb011e0be47679009030e103c27f85a7059a08ec0a287eb247e0c341c9886905a6059420a94430c6a00e468045a78a36206a207c0c90b1613cc22a840f082613fc4fc886110c5123e237879084df40ec2d3419589e6031404781951c0e162c2d186ed23fa25b437586611016228c0d68ea72886318440f41958b4211540ca84ff10b506562c5937a82db032480940c589fe123c04782cd180e051411d87eb018a0c3416991710886162c12285a50dd6198413780db12ee041a062c08f091e031411d82cd180e16a4376830d02da06549a98748832b4d4c522416d8b521bac33082d3288606b42798264818b231c2798de90b4a1bb40b68457018a233423e88ca82db4d4c48440c582da13cc6f485a52596031471e8800818b13cc6f485a50dda023c24788c726a603120b6c08f091e231c28d8ecf018b13cc6f485a50dda47f406293d3060600d412286eb0cc2078425d8ab105a6510c79d816d032a18e4920923d1265231e60388cf0b16169437693531279123e5648c07091e13cc4638457132a2572463c4f31592123c6038b7f12b9123e644848f0b521bb49a98962891f3224247946d0a5d123e64488c712f6301c5bf899509e606f42c585a30dda47f4181890507d2123c28d89d5103606b409a89b09913231c2918fb0918f13cc6f485a30dda231c9a988bc918f301c2918dfb118d26c62a18ef092f7301c56484f312f625744d849b79dca416c93b8d0092bb25744db85470b0e3e1a4dbc5a50dda47f498f855325ed26c64bd89b128da38024d8c97b1f622b224bdcc071362148c4bd8c0708ae2dfa4d8c9950a46146c4b185a915921bcc346808f0a4626dc28d86eb0cc213cc2c59365018627540d6944305a60c344d88c890f1126de6038b7e92bb257422b81130a5e25524aec95d0a5e16e44db4fb183163d7a564c4f31bd22b246fd92f6959313cc6f485a50dda2b2428d88bc959316fc56448c79c0214bc4678457118d3e8e2a18bf49f2b421473581c522113e2e2dd88ea966f2cdc9dc4f878a5e290c22b8a0e9ef31c9c6cd81048d3f0f8434f835b0c3d3d8e2e9821a9e9b044c7004f47902640244134f3f83163cb2751cea30d01328e6518d689e7b3634a558eb680ff01fc649874e937b376c2918f2700e6146c4de4f2b932a11547934eefa622395276cc5850b6a511497b4ea18b0a16d497b8e918a3e148c45c4e5f8a6e037a72dc97d137d39164048071117d38ee3088e45037e3962408c813102a12bc408435386a60492583cb07076e2baa25cc1770971323e5528a83088a2a3a03ac52700e921ae46e8c8f11c5060628d818090d3)))) (q (q (ReplayFast.packedGroup 6 0x28c6fd894109ee08e2051c039014613dc76840a3a8d62f5c27b80a281670a041e9828102da01d4059891d12a24e5c36386a70f6e33ec20840b3850205b4059818f08ee0b3411d814d028a1edc98d8ab10fd607646e986e31f5a3cc4302428182da01d40598361093a1c54140851f25364bda140c0b305020d8224ec47517890d860b680750ece202c162c91d12a203249cb85e515661b220b6c075016600e44a4816d07a602cc03a8039129205b427b8b7b06c21edc5a2416d807213dc44f816d0503160423a87d1096105b6a35816d16f508e6955892a81474aac5d240758a0e02cc01c85a10a4e08ec0a680750472028c63d85710ace15bc95f9205024e0b4c374852b0a8a19c48c2896b0a05028e051850f0a0e02cc293823900ea053401c81cd0e3208ec29392d10dda33bc8fe858503b22ac4169928705ee36143748cf70a5621ac1628545031e08341d583af24024a92051c50f016605342838527047201d401c81d70a96149c38c823b25a21bb436085850b420764558851f05a60ba4374852b0a8a384c66b85030a5e127425088a10502028c7d9877313dd14be62986f10985143e28380b300ea143a283c5850b6a4dfc283850f8b0a16d497b80390dca146ca3e45078166051438c823b0a4e2ac416986e90a5615146b883f10c7e1ebc00886fe89630b34293823b029a05145fd8e7d0e362cbc41f42b58532089a03ac23b059a0ad402d82eb00ea0fc43c14453859a08ec2f142b588ee0b340a68ab12636374c7d69260816700e405982b51bf23bb476888c088230cfca4b8744856b4e0c059c2b50072114c6fc894913a6062c20884b11ebe110c05944b196f60a6468f8d1b09621d045eb44b1859e178c29f8e98882300e422989d31292062c6fc841117ae3d7c2268ba4882300e415a8453082239044e98949031612c414c8edc89631f0c5fa4411913e2dec6ec93a0856b0ad401c8ea10821123e3a3932e856b114c24780391dda063c15a8df90a5e259a247c4530072293c79f89d288a700e476c441d867e132a208c8c11dda2522207d21301fa10ba184c2c70ee21ebc184436188aa0cdc1b0403989e600e20cac18b20dd00e627f819500710cae2dc85b726425162072c51b009d00e6208803909fe1ccc0c385b5279a013e96b8b38807313fc02787330b461bd435d80e500720cac82a92f70a360f2c58488a71fd62f82195c7330b461bd435d840f0de61a348ee8bf1169a45cc5f0403981ca00e427f841d08a61c547008331090a1ccc2d186f30d1a103428d8baf17e22d348b683e7065609f2229c52509ae15d43d8441d81ca00e423a857f27da5074399905525ed0396208804f0e66168c27f8e070dea1aec28d80e5260e120c43f8b251d0e2e62208cc0700710396072848315d1103e5ce8ae116523a1c44143938b6a16dc5d7436186c21bb42d18547254d0d863508ea28643146c5ac40398e6600e42d286ed064237c481d836107261134a29436188a6112428d8b9886431ccc01c85a50dda0d8419083932972146c2408b6e87274d4c5ac43618e6600e4190836107264e8428d88a68727146c9d0848111250d8628d93a110fd00e601c85a109fe0d8428d8a3a81cb146c56e403987261ccc294804f00720b24072841d1d26103c20881111a0d107607285a30dda1a84247841d0662135c24e85a30dd64e8443487bc881f0c8420784110bda52e220ec41d0fde146c34b44118a362a0201cc7330b461bac1c984b50a5206e482a80e50a0e13fc26b849d193a143c01c8e9309622a145ae84030f7900e602784b50a52135c24e80e5081e168c37b867f0dda1a84375848f00721d4466a84110f7900e6395871b0a52135c2b4857709fe00e42a682310a86058437782d3083a410424180df14dd153629486dc8a1f0e4c294850709ae15a42bb849d09fe013c01c87330b461bb436a80e5081e12d40dc8ca305a60bb43d381610462084c2a281cd0a561b4c2878e9323222e12287c50f2742228c65888668a1f4e8444145078e66168c37680e520aa1a84198848f1d2652e4258c48316ae2d441a08b58891f01cc8e493a110ed10769d0883c881f146c42993a115a10e4e27f85a107263cac51d85b725ee16242c38b2308aa2d5a1c9c39301cb039470085b90b6e3eaca2643939e4e26542d493a10dda169c3508c2886c3415497b85850b0e228c0b68b808643376c70385b71d1a5132186c6111c7638d2145c5750ade333a062c7dd275a4c4406242858a5a1294403404f89fe013a0e4c299022d013e0e4823b009d077690b851307c9013e027828503ba3e8c0e441dd809e3cac137804e81670a6406a80b3034604320e4c03903ba013c0e48c07050b061c0fc903a830f50640c38b3c83f32dfc22b899483b30b3c2f141c98b42013c5868039009e110c2f185d30929013e02781958b420062059c4791ca5013e279804e80d302cc424404f80d208ec01c8069009e0a6429281c90e2a065426b83610a8614e46d98c9d0e6648fc1f287c90a0d065614c81c9047e24141188eb70e2a485c0ca84231c023de429185a6832b44f4735819506ee3e5a0e4c2e70fba4eb431e80c5a0ba0a32027c0690476076438a804f018a07240348905007215fc2d08525096a135c0dc85430ade15dc2b487db09de366c399846f03f21aac07880df132a376a0fcc5a30dda) (ReplayFast.packedGroup 6 0x7940f690a1033e414a192c43501e23e9a052c3cd216d00b601688c1217a122c808402d918242f40168eeb12ba230485e8089079a31bc85b402d814a42e404c90a9005a0874850402d8132025c46090bd064a4b0c71f8e55005a414a192c5ff0cea259a052c0a521760c944638eeb0132188a463c0a521760c944638e3f013a188e85482230c464302463c8c1217a24146bb89050051029648289670d324a4405290a9013202744638eea814b230485e8223218202941704967920a23041f590bc92bb0f0c85d4905918242f4044836d120a42fc1bd8375216e331c85c4905920a02244ae8dc9216d258e09a8d6502cd257646090bd06fa38fc04b8933879a3baa482c8c1217a1e8485c836f216e025c4828eea921303e47d34905918242f404483c318de42ea460c8c10a6e4302480c77301ea3e9a46dc3c72175231e0148e3e918b46f485d48c1814222fe11190a8916b3b4447141a5824e069432b8c22914f100406490b0914311d475f489d8b76170433987e7030a465c67b8231039a005a449c7eb190521ae5e38bf309062ea220cc6a70831219e23b82cf028a3a7462d48618b2a163452b485d932a4bca42dd0d72242070c744485989aa0d2a429c8350192288a41dcb67066e2cc2251c4a30f211e3e5f5878e906710c41b88c670d0e1abc22d40178a4e005a418d087221607b478640c585ce0a64062481fa7b2251c0c589d08cef16f40328089244619da408c185007120362798c928bdf17bc44e48078b82264c97b47ef89061312113c29b044d1f960d69009046a3b1224ec6a123fa127434047cf8a3a1f923bfc18500e914ee3e7811689bf0b8c3e542ab85c60aaa262cb25098a2c8429d8b23022613f45938587279907d611a81f4898b14ec5948fcd1646127c592852d0a3224040c784c50d7e1a740d584de8a7724042798b21164a128428c818f16523abc27c8b2683eb062c0fa853b2965194e3bf8ee307020dd471a464f8a364eea036c4fd09fe13cc1da806d00722d3c5a3807d14ee2d2c28d8cbd27750afe33f865f0ce6194a036c07d030a13fc08984fd003213cc036864f107629d453b858727be4bdc376852323fa25a41318199032e032453582bf0fdd193e0c284ff09e6193c27f84fd030a1f9c28d8b4a8c9f4ed45a4864f0fef4ac453c47efa3fa4ac453887db94de11fc53c47c98b4a4b443e446df958a2cc45a7886514ee044436f47c98b0e2d223e1cb4f158a34a453b47c18f821f2427e87c3247e0a823e1c7c3022e023a3e1cd590f851f3e55882a08f9348541de47c38f8213fc4c384d509e6493c27e923f054234ac3c28a13169e242c5628d6f168d1f0629286148f7b06640cb80248f6323ec47482d912a5170e27f85250b86135c9098d8d0a89170e60b8c1b0a890b6e4e29021031625fa128d40d134106d62de8251036a170a051c2db014638023d4c11524611e9e73384711c391e965e38a3d035a24d20cfc7a508ee4bb42de82cb26663a740cf47a5822a4bb23c9c2f1024d1e2624f84e08f0f07ec0ce478189ce4be23b9d241249610ec308d03f25f9128e25186110ee606fc71d84351c191dce71a84351c15184630881c5038641a23a4d0d1037e425a251c749086a3e7c2518e0e8ee3231446d47659a8a18723a9c00f16f91d4667a812520491d363b7842a8e9338ec83a474786ce44f23a0d1ff04c50d0e1a189a68dbb2b14569885515be261458386dc8e6f4f5c39b434393660d0c4cb47379216246c49488bf07fe1d4a1f6c23507d91cae23083490e991bfe6df8fdb1b7e3b0c79746ab80be1aac1b88e048dd7358408244b388fe141a230c5290966065c26b43498aea0d243b74343866e4fba15fc47508c20afc3b78343084d1b7629184af066e2cda05bc525157e02dc0dc46b78316098234bc5890b0e2e5a347c03f01f21e921acc359037119ae335889e86b31ad41ac466b81922dea062c0c50b3a2d7a31ec0c9123518e64d380c91039152629085488c4f38548869478851b16d47c541798b3615f40bc828c80ff085c10d817300fd117e22f91f085d70b3c175830a8c170ce4347877a8bb714842ed45f987fe111c3e345518aa2130a2edc191266115462a885db0d8d0d0619f83408bdb119c8f8401b9bde006a2f2c9dd17e515262da81910a91176e35385d68b8f075c76640d181a21f022d3c4770bf9162e02083508a1f47f4677850e8a9b182c4f145498dc21f3c99845479da235fa297c0231f09143e95c8c3d125914360ce80748a0f120443b44f780420492258c58b166a0d8217cc2f9011d0d8627b836112ea12c227bc411007251aa258c3612076104401c8ba486c30d84291851b0072141c27b803900ea104457d85170a1a226c25886e48a1b104401c89c3090226ba283c51b0a0e16f428b841100722e84a22889b1df60b245fd8b768a0f00e427b85850a36141c20880390b4a226c260c4c11555141e208807500722bea260c6ed0dee47f4677867f0ca512c60af8d191556093c0af82c90b0a4b443358f910dda0b4c11886271ad2086c0878d02893b032413184c126d5104628f903b20aa4bdc37e85890d6e2ebc2868b9286c301d404742db85b615242a38fd086830ce458a4281a026151c2a992dc847316dc1a041eb82aa02c40f5416d88aa4e82059c245048e230a051c443131d01d605980750072)) (q (ReplayFast.packedGroup 6 0x38fc63790bf005e3d4c01590b706fe01742fa924b18ce042c85c40e387f6029623a834a800b0dd400290b8805342f405290bd12ba038c0028029217e42f4808848d03ca38fc1c88c1e81c700a485f90bd21724044246862503661a6a014d0bd014a00a401683a71d6d00a685e8e3f01c600a42ff867519664042099c38d183d038e85e87a1000a2572054d011010b42e41ec802d1a7a350404280a91c7e0eb41fd81331dd600ec94086050e3502a61ec802f1ea600b405485fb0c6a038c096813509c63baa071c3d9005a038c1d583fa81c712140b140a9805e3d4c015805901c502160178f53010a38fc01580a90c664a44071c05d07721cd2054d0b9010a38fc0178f5300563fa409783d9005a058c24283fb06da0e7c02e80a9216e17d423e924b1a6502167f483d9005e00b41d683fb0922038c775803b010a18fa09ed1bd217104ce2429011005e3d4c016813502c618cc3ef926502ae02ba071c02f1ea600c4242813320224074688863103c249642d982a3039e4dbc72390a0815f3e9c05392fc815b10c421d8909217d010e1e1834d008e3baa017c043015e42dc071802f21720f6c12691b9005e42e4057813d008602b4193925119cd09361f980ac81c7109485e40b1878242f2017c0af216e04f485f80ad090a0dc4058840d005e3e9c61687730d5900be05680af027a42dc85f837100861214016905d20223fa40788e3f005e01742fd8635203a179a058c02d0086354c77580e301623e9a107c8572039038e09e90bf015e42dc1b880f11c7e00a42fa924b18cd02c6021813d217e02bc85b8371015a121421a8d330d0e46cc3578d1508b63fa41b080b10f7502be07190bd041e42e409e90bf242638fc1bc813d01c642f49098e3f0086330c775820f2172012c85f80290bea17ec92086af049a103406c80af01623e9c7f484351a29093609e90bf015a1214218845881c7083c85c813d217e010c0168375049a1a6434a92911aa63bac0148e3f01e23e9c21a80e2849b083c85c813d217e1894808420f841e304c85e420f849a3bac1e188c4827b083c09e82df0c3242da16fc24d1dd6236c107813d183d093601680431aa5083e09e8043041e42dc2118cd8841f03fc71f90b906e600bc02e89010be904f623480ac8087350469e80ad027a3bac01680430e7d04f6056813d0f0507966848028836718d40b1413d841e3fa409f901103ca38fc09e90b7015a11dc6a0824d217e108c1cf81b2849b04b460990b906f200a42fd86351351083e80881e51c7e04f485b804b015a121480e863325224994014836d0f06083c85f8379217246742798c90841f108c28280f5063a3e9c98090b883cb079405680ff0931079609e90b7005a03fc1d180f1071506ce999834a833f22fc860413d879a0f1c85e8d2b2175042e1f98c1e815b042c09680ad06be0db409e8eeb075e150c71f90a9033e192209ec10b03ca02b2085c0ad064a042c673936e8217042c7758325027a06cc056810b1dd607960218db119a234f46a0820e836702bc0d9410b8216236c85b413da17602b41af836d005a3e9c1d58395075e42fc85c8e3f086a04f40f285e6827b042c85b802f06be0db41e38eeb027a3fa470f805c82170d7c1d080ac81c7492c9208610815b093485f90bd06be02b4096901106da038a056d011217a093405690b706be0b7c7d3836d02160e4485c877318310b7e85e824d217e121c1af836d01e205a671f8cb30d321a6c9488635005201846a581691dd608cc8298777215102b612690bf217a40440568fa701e238fc16f8620815b0e647f480ad05be32921ccc425027a24ca126c35f049a0e6485c42df825a1092126c35f074a03d47d390bd01fe38fc0168d3f216e00bc38583151b4e17d42fb9241079a3bac1268fe9027a354a126c603087210fc05682df0bc209342548643151a198c117826c884b00b421245e79aa63baa1afc35f0c4603fc2f3832519ce03d47d388c119d642e439a843b098923061af802d0bce354c85b893321790d7e46085e7216e231c85e8933005a35040a3813d06bd231e460802d1a822414463814706bf05241af8ca8918f179c46390b6920b179c85b813d118f3bac01683c7041a1f7c85d48c18c460c942374833848a3a941814623a17e0c9458685a1217e179c85b802d2022122441984f921720d9c1b485b10026024c2cd80650fd9179e016804b0bce42e446090bf0862188a460c32508de190627e834a8c4713141bc86408bcf0c940258cb887173adc08543258c460e2c0858325005a36ea1c5c623217e0e2c85e85e7070203c471f45e78c4642fc1c590bd064a230485c848701aa307c85d8b2b20ba179a460c623217e0e2c85e8375064a10c426243258c4642fc1c590bd120a42dc46390b907660c9446048c787822312460c623120a42dc1b690bf071642f420688c121720e7471f88c70e15230648290b706da188c85f838b217a10340bf88c10d0d24161b68623217e0e2c85e840d005a107c1d4838f1c7e42e44828eeb12d6354a482c4310052231e2fd88c18d5e116424690108c47108c85b838b217a00b406a84259aa624ca1c5c38b216e34ac85d802d01aa354c1e38eea87170e84016838b2172108c85f8425009634f46a0820d0fbe42ec2188cd31ad63bac311864180ca38fa311c37903cb1904014419f83c2) (q (ReplayFast.packedGroup 6 0x2d2c1ad8bac80e7146c435823910762d9c038c0c91bbd01b627e800b09e650242f240538a360f4403983e71da5002e005806d0a861e0c2799409249e0d9c90b80130492267c2799409001601b42a1849906ce301c3c1852500a60da40ee802300264aec67384fd13ea061412480930042485c64e8443092e174c9278071016e01ec11882a1024a41546a7827303ea16a437691fd0d4204a41018c3b055d04a61268129110509367038321078a29fa101c2df0906381c2578e9283eb1f0c53386ff00be0df46f5406d80a6502427985251c9e1512029d4090f01002e27e84f300a6301c0389409001614e429b806d18e6205c0fa81f70406087c4c1420389e6312c25a81b883eb1354a2d81b9061901b600585390a4a481427991170612087c866400b980e13cc292848500da151405b800b03ea080c86790cd05c2144c8634203845a3c948b289f50c2907d6005852500da15140388e7f1d0218542898d37049a39da005c52500da15143c1807100163a041e183c11bda39dc04c8dc0801701b460384f3016e502427e805318e6205c0fa878300e2002a0fad0d322d207041be909909aa456a005c4fd102e31cc0b184f30a4a151405b822d045e08a44c190c32146135426691c70406002c424850880db13f42798053180e50241f38d2b0a8607d488b911d18e601b4988822d215901b688e90dd0a1601b20fac1f51a5613f402984f30546088c8b24309a622087487a42a3902e07140e182232132487486941f580e2150c74282231cb101b65c18337070626ea029c06d00a614dc2a1821f045a4472036c03900a614dc2a184f3243a42b411190d280a7014c0fa803909aa1494242806d0a8a312c1519111043e431a151c2a308820b86385837d1aed0a8e86683c1219d01b6029803909aa13cc29c89f5243a3c9486690cf0782431a029c1f50072135427980710a4a34ac90283bd250a4874011801301264aec03e82f300da21b4115805283eb00e426a80710a4a39dc0fa8d2b240a3a0469b824d879a37b20fac0711cfe00e426a8e7703ea0f0474041f5807201c473f84d51cee13f47b08c33078e37b20cacb310fde2d3a0b1c8a5076e222a094cb0504563af2038d4090a4a1fac03884d5182e306c24c92050206267a038c4fd02c614dc2e18f610a4a13cca0482a3242633c401e88a10aee003c00680110a860fe41f883e7007221ac3f58195020612542e9821b0ea204a403882e10d5609320cac0390a4a502418f8319032a07d4184431f84360b246ae81290e4d0656a1494130dba1cdc18c87510ba612542218343046a065218cc1290e4e299a0b1c4f309fa00e443594090fd6149424b8bf509321e0c2e980ff02060c646c38c15238e485c0438ebb0e4e20240b1881d0316420218cc4990206149430a94090fd6267a157cedb162e4e844314237849e328a038ca91046e14b45e5894f114a276c088807103163aca11bc953179e22a44ef823702220aba139c57f05e609cc13d8d7323750ba660f899e834b48fc0d242e194ee2d2c4cb890b094a1f3a16fc4af29110a8e135919d05450aae2c68fa083bb18541f281dd193a135a151c32909ad099e0de931123b50936439888102c60cb2125c6df0f921bb48fe87f709062af48e28a6e83eb0ba47c641e59ea239820e9cd9f1156064446841cfa80625240c589d28367207c68d419f8c123c4c0af82da83370b1c911417f8f7a00e20b4c1ad00090136026834f08c6177a0b1c88106b621920abc0c9111d04ce2808065001e00f4059cc7d021102c603b8216815f39b40e1910a815b1e8c73640a9815a02a45b540ad815a14046f040ad9bc22c4427c8b6d16e616d460440a989fa3782016c4a50a5a00b2042d26b0d92197c12e855313d901761c79216808724fc57a8bdf139207d4552402f8166097a016c51d03a6092c155402b8b0e2182014c2b903bd0016808802f1ea600b402e90bd0052122c77580b1216e370409681630c66499400290b9010a02ba002c05d217a00a477580b1216e00b46e0804725020b4401580052176350418e8043069e11e4613408580ba42f485c80850f420dd40544085800a42ec18c929124e600bc7a9835d015a3d7471f402b80ba42f400290bb05c204cc85c836d00ba00a477590bd091600bc7a9802d072238fc042802a82670db402e80291dd642f400290bb005a0c6405890b7074a42fc218835d0d0e18d40428ce08163001485d805d016102a607c90be80bb150c29b819e805700ac684805c810b04b46e04029805e3d4c09a8028800b00bc7a98005202202a47758135005232dc0548eeb202200bc7a981350052021400240a9a02202a485b8133217a4a141ef90b902ae0dbc2458163025a1c6c0b44157815242dc002863325221c2c71f815704ce42e20abc0a9216e18cc948870b1c7e49cc056817e827b1c6c30281a2826740440028cb70109042e1b792fd0876186c3448d32815300bc7a9810b1dd602a40148135202102a600281330151042e00283a5008e00b431f8d05063e35041a6819b185d001669590bd217e121c085901102c618dc33a80051965042e09e8eeb076a042c096871a827b00bc7a99011026a34ac014410ba17e42ec0178f531c7e00ac08584bd2179042e0178f531c7e00ac01683d902160fec1b6805d0bea492c1dc90bf216e319c09e410b87b2) (ReplayFast.packedGroup 6 0x16e42db83c08147002c027c04f0a9a028c0bf8ed48147013c2a685190a8d013e2088187089a013c5e985b70b12034497b404f807206140278187089a3cb4051418781a2013c0c3832b08c9061e068804f082228ac4b98ba081a310440688457089a131427f851b1741034602780a31e5a061401c83c481470e348b8404f8146030c06a804f030e06d413980d0836b030c140851f09fe2e820c3c0a30186146c140417f8b6e00e40c280e58a36201a068c5890e81013e05180c3009e0a0428c83c300720614131865f0dee4b440c340a3865605fc07281b5030a034402783bd0a32028c1b041b581ca05fc19583c5100d03961958039030a201c27f80e482ff115c22684c509fe113422b84c5065603440a9c18502fd03460a98443065616041b081151baa3b241a380d1078e06d405193bc82a70cac0a983cb08ae11342628361030a13fc0bfc17f100d0f2e0a9832b03560d840c2880725620f1432f86f70b4a13cc34b41538656054c1e5944512ea028c403892307a3062c4d743cb82a6110c6ea833106560b4455d806f078e1b9c4ba80a30d222e841ea8b8a878f05fc22683c58a3e1b920bfc51b0a3e2e820a9c44312e211e419580391d2a061440381f905a2054c204840702fd0f0e00b845707790f065c7844916c90ef69ab8016876b4ae40d5412b876a43ec376812b0a290ed682a89c11f4a4b821d6c47d111904ae240847f0256273c5c743a78f5a2e440e281c31e890e8e9ad8e68873f191c8b7438987121a921ccc38d14160e4619c851f09961b2432f825d0aae154c621438f8a4e06721c6c38d0a02291a1c6c4ff082229021c5c92d025e4ae21c3c2d10b9e1aca1c2c49f0bb50e0e24f8f75031e1d2a1afc29b18450d762978366869b03241a2c18f04c60a9c20c865c8687465c3f385c10462061433989d704250cb6360818f1fc10ca61f087bf09890c9e1938915015213e428089170c160b7a193c59b23e60c9c49c894108da163c16f8f1509f21a9449d86cb06b6127c194432789f211b416f8481064e24744a683ff0bae164c24f835b0d4a1b2c194c4e1045a1372193c4fd09022522192c5b9114d02c616880b086430d14395428b8ad20a2a18fc103081d0a2e2b0828a8633146c1e84309867e377a17cc46b09290b8e0f681ef02750b7e48687ef120505965a784831661039e50a801709fa284c08981651dad005e0738113002e197c39c85c0802f005c50680e7163d005e16f8ac101ce1ce400b42df968a296416f8a0d168a039c08987390d021bb4968866d16850b7e0738739168a0b74073899102261fa44834017802e29cc5a28113044e3b5c5a140e781ce2b0416f8c5f1685039e17180e705f22d0a073cb41168a2cb411c80e685c7005c539824f05922d141718b3f0b1a1db45a0852d094a0c2416982bd039a3c82184cb45022617ca171c4f916860b7e5a093db1689039e27c8b3e802f039c00b8b4524ce2962073c01705be039c50642df968a19b452c40e781ce2b0442f8017120e13e459f87d51659039e00b82df256219545a280e70612283433082e309f22cfc3e5890686130a6c130d31b0339039e00b82df25621954945824701ce47c422185ed10be2c4c13084c481cf2d145068dd7039a0534073899085bf0b7c1848185047605140a689070fd62c0414f8e548613061414d890709f2062c4c882e1847605140a687eb1ddd005e5a28b43276a06141b08b4516864ed40c2801700ea2b0216fd40b1321005e5a28b430b0a169437b867f0dda33bc9da818505b2466c37785ef039a08c400b899081cf2d045a280e728c219ba152d2e7148d09b615284fd09e6291c49f886b0b2a09140d68ab105a609b433386cb17c63e6c5ef42af89aa37040a242a589e60a942d0853b00ea0b4c0c28f2d14921ba42968a44854b290c7d4803882db05b405442a3837a0012124c4210695072e0e592b08407032405441ab8356080c2808aa4840706ac27d8aa10b0e169437686c1049202a415181850072080a151c5a50dda47f412e855315464bda124c1ab0a022a9415182a5153e09240d593df09f62a82152c4ff03550a8e0d582a309fe2a7a151c1ab0a022a940618a930a3e16e415280a304e706141b0424d9ee216bc7c441ab849a0abc552881111c60abc55282a305be2a842c385a30de64bbc13981ab038d09ce1578aa514e2238c15182df1542161c2d186f30d961bb48fe825d0aae154c13982af154a29c415182df1542161c2d186f30d1a2a24700835b070e0f2c1c24273838609cc27042df89e60932157c4fd04990a8e12682a309fa2a92151ca71089e2a22124c6ed04924cea139c35b151109361268aa514e22a7c19c851f04e6238c0c784cb0d8e1a9c3968a89239602a2139ca71153e27a4471826f8672147c0c793711ee9093654f851f116909260c788e284072a5c54f41f5a3fa3dd20eece191101058e0c887e6826f2f6c9c641299e2a44343bd40b79a6a04da03dcb012442084a039c2bf0b8101b64d386391bbd002ea048c070016014c0368039030a3b6c2d482af0dda47f4350825d0ab23a3c8fa8f0680db002c03685b71c3600e2036c00b180e502428d826e80a713f47b0400b980e13cc27e940910d601b47b0800b114a2194439888b02c60cdc32786d70db61a8c34980528017502427e84f3180e002c036886b00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4456a851b09e62b3425084f9098e3abc56944c7831e23b2261d1df0ab24c5a260c82910961ffc40a87e510f909c60d68593048a4f4c32d86550d9619841384407880e185a25ed2b10cbe1bdc02742e585ca1ef225ac04f0dda1a0481d85b904fd12be22b80a8893b06741b0442388a2108c2aa4491a3aa1dd2034c57f00d1123e89984d5210507fe0ff8f2888f30cfc1a2446580161cf2231c4f310d50f2e28d83ca88b7119c016445988fe51fa227c52113d91106290819127cd10fe4b680c9208d10960df910288470cec2a785bf0aa110865e08bcb285224d420cc51914c5103e5dc8f7f15d505a651b8bbd02d224ba1efc0d10b510f6e2d286ed23fa4ac49a98a9884ff09fc5e783db0a022cca13fc27f17860f6c27f8b3284ff09fc7c943db926e0f7c5e783db0ece2f0a1edc3df179e0f6c2d486ed23fa103c9c483df00722f3a207c3df179e00e41ef8bcf07b616a437691fd030a4ac454e8a3f0dea1aec1b682e715da0064005888d1d0e2eea1efc4f9179213f45e183df147e19b45dd860b17250f7e49b84fd17862f240fa86cd07bd0fb60d681f5031e29921efcc6b17250f6e1ed8bcf089e2e4a1edc93707b628fc1ef8bc3172613e45e48c6b03ea1b321efcb930896002c5dd43db8cda2eec2258b9283d31d6c39481e920dd0f661c8885087ab2f4449c81ad14810f46005818087973e6c36686cb0daa1c4c94c43c78b6a0fb21e2cc75186613cc55b42e785ce1f7416389f526e9013e02785a88787449c81982fb22090f061ec809b0a020fea1dec46b00590eb62de8792863b0c749c6439988f2160411d87d113310e4e3da84f705810e4696d821a871f0a844cf438d804a1e74773435595fa06821a9c8fb1012057c49f4347801e007c691432ba206449417d903086430704847430f9c92123471042f98b8e0452153cc85190e1752020c42f00822c62151c5b5044905d60ba817306a6470a139cdbd09020eb212fc18b031e3c4c4568a6d134106d624793d482ff0cec1a6413389a60e3a059c18f07a100b614f802c81471f342e28676805b13f4051802d016625244918481127102ce27e802d014604cc8f8827302fd00b60518501026600b46ce91f104be02cc0da892b0c1625020dac0b323e2367401681330a02028c12f849f036a248449e8bb50f1506d62a4931b090222ca059d1f11b3a00b40998501014602cc12f818f036a0e6499a860b145d06d60c78245035a06d4002900d0406295212fc2df04be07f4508425f831e14649a286c90d8a197c9528355142902ce8f880b30a0213f412f80171b3a485c7188c450f5505fe515817f149d097e98d8d9d0a02485c8f880b304be04cc24f84bb066200b42d88583033a074c26386bf0d921a7432f8ac705460b1c18891f104be14040598d9d242e12ec0ce81d3005a150c3298a150a922552151c9e111862794329835b0a86138479c8e3485030b347f9425f848a04cc24f8331005a097c153865b0d8a130c25d931b1d21066e16792d8816736340598d8703360c3a101c367004606ea099c4fd005a36748f8820303c206740998a5117d2073c12285211a3a477a099c5b503c21524525894302660892101cd9d04064c6c45d4203814636748f88203145a29442408a428407028c0168d9d0406063c952865b0d8a4d145ec8203031e00b4952865b0d8a4d146ce8bf10406063c01692a50cb61b149a284811b3a2e9a101c0a31b3a2f445cf815389022fa2099c51f0a4613f44e6410d975629445c08b4907fe111c9f840a3892a12642a18f28805b04340168d9d0146054c09e40a382660434051802d1b3a054c2408128827b228c0648b808253080c44840a3805a030c6ce812901462d5a094cd9d005a03240a9887c821b030c05140b39b1a0c42016c0c3014604a40598d9d23e200b40fe891c805b00b4185802d018647c409e810c805b02cc09491f11b3a06f400281ad058e0b3446e88b1005a2462094c0c9025202cc1398153101509ce6ce91f103fb06b41514129825204ce06191f1021a0be40fe8f290e5e04ca094c0c902521404262827308a2054c43c4273816609cc0a984fd10f509ce6ce91f1036a054c3ff41b5835a063c0028c692109054e8f881528253032405983ff23e213f4240812902a70b3c96c8a03027b0c4404e8132825316d44478743100502ce06180b3014713f42d8856b0a0210ac5f384290ba6028a059c4fd23e204a450e8501140e367450f8a17018616c42b3857d06960ce430580a924c2209c05992a1021a04f4726412989fa14048f8834b025213144658187145504a627e8501025236748f8815311a6283c5258187831e0e420a9c0c902a620940739261093e189c50541538192054c417926102ff12045204153888e0cec89a41298b62030c2b58d9d23e228cc528850109fa28545278153025228920a9c8d9031e313c30583988167030c08440a3a3e202cc185404f809e301c05140d1809e028c068839300160f4c0a9836081a3034482a897481a3113c2c485a50a36028c02780d10f2a2b0c74d83211ca1034602780a308ea160428f800b07a62fb444d944527da1302051c0d108925134051851f12e9028e0688449289a028c5bb851b12e903462d080d10146013c0bf8ba114762ebc5ac92d10dda1edc24e887e82ff4f6c6ec8b5d0a323cd4209828081a3) (ReplayFast.packedGroup 6 0x7d40fb80e1019a079c6b140e180b208c42be85810ac625140fb80e10396323a0edced516f105862e58d9102c211a4129416183f615f4118857f00c614e40ce81e903fa07dc16d881f02c2076c0e787151c020b64420818f03d507f668d8d3104ee08bc69041fb80c615f4118857f033a07a4120925f07ea14e40fd82d303fa07dc16d8161103d07f6687822d1a6107ee2c0857f033a15f42e5855d0aca17341479041052e03cc0aa81f5093a07dc7218b7917f2113a0fbc57f0afa16044a28a8b031e3b545d141d78afe15f40ce881f0366304408080fb03ad07d66aa822b1b6d06ce2bf857d033a06ca0f5c57f12de062c47241e99b2215f4150857f033a346c16d81d305ea073c16e8d9283cf15fc3c341db8afe045424e41d7993e296c63b41c981fe1fac39341a5831a0f1a0cac2bf1635064e17e85c0822713640fe4017832a005c0898cf305bd06261198ce4815714c416e82450b1a127c97f91e30e1e1c440c9818923fa190c33286c309ba0c0c0558efd063610e466d41998d021c3c29891d8832b13f40ca4197893e16340d684df0cc6199c53086cb086e13820cac195032e044c42e804e832f065c00d8016832f065402786ed0976044c3b6868082f713f45aa416d82da223a0b2c455095d002625484a70c1e0022048c49f01210546435849f087904c63a185bf070503ae3ad81e91b6a3be2070c4430462016407e842b1afe072c30940d1840a01d2067cc8b00e9025616781eb02a1022e28d8a4c810708d41cf80e080ff09cc03ecdbd0966220a01cc1030d1d006e02980190072006c00584fd030a13fc279873d01a21ccc1ed84911e6e1ae40d5813108fa297200dc4f3007213540cb8053059206e427e80190332002c00d8087011208f4942807d0542023c17a8005072603ac100838f182e01fa03ec01b010e020c16485bd00a6006401c84cf033213fc2bf824f011601f410087eb15ee0b0c6a7905d017e00840f3810480fb022c00d808909e613fc01c85bd010615fc1b49285001608f426a80530592006427e8529042e0ae404a80cf03ea2c3423d8cd300f9033e01c819709aa0d242038002812b093c0cb846f0692101c12a82e48117006c01c85bd0afe002c04380530592006427e8e2d09d604940458c1719a6272c0bd847a8117006c11e816480fb4c2c4f7401b89e600e426a819700a606e427f84fd0032002c63a807d0116024c1069285071e0bb400d8237065e1ef203ec03900a613fc4c384f3032e0b240dc84fd00320664005807d0542023c17a800507261f0407581fb00ff389481181c3019d01f601c805300fe0b2427f84f300323b2404a807d034a07ec2a18d4f07ca00841b341a58072002c2de8ec90afe065c03e805309aa0b240b2867119a611ec1a484070006002c029847b003213f40bdc4bf0e7a41541ef86ed0d02146c844930682cb14a42a2807f89e6014c16485bd001615fc649853500fe11ea098c7db08ae3a1c41e8481108903ae0758352807300e427e846481d721ac15281ad140a057c41a407f803213f429c84f30a52392c03f808f05421dac4358005078a1e9417a80cf035a281452983b70785033e47d8817078501fe29485390016014c27e920500fe0d8439e407f89fe1e04279901f00a614e40cc8197130e13543b784070f7a033c075842d020a174c00584fd09fe13544c3807f0f0211bc72f89ee80ff006427e853709fe261c62584d5099e13cc3bc8197030a002c2bf83490f0201fc2de824f0af609ec4f781f7044221b203fc52b02ca092c26240198e320064098807f199a072203fc529047601fc4068544826314a411d80190262014c16680891d06077c073c0110c7e0e4203fc0190262014c11d82cd0a520694230807f0112077c741407f89fe006411d82cd001614a41fd8ab1013601fa00cc4ff09fa075c00c8ab105fe014c294857f059a17540738fd903ae133c0d2846109e613f4005871902f611ec1a4934c83af039c7ec81a508c2014c27e84f305fe002c13682cd0a5215fc0a284d70aea15bc2bb85d519a211ec1b0842b10d6077c25f847f147a24d41e58bca834b014c26a8cc30289039e07384d5028a14dc02984f30a522adc15740e789fe4c6c294823b05fe014c1668719001615fc23080e7020603f43f5814503b606642ea874d08f5039e27f80e705fe13cc29b931125f208ec0b2c983043e07da08bc7eb0289039e29582ff09e64c4427e84ff09760b7c0738165022e001416981ad10d61ba45a44165956213f4279859f09fe0bfc02982cd0e3215fc2998c931c9605ec943929f03ae05940cc84cf130e15ec1a481a482cb131401c8164878b3dcc29942ff84760b34294814d042e13cc0298c7518662ada00cc23b0a5200641e29252834b002c23d863f034a4cca132c13d10d6013c3769353174d04f609e84fd173d04f609e82ff0cda099217fc51f171a28b471e91d51eea249217ec2dd048a19fc2f882fd043e473212bc523044904f6435804f0dda1b04492818f268a2e9a086c13d021907d60fa870f0cf2071c71682d300a613cc00580a905fe057c4388875269e21ba0fad44d0d02146c7838b84838f2b5412b805791da002c566818f038e2b4c02786ed0d82002c56684c7159e127c02b41c780162b3447684c70cda2b3c4fb81ad031e127c0fa86450d9a071c1118ef6898f)) (q (ReplayFast.packedGroup 6 0xc5c64b80c900fd03a6081806081c316040b2857f1bba37d4054833b02d9036e030809f07ba0fea066c081019a01841d48d97076236941ce8d99075e36840238d790b9617342be85810b9233e46dc848d0152104c15380f1195e251421a823315b1033629b80cd0f023662066cda1002e418c1b78d96813301842bf85810e0d020629b85cb092d019e1bd801680c73f4c697406180c615fc2c0834b00c2018c03380810a6e005c1b980cd0132088c6e84099843e088c10e8d57013235d2066c0471b0614dc0238d8f1eb608a469c8d5b013313b49884081808e360429b82231b8d018e03083ab00c20fcc03380470afe15f42c08099010203340ed80db09f60e844a281f700c636046be8d831b1e0cfc21885d916b9018e0e180630442350a031c0472622018c07440db8a6e0182066c0811b6e011c1108d8a810301841f783f307ee020402380cd0a6e13ec06d8d8b0446378a06dc5810afe15f40ed87b303ee0cfc28f80a90fce036c2268c8f1bde1ebc15040db8afa160413293fb16b50336030808100ce03341f980470afa16041d0894503ee36040e18d250cae351a066c3a11b8902661ca80608103018467c808107e60eac6d28489072a16040548da50afe15f46cc843103b60f5c28f83088103011c6bc806700c215fc2c080170696365c1b98d99055233fc0024079888e0f5a033c061008e307429b822318710186033806100f20db40408099197632fc1d28cb50e1617fc33a8cb319350266040807906da02641d280fb1b2e368467c83350e150266040807906da01846ee8da501e637d464b83eb19963d72040c06700c230141898c3480f3018402385c90a8a172c2be85810f0201e43068c3480f3005c2e5857d0b02183437c406f89ce140a033c061008e17242a2852b00ce0614625806f00f215f42bf8ba3175a26ec4e3407981b614ac023857f0aba15942c0807916aa2e949d086d310f60b4c14b805b011d01e62c080790b0a31b43a28b5880f3147c2c08c7f16b901be02385c90a8a15fc033852f00f2312c21d806e80f30f8c66f406f808e360c10f8d4880cf018402385c90a8a01bc03c8067150e020421d8d83038a30aa040c43b1a4d01e62bf857d0b0201e428180810132054448d4099808e17242a2852b00f215f42bf85030102160439985a30de61b2c04c8917093e10ec26e40998afe01e4399857d0a063ee4040c57f0afa16044a3891512924e8424088050b4e24e203cc57f0afa160427d801700f2251c48a894909024e8449c8783100901e62be85810822246c2fc894e80df011c2e485450afe15f42c0806f09f613a400b8067124624a4487892712560cec2c2917680df15f4030857f0b0201bc4918929121e1ccc3a2406f808e17242e680672622084c0378d17043a344a037c57f0165018602385cb0afa16042218493161a13ec4a281f700c2346c03381bd262209dc0744061888601842c085cb092615f40238b0d128a13ec2bf81db0b9215142979095076610cc198826507ae388a030c0610b96110c24980470b9215142bf857d0b0232ec0378c9507ae10c45868dcb09f60f8c0ea8f9d0a5e34b2037c0f31b4101862e584430926121c03786990d364a4431a80790702005c27d83810b0202a42bf857d00c2352c3858f5d04c60d1432f8bd507922b2a03cc581090e02a46028c2101e6303460180c919c101be243857f0b020fac1b6838106f63c0a035c44907ad019e033806b1822070c687406b838a1f4a033c047183a345c0e08d3880c7011c2bf85cd0b9205c46bd819c808f14e4033857f0afa140c02385610aba150c031806b09e201bc8458c3880df15fc0ce80670afa027477a87eb00ca004c8dc860703a2143440f406b80ce15fc031854309da01ac04e8aad0482143414c81b280d715fc0238067002e16046188c2b06de3c0a023c54300ce01ac00b857f0afa1604031819d008e01bc1a594450c0e207c1b081cf025a16d44bc9359016501ae2bf81e1033a01ac0f08067002e172c2bf85cd0afa16042a180791b1a1fac62e8c6309ca0dec1b0808118c901e60f0806b0a8601bc2bf857d17fe304440f850d24bd01be03380170afe16040238c6306fa419a023c0670afe15f429c85030b02011c696806f09da3c8c6a88dc303821bc2037c067002e15fc2c0863a808f026403380170afe15842ae858106ee0df41c0806f26f213c403c804706a2497c0118d99060a31440db406f80ce15f42c085c91e4637143a7878308dd01ae2a1806b03c2019c2e5857f0afa160424d8b0d17fa34bc0f98e01103d01ae2bf81e100de03340d9806b1a350336033857d0b02172c2bf85cd020205541a58361103e1394692406b83e640ec0e74067819a17342b2899d00ce0034035801d1bce187409c8299001a01ac00e80671bce18742bf932b00ea06ca066c0e102c20a6406685cd06160ad46b686eb02de01d407081610532018c0d9416f809205ba070c0cd09f606f2066c539214a13ec0b080cd0b9615fc2f580e100c606741b6830501f601d42bf819d0afa207c0eb8d0f1a4209a464f40e18afe018c0ce8539046215f42c080e1216a07dc0ed8fd71a1e33b4208848d054903362e583af076217f403181cb0b960ebc2fe839d0199072e2bf8581036636942088ed481c30a646d281f71a3503360b083050aca03dc6c683b101fa) (q (ReplayFast.packedGroup 6 0x3c407d802d0886005c087810b2562197435381191e162d8208cc0fb00d609fc22f93cb1765042e49780f100d603ec0318103053606140c5810b1371043e035806301e203ec081829b002e147c19c878d030a4edc085c14d028a07fc1404103853600b4167835f0b8a486c18540fb816e01ac336947515c503c6280806a819b16d46ff40b784fe02dc06d851f0199036e2da8192816f01ac066827f0b6a036c336872d19e602da06dc0cd00d609fc466818f00c601e4198833f23ae2862066c06b09fa0314a118bb2818b01ac93380628157140400b408189fa01ae13f808127b601aa040c08100c63d845df4081a70601ae035842080f3147c2da91b080d7006c02380630a4a1a1423189bf15360e5c13f82851795018e13f806b0016031403c8bc10cda11ac27c892f00c649d4078407980d6018c03c80c5010224d433688cd09f209fc6fd81991261020613f85b500f2298a031c079018a01ac0318aeb0cda27ec00584f915ca2b9c1c188f080f301e41cd807909fa031403589bf0a42033203cc0c500d6036c023806b00f2020428b90f308ea19b427e827f015613e428f80f1910e28dc5b08bbd019203a60d68832810303140318aeb0a3e020203cc0c500c601e45758a5f0102018c03580c515d619b44fd827f09f223c4573819715ad01e6062807900d6036e28f80cc80f313f403c84f90a3e2ef203cc27f00f202ae28f892e80f301ac33685bf01b601e444380ab1055036e4f380e1152901e6035866d01b6147c03c40db8b1a0b6412380da81c3063c0c440db855a06b4419812f0fb1035e19d8016818b09fc062841127b62efa066c00b1781032e02393ec818b002c035408189fa2b92035c06b09fa02042884099890209fa040c06b04fe16d4040859b0e5a0a7428085b1002e110c04c8519016e03145b2827f06760d342408884818b2d440bf8876816f13f4193891e8133298c2aa8910810309fc2da80810cbe2c6a040c51f010220ac7ba8800810301ac040827f0b6a1704370867f0d7a02640c98a34813309fc3aa88cd09f24e1451c408180d613f4031884d15c62b9413f85b515d2146437086a30102071c064926915ad0206031806b09fa2b9413f85b515d214642e0865f0e5a23c47ba89fa80d7018c0358aeb00c60204574406b80d62ee45db808191ce013a035c06b0132222c03194291796006c4df851d016d01ae04c888b00c650a45e08bcb0a32103c11880811536396c445851927360b4c2e0865f0c5a128403581cd1e42176413f40b792fa103a04cc09900361c3413f4099a0aa013c376868104fe4bec28c9306810302040c284bd0fce146c5e5408186c22d4c13f406b859236a41608243021e02dc12e4063818a02040318099009e1bb48fe827f0b0a0d840c2825d07b6090c16387dd02e61a0c3a84063819a116c2808017010200b4221822701ae09fc7d98081044e00b4221845b0a02005c031827f019a035c19d850701ba0d3447040638102089c0168443019a116c280801701ae032c03180db14da032403540db89fa2a5206bc885015206ac27e8c3717650336336808081330264062c4530101026604080c5153626fc49a818b072e1f9a040c099010210442588a368103026404080d6813302640408a3d003226fc1cb9429044a24d204cc27f06c2061400c8f2d001628d44ad93a708ae13fc00b4081805a11ac27e80810132032c5c58a370fc6221a065c45b09fa2d8204cc45b053e026450c84f916c6044c4884099810209fc2808017005a110c19d85071d5a3aa40c782451199020622d8501002e221451a80a9087e2e2203cc4fd146d01ae27e888680c713f45c54061831a096a023c06100d6036c04c8061010203f40708017019a110c67880f70fd6009c0238c4d00c6327c63b8ced090a01e409a80ca808f173404c806101fa011c2e487eb0b960554070821b0afe15f41b0881e8133005c0668061013236840748d9906e2484c6cb40e980c2026408c8da08133005c066837506f6366404c8d9681b7011c2e483ce819b0184040809f075e305c03080470b9615fc2e685c90fd6019410d803d01d2040c06d8d2f18ca033468540e98b92011c2e6821b0b9615fc68d82a718ae33e4066c1551ef9020603580470b921512035c061019a020407b810301fa0ebc1ce83a91b9e01ac06d8cbf1bba3714053810a80d70334030810301fa03dc040839d1b9e0ebc2e5849500d615f47a784311735036e030810301b5020603080470b9a17240708889010103867b48060810301843f58061019a03f4081801700d6172c2e6857d0b02055404080e101d233b46268d2f026a2a9c1eb40e980d615fc2be881e81c3011c63b8c8103da0002040c0170afa16044d38639192e111c4d9406b819a0184040806b0206038206dc0fd192d01ae06d80610b96173406181550fd603340308103018602042c0852b008e15fc078806b01d2362c6ee8df501520cfc07d8bd681e30ebc03040db80c2036c1d780cd00c2040c06680f101b602042c0852b008e01ac07080e91b1637746fa80a90192225c07dc2210da503a62c084131e9e02a2070c0f10b0215fc2be8c971afe076c7d78df080d716040708f4f015203a40358c8c81e303f403040e987520182070c0610752371206dc0810b0203342bf801702ca036c0748ddd01c237d46e280a90ea6) (ReplayFast.packedGroup 6 0xd6c212407589fa05640a9807482b305645c08193890202a20accf1506760e2208bc1bb002e13f4002811702b22534240893a82b3005c1ad86f1225d045e13288b3121e248c418833b09b644ba03fc26511660e14491407d92c209bc4e64041807613f427c8543075e33c460b87eb022e0044006800f007a064c10c80cb248e01fc020921304ea04e417887eb092a083409180ef1d7a1e3c03e4139802e0f8434f87e1051215b203fccf1001e0ebc23585af041a048c0e4807e8077150c1d78cf10076305c3f580110326084406581de807713f427c8543075e0a742cd85b101f2110c39680170076003c008819d03723ccc149873b24de093c09c80eb02b20bcc0ec8123039221a4409881b0f8e20620acc03d0076056400a81c90c12203c76387e686130c4c24f82e526610b3645d88d31286245c19d81b483cf07ac0f38312854b20bc40281ad113108be81885af2091085e0d58f130fcd08062808cac83cf0b9499a419782fe0d920bac247048a08ba0a6c1972221039e07380a88233063c0fb40e7838e4e6c0f64029840206840248028809f0b0c29382c900c6046400583130b7a3ba40f585b901ce013c0c781f10602359a073c30913d901be2a283e301bd00ae29388fe80332ac400c802b00f60b5c037805b0a4e0b3411d80e7054a021c39181e7029a085c02281a1191605d43fc41e78476149c2a2852b0032079c18942a58476149c07385450a560064015807b05ae01bc02d8313059a3a0c0f3c1cd096e07aa073c06f00b60b3438c823b0a4e0fc41fc8e8301ce2f32037c02b00de0f9c03d801905ae018c18981eb0ebe1b1c349831880df08ec293802b003201ec1a5811708de01ba08bc2cd0032149c0f3811680df151403780de80f7114c16682c31dd200ac166823b0a4e494c03d87eb107e087c3e6402b83d600ac293823b0f2e0b0a015c4fb065e365411d872305320064189852b059a149c17687690d9a00ac53d832705490cbe1f78532864f121416142ad8302006c156413b82be04ea027c04f17ed0c6e0278b708627013c47c4095809e0252185c04f1c850c2602783d0860f013c80d4305809e1c02180c04f0c790a9602782a483bb013c0ee4043809e010a036c04f00d90bfe027863885fb013c42942ed809e21aa172c04f103d0b8e02787b085bf013c72242d7809e1392161c04f0e790b060278822857f013c34542b9809e357215ac04f060d0ac602794b0855f013ca1442ad809e504a154c04f279d0a9e0278a308543013c547429b809e29a214bc04f15e90a560278808851f013c44a4285809e2072140c04f144509fe027893e84f7013c4a94277809e269a139c04f139109b6027898484b7013c4ef4259809e291a12ac04f1615094e0278ab88497013c5d84241809e2f8a11bc04f14ad08ce0278b86845f013c4f84229809e2a0a10dc04f12c9084e0278854840b013c42141ff809e23a20fec04f115107ee02789b283f3013c49441f7809e23ea0fac04f11ad07ce027888083e3013c48d41ed809e21ca0f5c04f25a50606027818083d3013c005833f11f100e66d6803883cf1fac60d83d8825721ec0648b54822309440648608809f013c00d84b5022213fc0fc812a8223002c027c04f08224f6c95a404f8822013c376946b26a22fb2068c51f083901d627e8bd08053085c014814a80b711dc1679267180e1edc00c81e709ca016c03a82990bc60bac06882070221079e00c87b7180e0d2c0b488670fd630020ebc447002d04ee0eb862f0275078e06281a083b70fa400b41d783e2400c314862b23aa19f413182e30601061e0c3801683ab0cdc00b41cb866e37320d9d13108e23fd2048c4030b2602420ccc339002d065e84681ed1e1d037e06f83b3002d064e2e78f62814b029424d418995ba062456d85b719e623ba055c3390155062627e8adf009e1bb49a98adc808f011c4c5417f808e096209bc047026d05de02386fa82e7011c1ac4171808e12e20b7c04709dd05b60238e9882d3011c3024165808e20e20b0c04719d1054602387f0828b011c78c4139808e3152097c0470d0904660238a268223011c16b410f808e43ca07dc047240d03c6023840481cb011c2a040cf808e334a062c04702ed02de02385d481333e0c76f81d2812b091c55c408f8eaa1fd2040c6ef03c6501202dc05b011d01ae08887fc80b71434208801700b601ac1b081850102115c7968a4081030d840c2841101024ca4527408186c2061420890fb0dda47f49e9807781022902035c05b082201dc00b8bd722fe1bb435080cf012a01ac5bd4077802e016c067809502ca01da04ac3991d8101de00b805b21f61bb4350808100d602a202dc047013211dc3e880470132025496886ed08ee0b3420880b7018636ac15880d100ee016c1698dd30dd2143c55584970a5a36c455490d504260d1c91d40b7812a4b4437691fd08224b7c4f5877f2549025604c8411008e2fb423b85270c0a289c5588063012a4a1c942889281331044a358361030a3cb40728a4c810311fc031406b852a018e04080b715ae01ac13f80630902499c5714081818a01ac040845b015202645a8408181e2005c19b840d00d6018c16780fb053e0c44040834b047613e40ce81bd02d24edc83f410b8f0a005a07dc06b09fa01ac07d822702162a54470818f0a3e1c544f6410b80d6)))) (q (q (ReplayFast.packedGroup 6 0x1c603881fd05460a3a00dc0730036013c006401b855a025402782c10a4e091c07382d10e620d0c171801b0351039e07383390129039e02782c100e60254156823304520ac40f980e680e702541568119046616d40f88277009e08a40f9807283e3046411985b500160c4c02182ad131904660058043055a07c432f81f7023216d42e041f78b7617020f8c00b062607c46f9827b012a07c42dd82ad0b82091c33f86730dde0874a0241f180160c4c02182ad023207c400581d90b6a0c4c0f584a103fe310a0f8c5b500860ab403891b1040a0644027806c8233094c03881d903f9025604a829b04aa16d415685c10cbe07c41898119256107c604a82ad04aa16d42e0865f053607dca59801b04d9025612a85b5038e010c156804f03120ffc04a800b0eae0a5a04ac26d0b6a0ab44c683128087010c0f8826d012a071a0f8c04304aa16d415681f103be07a414d91ad296607da0f8c04303c209542da81c7055a0ad438186a7031249a414b800b02770b947c140438276077c0f48043045208cc12382d903e607c413b41f384660b64156889c83e31d840f840438086025619f801b0625010e09d81df03d20ab404a80430626035c3db82ad042d010e0ef81e90016010a0f4c2cb0665025624281cb0582069439887e7012a120415041a580a60b9209dc2ad066e06940f482b7066a07cc1938f830276062c14a43278b6a154c18d827b03fa111435b41f3824e16d419381f3090207f20f4c1e903490c6e2da824a856f09042da828f04e60ab418d82b709863e3c18941a5866e09dc0f6833d015207c4119800b034a0c4a19ec2ad04660cee2da86810cf2057c95b81f0866f0ab402782c1066e08cc114807380e607b219bc04f05820ab419b86e10d460ce4100926905410ce6156919f009e0b0429382ad06710cde02782c10a4e0ab419b919f0673049c06482d905720d0a19bc2c1055a08040d586e100164754189826303ff063c0ff433584b612040fd41a584ee071c0d281ec866716f499981d8865f105c7ef83b4864f032409d4319a562080413142a79dbe0a9a183c1b3017e1e9a08dc11b1c52054c71341b5836a1e9c09e83019fee11c489c42f384ca120c73d414f829e3db2151c48103e508de94c82ec843709dc11982a303e107d617e82370b6a086c4ec91d503ea098a093c12704650b36891814d22490aa61898f3503d507d610d818b03e90a26789847f039d09d60308e6484df22e44558cab117908668998e69029a44ea109c47d00c508460eb855a84030814064822883bf11dc16141d98396077c18981d9032207ac66083d30465077e031831303d616d40ec82cb076e27640c88e0923aa09740e6855904863ad20ecc1cb009e07ac005831305ca33041e982768397013c08a41b5839645020d1c0d5188207ac6c483fd095a018a0aece111f7a045c7db414f9bfa05347b74127819207f2003d409000d03962ee860080b70c0414a400780160ef400c819d000e301c17f82e506260d2c16b907f036a0a6417e400788ee030c167814f00b6057424b8709000e003c0d180e52476049a0d1c477092e030c0ae805b03463aac00382cf0db2033a0e5c4711ff106a60c78312831b0aa4120847d0495005e199801682b30dbc00b415386ea005a0a6c373002d04f61bb8016822f0de400b40bf86fa005a05dc37f002d01f619e801680eb0dc400b40618702005a02cc35b002d015e22580168083114400b403d89fa080201dc8470425003618382528007027c1f392130076010427c82750a6e150c1d78cf1182e005c3f58011001a004c01e8075005a015c45091d7085e000c2e983fb041a15e405d80bf2606461c35583bb0f1e130202bc3e7242600ec02084f904ea14dc2a183af182e33c40088075005a06ec3f5801709fa016402b8061022e01f409e8de5216606a40e9413d805a04f40a6823508e60cec57c414d939a4f0c19d9090827b071c11a89a280fb005c27e844700fa071a08bc02d06b604f43a48447038e08d408b413d86b64fdc6cf9074822f255c1f689a080c3005c030835b022e111c45886f10299045e378915880c3250c45d89170676111c23940578076010427c83af002e13f402b82cd09fa018449180cd1255018627e88b11192245424f844080af13f401d804109f214dc2a183e7242609d41d78c1719e2004403a8117005a018402b81d900fb268c5ba818d046a0d04839406189fa00ec02084f90a6e150c1f3921304ea0ebc60b8cf1002201d401681bb0fd6005c0308159039606b409e815300f9072e0e58d9f2121056619b90ca80c313f401d804109f214dc2a183e7242609d41d78c1719e2004403a802d0376018409e89af002e484c51581ad140208d416d833720ad04f652589cd17d22be42da82dd130101861f392130076010427c82750a6e150c1d78c1719e2004403a802d002e0cec09e805902b2147c9a086c90c960624030895882b301641f64117805a33c400881bb075e005c08b815904ca06240ec8451172a28a435889ac83b32d544cd86b1142d05661d780171166243c49189210a42108a08bc3af0fd6005c60b9213022e22cc487892302a70cec2394117982e09d413280b3212e427c26d905e80eb06ec3f5801709fa016422185af08ce11ac08b800500ea09943cc81ad037e285c515833b220101d600280750f32) (q (ReplayFast.packedGroup 6 0x1e05580071239010e2dc8090800f002c02180ab144a001c27e84f916f62e04098840300c502ae03880068087002c0038043123a19b40c940438016010c33680a88087002c00384f9001613f42408b7b170200b60c7851f0109001e003817b0015005600584fd1229001e5ae890f16b216d420c400380160a7c0058003000e24ac2da807304ca140427e80431245001e0058003032a01cc0038917123a16d427e8110800f002c00380030a02005401684fd01b900b600380ab00060054354865f12da12044054007801602ac0018195077a00b422181a9000d02ae0058003032a0ef40168443015606940d480a9119e0ffc113832e834b02ac00181a5090223620d2c00b09fa002c0d38003044e00540d284811016157c47541a5801601cc0018227051a06540d241a7801600540018227051a065428080730cba1a9c00c80dd034b245c088c91526360e1445840dd801600b422181a68157002c00181950a02005401684430ffe243c465822711be037406b80191245001e9f980a88007002c27e800b015614040398015005a110c0ca826103ba04440018331242e1d4c84083171e92072c02c88991d5a2dd2001c00b04c201cc2808015005a056c00180ff1e921f5c003411180160ef40ca818b1e2602cc12881111de6097c113895e82b7056c83f4111832a0442055c00b0a0201cc0ca80ab034a067491a823b243a440410f8004834b002c0c78501015606541a5907e815702ac005415b866238bc0d280bf02b6420a0eec07305c1076606b8344800f001c0ca815782ae02a20e5c195025506a60038015032a244a0d3d1c91e2e035c40241238006002a007c00f0026048c135805f80be38140a68dea834b420483f814d1c5d01a626680688337091c12289f2822b035c7f1410386961bc48994015a636002c1de811500160b3c18885430a7e066c27e802d0b560654028834b09f2005408182eb195206940ec81a7241e06a4085816f0172072a0ecc283254605bc08541cb834e483c0d481050216052417441a98fd6522a0d2c00b059e0c4411f819b00a213e40168369199a042c07f871c802b002c16783110a86066c27e819500a20d2c27c802d05ee4a1c1b4810b0fd603fc00a41a3890611fc43c419588b6002a0c6d15d08e23fea0c0d137228e056489f40e781ce06ca0bac367021505b690b8e4f224602fc8944163835a0bca09dc13b02c639c405d915282c701d40a68e748277453c73781172295049e730912b022e02ec8929217224504660eb89208227190400540e78f4e053418040cf801613e41b4404f80161404067806308ea013c00540cf88ea0256031800b09f213f417984ab0b72010a040c5b903122bbc47989fd19322bc2027c4f909fa11fc027407b833246c2039c4f90015016e40288f51272234432c894880a31404005404f8b720bcc23e80431749006627e800a801b1fec0c7884e8017018c005800d00c6120c027801903b2060418981fb02c60a8200cc063001a120c00c800d009e0c4c0c085b50b8219440fd81dd0eba07e2027c04f00a2018c00680730906016c1504073809e003400c806309060252028c08105850036006807304810036028845d001901ce109824a8087147c021405b85820064189805b03fa147c039405b85820064189819500b6149c15c851f0685006600c807b04a9025612582d9054102060d1800c80f7006403d40738b8219cc37091d507160c8a02dc05b003201cc03dc071031101ce2da82bf0fd207e4038c48300c5016e2da82bf0032003413682852736301c13940539cd644d40a6913c80a30c4c0cc82a880330064006807b03cd00662798018808706647a1401b8a66151200cc0630032002e005818c8033003403d82ed057e0abc006807b0611003602180510396003400d829902ea0b0400c82ad0dc247540d2825c80a3006c00680530532006c00c82ad00a201c402d821b050101c618d82a680b749a422286a926d2197c2da855304b64c7c13d40518086006c00c827f048209cc028825880a7006c00c800d05fe049c14c82fd00b601462da82ad0449010e021801b001600640ce82e5000e014463c816d0a7a1e0a028c043001a040400d8477059e002c00c800d033a0b9461f80fd0dc6033a021d4090016006c00c819d05ca0c4c00382d706963d2c3828ee1060a0d1416f400d80360064006819d00a200340c282ad0086006c00c800d00a201c417381f5022613cc1764051801a006c00c805303390036028807100360064006818b066a09ca006c00d003600640388d1d055a1b8434086e71f06475438786d100e60bfc0939009263e0b1c17e82431d9607ac2ce8236801b014415681cb0fce0032039c2ad0fce0802028c05100e2002c00d800708f20c4a028c071001606a400d80071e92006418982ad04ee4efc32d836b03d647e416b83f3210601cc1e6871f00a101ce00d80190e0a0c1476e40718036006413d85b5055a01c40058007027501c60fc827b090209fa036c5b507fe163c2f440438582170432f831880370254039806d0036010c15685bb0dfa4a2c9938679048e1f9c0388233010209da038c2ad0fce16ec38186a70dfa4a2c9938679048e01c48e48445061602041204071849602040fd406d80e601b40ef81e9001901b600d809500e6010c156806d00e208cc054833b03d9) (ReplayFast.packedGroup 6 0x46c030813d001501a610e813b09460862025c47d09060162023c219024d00de467882d01920e9a017c0330222040424c802f00a20252017c04b000e00dc028803302220404046803303e2044407e8c0f083e01a40178489201500be088841f00a200cc0f8802f03e603f4037807d022e0714023911909da080a03ecc0f1cba06fc0a88e4880df044420f805100ae039406a803303e200bc07981f301fa303c1188151008e385c714830f02be20a4181826919c5011e0e08489202d00de0198051022203f408081f1005e07cc6078e89006e4584023841f00d242740e0815121ad01a626a8160806f04440198101066200dc017404b80a200cc08880fd020200bc0f9840d00823a240238037806e01ba023c859213a070409890d6805f0444019810100a203f4607802f008e012c0f8818d19ce01a43ac404b822200cc0808d5f006d011e01780510f06011c05481190f0600cc0f98047119e0c0c32e86a7005e02a409681110202014407e8e892096106c03e8f54808f1e0c0888033020200dc09680f301fa303c0238e8920963f2c04080b7028e04fc02540818066040482580f31f9604b40a4814100973c6c7ff8cfd018217ea023c051005e010402b890e805f00640288033022203f408080810222035401981f30202013c24d805b00a203cc1989373008e145c039804b23aa00bc1318303021e074a025c043009e126c33d804b021e22dc455808f02f9012e048804f093608640e7822f1f82081c81e4047822200cc080804f093603540f9805b0662010c2da87630dc100de0398037006607cc28b80190a4e37ec04c40378066044402881f3037a064c01980fd026607c40f98c0f046e012c268804706960c7429f85270a96216c1868037033e045c71c419380a200cc08880fd0662037c04881d5000d063624c80510066044407e80df03e600640398091037a08fc378924f181e43240c68ce704560d9410b914c80df0144088808d003201ba046c03301fa020606f8073012101be0288033022203f406f807306d200cc0f98073037a03f411f80df011a0f8c10b806f03a2064c11b80811d1238a47398e8b0bb2122402c418d859602dc0318141031908fe0e7823f22c245340ff8041042508fe0e7823b22aa02ec739423b83fe035c104408181762fbc04042379cf20c84864422f839e459c1199154840f10cc244892083270b242de80490a5e322c10387bb071a050405b40818066064c84e40038006020202dc00300b50036001800c801708bc005403d807a002a09cc0030271046e08d800a833f000c0cf423380061a7a114c3c10015089e0018668844b000c1d6421d80060ca2026c04d0015086e00187648433000c3b8417982f2002a10bc0032605084e00182d48423000c1f0420fa48e002a105c72d001500ee001803a8413000c2b642058006187a100c00305b507fe00187e083a3000c0e841fd800652b20fdc003135507e6001918683ef49e400541f5a4ce002a0f9c29d001507c62d6800a83db16ac00541eb8b36002a0f4c5990015079e0018afa83bf000c47a41c78006071a0eec003109d073e00182f08397000c57741c380060bba0dbc00305e906a60018af8834f000c4ff41a5800623ca0cac00311ed064e2d7800a831316c40054185800625fa0bec003115d05ee00189fc829b000c57f412188da002a088c00b0a020002069cba508fe2e52000c00b006616bc126811102423e0408b8e030fd6361c07b8f410002021c78f8435029a013c21480d3081204947978489041d05360058033049a04847c081171c06044414e8d8d1ece04c410f8f588263002c0db81bd09ea1f12090c11100e6485a088c00b1ef6093405d8e030fd601d47c084f9249e05f2081c0dd069503960018188806f405c71481c3205100ce0058501006600dc89d40338006002c0888c1f020600140198467188e087c88391a5133d00de0058033006e02244c38e69030a04442338357029a08642479234806f002c27e800b0066044423392350a5e067489991b903c244ec085831501f203fc3f5803f1f763dc478490350342029c01b8daf02d60392081c00b006613e490e4033801613f40059083022211ac0198f1302060d8c49181911165040e0059083006604442358f13016612040e740338066441c00584f9043a43ac10f9311000900ce00581111b4600cc78487eb0416082408183a3000a02dc27c81b90492008c0ba4033801607848418111006613e411e812101f203fc77a80651f763dc481a91330022004c0538daf03720d9c300800522760c549844121801604442338103074600140dc80230f8a05d2081c00b0222119c0814111801613e48a281210262044473441318242033c1b380891c6d048689d800b0006451408b8e6900ea44cc6c691070b62361c2cd89ab044244a2088c0bb242e44ca06ec4670015010e495804304262502021cdfb0032252428f80430f6e00644a4851f008603741e9891c81bb002c00c894903322544250866d11b209144958597042102ae235800a8087202c162800b0e5a23644958063008613e44a64059801613f45eb8199001602ac5ce84fd17ae1cb427c894114922f7419687b900b206b436687888157002c27e8bd70152035c4a0818f01a21b1c36486a70cbe4f4c12e8a490ab2166c14e8f110829024602792170241))) (q (ReplayFast.packedGroup 6 0x649958017041a09ac29b81b7006e0be408f8049020900ae03180010032013411e817504d6050c07381410209009e00c80010206009400181bd1caa150c019800103da14fc10d80051846042c01381d1041e0d9c0318001249e05fc078815b03821e9c15d8386804f493c0cb8063025e1df408e83068007000406e8017024200641a5802b0152009c04e81fb037a00141ea8063067e008c00140278002037400b802502421fac00c834b005602a4096898700ca004401381bb000a0f5419f902f1e0a41fc0c88d108057048c0ed8032804b000406e8019002e01cc015803d007e01040038001088609140298ef3022a0092029c04703b22e92023c0e501d20992020c03f0002110c00381d9149e07640128481145500fe0008443000e010c02d85b501ae487c20d85190d52197c18188d4807b00ac0398017037a00140178007006303243ff8363160500be002802f000e03245818829090220da017c1ad04ca04a4240810c80570484000402594824fcc5ca401d82da398200bc0ab0001002e1668e6080030144000800b006100062a18000801700040398e4f0032048c1f883f90016038c24a400180e600640198051002e007401780010082009402a803d03a6080416e827d0de20d2c8919135042e054c1b4912e803b00c40158ef5003900960198051005e005c0008041007a006403880b28003261c3f992150d0600fc0008024808342140a980672102485c83f402f80aa01440174037800a079401b8204805f01cc023812300660104017809d1dea054c0338058808f01cc02980170066393c00580190a86149c29b8189006235c42b583f101c60d2c65680cb06aa073c72a804680a7015402b81bc8017002c029403d80a2017c01e818903d200ba02fc03d00be150c019405f80e600f40338153002e027477a805980ca2bcc897403d807a015e0f48188807b006401e804317d206240f58a511fe22fc201ec03d037a01560f58188807b00f4028804182461264018403d807a014429b8017006500f60218e55006e0064028835c806f001405780ad09b63c72018c0310056048c019801d006e018a00ec15300ce06240f5912f019e085c00e4037805600c4091803302a606240f580730032361c02e81fb0656121c0014031805600640398189002e15ac0f580331c9e002c0de8113041a32b45f38005036e013c69d80ef0342049c031815d1caa09a422c8042805701cc028818903d600bc884802b0a6e1e04019913d002e056489a8d8703f60884895402f80a2150c0198017013a3bd40329135002605643a3402b80a200bc00b80331c9e014c0c481eb005606f4089820d00aa013c62481b714fa234a017c0510032048c01985450a4e04cc84281db1e2500ae47e8c691f29008e891910105f640ba00bc023002e017413a913c8047008c03380611cc5008e89a80bf1cd5007e0ea81db015100760a9912f07c620842438058802f054c09e8e6a8017002c73280bb225d002e03a81171cc50006011801f003a004404380890016027c04e8097003201cc1b2806903f606f401b80fd01ee00f42c5802f00561e7402b8001002e00c4020403d801600dc07e804f007a10ba01bc019031215ac01b804f195a109a01bc00b00e6022404f801f010e01a4077810903f6008c1b280190b1600dc00f80870016027c0118011003a1e7402b80d903f60be2018c06702a6123401840578936174c75d81f880630b4c00f8011006202a417c80d900ae01ac02f81311eed01ae054805700be3d947ab82fb04d205ea02fc9630192059c77f8c7118b1015ea2d8fc4808308ac11090b2802f005c110902a802f054c11590148003002c04f80010456405a000c00b012e027404f80011de23c6c7808eb104d20bec0e3804102f50006005809f0002004400b803104423532018c1d700ae02a200bc031026a002c04e809f02d6516c02f8167014e336c93280170c663164889405f9f963f2403a8fc6806f04e4015402f805607fc11d802f03ae0842017c221222900ae015915322aa05648a7402b8056454403a914c8057019c0a9914a801700ac035800b0112008c0398365010e007c0088037003200bc2a5812504ce0d3c09d822100dd00de015820b03f500ae005801f002200ac16580d9006e09e40fd403780321f14044802300e60d9409d800b01be00ac165801f00220364164819d013601aca22803704ce017c3048eb900fa01ec4024037801601cc00c802b01020624164819d056600dc0c181f3037900de005802b0596007c1598089004601cc1b280190f8a037c1648537005e02040c4801101b2067404d806b0b7a03ec0f98037000e01043c88df70f3e067c1374037833a01640548f13006e01f416e81a480570224011807306ca00643e280df013600bc035800b010e007c008802b011a1ed43cd87a90249023603481fa8103021c0f581f10fd901ae044802300e60d9405080df003232b2005c00b00d307ac0f9818880170064044802300e60d94005802f87f2029406f400b810e01cc044801f01de008c1b28107018601a401780df00161f1424580d500c601640d5821300d6068a034c01f010e03bc03981bd0386022401183650022028404d803d027601a4653806304221254025407d861a1e4408b80751c6501be0378c2500ea02ec72c406f9cae444408b91148017) (q (ReplayFast.packedGroup 6 0x14001800700220024007800d01c20002003c003001e001c5f48a5100863dd40c7865b0d8a0342003c00f000a000c00580131286001c122928323c606fc05a4013801e002c00280d70026063c03c4013801e000c46982452506087c05a40018002287a008c00116e900360008916801300045c040078006006a002c051000a000c03981870329001600180730351000e007800d000a0024001801d0032069c0d684d90022018c3db800702990046031814d037a028c0b4800788fe072a002c019000200140048003038e00740ee80c912da19540008245038e13640a68047004601b2002c003003a0082001c019001e001c004801d0022004c0fa882f000a000a009c011000e00740fa889e8023003c004801d002614c40088076802700745eb801d275d001e0008007003a0064009800f149e16540318325094a2fb2009c001000e00742da801323fa1a044b6800f0032022a009c5310032007438791d9001e01c45154009801a007400a80430032002400788d0801300640ef853103c247648f1870f23fa0c0c01a80c700c600242008016801b000400e800d0026001c02180190b6a2014064800f1d220262009c01d0032007c4e981850026003c4af401f803a003400c818b001e0094013801f149d009e11a818b00324024672865b113e0dac6054025801e062c00e8019029a069c07285b50a6209c4011c4a503cd007e1e3882e801b003c0068043003a00644e9814d0fca293a006c01d0b1a14c400f801903be22e400788d1001a4a0c8f181ef19b9007e00c8023003e14c42c6801d001e367c4af8215046a27ac15582cb05a6009412e8243057a018c0e6918a804b16d4390402180320082011c019003a007c010c00f034d007e29885b5003a09140d680b50032095c0c240158002005400ec51f003a063c042401d8002007400f80630472246200fc01d005a000448e401d805a033402140178a621b3c26440138a6200460d682dd23b216443888557143500360ef82dd11a10006028804f003200040658c0700c601cc007828900960bcc07280d3001a11fc22c8921010626b2006c0e5001e010c51986b113690006007805101ba013c0068485039e007459d80110002041c1068c488023004c006801d039e2cec1dc82250022005a00ec063003e0032009c011009e00340e78427085e15c42bc80630026007400fc47d0421007659d817702750036028800d00e6081400c8209093e08cc1088593033206bc35f86c90d3a197c26e8531033609740c78218801b01cc00e8265180e03940d58a29173a091c298800d055500760288c070096018a00bc019026d002e03980170a62002c5f285310352146c06d400b802e14c400e81950016252a00ec0170a3e16d48d68f74802f14c400b801b80e6292a00bc53100e616d467988d280030c7c000401381fa0002008c1f10001003e0f98000801b06c411185908017146406d4005800200340f9818f105e091416e8073054a22642c8852d1135000e8f1822319c9000600080ab00e600640018001001e00142a18c23001603740f5801102e63952008c0010242037400281130a6e1bc402187250a6244da002c003000204840078c23001603740f580330022004c02e878102de056c05c8287000a006400b81c1003e398a00bc00101ba048437888210085004e0008121001e042c06e811280230004090800f18460374008801306d2044c08540138006089c0bc401180060004090800f184603740f5824f02de0a4c085945b0371003e00080dd000607ac07c828b001e093c0fb82930d6a06e2007c003000203e40f5800f052215cc0bc400f801e07f40008121044e0fec75b8065002206e40028369003614e41168180801f002c00081210fd6000c07c81fd1d6e0194008801903d606e4149873b0026089c07f80dd0b9e17440aa80bd0a4e14fc1df81c900c606cc0a280eb0e2d002e00c800f00020374090800303d648d4297932b06ce00e4085800b026603d42a1814f004200440dc8011002e0072010c001000614bc0f5932b0072308c64580dd0816078a00ec66b02ae1204095400f8002037425d8c8b0a5e102c00084bb000614bc0f5932b0072308c06281b9000612ec297800103d64cac01c8c230242037491a83670216150c0f18045003a031400580f501da04cc00b800f007600840fe822707f50086195802301ae3daa00ec1eb049e05c200bc045033a000c0f582d101623324014864c8017000c000852f03d64cac01c8c231916041400181eb02ca487439d400380020484031801d00e6000c00081bd000a4a8407a80f9015603740058019002e052c017816300810076010801d00c500860398001037a001405580dd0032001c018803e803b00040558003254203d407c80dd00e6002c00c814b002f007400b810a803b08a408980e6802f30bc0da400b86ce0da4010809301dd000e03980010242000c01280170032009c02185b5005600dc01e800b0de241fc789848100fd002e2a581cf04320074005403d8032040c00040378032308c09681e118f6083c1a586f11cc604140a480368057009c0128003003206f40028c23025a00040ce852f03c231ec02686f11cc600ac69b803792f23c12015c21f2201009e00b8025000600640de8c230002009c0ce852f0a4e083c026802b006e042c6628544806f) (ReplayFast.packedGroup 0 0x28801900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37226 : (runProg 6 (evenMask 217) (s37226,get4 s37226 0) p37226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h15 h23 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h102 h107 h109 h116 h117 h120 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u87 := (R u23 Z1129 23)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37226 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4913 u84 84) u109 109),(R Z7398 u80 80),(R u1 Z5 1)⟩,⟨Z1108,Z5438,Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z5956,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z6741,Z3372,Z3372⟩⟩,⟨⟨(R Z298 u102 102),(R Z5027 u107 107),(R Z7524 u28 28),(R Z298 u102 102)⟩,⟨Z1377,(R Z5547 u117 117),Z1377,Z1377⟩,⟨(R u47 Z2407 47),Z6126,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3620,Z6864,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5129 u84 84) u107 107),(R Z7689 u28 28),(R u76 Z588 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5643 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6322 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3875,Z6987,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z856 65),Z5242,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z5782 u127 127),Z1836,Z1836⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6502,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4388 u107 107),Z7153,(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4952,(R Z7430 u80 80),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5469 u117 117),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2173,(R Z5990 u28 28),Z2173,Z2173⟩,⟨Z3445,(R Z6780 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z370 71),(R Z5047 u117 117),(R Z7568 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5567,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6180,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z6894,Z3708,Z3708⟩⟩,⟨⟨Z637,(R (R Z5158 u84 84) u107 107),Z7723,Z637⟩,⟨(R u65 Z1694 65),(R Z5674 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2790 62),Z6366,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4068,Z7054,Z4068,Z4068⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5271,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1856 116),(R (R Z5803 u107 107) u117 117),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z3071,(R Z6550 u28 28),Z3071,Z3071⟩,⟨(R Z4484 u109 109),(R Z7205 u28 28),(R Z4484 u109 109),(R Z4484 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4975 u117 117),(R Z7461 u80 80),(R u65 Z65 65)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5488,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2213,Z6034,Z2213,Z2213⟩,⟨Z3503,Z6809,Z3503,Z3503⟩⟩,⟨⟨Z436,(R (R Z5072 u84 84) u127 127),(R Z7596 u28 28),Z436⟩,⟨Z1497,Z5592,Z1497,Z1497⟩,⟨Z2579,Z6230,Z2579,Z2579⟩,⟨Z3776,Z6925,Z3776,Z3776⟩⟩,⟨⟨Z685,(R (R Z5177 u84 84) u127 127),(R Z7754 u28 28),Z685⟩,⟨Z1740,(R Z5694 u117 117),Z1740,Z1740⟩,⟨(R u120 Z2920 120),(R Z6412 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z4142 u84 84),(R Z7077 u80 80),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z973,(R (R Z5291 u109 109) u127 127),Z973,Z973⟩,⟨(R u38 Z1925 38),(R Z5826 u109 109),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6608,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨(R (R Z4590 u107 107) u109 109),Z7260,(R (R Z4590 u107 107) u109 109),(R (R Z4590 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z4997,Z7501,(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5514,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u76 Z2281 76),Z6080,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3572,(R Z6839 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5107 u84 84) u109 109),Z7639,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u23 Z1564 23),(R (R Z5624 u107 107) u127 127),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R Z2637 u52 52),Z6268,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,Z6951,Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5217,Z7808,(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5762 u109 109),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2951 121),(R Z6456 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4228,Z7114,Z4228,Z4228⟩⟩,⟨⟨Z1076,Z5419,Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R (R Z5849 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6688,Z3319,Z3319⟩,⟨Z4668,Z7308,Z4668,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4919 u84 84),(R Z7404 u80 80),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1116,(R Z5445 u107 107),Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z5966,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3412,(R Z6749 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5032 u109 109) u117 117),Z7532,(R u71 Z322 71)⟩,⟨Z1384,(R Z5552 u107 107),Z1384,Z1384⟩,⟨(R u47 Z2461 47),Z6134,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3651,Z6874,Z3651,Z3651⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5134 u84 84) u117 117),(R Z7693 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1654 u128 128),(R (R Z5649 u117 117) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,(R Z6332 u80 80),Z2731,Z2731⟩,⟨Z3879,(R Z6996 u28 28),Z3879,Z3879⟩⟩,⟨⟨(R u26 Z873 26),Z5248,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1844 u52 52),(R (R Z5789 u107 107) u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z3021 57),Z6516,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4404,Z7163,Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4957 u107 107),(R Z7439 u80 80),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5474 u107 107),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2185,Z6000,Z2185,Z2185⟩,⟨Z3454,(R Z6788 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z392 1),(R Z5056 u127 127),(R Z7578 u28 28),(R u1 Z392 1)⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨(R u57 Z2522 57),Z6188,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3715,Z6900,Z3715,Z3715⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5163 u84 84) u107 107),(R Z7736 u28 28),(R Z650 u109 109)⟩,⟨(R u65 Z1701 65),(R (R Z5679 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),Z6378,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4086 u107 107),Z7059,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u23 Z922 23),(R Z5276 u127 127),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u116 Z1860 116),(R Z5809 u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6566 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4498 u117 117),Z7220,(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4981,(R Z7470 u80 80),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5493 u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2245,(R Z6042 u80 80),Z2245,Z2245⟩,⟨Z3512,Z6813,Z3512,Z3512⟩⟩,⟨⟨(R u26 Z459 26),(R Z5092 u84 84),Z7607,(R u26 Z459 26)⟩,⟨(R u126 Z1535 126),(R Z5609 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2585 u58 58),Z6238,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3783,(R Z6933 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z696,(R (R Z5182 u84 84) u127 127),(R Z7765 u28 28),Z696⟩,⟨Z1758,(R Z5701 u127 127),Z1758,Z1758⟩,⟨(R u57 Z2939 57),Z6422,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4162 u84 84),(R Z7085 u28 28),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5296,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1934 38),(R (R Z5831 u109 109) u127 127),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u126 Z3204 126),Z6632,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4616 u107 107),Z7273,(R Z4616 u107 107),(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5012 u107 107),Z7506,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,Z5519,Z1358,Z1358⟩,⟨(R u76 Z2286 76),Z6100,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3579,(R Z6843 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z520 76),(R Z5113 u84 84),(R Z7646 u28 28),(R u76 Z520 76)⟩,⟨Z1582,(R (R Z5628 u109 109) u117 117),Z1582,Z1582⟩,⟨(R u116 Z2646 116),Z6280,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3854,Z6955,Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z5223,Z7826,(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z1816 u107 107),(R (R Z5767 u109 109) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2955 121),Z6468,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4252 u127 127),Z7124,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩,⟨⟨Z1082,Z5424,Z1082,Z1082⟩,⟨(R u38 Z2041 38),(R Z5856 u127 127),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3325,Z6715,Z3325,Z3325⟩,⟨(R Z4692 u127 127),(R Z7322 u28 28),(R Z4692 u127 127),(R Z4692 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4925,(R (R Z7413 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z1123,(R Z5450 u117 117),Z1123,Z1123⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨Z3422,(R Z6754 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z329 71),Z5037,Z7542,(R u71 Z329 71)⟩,⟨Z1390,(R (R Z5558 u107 107) u127 127),Z1390,Z1390⟩,⟨Z2491,Z6146,Z2491,Z2491⟩,⟨Z3675,(R Z6886 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z609,(R (R Z5149 u84 84) u109 109),Z7705,Z609⟩,⟨(R (R Z1658 u80 80) u128 128),Z5665,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2743,Z6352,Z2743,Z2743⟩,⟨Z3883,Z7011,Z3883,Z3883⟩⟩,⟨⟨(R u26 Z882 26),Z5252,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1848,(R (R Z5794 u107 107) u109 109),Z1848,Z1848⟩,⟨(R u57 Z3031 57),Z6532,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4446,(R Z7189 u80 80),Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4961,(R (R Z7446 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1182,(R Z5479 u107 107),Z1182,Z1182⟩,⟨(R u47 Z2194 47),Z6010,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3470,Z6797,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z418 65),(R Z5063 u84 84),Z7583,(R u65 Z418 65)⟩,⟨Z1475,Z5579,Z1475,Z1475⟩,⟨(R u121 Z2541 121),Z6198,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,Z6912,Z3733,Z3733⟩⟩,⟨⟨Z654,(R (R Z5167 u84 84) u109 109),(R Z7742 u28 28),Z654⟩,⟨Z1712,(R Z5685 u109 109),Z1712,Z1712⟩,⟨(R u23 Z2843 23),Z6398,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨(R Z4108 u117 117),Z7064,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5281 u107 107) u117 117),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u116 Z1864 116),(R (R Z5816 u107 107) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z3120 u128 128),Z6580,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4554 u107 107),Z7241,(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4986,Z7490,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5502 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨Z3534,Z6823,Z3534,Z3534⟩⟩,⟨⟨Z473,(R Z5096 u84 84),Z7614,Z473⟩,⟨(R u126 Z1546 126),(R Z5613 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2598 116),Z6248,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3789,(R Z6938 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5189 u84 84) u117 117) u127 127),Z7777,(R Z702 u80 80)⟩,⟨Z1762,(R (R Z5753 u107 107) u109 109),Z1762,Z1762⟩,⟨(R u57 Z2943 57),Z6430,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4184 u84 84),Z7096,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨(R u23 Z1027 23),Z5301,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R (R u38 Z1945 38) u46 46),Z5838,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u126 Z3208 126),Z6650,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R (R Z4636 u109 109) u117 117),(R Z7295 u80 80),(R (R Z4636 u109 109) u117 117),(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5017 u117 117),Z7513,(R u38 Z267 38)⟩,⟨(R Z1365 u28 28),Z5525,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u47 Z2310 47),Z6108,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3594,Z6849,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5119 u84 84) u109 109),Z7656,(R u76 Z574 76)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5633,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2665,(R Z6300 u80 80),Z2665,Z2665⟩,⟨Z3861,Z6966,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z840 65),Z5230,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5772,Z1820,Z1820⟩,⟨(R u121 Z2959 121),Z6476,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4336 u107 107),(R Z7132 u28 28),(R Z4336 u107 107),(R Z4336 u107 107)⟩⟩,⟨⟨Z1092,Z5429,Z1092,Z1092⟩,⟨(R u120 Z2064 120),(R (R Z5865 u117 117) u127 127),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3339,Z6731,Z3339,Z3339⟩,⟨(R (R Z4720 u117 117) u127 127),Z7339,(R (R Z4720 u117 117) u127 127),(R (R Z4720 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4931,(R Z7419 u80 80),(R u65 Z27 65)⟩,⟨Z1127,(R Z5465 u109 109),Z1127,Z1127⟩,⟨(R (R Z2161 u46 46) u58 58),Z5982,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3428,Z6760,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z363 71),Z5042,Z7551,(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),(R (R Z5562 u109 109) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6172,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3691,Z6890,Z3691,Z3691⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5153 u84 84) u117 117),Z7713,(R (R Z625 u5 5) u15 15)⟩,⟨(R u1 Z1672 1),Z5670,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2777 62),Z6360,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z4052 u84 84),Z7022,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z909,(R Z5257 u127 127),Z909,Z909⟩,⟨(R u116 Z1852 116),(R (R Z5798 u107 107) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z3046 121),(R Z6542 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4466 u127 127),(R Z7197 u80 80),(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4966,(R (R Z7452 u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1222,(R Z5483 u109 109),Z1222,Z1222⟩,⟨Z2204,Z6026,Z2204,Z2204⟩,⟨Z3488,Z6801,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z427 65),(R Z5067 u84 84),(R Z7590 u28 28),(R u65 Z427 65)⟩,⟨Z1487,(R Z5586 u127 127),Z1487,Z1487⟩,⟨(R Z2556 u117 117),Z6212,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3760,Z6921,Z3760,Z3760⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5172 u84 84),(R Z7748 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u38 Z1724 38),(R Z5689 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6406,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4130 u84 84),(R (R Z7072 u28 28) u80 80),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5286 u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5821 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6598,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4566,(R Z7251 u28 28),Z4566,Z4566⟩⟩⟩,⟨⟨⟨Z141,Z4992,Z7494,Z141⟩,⟨(R Z1282 u90 90),Z5509,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2264 u12 12),(R Z6064 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3566,Z6832,Z3566,Z3566⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5101 u84 84) u127 127),Z7629,(R Z491 u90 90)⟩,⟨Z1557,(R Z5618 u107 107),Z1557,Z1557⟩,⟨Z2613,Z6258,Z2613,Z2613⟩,⟨Z3806,Z6946,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z745 71),(R Z5213 u107 107),Z7799,(R u71 Z745 71)⟩,⟨Z1767,(R (R Z5757 u107 107) u117 117),Z1767,Z1767⟩,⟨(R u57 Z2947 57),Z6448,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4208,Z7102,Z4208,Z4208⟩⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5306 u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2007 71),(R Z5843 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u47 Z3231 47),Z6660,(R u47 Z3231 47),(R u47 Z3231 47)⟩,⟨Z4650,(R Z7300 u80 80),Z4650,Z4650⟩⟩⟩,⟨⟨⟨Z294,(R Z5022 u107 107),Z7517,Z294⟩,⟨Z1373,(R Z5531 u127 127),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6116,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3615,Z6858,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5123 u84 84) u117 117),Z7672,(R u76 Z581 76)⟩,⟨Z1606,Z5638,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6310 u28 28) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3866,(R Z6982 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z849 65),(R Z5238 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z6494 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4356 u117 117),Z7146,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5434 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2076 120),Z5899,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3353,Z6735,Z3353,Z3353⟩,⟨(R Z4907 u84 84),(R Z7357 u28 28),(R Z4907 u84 84),(R Z4907 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4914 u84 84),(R Z7399 u80 80),(R u1 Z6 1)⟩,⟨Z1113,(R Z5439 u117 117),Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z6743,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5028 u107 107) u127 127),(R Z7526 u28 28),(R u71 Z318 71)⟩,⟨Z1378,Z5549,Z1378,Z1378⟩,⟨(R u47 Z2413 47),Z6128,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3642,Z6865,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5130 u84 84) u109 109),(R Z7690 u28 28),(R u76 Z592 76)⟩,⟨Z1633,Z5645,Z1633,Z1633⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6326 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3876,Z6988,Z3876,Z3876⟩⟩,⟨⟨Z859,(R Z5243 u117 117),Z859,Z859⟩,⟨(R Z1839 u52 52),(R Z5784 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3018,Z6506,Z3018,Z3018⟩,⟨(R Z4392 u109 109),Z7154,(R Z4392 u109 109),(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4953,(R (R Z7434 u28 28) u80 80),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5471,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2177,(R Z5992 u28 28),Z2177,Z2177⟩,⟨Z3446,(R Z6782 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R Z386 u80 80),(R Z5050 u127 127),Z7571,(R Z386 u80 80)⟩,⟨Z1447,(R Z5568 u117 117),Z1447,Z1447⟩,⟨(R u57 Z2515 57),Z6182,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3710,Z6895,Z3710,Z3710⟩⟩,⟨⟨Z646,(R (R Z5159 u84 84) u107 107),(R Z7733 u28 28),Z646⟩,⟨(R u65 Z1695 65),(R Z5675 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6368,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z4074,Z7055,Z4074,Z4074⟩⟩,⟨⟨(R Z915 u90 90),Z5272,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1857,(R Z5805 u107 107),Z1857,Z1857⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6552 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4486,Z7210,Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4977,(R Z7463 u80 80),(R u65 Z66 65)⟩,⟨Z1235,Z5489,Z1235,Z1235⟩,⟨Z2242,Z6036,Z2242,Z2242⟩,⟨Z3505,Z6810,Z3505,Z3505⟩⟩,⟨⟨Z440,(R Z5088 u84 84),Z7598,Z440⟩,⟨Z1498,(R Z5594 u117 117),Z1498,Z1498⟩,⟨(R (R Z2581 u52 52) u58 58),Z6232,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3778,Z6927,Z3778,Z3778⟩⟩,⟨⟨Z686,(R Z5178 u84 84),(R Z7755 u28 28),Z686⟩,⟨Z1746,Z5696,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6414,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R Z4150 u84 84),(R Z7078 u80 80),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z976,Z5292,Z976,Z976⟩,⟨(R u38 Z1928 38),(R (R Z5827 u109 109) u127 127),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z3197 126),Z6610,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4594 u107 107),Z7261,(R Z4594 u107 107),(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4998 u117 117),(R Z7502 u28 28),(R u76 Z182 76)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5515,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,Z6082,Z2282,Z2282⟩,⟨Z3574,(R Z6840 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5108 u84 84),(R Z7643 u28 28),(R (R Z517 u3 3) u12 12)⟩,⟨Z1566,(R Z5625 u109 109),Z1566,Z1566⟩,⟨Z2639,Z6272,Z2639,Z2639⟩,⟨Z3835,Z6952,Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5218 u117 117),Z7811,(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R Z1813 u107 107),(R Z5763 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2952 121),Z6460,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4236,Z7120,Z4236,Z4236⟩⟩,⟨⟨Z1077,Z5421,Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5852 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,Z6698,Z3320,Z3320⟩,⟨(R Z4670 u127 127),Z7309,(R Z4670 u127 127),(R Z4670 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4920 u84 84) u127 127),(R Z7406 u80 80),(R u65 Z19 65)⟩,⟨Z1118,Z5447,Z1118,Z1118⟩,⟨(R (R Z2131 u107 107) u109 109),Z5968,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3413,Z6750,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z324 71),(R Z5034 u109 109),Z7535,(R u71 Z324 71)⟩,⟨Z1386,(R Z5554 u107 107),Z1386,Z1386⟩,⟨(R u47 Z2463 47),Z6136,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3653,Z6877,Z3653,Z3653⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5136 u84 84),(R Z7696 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5652 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2735,(R Z6334 u80 80),Z2735,Z2735⟩,⟨Z3880,(R Z6997 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u26 Z875 26),(R Z5249 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1845,(R (R Z5790 u107 107) u109 109),Z1845,Z1845⟩,⟨(R u57 Z3022 57),Z6518,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4408 u117 117),(R Z7173 u80 80),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4958 u109 109),(R Z7440 u80 80),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5475 u107 107),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨Z3456,(R Z6789 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z396 1),(R Z5058 u84 84),Z7580,(R u1 Z396 1)⟩,⟨(R Z1469 u30 30),(R Z5573 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2524 57),Z6190,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3716,Z6901,Z3716,Z3716⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z7737 u28 28),(R Z651 u109 109)⟩,⟨(R u65 Z1703 65),(R Z5680 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z6380,Z2825,Z2825⟩,⟨Z4094,Z7060,Z4094,Z4094⟩⟩,⟨⟨(R u23 Z924 23),(R (R Z5277 u107 107) u109 109),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u116 Z1861 116),(R (R Z5810 u107 107) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z3105 116),(R Z6568 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4500 u117 117),Z7222,(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4982 u107 107),(R Z7479 u80 80),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),Z5494,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,(R Z6044 u80 80),Z2247,Z2247⟩,⟨Z3515,Z6814,Z3515,Z3515⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5093 u84 84) u107 107),Z7608,(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),Z5610,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6240,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3784,(R Z6934 u80 80),Z3784,Z3784⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5183 u84 84) u117 117),Z7769,(R Z699 u80 80)⟩,⟨(R Z1759 u102 102),(R Z5703 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2940 57),Z6424,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4168 u84 84),Z7087,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5297 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1936 38),(R (R Z5833 u109 109) u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 Z3205 126),Z6634,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R Z4618 u107 107) u127 127),Z7283,(R (R Z4618 u107 107) u127 127),(R (R Z4618 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5013 u109 109),Z7508,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1361,Z5522,Z1361,Z1361⟩,⟨(R u76 Z2287 76),Z6102,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3589,(R Z6844 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5114 u84 84) u127 127),(R Z7647 u28 28),(R u76 Z522 76)⟩,⟨Z1585,(R Z5630 u109 109),Z1585,Z1585⟩,⟨(R u116 Z2648 116),Z6292,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3858,(R Z6961 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z811,(R Z5227 u109 109),Z7829,Z811⟩,⟨(R Z1817 u107 107),Z5768,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),Z6471,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4316,(R Z7128 u28 28),Z4316,Z4316⟩⟩,⟨⟨Z1083,Z5425,Z1083,Z1083⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5858 u117 117),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3331,(R Z6716 u80 80),Z3331,Z3331⟩,⟨(R Z4696 u117 117),Z7332,(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4927,(R Z7415 u80 80),(R u65 Z23 65)⟩,⟨Z1124,Z5452,Z1124,Z1124⟩,⟨Z2151,Z5976,Z2151,Z2151⟩,⟨Z3424,Z6756,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z331 71),(R Z5038 u117 117),Z7545,(R u71 Z331 71)⟩,⟨Z1391,(R Z5559 u109 109),Z1391,Z1391⟩,⟨(R (R Z2501 u111 111) u128 128),Z6148,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3677,Z6887,Z3677,Z3677⟩⟩,⟨⟨Z618,(R Z5150 u84 84),Z7707,Z618⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨Z2744,Z6354,Z2744,Z2744⟩,⟨Z3884,Z7012,Z3884,Z3884⟩⟩,⟨⟨(R u26 Z884 26),Z5253,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1849,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1849,Z1849⟩,⟨(R u57 Z3032 57),(R Z6534 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4450,(R Z7191 u80 80),Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4962 u117 117),(R (R Z7447 u28 28) u80 80),(R u1 Z41 1)⟩,⟨(R u23 Z1187 23),(R (R Z5480 u107 107) u127 127),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R u47 Z2196 47),Z6012,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3471,Z6798,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5064 u84 84) u107 107),Z7584,(R u65 Z421 65)⟩,⟨Z1481,(R Z5580 u127 127),Z1481,Z1481⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,Z6918,Z3735,Z3735⟩⟩,⟨⟨Z657,(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z7743 u28 28),Z657⟩,⟨(R u38 Z1713 38),(R (R Z5686 u109 109) u127 127),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6400,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4114,(R Z7068 u80 80),Z4114,Z4114⟩⟩,⟨⟨(R Z941 u3 3),(R Z5283 u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1866,(R Z5817 u109 109),Z1866,Z1866⟩,⟨Z3124,Z6582,Z3124,Z3124⟩,⟨(R Z4556 u107 107),Z7243,(R Z4556 u107 107),(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4987 u117 117),(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5504 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6056,Z2254,Z2254⟩,⟨Z3547,Z6825,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z477 76),(R Z5097 u84 84),Z7617,(R u76 Z477 76)⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨(R u116 Z2599 116),Z6252,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3801,(R Z6939 u80 80),Z3801,Z3801⟩⟩,⟨⟨Z703,(R (R Z5192 u84 84) u127 127),Z7778,Z703⟩,⟨(R Z1763 u102 102),(R Z5754 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2944 57),Z6432,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4196,(R Z7097 u28 28),Z4196,Z4196⟩⟩,⟨⟨Z1032,(R Z5302 u127 127),Z1032,Z1032⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5839 u117 117),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u126 Z3209 126),Z6652,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R Z4644 u109 109),(R (R Z7297 u28 28) u80 80),(R Z4644 u109 109),(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5019,Z7514,(R (R Z268 u5 5) u8 8)⟩,⟨Z1368,Z5526,Z1368,Z1368⟩,⟨(R Z2320 u46 46),(R Z6110 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3596,Z6851,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z575 76),(R Z5120 u84 84),Z7661,(R u76 Z575 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5634 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6302 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3862,(R Z6972 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z843 65),(R Z5231 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R Z5773 u127 127),Z1822,Z1822⟩,⟨(R u121 Z2960 121),Z6478,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4340 u109 109),(R Z7136 u28 28),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩,⟨⟨Z1095,(R Z5430 u127 127),Z1095,Z1095⟩,⟨(R u120 Z2073 120),(R Z5868 u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3341,Z6732,Z3341,Z3341⟩,⟨(R Z4732 u127 127),(R Z7353 u28 28),(R Z4732 u127 127),(R Z4732 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4933 u117 117),(R (R Z7424 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z1128,Z5466,Z1128,Z1128⟩,⟨(R (R Z2162 u46 46) u58 58),Z5984,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3430,(R Z6764 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z364 71),(R Z5043 u117 117),Z7556,(R u71 Z364 71)⟩,⟨Z1427,(R Z5564 u109 109),Z1427,Z1427⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6174 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3692,(R Z6891 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z626,(R Z5155 u84 84),Z7714,Z626⟩,⟨(R u1 Z1674 1),(R Z5671 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6362 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z4054,Z7027,Z4054,Z4054⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5268 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R Z5800 u107 107),Z1853,Z1853⟩,⟨(R u121 Z3048 121),(R Z6544 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4474,Z7202,Z4474,Z4474⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4967,(R Z7454 u80 80),(R u65 Z62 65)⟩,⟨(R u120 Z1223 120),(R (R Z5484 u109 109) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u47 Z2207 47),Z6028,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3489,Z6802,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z428 65),(R Z5068 u84 84),(R Z7591 u28 28),(R u65 Z428 65)⟩,⟨Z1490,Z5588,Z1490,Z1490⟩,⟨Z2560,Z6214,Z2560,Z2560⟩,⟨Z3762,(R Z6922 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5173 u84 84),(R Z7749 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,Z5691,Z1726,Z1726⟩,⟨(R u120 Z2914 120),Z6408,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4132 u84 84),(R Z7073 u80 80),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5287 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5822 u109 109) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6600,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4570,(R Z7252 u28 28),Z4570,Z4570⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z4993 u107 107),Z7495,(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R u26 Z1296 26),Z5511,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2267 u12 12),Z6068,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3568,Z6833,Z3568,Z3568⟩⟩,⟨⟨Z493,(R Z5102 u84 84),(R Z7633 u28 28),Z493⟩,⟨(R u23 Z1558 23),(R Z5619 u107 107),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2632,Z6260,Z2632,Z2632⟩,⟨Z3808,Z6947,Z3808,Z3808⟩⟩,⟨⟨(R u71 Z748 71),(R Z5214 u109 109),Z7802,(R u71 Z748 71)⟩,⟨Z1773,(R Z5759 u107 107),Z1773,Z1773⟩,⟨(R (R u57 Z2948 57) u58 58),Z6450,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z4216,Z7103,Z4216,Z4216⟩⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z5308 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2010 71),Z5845,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3233 u64 64),Z6672,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4654,(R Z7302 u80 80),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5023 u107 107),Z7518,(R Z295 u102 102)⟩,⟨Z1374,(R Z5542 u107 107),Z1374,Z1374⟩,⟨(R (R Z2396 u102 102) u109 109),Z6118,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3616,Z6859,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z582 76),(R Z5125 u84 84),Z7673,(R u76 Z582 76)⟩,⟨Z1614,(R Z5639 u117 117),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6314 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3868,Z6983,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z851 65),(R Z5239 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R Z5778 u127 127),Z1829,Z1829⟩,⟨(R u121 Z2964 121),(R Z6496 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4364,Z7147,Z4364,Z4364⟩⟩,⟨⟨Z1103,(R Z5435 u109 109),Z1103,Z1103⟩,⟨(R Z2078 u102 102),(R Z5915 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3355,Z6737,Z3355,Z3355⟩,⟨(R Z4908 u84 84),Z7372,(R Z4908 u84 84),(R Z4908 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4915 u84 84),(R Z7400 u80 80),(R u1 Z7 1)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z5962,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3375,Z6744,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),(R Z5029 u109 109),(R Z7527 u28 28),(R u71 Z319 71)⟩,⟨Z1379,(R Z5550 u127 127),Z1379,Z1379⟩,⟨Z2454,(R Z6130 u28 28),Z2454,Z2454⟩,⟨Z3645,Z6868,Z3645,Z3645⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5131 u84 84),(R Z7691 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨Z1637,(R Z5646 u127 127),Z1637,Z1637⟩,⟨Z2722,(R Z6328 u80 80),Z2722,Z2722⟩,⟨Z3877,(R Z6993 u28 28),Z3877,Z3877⟩⟩,⟨⟨Z864,Z5245,Z864,Z864⟩,⟨(R Z1842 u52 52),(R (R Z5785 u117 117) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3019 57),Z6508,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4396,Z7157,Z4396,Z4396⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4954,(R Z7436 u80 80),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5472 u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2180,Z5994,Z2180,Z2180⟩,⟨Z3449,(R (R Z6783 u28 28) u80 80),Z3449,Z3449⟩⟩,⟨⟨Z387,(R Z5052 u117 117),Z7572,Z387⟩,⟨Z1458,Z5570,Z1458,Z1458⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z6896,Z3712,Z3712⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5160 u84 84) u107 107),(R Z7734 u28 28),(R Z647 u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6370,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4076,Z7056,Z4076,Z4076⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5273 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1858 116),(R (R Z5806 u107 107) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6554 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4490,Z7216,Z4490,Z4490⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4978 u127 127),(R Z7464 u80 80),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5490 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨Z3509,Z6811,Z3509,Z3509⟩⟩,⟨⟨(R u26 Z446 26),(R Z5089 u84 84),Z7601,(R u26 Z446 26)⟩,⟨Z1499,Z5596,Z1499,Z1499⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6234 u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3780,Z6928,Z3780,Z3780⟩⟩,⟨⟨Z687,(R (R Z5179 u84 84) u117 117),(R Z7759 u28 28),Z687⟩,⟨Z1752,(R Z5697 u127 127),Z1752,Z1752⟩,⟨(R (R u120 Z2928 120) u128 128),Z6416,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7082,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨Z982,Z5293,Z982,Z982⟩,⟨(R u38 Z1930 38),(R (R Z5828 u109 109) u117 117),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u126 Z3198 126),Z6614,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4596 u107 107),Z7265,(R Z4596 u107 107),(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5000,Z7503,(R Z190 u84 84)⟩,⟨Z1341,Z5516,Z1341,Z1341⟩,⟨(R u76 Z2283 76),Z6086,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3575,(R Z6841 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5109 u84 84),(R Z7644 u28 28),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u23 Z1568 23),(R Z5626 u109 109),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u116 Z2643 116),Z6276,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3837,Z6953,Z3837,Z3837⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z5220,Z7822,(R (R Z781 u12 12) u15 15)⟩,⟨Z1814,(R (R Z5764 u109 109) u117 117),Z1814,Z1814⟩,⟨(R u121 Z2953 121),Z6464,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4240 u117 117),Z7121,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z1079,(R Z5422 u107 107),Z1079,Z1079⟩,⟨(R Z2024 u111 111),(R Z5853 u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩,⟨(R Z4680 u117 117),Z7316,(R Z4680 u117 117),(R Z4680 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4922,(R Z7407 u80 80),(R u65 Z20 65)⟩,⟨Z1119,Z5448,Z1119,Z1119⟩,⟨Z2136,(R Z5970 u80 80),Z2136,Z2136⟩,⟨Z3415,Z6751,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5035 u109 109) u127 127),Z7539,(R u71 Z326 71)⟩,⟨Z1388,(R (R Z5555 u107 107) u117 117),Z1388,Z1388⟩,⟨Z2472,Z6138,Z2472,Z2472⟩,⟨Z3656,Z6884,Z3656,Z3656⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5137 u84 84) u127 127),Z7698,(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5663 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2740,(R Z6348 u80 80),Z2740,Z2740⟩,⟨Z3881,(R Z7000 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z877,(R Z5250 u109 109),Z877,Z877⟩,⟨Z1846,(R (R Z5791 u107 107) u109 109),Z1846,Z1846⟩,⟨(R u57 Z3029 57),Z6520,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4416,Z7174,Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4959,(R (R Z7444 u28 28) u80 80),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5476 u107 107),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2187,Z6004,Z2187,Z2187⟩,⟨Z3458,Z6794,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z398 1),(R Z5059 u84 84),Z7581,(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5576 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2525 57),Z6192,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3725,Z6903,Z3725,Z3725⟩⟩,⟨⟨Z652,(R (R Z5165 u84 84) u109 109),(R Z7740 u28 28),Z652⟩,⟨(R u65 Z1704 65),(R Z5681 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2836,Z6382,Z2836,Z2836⟩,⟨Z4100,Z7061,Z4100,Z4100⟩⟩,⟨⟨Z926,(R Z5278 u107 107),Z926,Z926⟩,⟨Z1862,(R (R Z5812 u107 107) u117 117),Z1862,Z1862⟩,⟨(R u116 Z3106 116),Z6574,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨Z4506,Z7232,Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4983 u109 109),(R Z7485 u80 80),(R u65 Z71 65)⟩,⟨(R u57 Z1250 57),(R Z5495 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z3528,(R Z6819 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5094 u84 84) u109 109),Z7612,(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),Z5611,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2589 116),Z6244,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3786,(R (R Z6936 u28 28) u80 80),Z3786,Z3786⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5186 u84 84) u127 127),Z7771,(R Z700 u80 80)⟩,⟨(R Z1760 u102 102),(R (R Z5704 u117 117) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2941 57),Z6426,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7090,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨Z1023,Z5298,Z1023,Z1023⟩,⟨(R u38 Z1937 38),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3206 126),Z6636,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4624 u109 109),(R Z7293 u80 80),(R Z4624 u109 109),(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5014,Z7511,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5523 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),Z6104,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3591,(R Z6847 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z525 76),(R Z5117 u84 84),(R Z7648 u28 28),(R u76 Z525 76)⟩,⟨Z1591,(R (R Z5631 u109 109) u127 127),Z1591,Z1591⟩,⟨(R u116 Z2649 116),(R Z6294 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3859,Z6963,Z3859,Z3859⟩⟩,⟨⟨(R u1 Z814 1),Z5228,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5769,Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z6472,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4322,(R Z7129 u28 28),Z4322,Z4322⟩⟩,⟨⟨Z1088,Z5426,Z1088,Z1088⟩,⟨Z2061,(R (R Z5859 u117 117) u127 127),Z2061,Z2061⟩,⟨Z3333,Z6724,Z3333,Z3333⟩,⟨(R Z4716 u117 117),Z7337,(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4928 u107 107),(R Z7416 u80 80),(R u65 Z25 65)⟩,⟨Z1125,(R Z5453 u127 127),Z1125,Z1125⟩,⟨(R (R Z2157 u46 46) u58 58),Z5978,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5040,Z7547,(R (R u71 Z333 71) u87 87)⟩,⟨Z1392,(R Z5560 u109 109),Z1392,Z1392⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6150,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3689,Z6888,Z3689,Z3689⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5151 u84 84),Z7708,(R (R Z620 u5 5) u15 15)⟩,⟨(R u1 Z1663 1),Z5667,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2745,Z6356,Z2745,Z2745⟩,⟨Z3886,Z7017,Z3886,Z3886⟩⟩,⟨⟨Z887,(R Z5254 u117 117),Z887,Z887⟩,⟨(R u116 Z1850 116),(R Z5796 u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3033 57),(R Z6536 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4456 u117 117),(R (R Z7192 u28 28) u80 80),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4964,(R (R Z7448 u28 28) u80 80),(R u1 Z43 1)⟩,⟨Z1193,(R Z5481 u109 109),Z1193,Z1193⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨Z3472,Z6799,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5065 u84 84) u109 109),(R Z7588 u28 28),(R u65 Z422 65)⟩,⟨Z1484,(R Z5582 u117 117),Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,Z6919,Z3739,Z3739⟩⟩,⟨⟨Z663,(R (R Z5170 u84 84) u109 109),(R Z7744 u28 28),Z663⟩,⟨(R u38 Z1718 38),Z5687,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6402,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z4116,(R Z7069 u80 80),Z4116,Z4116⟩⟩,⟨⟨Z958,(R (R Z5284 u107 107) u127 127),Z958,Z958⟩,⟨Z1871,(R Z5818 u109 109),Z1871,Z1871⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6584,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4562,(R Z7249 u28 28),Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4989,Z7492,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5505 u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6060,Z2256,Z2256⟩,⟨Z3563,(R Z6829 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5098 u84 84) u117 117),Z7622,(R u76 Z479 76)⟩,⟨Z1554,(R Z5616 u127 127),Z1554,Z1554⟩,⟨(R u116 Z2602 116),(R Z6254 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3803,(R Z6941 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R Z704 u80 80),Z5210,Z7787,(R Z704 u80 80)⟩,⟨(R Z1764 u102 102),(R Z5755 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2945 57),Z6434,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4200,Z7099,Z4200,Z4200⟩⟩,⟨⟨(R u23 Z1038 23),(R Z5303 u117 117),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5841,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6654,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨(R (R Z4646 u109 109) u127 127),(R Z7298 u80 80),(R (R Z4646 u109 109) u127 127),(R (R Z4646 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨Z287,(R Z5020 u127 127),Z7515,Z287⟩,⟨Z1369,Z5527,Z1369,Z1369⟩,⟨(R u126 Z2386 126),(R Z6112 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z6852,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z576 76),(R Z5121 u84 84),Z7667,(R u76 Z576 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5636,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u116 Z2694 116),(R Z6304 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3863,Z6976,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5774,Z1823,Z1823⟩,⟨(R u121 Z2961 121),Z6490,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4344,Z7137,Z4344,Z4344⟩⟩,⟨⟨(R Z1098 u30 30),Z5431,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2074,(R (R Z5871 u117 117) u127 127),Z2074,Z2074⟩,⟨Z3351,(R Z6733 u80 80),Z3351,Z3351⟩,⟨(R Z4904 u84 84),(R Z7354 u28 28),(R Z4904 u84 84),(R Z4904 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4935,(R Z7427 u80 80),(R u65 Z29 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5467,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2164,Z5986,Z2164,Z2164⟩,⟨Z3441,(R Z6769 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z366 71),Z5045,Z7557,(R u71 Z366 71)⟩,⟨(R u76 Z1430 76),(R (R Z5565 u109 109) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R Z6176 u80 80),Z2507,Z2507⟩,⟨Z3696,Z6892,Z3696,Z3696⟩⟩,⟨⟨Z628,(R (R Z5156 u84 84) u127 127),Z7717,Z628⟩,⟨(R u65 Z1689 65),(R (R Z5672 u107 107) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2781 62),(R Z6363 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4056,Z7037,Z4056,Z4056⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5269 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),(R (R Z5801 u107 107) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z3059 121),(R Z6546 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4478 u107 107),Z7203,(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4970 u107 107),(R Z7456 u80 80),(R u65 Z63 65)⟩,⟨(R u120 Z1224 120),(R Z5486 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u47 Z2208 47),Z6030,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3495,Z6805,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5069 u84 84) u117 117),(R Z7592 u28 28),(R u65 Z430 65)⟩,⟨Z1495,(R Z5590 u109 109),Z1495,Z1495⟩,⟨Z2567,Z6216,Z2567,Z2567⟩,⟨Z3763,Z6923,Z3763,Z3763⟩⟩,⟨⟨Z683,(R (R Z5174 u84 84) u117 117),(R Z7750 u28 28),Z683⟩,⟨Z1727,(R Z5692 u127 127),Z1727,Z1727⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6410 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R Z4136 u84 84),(R Z7074 u80 80),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5288 u109 109) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5823 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6602,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4582,(R Z7253 u28 28),Z4582,Z4582⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4995,Z7496,(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5512 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2279,Z6070,Z2279,Z2279⟩,⟨Z3569,Z6834,Z3569,Z3569⟩⟩,⟨⟨Z509,(R Z5105 u84 84),Z7636,Z509⟩,⟨Z1560,(R (R Z5621 u107 107) u117 117),Z1560,Z1560⟩,⟨(R Z2634 u52 52),Z6262,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3823,(R Z6949 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5215,Z7803,(R (R Z754 u80 80) u111 111)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5760 u107 107) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2949 121),Z6452,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4224 u109 109),(R Z7108 u28 28),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z5309 u117 117) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2013 71),(R Z5846 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z6674,Z3317,Z3317⟩,⟨(R Z4660 u117 117),(R Z7303 u80 80),(R Z4660 u117 117),(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5024 u107 107),(R Z7522 u28 28),(R Z296 u102 102)⟩,⟨Z1375,(R Z5543 u109 109),Z1375,Z1375⟩,⟨(R u47 Z2402 47),Z6120,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3618,Z6862,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5126 u84 84) u127 127),Z7674,(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5641,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6316 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3873,Z6984,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z853 65),Z5240,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z5779 u117 117),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6498,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4374,Z7148,Z4374,Z4374⟩⟩,⟨⟨Z1104,Z5436,Z1104,Z1104⟩,⟨Z2083,Z5939,Z2083,Z2083⟩,⟨Z3357,(R Z6738 u28 28),Z3357,Z3357⟩,⟨(R Z4911 u84 84),Z7378,(R Z4911 u84 84),(R Z4911 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4917 u84 84) u117 117),(R (R Z7401 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z1115,Z5444,Z1115,Z1115⟩,⟨(R u121 Z2117 121),Z5964,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z6748,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z320 71),(R Z5030 u109 109),(R Z7530 u28 28),(R u71 Z320 71)⟩,⟨Z1381,(R (R Z5551 u107 107) u109 109),Z1381,Z1381⟩,⟨(R u47 Z2459 47),(R Z6132 u28 28),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3647,Z6869,Z3647,Z3647⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5132 u84 84),(R Z7692 u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨Z1643,(R Z5648 u117 117),Z1643,Z1643⟩,⟨Z2723,(R Z6330 u80 80),Z2723,Z2723⟩,⟨Z3878,(R Z6995 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u26 Z866 26),(R Z5246 u127 127),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1843 u52 52),(R Z5788 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z3020 57),Z6512,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4400,Z7158,Z4400,Z4400⟩⟩⟩,⟨⟨⟨Z35,Z4956,(R Z7437 u80 80),Z35⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5473 u107 107) u109 109),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2183,Z5998,Z2183,Z2183⟩,⟨Z3452,(R Z6786 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5053 u117 117) u127 127),Z7574,(R u1 Z389 1)⟩,⟨Z1461,(R Z5571 u127 127),Z1461,Z1461⟩,⟨(R u57 Z2521 57),Z6186,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z6897,Z3713,Z3713⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z7735 u28 28),(R Z649 u109 109)⟩,⟨(R u65 Z1700 65),(R Z5678 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6374,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4082,(R Z7058 u28 28),Z4082,Z4082⟩⟩,⟨⟨Z917,Z5275,Z917,Z917⟩,⟨Z1859,(R (R Z5807 u107 107) u117 117),Z1859,Z1859⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6556 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4494,(R Z7217 u28 28),Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4979,(R Z7469 u80 80),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5492,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2244,Z6040,Z2244,Z2244⟩,⟨Z3510,Z6812,Z3510,Z3510⟩⟩,⟨⟨(R u26 Z450 26),(R Z5090 u84 84),Z7605,(R u26 Z450 26)⟩,⟨(R u126 Z1530 126),(R Z5597 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6236 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3782,(R Z6932 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z695,(R Z5181 u84 84),(R Z7762 u28 28),Z695⟩,⟨Z1753,Z5700,Z1753,Z1753⟩,⟨(R u57 Z2938 57),Z6418,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4160 u84 84) u109 109),Z7084,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5294 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1931 38),(R Z5830 u109 109),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3199 126),Z6626,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R Z4608 u107 107) u117 117),Z7267,(R (R Z4608 u107 107) u117 117),(R (R Z4608 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5001 u127 127),Z7504,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1355,(R Z5517 u117 117),Z1355,Z1355⟩,⟨(R u76 Z2284 76),Z6098,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3577,(R Z6842 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5111 u84 84) u117 117),(R Z7645 u28 28),(R (R Z519 u3 3) u15 15)⟩,⟨Z1580,(R Z5627 u109 109),Z1580,Z1580⟩,⟨(R u116 Z2645 116),Z6278,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3840,Z6954,Z3840,Z3840⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5221 u127 127),Z7823,(R (R Z782 u8 8) u15 15)⟩,⟨(R Z1815 u107 107),(R Z5766 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2954 121),Z6466,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4248,Z7123,Z4248,Z4248⟩⟩,⟨⟨Z1080,(R Z5423 u109 109),Z1080,Z1080⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨Z3323,Z6714,Z3323,Z3323⟩,⟨Z4688,Z7319,Z4688,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4923,(R Z7412 u80 80),(R u65 Z21 65)⟩,⟨Z1121,Z5449,Z1121,Z1121⟩,⟨Z2140,(R Z5972 u80 80),Z2140,Z2140⟩,⟨Z3417,Z6753,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z327 71),Z5036,Z7541,(R u71 Z327 71)⟩,⟨Z1389,(R Z5557 u107 107),Z1389,Z1389⟩,⟨(R (R Z2480 u46 46) u64 64),Z6142,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3658,Z6885,Z3658,Z3658⟩⟩,⟨⟨Z599,(R (R Z5148 u84 84) u107 107),Z7701,Z599⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5664 u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2741,Z6350,Z2741,Z2741⟩,⟨Z3882,Z7009,Z3882,Z3882⟩⟩,⟨⟨(R u26 Z879 26),Z5251,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1847 116),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3030 57),Z6530,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4422,(R Z7178 u28 28),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4960,(R (R Z7445 u28 28) u80 80),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5477 u107 107) u117 117),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2188,Z6008,Z2188,Z2188⟩,⟨Z3469,(R Z6796 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),(R Z5060 u84 84),Z7582,(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5577 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6194 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,Z6909,Z3729,Z3729⟩⟩,⟨⟨Z653,(R (R Z5166 u84 84) u109 109),(R Z7741 u28 28),Z653⟩,⟨Z1706,(R (R Z5683 u109 109) u117 117),Z1706,Z1706⟩,⟨(R u23 Z2840 23),Z6386,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨Z4102,Z7063,Z4102,Z4102⟩⟩,⟨⟨(R u23 Z928 23),(R Z5279 u107 107),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u116 Z1863 116),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z3117 116),Z6576,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4510 u127 127),Z7240,(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z4985,Z7489,Z87⟩,⟨(R u121 Z1274 121),(R Z5498 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨Z3531,Z6822,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z470 76),(R Z5095 u84 84),Z7613,(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),Z5612,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2590 116),Z6246,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3787,(R Z6937 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5188 u84 84) u117 117),Z7772,(R Z701 u80 80)⟩,⟨(R Z1761 u102 102),(R Z5707 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2942 57),Z6428,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4182 u84 84),Z7091,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u23 Z1025 23),(R Z5299 u117 117),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u38 Z1943 38),(R (R Z5837 u109 109) u127 127),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u126 Z3207 126),Z6638,(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4632 u109 109),(R Z7294 u80 80),(R Z4632 u109 109),(R Z4632 u109 109)⟩⟩⟩,⟨⟨⟨Z247,Z5016,(R Z7512 u28 28),Z247⟩,⟨(R Z1364 u28 28),(R Z5524 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),Z6106,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3593,Z6848,Z3593,Z3593⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5118 u84 84) u107 107),Z7654,(R Z545 u107 107)⟩,⟨(R Z1600 u87 87),Z5632,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2658,(R Z6296 u80 80),Z2658,Z2658⟩,⟨Z3860,Z6964,Z3860,Z3860⟩⟩,⟨⟨(R u1 Z817 1),Z5229,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R Z5770 u117 117),Z1819,Z1819⟩,⟨(R u121 Z2958 121),Z6474,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4334 u107 107),(R Z7130 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩,⟨⟨Z1089,(R Z5427 u117 117),Z1089,Z1089⟩,⟨(R u120 Z2062 120),(R Z5862 u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3337,Z6726,Z3337,Z3337⟩,⟨(R (R Z4718 u117 117) u127 127),Z7338,(R (R Z4718 u117 117) u127 127),(R (R Z4718 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4929 u109 109),(R Z7418 u80 80),(R u65 Z26 65)⟩,⟨Z1126,(R Z5464 u107 107),Z1126,Z1126⟩,⟨(R (R Z2159 u46 46) u58 58),Z5980,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,Z6759,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z361 71),(R Z5041 u127 127),Z7548,(R u71 Z361 71)⟩,⟨Z1393,(R Z5561 u109 109),Z1393,Z1393⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z6154,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3690,Z6889,Z3690,Z3690⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5152 u84 84),Z7712,(R (R Z621 u5 5) u15 15)⟩,⟨(R u1 Z1666 1),(R Z5668 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2772,Z6358,Z2772,Z2772⟩,⟨(R Z4050 u84 84),Z7018,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨Z897,Z5256,Z897,Z897⟩,⟨Z1851,(R Z5797 u107 107),Z1851,Z1851⟩,⟨(R u57 Z3034 57),(R Z6538 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4462,(R Z7195 u80 80),Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4965 u127 127),(R (R Z7449 u28 28) u80 80),(R u1 Z44 1)⟩,⟨(R (R Z1208 u8 8) u56 56),(R Z5482 u109 109),(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R u47 Z2200 47),Z6016,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3475,Z6800,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z424 65),(R Z5066 u84 84),(R Z7589 u28 28),(R u65 Z424 65)⟩,⟨Z1485,(R (R Z5583 u117 117) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6206,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z6920,Z3756,Z3756⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z7747 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R u38 Z1723 38),Z5688,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6404,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4120 u127 127),(R Z7070 u80 80),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5285 u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u38 Z1879 38),(R (R Z5819 u109 109) u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6586,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4564,(R Z7250 u28 28),Z4564,Z4564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4990 u127 127),Z7493,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5508 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z6062 u28 28),Z2259,Z2259⟩,⟨Z3564,Z6831,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z481 76),(R Z5100 u84 84),Z7623,(R u76 Z481 76)⟩,⟨(R u23 Z1555 23),(R (R Z5617 u107 107) u109 109),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2611,(R Z6256 u28 28),Z2611,Z2611⟩,⟨Z3805,(R Z6942 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z742 71),Z5212,Z7798,(R u71 Z742 71)⟩,⟨Z1765,(R Z5756 u107 107),Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z6446,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4206,Z7100,Z4206,Z4206⟩⟩,⟨⟨Z1054,Z5305,Z1054,Z1054⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5842 u127 127),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u47 Z3228 47),Z6656,(R u47 Z3228 47),(R u47 Z3228 47)⟩,⟨(R (R Z4648 u109 109) u127 127),(R Z7299 u80 80),(R (R Z4648 u109 109) u127 127),(R (R Z4648 u109 109) u127 127)⟩⟩⟩,⟨⟨⟨Z290,(R (R Z5021 u107 107) u109 109),Z7516,Z290⟩,⟨Z1372,Z5530,Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6114,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3614,Z6856,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z580 76),(R Z5122 u84 84),Z7668,(R u76 Z580 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5637 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u116 Z2695 116),(R Z6308 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3864,Z6978,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z847 65),(R Z5234 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R Z5775 u117 117),Z1825,Z1825⟩,⟨(R u121 Z2962 121),Z6492,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4354 u117 117),Z7145,(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩,⟨⟨(R Z1100 u30 30),Z5433,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2075 120),(R Z5895 u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3352,Z6734,Z3352,Z3352⟩,⟨(R Z4906 u84 84),(R Z7355 u28 28),(R Z4906 u84 84),(R Z4906 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4936 u127 127),(R Z7428 u80 80),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5468,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2171,Z5988,Z2171,Z2171⟩,⟨Z3443,(R Z6779 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z367 71),(R Z5046 u127 127),Z7563,(R u71 Z367 71)⟩,⟨(R u76 Z1439 76),Z5566,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z6178,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z6893,Z3707,Z3707⟩⟩,⟨⟨Z631,(R (R (R Z5157 u84 84) u107 107) u109 109),Z7719,Z631⟩,⟨(R u65 Z1692 65),(R Z5673 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6364 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z4064,Z7048,Z4064,Z4064⟩⟩,⟨⟨(R Z913 u84 84),Z5270,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1855,(R Z5802 u107 107),Z1855,Z1855⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6548 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4482 u109 109),Z7204,(R Z4482 u109 109),(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4971 u109 109),(R Z7457 u80 80),(R u65 Z64 65)⟩,⟨(R u120 Z1228 120),(R (R Z5487 u109 109) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨Z3498,(R Z6808 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R Z5071 u84 84),(R Z7593 u28 28),(R u65 Z431 65)⟩,⟨Z1496,Z5591,Z1496,Z1496⟩,⟨Z2570,Z6218,Z2570,Z2570⟩,⟨Z3775,Z6924,Z3775,Z3775⟩⟩,⟨⟨Z684,(R Z5176 u84 84),(R Z7753 u28 28),Z684⟩,⟨(R u38 Z1729 38),Z5693,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6411 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R Z4138 u84 84),(R Z7075 u80 80),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z971,(R Z5290 u109 109),Z971,Z971⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z3181 62),Z6606,(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4584,Z7258,Z4584,Z4584⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4996,Z7497,(R (R Z164 u3 3) u8 8)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5513 u109 109),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2280,Z6074,Z2280,Z2280⟩,⟨Z3570,Z6835,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5106 u84 84) u107 107),Z7637,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u23 Z1562 23),(R Z5623 u107 107),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R Z2635 u52 52),Z6264,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,Z6950,Z3830,Z3830⟩⟩,⟨⟨Z774,Z5216,Z7804,Z774⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5761 u109 109),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2950 121),(R Z6454 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4226,Z7112,Z4226,Z4226⟩⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R Z5312 u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2016 71),(R Z5848 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z6686,Z3318,Z3318⟩,⟨Z4666,Z7307,Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z5025 u107 107) u117 117),(R Z7523 u28 28),(R Z297 u102 102)⟩,⟨Z1376,Z5544,Z1376,Z1376⟩,⟨(R u47 Z2404 47),Z6122,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3619,Z6863,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z587 76),(R Z5128 u84 84),(R Z7688 u28 28),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5642 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6318 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3874,Z6985,Z3874,Z3874⟩⟩,⟨⟨(R u65 Z854 65),Z5241,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6500,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4376,Z7151,Z4376,Z4376⟩⟩,⟨⟨Z1105,Z5437,Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z6740,Z3359,Z3359⟩,⟨(R (R Z4912 u84 84) u107 107),Z7388,(R (R Z4912 u84 84) u107 107),(R (R Z4912 u84 84) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37226 ok37226)
