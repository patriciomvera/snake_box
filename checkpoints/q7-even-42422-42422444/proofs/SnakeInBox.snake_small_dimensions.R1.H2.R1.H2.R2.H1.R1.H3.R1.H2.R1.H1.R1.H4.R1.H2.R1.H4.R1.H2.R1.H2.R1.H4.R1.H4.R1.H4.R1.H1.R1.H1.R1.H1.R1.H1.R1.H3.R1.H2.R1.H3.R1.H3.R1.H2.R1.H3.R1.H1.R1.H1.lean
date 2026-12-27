import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 122058140057694) (lf 90117)) (node (lf 56627600613411) (lf 8412724189696705167388) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933703852103) (lf 1035953265466703944) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007251) (lf 828743704692031500) (lf 2007251) (lf 2007251))) (node (node (lf 614411) (lf 94567060275244) (lf 891820490170613808) (lf 614411)) (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 186922882998292) (lf 16442679328) (lf 186922882998292) (lf 186922882998292)) (node (lf 3162371) (lf 936856484028481548) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 1035933474257109003) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669463) (lf 954863182198407222) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690001999) (lf 108862658011206) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 792716001010778134) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 136348770959466) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 9150593969139103825978) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911075) (lf 8191029983444245594120) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 7969885237237047148570) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 837755296490422283) (lf 828755801064947750) (lf 1204359)) (node (lf 8486322024707295297670) (lf 864785690750451752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 22280798282) (lf 8486511196778003169364) (lf 22280798282) (lf 22280798282)) (node (lf 8121147447) (lf 738675010679554060) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 837769590141796363) (lf 114362364133456) (lf 774698310208405636)) (node (lf 1450033) (lf 8486340038001930223660) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 1103496267042521096) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 6272586620770541846548) (lf 3326217) (lf 3326217))) (node (node (lf 5704491029) (lf 126450682888203) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 1026920777310191670) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 108864000188486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 8191102048734865047574) (lf 3424565) (lf 3424565))) (node (node (lf 8117414155484147122316) (lf 1144000075715117084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047604256) (lf 105560230395968) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2040037) (lf 936838891574001672) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 107763951075360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 891820489499525158) (lf 11074084997)) (node (lf 837764100167843978) (lf 1144014369366392872) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 1117015860944044118) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 747687707492532236) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 7969903271426765963326) (lf 1695889)) (node (lf 12953460881) (lf 9150539918246993887276) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1103496267310956556) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 107763146588180) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 1144030862645379156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844155546) (lf 9371981917422762115126) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 7084387479601361141788) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8486511185782886891584) (lf 13356277955) (lf 13356277955)) (node (lf 69826438291535) (lf 891813890416492552) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506539) (lf 936857579513495584) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 116557292929064) (lf 999900283755282474) (lf 1368199)) (node (lf 130304007577765) (lf 125351037042728) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206673) (lf 1035951066711900256) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 828755799320117260) (lf 1810621) (lf 1810621))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 8781623070961850581072) (lf 2214731785)) (node (lf 2523156) (lf 9372062976718496792620) (lf 2523156) (lf 2523156)) (node (lf 14967005387) (lf 1103490770423824406) (lf 14967005387) (lf 14967005387)) (node (lf 3522845) (lf 891820488291565588) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 102261695512634) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789637) (lf 6493920521460625080328) (lf 15369789637) (lf 15369789637)) (node (lf 3424585) (lf 101166076870682) (lf 3424585) (lf 3424585))) (node (node (lf 11476983971) (lf 1035913683047874588) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 1026937269984591944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906513073) (lf 7674737322161552801800) (lf 15906513073) (lf 15906513073)) (node (lf 3449251) (lf 855777398695116842) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 85771235328007) (lf 972881984123240510) (lf 155659)) (node (lf 30239724199971) (lf 9371954881531346681884) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477229061658452038) (lf 1117019159478976584) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 94563771711499) (lf 7674737344151785357360) (lf 1663115)) (node (lf 7449600047) (lf 1117018059967332392) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 1103464381204840456) (lf 121510599237829) (lf 121510599237829)) (node (lf 3285391) (lf 7674737324360576057356) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 1116998268757737483) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1035927976699035702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 118758262661208) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326251) (lf 972859988789952534) (lf 3326251) (lf 3326251))) (node (node (lf 1279039888305586188) (lf 1144050653250650123) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551833775) (lf 9150611983537613340730) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911047) (lf 90169080545288) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 12349374496) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 85766739034123) (lf 7969786164642314584102) (lf 1335435)) (node (lf 162730942472200) (lf 1026915279751708712) (lf 162730942472200) (lf 162730942472200)) (node (lf 22280798220) (lf 8486529211176512684116) (lf 22280798220) (lf 22280798220)) (node (lf 7986798679) (lf 882790198755409932) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 954863185621057590) (lf 936857586492899398) (lf 253969)) (node (lf 26941055115281) (lf 8412580083304722071596) (lf 26941055115281) (lf 26941055115281)) (node (lf 65427317907479) (lf 1103512759717183496) (lf 65427317907479) (lf 65427317907479)) (node (lf 3260685) (lf 7305604288900155785236) (lf 3260685) (lf 3260685))) (node (node (lf 14295408787) (lf 136348770959432) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 1144014369366655030) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457315920) (lf 134703463563334) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 7969786155846221561878) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 8265096213702441074752) (lf 106115691389105) (lf 106115691389105)) (node (lf 13355992209000575549514) (lf 882796795556839432) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3424613) (lf 108863999754272) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 1351106279510458380) (lf 1116994970222805032) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893198023) (lf 1117018059967332438) (lf 13893198023) (lf 13893198023)) (node (lf 16712130745) (lf 891802895568650252) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302663) (lf 864793387331960843) (lf 909835989533933638) (lf 1302663)) (node (lf 483379) (lf 1116987273641639980) (lf 483379) (lf 483379)) (node (lf 12691792317210438565960) (lf 1103473178103300116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326231) (lf 828753600833699860) (lf 3326231) (lf 3326231))) (node (node (lf 12416376969) (lf 126452897726550) (lf 12416376969) (lf 12416376969)) (node (lf 12685107373) (lf 864793387868880954) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 738667313829609480) (lf 7181459523) (lf 7181459523)) (node (lf 3473729) (lf 8191327228716233981974) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293663) (lf 9371783744745506291740) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 17114718415) (lf 999900281473581064) (lf 17114718415) (lf 17114718415)) (node (lf 3309935) (lf 999917870841004064) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 123151745089547) (lf 972885283060777002) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 116554004594728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 1144037459111002208) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902529118) (lf 7453250294686092181516) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436088337) (lf 1116994970222805003) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 8264979114614571089974) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060556353738) (lf 1103492969715548186) (lf 122060556353738) (lf 122060556353738)) (node (lf 3277089) (lf 7674737328758622568468) (lf 3277089) (lf 3277089))) (node (node (lf 10404224882845061103626) (lf 1035953265466703883) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251527134608856825886) (lf 8265096210403906191418) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906676901) (lf 7305577260705321746440) (lf 15906676901) (lf 15906676901)) (node (lf 3195211) (lf 828755800259641370) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 1144030862041055304) (lf 47833655337027) (lf 47833655337027)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947)) (node (lf 3187075) (lf 855780697230000176) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 9060286475) (lf 130855038386286) (lf 548883)) (node (lf 88859811120685952419553286) (lf 9371972895929856196636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1144050653250650184) (lf 1663051) (lf 1663051)) (node (lf 1108019663920054450) (lf 8781316788803793485836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3020136461) (lf 1008900883859898412) (lf 8781623053369664536624) (lf 3020136461)) (node (lf 16040468655) (lf 139646433312808) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 134701181370376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 116557292929096) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 954863182332723254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 972868787232243750) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 792723704437407766) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186381) (lf 85766739132444) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371810785588751548574) (lf 1116994970223198266) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15503777959) (lf 936823494652723208) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 118758262374432) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 85770967367708) (lf 909828290939273254) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1144008871808172072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1035944469642133588) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 90169348980748) (lf 16712130791) (lf 16712130791))) (node (node (lf 385055) (lf 100061329932299) (lf 999913478834339920) (lf 385055)) (node (lf 11215908654132681342992) (lf 1026915279751938092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 1103466580496564236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244303) (lf 101165002129428) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 9150593966940080570422) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025212113) (lf 134704671522904) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359035) (lf 936849887629803542) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 7822239228152575868956) (lf 4228112411) (lf 4228112411)) (node (lf 106115624304816) (lf 9150539929242110165056) (lf 106115624304816) (lf 106115624304816)) (node (lf 109412288176132714901618730) (lf 8191102041038283653128) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359079) (lf 107764890714144) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 1144000075715018763) (lf 8191327237512327004198) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 1008911876090232872) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1144040757645852758) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 6272640659568023879692) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 954865384912748602) (lf 1071965576119566406) (lf 1695903)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1103490770289606676) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 8191102047635353419796) (lf 3277083) (lf 3277083))) (node (node (lf 14563844233) (lf 136348770959446) (lf 14563844233) (lf 14563844233)) (node (lf 12684992669) (lf 8412580091001303466042) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3457347) (lf 855768595756744730) (lf 3457347) (lf 3457347))) (node (node (lf 10625756967207516225552) (lf 8412580074508629049372) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 1035933474525855808) (lf 15235375299) (lf 15235375299)) (node (lf 1144045712428351662) (lf 7674701293364533772296) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3391859) (lf 101166211170342) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205152082650513412) (lf 136348770959400) (lf 891813893100847152) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 116555346772008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1117018059967381604) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388959) (lf 7674638245168773726220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14026940557) (lf 105562176553024) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 864791188845625398) (lf 105015777091763) (lf 105015777091763)) (node (lf 122059885199514) (lf 16443277344) (lf 122059885199514) (lf 122059885199514)) (node (lf 3227943) (lf 8191327227616722354196) (lf 3227943) (lf 3227943))) (node (node (lf 12550643867) (lf 1117018061242564708) (lf 12550643867) (lf 12550643867)) (node (lf 106115691405471) (lf 9150539925943575281722) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808365639) (lf 8781316786604770230280) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457357) (lf 8191120065332397817882) (lf 3457357) (lf 3457357))) (node (node (lf 94569074278532) (lf 9150539909450900865052) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217785703672605851654) (lf 7114244168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007699) (lf 8781650052977196253192) (lf 1007699) (lf 1007699)) (node (lf 3416479) (lf 972874287541846064) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 85771235426332) (lf 1071965573972082758) (lf 1138821)) (node (lf 819750800901554310) (lf 1116978477548781596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 116555346788436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 7305586270103599759372) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 1116987273641295883) (lf 936853188446388286) (lf 95118293082253)) (node (lf 12819226791) (lf 8412535047308448284716) (lf 12819226791) (lf 12819226791)) (node (lf 48934106587207) (lf 134702523547656) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211529) (lf 738672812193136660) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 123154631229512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 954863183674900534) (lf 16711622839) (lf 16711622839)) (node (lf 17114587343) (lf 972874284790382640) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 999889287296827414) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 1026906483658653724) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 105558888218688) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 792723703497883656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 891803990382395424) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 1071957877524906022) (lf 1409359877)) (node (lf 102815948431523) (lf 1008906378532012072) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1144030862041235540) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 107761535025164) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 1026920777309929483) (lf 936856487383924798) (lf 1187979)) (node (lf 12953460911) (lf 8265096202707324796972) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 134702523580428) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 972858889278324756) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044239291965446) (lf 116557561544788) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911211163) (lf 9150611981338590085174) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958095064) (lf 1103500669249847366) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506491) (lf 909834886935298070) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 8486322014807327686684) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 105560230510656) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 882802293115060232) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 114362363281440) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 102263641554984) (lf 7453277332776530870314) (lf 319495)) (node (lf 103915460059277) (lf 1144019866924613672) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 8486529217773582450784) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 7305658327697637818380) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 999917877686157400) (lf 1140957193)) (node (lf 837769598262853778) (lf 9150620983040286703660) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967087259) (lf 134701181485078) (lf 14967087259) (lf 14967087259)) (node (lf 3391773) (lf 107764488765460) (lf 3391773) (lf 3391773))) (node (node (lf 118757323341960) (lf 1035951066443415563) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356244527) (lf 954865381221662778) (lf 35738356244527) (lf 35738356244527)) (node (lf 23891583074) (lf 5682263782215928414216) (lf 23891583074) (lf 23891583074)) (node (lf 3260743) (lf 972862187813208090) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 9371810766343270563868) (lf 11208532131) (lf 11208532131)) (node (lf 125358554259650) (lf 1144019866924957760) (lf 125358554259650) (lf 125358554259650)) (node (lf 1958065) (lf 936856483760046088) (lf 1958065) (lf 1958065)) (node (lf 3252619) (lf 972868789983707174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 819749699509993516) (lf 1071957878195994672) (lf 1138699)) (node (lf 3288719399) (lf 125351037157416) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1144040757645885542) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204243271902) (lf 7305766414088694906892) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 936845489248239752) (lf 105558888153099) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 8412580088802280210486) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 12349374587) (lf 15101305045) (lf 15101305045)) (node (lf 3408169) (lf 828747003898052630) (lf 3408169) (lf 3408169))) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 1116994970223034426) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219142) (lf 6493929528659879837704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 972878684917268506) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 1035913683047989276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1035951066443415624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 738671712144621580) (lf 679987) (lf 679987)) (node (lf 3539325) (lf 108864000524358) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 130854233079918) (lf 155653)) (node (lf 30239724216359) (lf 8486511165991677591580) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 125351439925320) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219))) (node (node (lf 1155211) (lf 954857684640038923) (lf 936856486444400688) (lf 1155211)) (node (lf 7449468971) (lf 1144037459110920232) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 1103458883646619656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 972885281047511052) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 105562176831552) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841239) (lf 100061330079798) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 134704134389840) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 101165136347158) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635348) (lf 139646433312779) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007367) (lf 6272586614173472079880) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 91270471270432) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 7010528451209908797478) (lf 1335431)) (node (lf 26940786663433) (lf 954857684640038952) (lf 26940786663433) (lf 26940786663433)) (node (lf 182524299526156) (lf 1008922871877861460) (lf 182524299526156) (lf 182524299526156)) (node (lf 8523800679) (lf 6272586616372495335436) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907479523466) (lf 837769595577647158) (lf 118760410644568) (lf 774704907479523466)) (node (lf 26941189365801) (lf 837764095804915756) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 1103500665089097736) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 828747003763834900) (lf 3178765) (lf 3178765))) (node (node (lf 5704425477) (lf 9060565064) (lf 5704425477) (lf 5704425477)) (node (lf 32439015923739) (lf 1035927976699150390) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 134704134553680) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473717) (lf 7305676347593705472022) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651824268) (lf 6862963500321660567580) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 175926222913568) (lf 1116998268757803072) (lf 175926222913568) (lf 175926222913568)) (node (lf 16644882660) (lf 972867688593031176) (lf 16644882660) (lf 16644882660)) (node (lf 3539297) (lf 972874282441244704) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221568645) (lf 85770967531548) (lf 936856485773312038) (lf 13221568645)) (node (lf 837765199679471754) (lf 864793387331960872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448519) (lf 1144037459110920278) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 765702106002046988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302667) (lf 1116992771199516683) (lf 7969930293024530235454) (lf 1302667)) (node (lf 864788446912544912) (lf 9371900847131911159852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1103500665357533196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 891802896105521172) (lf 3227927) (lf 3227927))) (node (node (lf 10134659209) (lf 1144030862041055243) (lf 10134659209) (lf 10134659209)) (node (lf 846779546229620890) (lf 1116992771199942710) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 5534653800828964536328) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 7969885235038023893014) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 8412553052910864777244) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1008911876761583680) (lf 13624713411) (lf 13624713411)) (node (lf 13503516619794991923246) (lf 909828288926007304) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539307) (lf 972886377069330464) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 116553870016523) (lf 7969849217236121141290) (lf 1630343)) (node (lf 103915728511117) (lf 126450682888232) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751184) (lf 9150621011627589025888) (lf 123159329751184) (lf 123159329751184)) (node (lf 134156258083004) (lf 7010528436916257636364) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 3288473609) (lf 102261695397899) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 837769591081353270) (lf 1499191) (lf 1499191)) (node (lf 14967005339) (lf 1103496267982045206) (lf 14967005339) (lf 14967005339)) (node (lf 3178785) (lf 936856484565352468) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 1116994970222919738) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789605) (lf 828743704423596040) (lf 15369789605) (lf 15369789605)) (node (lf 3457353) (lf 6272640667264605274138) (lf 3457353) (lf 3457353))) (node (node (lf 12013854883) (lf 85769021095964) (lf 12013854883) (lf 12013854883)) (node (lf 125358554259588) (lf 1035944469373550664) (lf 125358554259588) (lf 125358554259588)) (node (lf 1712305) (lf 7969885227341442498568) (lf 1712305) (lf 1712305)) (node (lf 3473785) (lf 909820594223661098) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 85770966892555) (lf 108864805830726) (lf 286731)) (node (lf 56628540203047) (lf 8486529180390187106332) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477224663142154248) (lf 1144040757645852744) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 94567328825388) (lf 7969885249331675054128) (lf 1155085)) (node (lf 11879702699) (lf 1144039658134208552) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 675614719150833672) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 7969885229540465754124) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 100062672257078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393488019486) (lf 134702523793446) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3375405) (lf 999881586956828694) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 1144050654123114616) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833759) (lf 9371972912422530613306) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 101164196823048) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 13154680864) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 954848891969896476) (lf 855785095410728998) (lf 1597579)) (node (lf 1400875) (lf 1035922479140667432) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1026937270387376212) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 7305604284502109274124) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 954863182198259723) (lf 972886383511928902) (lf 647185)) (node (lf 35737416572945) (lf 8486367059599694495788) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 1103463281961631756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 7969687075554907602964) (lf 3293453) (lf 3293453))) (node (node (lf 10537312389) (lf 139647037456456) (lf 10537312389) (lf 10537312389)) (node (lf 11585104749883086422042) (lf 8412724203990356328502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457315872) (lf 134703731998794) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408183) (lf 855785094336987158) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 6863008536317934354460) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355992209000575549482) (lf 7305658325498614562824) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457381) (lf 111063023042592) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 1116978477548142603) (lf 7969885243834116915238) (lf 11074183301)) (node (lf 164929965760554) (lf 1144016568389681192) (lf 164929965760554) (lf 164929965760554)) (node (lf 14966972619) (lf 1144039658134208598) (lf 14966972619) (lf 14966972619)) (node (lf 16711884985) (lf 936838891842437132) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433735) (lf 102263641669690) (lf 936857587298205766) (lf 1433735)) (node (lf 417811) (lf 1144008871808516140) (lf 417811) (lf 417811)) (node (lf 136904298930389) (lf 134702523645972) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 882796796362145812) (lf 3162395) (lf 3162395))) (node (node (lf 14563860617) (lf 126450683002891) (lf 14563860617) (lf 14563860617)) (node (lf 12685107357) (lf 7822284280641524072506) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 6272523563778688778248) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 90170288504858) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293661) (lf 864776895194464284) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 17114718383) (lf 1071957875511640072) (lf 17114718383) (lf 17114718383)) (node (lf 3342703) (lf 1071975465952673824) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740061023700435124228) (lf 126452897726504) (lf 7674737340853250474026) (lf 9740061023700435124228)) (node (lf 8707709976289488486564) (lf 1008922871206674472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 9372063005305799114848) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902529086) (lf 828759097855049740) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 1116994971498381370) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8412553067204515938358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060556353690) (lf 16443015200) (lf 122060556353690) (lf 122060556353690)) (node (lf 3293473) (lf 7969885233938512265236) (lf 3293473) (lf 3293473))) (node (node (lf 102815008792731) (lf 125351439925259) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 8412670162993851039802) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369543845) (lf 7674512142180183867400) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 7010528444612839030810) (lf 3342667) (lf 3342667))) (node (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 123151745466440) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 8191291192222633558024) (lf 974931) (lf 974931)) (node (lf 3219847) (lf 107763952025648) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 936857585150722118) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1035913683316555804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7181295691) (lf 1008922871206690900) (lf 7181295691) (lf 7181295691)) (node (lf 2040053) (lf 675616912067182604) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 1026915279751708683) (lf 107764891713598) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1144050653250650152) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 90169081290760) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 7969930265536739541004) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 9060401224) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 1103503965637296166) (lf 15101321375) (lf 15101321375)) (node (lf 3506477) (lf 101166076837910) (lf 3506477) (lf 3506477))) (node (node (lf 121506572230797) (lf 954848888546983964) (lf 121506572230797) (lf 121506572230797)) (node (lf 9371810785588751483038) (lf 1144016568390074426) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 972852292208558088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277145) (lf 101166210138144) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 85767678558219) (lf 936849888703545382) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 837769590141796392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 9150621005030519259220) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 765688905285763084) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 100064886964278) (lf 999917876880851032) (lf 647199)) (node (lf 11215908654132681310224) (lf 1035922479140896812) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1777753) (lf 76974068596748) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 855765297221861396) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 1026937269984591883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 9371954895824997842998) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025179345) (lf 134705074176094) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 972878684648833046) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 819740899860201500) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 9371900858127027437632) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941733) (lf 828755799051681800) (lf 1941733) (lf 1941733)) (node (lf 3408231) (lf 936853181466918944) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 1144000076588236828) (lf 8781623047872106397734) (lf 1105927)) (node (lf 97318390292621) (lf 1026926274868150312) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 136347495776342) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 828753600296828940) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 102263641784378) (lf 972888583340490826) (lf 1695919)) (node (lf 12282388627) (lf 8486529189186280128556) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 1103496267847827476) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293467) (lf 882802293920366612) (lf 3293467) (lf 3293467))) (node (node (lf 14564139157) (lf 139646433148939) (lf 14564139157) (lf 14564139157)) (node (lf 864795044787617948) (lf 8486367067296275890234) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 107762474549274) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 8486367050803601473564) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9150620994035402981440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 7969849198544423469064) (lf 1958125) (lf 1958125)) (node (lf 3424627) (lf 107763280936998) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205152083120300038) (lf 139647037456424) (lf 909828291610361904) (lf 9740205152083120300038)) (node (lf 8707709976289488437388) (lf 1117009263874179112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 1144039658134257764) (lf 1728707) (lf 1728707)) (node (lf 140204310388927) (lf 855785093665898508) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456905) (lf 105557948629003) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 134704670638112) (lf 1843421) (lf 1843421)) (node (lf 3260711) (lf 8781623037976501747732) (lf 3260711) (lf 3260711))) (node (node (lf 12550660251) (lf 1144039658134208523) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 9371900854828492554298) (lf 140200686117051) (lf 140200686117051)) (node (lf 56631493189671) (lf 675614713043927048) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 855785094605422618) (lf 3490125) (lf 3490125))) (node (node (lf 125355869642914) (lf 9371900838335818137628) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768226848774) (lf 136347495612488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007667) (lf 5534689831825006821388) (lf 1007667) (lf 1007667)) (node (lf 3441021) (lf 1071953479344177200) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 774704906874748956) (lf 972891879727890512) (lf 1204357)) (node (lf 1035923583015338118) (lf 1144000075715657756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 1117009263874195540) (lf 13893198019) (lf 13893198019)) (node (lf 8523817079) (lf 7674521151578461880332) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 972881985465417790) (lf 95118293049477)) (node (lf 16040452263) (lf 8486322023603420708908) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 134703328854024) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 882788000268992532) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 125353386082376) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 9150539923744552026166) (lf 16711688377) (lf 16711688377)) (node (lf 17114587295) (lf 134702926594110) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 1035913683047612444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356162593) (lf 1008911876090298432) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892581) (lf 101166076723208) (lf 1892581) (lf 1892581)) (node (lf 3408225) (lf 936839987327189024) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 1008892087766876188) (lf 7674701309857208188966) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 1026920777309929512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 9372062998708729348180) (lf 6375989319) (lf 6375989319)) (node (lf 1144050661371723958) (lf 891789696731185164) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1187975) (lf 1035927978913873974) (lf 972885284402954302) (lf 1187975)) (node (lf 106114751766673) (lf 8412670155297269645356) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 134703328886796) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 747687708029403156) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 1117009264881107028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 9371972910223507357750) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958095056) (lf 972886379418288198) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522875) (lf 936856484699570198) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 819740901202378780) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 1116998268757917760) (lf 5570617411) (lf 5570617411)) (node (lf 69826438324327) (lf 7674638242969750470664) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 118760409858080) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 102258474024971) (lf 107764488945706) (lf 581639)) (node (lf 130303739125901) (lf 116553870278696) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 1026943867457142880) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 7674593209172499939340) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 1026922976333217803) (lf 1071975471724216408) (lf 2214731789)) (node (lf 2523186) (lf 9371981911925203976236) (lf 2523186) (lf 2523186)) (node (lf 14832787659) (lf 1103473178237517846) (lf 14832787659) (lf 14832787659)) (node (lf 3440925) (lf 891813891221798932) (lf 3440925) (lf 3440925))) (node (node (lf 118759605059732) (lf 123154362876000) (lf 118759605059732) (lf 118759605059732)) (node (lf 69823350956091) (lf 102260353335354) (lf 69823350956091) (lf 69823350956091)) (node (lf 23891583074) (lf 666607513789169672) (lf 23891583074) (lf 23891583074)) (node (lf 3293511) (lf 747687708432056346) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 954848888547246108) (lf 11476967587) (lf 11476967587)) (node (lf 116561454579844) (lf 9372062987713613070400) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040730801) (lf 972885280779075592) (lf 16040730801) (lf 16040730801)) (node (lf 3375481) (lf 1071947981786038310) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 837764092583575563) (lf 882809992380923952) (lf 106507)) (node (lf 4228259887) (lf 136347495612456) (lf 4228259887) (lf 4228259887)) (node (lf 186922882998354) (lf 9372063008604333998182) (lf 186922882998354) (lf 186922882998354)) (node (lf 140204243271870) (lf 7453340366678639755276) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1204243) (lf 1008911876090232843) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 8486367065097252634678) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 16443277476) (lf 15101304989) (lf 15101304989)) (node (lf 3424553) (lf 7305604289999667413014) (lf 3424553) (lf 3424553))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 1144016568389910586) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400242012121219110) (lf 882787999463686152) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293521) (lf 7453340374375221149722) (lf 3293521) (lf 3293521))) (node (node (lf 125355869642884) (lf 85769021210652) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457193447558) (lf 123152416637000) (lf 126457193447558) (lf 126457193447558)) (node (lf 13651140118577370775602) (lf 6124985642184786214924) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3359103) (lf 111063023779914) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 107764891549758) (lf 286725)) (node (lf 56628003282983) (lf 1008892085552283676) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 1117018059967332424) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 882786900220477452) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 954857688331354156) (lf 972885283463430192) (lf 1269899)) (node (lf 4228243495) (lf 1035953265466703912) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 1103463281693196296) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195139) (lf 1071964472849842188) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 105560230330379) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1008906378532159542) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 114360216150096) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260715) (lf 107762206113814) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635340) (lf 139647305891946) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866543) (lf 8486529196882861523002) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007335) (lf 882790198486974472) (lf 15504007335) (lf 15504007335)) (node (lf 3473749) (lf 93469494558752) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 864776894657298443) (lf 828759099599880230) (lf 1597575)) (node (lf 162730942472230) (lf 94563771711528) (lf 162730942472230) (lf 162730942472230)) (node (lf 182524299526156) (lf 9150593983432754987092) (lf 182524299526156) (lf 182524299526156)) (node (lf 8523800663) (lf 828747003226963980) (lf 8523800663) (lf 8523800663))) (node (node (lf 774704907278172292) (lf 864791188308672523) (lf 122058945527902) (lf 774704907278172292)) (node (lf 35737416622121) (lf 9150422824656682041388) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907527) (lf 972852294557827080) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 7010456383720266088468) (lf 3195149) (lf 3195149))) (node (node (lf 10182981046450943836164) (lf 9329000520) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 100062672371766) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332689952801) (lf 134704671424600) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 882802294054584342) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 1144019866924679232) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 1071946880395362312) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 104465953177632) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 85769020735499) (lf 972885282792341542) (lf 10000375941)) (node (lf 1417261) (lf 102259413696552) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1035953265466703958) (lf 14966989007) (lf 14966989007)) (node (lf 25233924184) (lf 101166076755980) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433739) (lf 1116992772475125814) (lf 8191327250706466537534) (lf 1433739)) (node (lf 1466419) (lf 1026915279752052780) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 1103464382010146836) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 936838892379308052) (lf 3277079) (lf 3277079))) (node (node (lf 12416376981) (lf 123154362794070) (lf 12416376981) (lf 12416376981)) (node (lf 855786745484361882) (lf 1144014369366818870) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 8191246163922941165590) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 837755299711893532) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 13503584176538181550126) (lf 936849886690279432) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3162479) (lf 999907975236206624) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 9060401192) (lf 8191210146121038413866) (lf 1122313)) (node (lf 103915460010125) (lf 136347495497768) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 882798994848563212) (lf 2089087) (lf 2089087))) (node (node (lf 5435957257) (lf 102263910383674) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 7822257256844736544822) (lf 30239992635415) (lf 30239992635415)) (node (lf 14966939803) (lf 1103500666028621846) (lf 14966939803) (lf 14966939803)) (node (lf 3211553) (lf 972885281584381972) (lf 3211553) (lf 3211553))) (node (node (lf 10404098780955983101962) (lf 1117015862219309152) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216705591) (lf 1144016568389795898) (lf 69823216705591) (lf 69823216705591)) (node (lf 125909316706469) (lf 7010429355525432049672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490121) (lf 828753601236353050) (lf 3490121) (lf 3490121))) (node (node (lf 15235080355) (lf 1116978477548503068) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 116555346772040) (lf 1630279) (lf 1630279)) (node (lf 130857723101360) (lf 8191246156226359771144) (lf 130857723101360) (lf 130857723101360)) (node (lf 3506553) (lf 972870989006962730) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 9060024331) (lf 114362363969616) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1026906484061798428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477229061188665352) (lf 136347495776328) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1859763) (lf 7969660049559096819724) (lf 1859763) (lf 1859763))) (node (node (lf 3020038157) (lf 1008900883591462956) (lf 7969930285327948841008) (lf 3020038157)) (node (lf 11879702695) (lf 1117019159478976552) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1103466580228128776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 8191246158425383026700) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1116992771199664182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382309134366) (lf 101166210834470) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3391789) (lf 747687708163620886) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 819740897712603164) (lf 103914386186389) (lf 103914386186389)) (node (lf 7084410014100092207262) (lf 9150620990736868098106) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16577781959) (lf 107761266589704) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 108862657576992) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 954848888546885643) (lf 107764488912934) (lf 1335443)) (node (lf 58827831877675) (lf 94565113888808) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 7453178237092054122508) (lf 7986667575) (lf 7986667575))) (node (node (lf 253963) (lf 954863185889493046) (lf 999907981276201030) (lf 253963)) (node (lf 91880723694654925561987088) (lf 864785693569187884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 666609718919331852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 90169885851668) (lf 3162383) (lf 3162383))) (node (node (lf 14295474325) (lf 116557292945492) (lf 14295474325) (lf 14295474325)) (node (lf 105016045559979) (lf 8486511180285328752694) (lf 105016045559979) (lf 105016045559979)) (node (lf 1585320401457250336) (lf 134704134651984) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 107764488781846) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 7084369465202851627036) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118384) (lf 8486457142587358347328) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13355992209000575352874) (lf 7674593206973476683784) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3506533) (lf 114361557975072) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 8191246172719034187814) (lf 13221666949)) (node (lf 164929764409356) (lf 105557948629032) (lf 164929764409356) (lf 164929764409356)) (node (lf 16040714443) (lf 126450951569494) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521802424) (lf 972867688861466636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695879) (lf 102259413696523) (lf 972886384317235270) (lf 1695879)) (node (lf 3959873587) (lf 8412724198492798189612) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 1103486372243030036) (lf 15101272277) (lf 15101272277)) (node (lf 3195163) (lf 7305658332095684329492) (lf 3195163) (lf 3195163))) (node (node (lf 14564139159) (lf 136348502523990) (lf 14564139159) (lf 14564139159)) (node (lf 12953559213) (lf 864793388808405050) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 828739306377019400) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 765696601867157530) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 7822284264148849655836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 140203773452495) (lf 882809989696569352) (lf 140203773452495) (lf 140203773452495)) (node (lf 3482023) (lf 765703207124287526) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523944) (lf 8781541985277836836906) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 1026937269984591912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 9150621013826612281444) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902398014) (lf 882802293383495692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731940489) (lf 1144016568994218042) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 8486340043499488362550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060556288154) (lf 16443179040) (lf 122060556288154) (lf 122060556288154)) (node (lf 3162407) (lf 8191246162823429537812) (lf 3162407) (lf 3162407))) (node (node (lf 10671595675) (lf 1117018059967332359) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405495) (lf 8486457139288823463994) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074083391570215076) (lf 7969660047360073564168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 7453250302382673575962) (lf 3391821) (lf 3391821))) (node (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 125351037157448) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 8191327221019652587528) (lf 974899) (lf 974899)) (node (lf 3375485) (lf 891809494249029680) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726475) (lf 972886382169751622) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 9150620974244193681436) (lf 100617059360931) (lf 100617059360931)) (node (lf 7181262915) (lf 1026937269984608340) (lf 7181262915) (lf 7181262915)) (node (lf 2007269) (lf 828744804203675660) (lf 2007269) (lf 2007269))) (node (node (lf 86321394720901) (lf 1035922479140667403) (lf 891817192172601406) (lf 86321394720901)) (node (lf 12819226795) (lf 7822239236948668891180) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1103473177297993736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 8191327223218675843084) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 123154362794056) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 8412670160794827784246) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 134702523826218) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 107763146604566) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 85767678656540) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371810785588483047582) (lf 9372062984415078187066) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805726941383) (lf 747687707224096776) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 855775192826560544) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 85771235803164) (lf 972878685722574886) (lf 1089541)) (node (lf 96218878664867) (lf 864791188308672552) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 9371981933915436531796) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 101164465258508) (lf 17114783975) (lf 17114783975))) (node (node (lf 647215) (lf 1008906381149601846) (lf 1071975470918910040) (lf 647215)) (node (lf 106114751783085) (lf 1116987273641525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 134701181403148) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 107762071896084) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856606773254) (lf 1035944471588290644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 8486529194683838267446) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709890961617) (lf 134706147917934) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440955) (lf 999900282413105174) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 8264961085922410414108) (lf 4228112407) (lf 4228112407)) (node (lf 106115490054320) (lf 1008911876090413120) (lf 106115490054320) (lf 106115490054320)) (node (lf 1941677) (lf 882798994580127752) (lf 1941677) (lf 1941677)) (node (lf 3424615) (lf 972881979022753824) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 94567328481320) (lf 828759099868315690) (lf 73735)) (node (lf 103915460059301) (lf 1035933474257109032) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 139646433312854) (lf 1712209) (lf 1712209)) (node (lf 3113082) (lf 7010510422517748121612) (lf 3113082) (lf 3113082))) (node (node (lf 7600842271574581133446) (lf 102260353220619) (lf 972891881875374160) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 14967087315) (lf 1103500665894404116) (lf 14967087315) (lf 14967087315)) (node (lf 3326235) (lf 7305703368091958116372) (lf 3326235) (lf 3326235))) (node (node (lf 14564139145) (lf 1026943869403299936) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 864793390150582330) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 7674476113383164837896) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 891797393312579610) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 864776897476165660) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 9371981922920320254016) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040960177) (lf 891820487486259208) (lf 16040960177) (lf 16040960177)) (node (lf 3473779) (lf 891803996690890790) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9731907717) (lf 139646432772107) (lf 936849889374634032) (lf 9731907717)) (node (lf 1433647) (lf 1144030862041055272) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 9372063007504822370404) (lf 1728659) (lf 1728659)) (node (lf 140204310257855) (lf 107764488699916) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940553) (lf 954868679756480523) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 864791189785149494) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810645) (lf 134701986906160) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 738675011350642710) (lf 3309863) (lf 3309863))) (node (node (lf 12550627475) (lf 126450951569419) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372719) (lf 1008908577555529786) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 738672811387830280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539277) (lf 107764488814618) (lf 3539277) (lf 3539277))) (node (node (lf 1026915284114751620) (lf 1008892084881113116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 139646433149000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091)) (node (lf 3473789) (lf 104465954013246) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 819740903148535836) (lf 999917875538673752) (lf 1335429)) (node (lf 1035927981061849222) (lf 9372062967922403770396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113263322349706) (lf 1144030862041071700) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 7969669056758351577100) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 1144008871808172043) (lf 108864805994566) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 819749697295401004) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1103490769484300296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 7969669061156398088212) (lf 3260681) (lf 3260681))) (node (node (lf 1946329107) (lf 125351037042699) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261814) (lf 9371900852629469298742) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 16443277496) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873428) (lf 85769020833820) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926223028272) (lf 1026926274868215872) (lf 175926223028272) (lf 175926223028272)) (node (lf 16711999717) (lf 107763146489864) (lf 16711999717) (lf 16711999717)) (node (lf 3440993) (lf 972868784883023904) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 7969849215037097885734) (lf 9463472261)) (node (lf 783720904639398026) (lf 1035927976698888232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1026943867054456918) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 936825693675978764) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 1035927976698888203) (lf 7674737351848366751806) (lf 1302673)) (node (lf 12953460909) (lf 8486457131592242069548) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 1103490769752735756) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 792723704303190036) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 1117009263874179083) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221098) (lf 1035927976967716918) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709958062288) (lf 1103500669920936016) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244351) (lf 972885281718599702) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 9150404801462079504412) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 1144019866924793920) (lf 6644359235) (lf 6644359235)) (node (lf 61030076833871) (lf 855785093397463048) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 122058944790560) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 102263909990440) (lf 909828291207708714) (lf 1122439)) (node (lf 103915728511141) (lf 5771952168) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 9150612004428334268512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941725) (lf 7969741114352389636108) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 1035930177937129530) (lf 7969930297422576746566) (lf 3288473613)) (node (lf 20669939732) (lf 1116987273641803820) (lf 20669939732) (lf 20669939732)) (node (lf 14832787611) (lf 134702523662358) (lf 14832787611) (lf 14832787611)) (node (lf 3473693) (lf 936849887495585812) (lf 3473693) (lf 3473693))) (node (node (lf 118759605059720) (lf 123152416636939) (lf 118759605059720) (lf 118759605059720)) (node (lf 69823350956087) (lf 1008908577555415098) (lf 69823350956087) (lf 69823350956087)) (node (lf 23891583074) (lf 738671711876186120) (lf 23891583074) (lf 23891583074)) (node (lf 3342663) (lf 765702106941571098) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 85767678918684) (lf 12013838499) (lf 12013838499)) (node (lf 125357547602052) (lf 116554004594760) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941713) (lf 999906878543347720) (lf 1941713) (lf 1941713)) (node (lf 3408249) (lf 792727003911815210) (lf 3408249) (lf 3408249)))) (node (node (node (lf 221195) (lf 837764098019508268) (lf 7305766433879904206896) (lf 221195)) (node (lf 7449485359) (lf 139646433148968) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 1144050653250650218) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204243140798) (lf 8781505939988143390732) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1543675923) (lf 1026926274868150283) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 864791191127326774) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 13154680955) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 90170020069398) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 1144040757645852683) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 8412724206189379584058) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400238163494748198) (lf 7305586267904576503816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 972885281987035162) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 1116978477548617756) (lf 1368103) (lf 1368103)) (node (lf 126457663250566) (lf 1117015860944044104) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023669) (lf 6272559594774731063308) (lf 2023669) (lf 2023669)) (node (lf 3383707) (lf 114361558663248) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 891817190830424126) (lf 548869)) (node (lf 56628540153895) (lf 9150593952646429409308) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852041) (lf 1144039658134208584) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 94567060389932) (lf 999906881227702320) (lf 1400971)) (node (lf 7449468967) (lf 125351439925288) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 666607519896076296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1026920777310076982) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701903) (lf 134704671260760) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 936831191234117654) (lf 3309867) (lf 3309867))) (node (node (lf 1279038238836817932) (lf 1144050653854679160) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 1026922976736215098) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577847527) (lf 7305604282303086018568) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 96768029491232) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 85770967253020) (lf 7010555472807673069606) (lf 1204363)) (node (lf 162730472685576) (lf 1008900880973791272) (lf 162730472685576) (lf 162730472685576)) (node (lf 22280749068) (lf 9371954912317672259668) (lf 22280749068) (lf 22280749068)) (node (lf 8523800631) (lf 7010456379322219577356) (lf 8523800631) (lf 8523800631))) (node (node (lf 139275) (lf 100064618414134) (lf 130855038550126) (lf 139275)) (node (lf 35737416605737) (lf 9371783753541599313964) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 1103503963624030216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 882790199292280852) (lf 3244301) (lf 3244301))) (node (node (lf 10537312403) (lf 136348502523976) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957909018) (lf 1116992771199778870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287299617) (lf 1103490773108179006) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 7305703369191469744150) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421873) (lf 954868679890862144) (lf 106115691421873) (lf 106115691421873)) (node (lf 58830516477995) (lf 828753600028393480) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 13154844704) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 85771235967004) (lf 999906880556613670) (lf 11074117765)) (node (lf 26941055131661) (lf 954865381221548072) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 125351439925334) (lf 16040730831) (lf 16040730831)) (node (lf 16712130777) (lf 855774098549620748) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695883) (lf 1144014369366392843) (lf 8781623061066245931070) (lf 1695883)) (node (lf 450611) (lf 94565114232876) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 134701181468692) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 972867689398337556) (lf 3293463) (lf 3293463))) (node (node (lf 14563860629) (lf 123151745466379) (lf 14563860629) (lf 14563860629)) (node (lf 12953559227) (lf 9372062982216054931510) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 630578716770140168) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 7969930271034297679894) (lf 3440961) (lf 3440961))) (node (node (lf 53328528793629) (lf 9150422815860589019164) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 9371954901322555981888) (lf 15235326147) (lf 15235326147)) (node (lf 17114718439) (lf 972878683709308936) (lf 17114718439) (lf 17114718439)) (node (lf 3285391) (lf 972891874627551264) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950981) (lf 123154362794024) (lf 8781505956480817807402) (lf 40134925950981)) (node (lf 130303739076749) (lf 139646433034280) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1117015860944126048) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 7305676342096147333132) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 1116994971229945914) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 837769592020877366) (lf 34638307581975) (lf 34638307581975)) (node (lf 14161633435) (lf 1103475377529241626) (lf 14161633435) (lf 14161633435)) (node (lf 3244321) (lf 999906879348654100) (lf 3244321) (lf 3244321))) (node (node (lf 10404224882845128286218) (lf 1144037459110920203) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 96111964126363120197550110) (lf 954865381355978810) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906676933) (lf 882786899952041992) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 6494019610548032061466) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 954848888681562140) (lf 12013887651) (lf 12013887651)) (node (lf 43435608825923) (lf 1117009263874179144) (lf 43435608825923) (lf 43435608825923)) (node (lf 1007735) (lf 7674755336560062316552) (lf 1007735) (lf 1007735)) (node (lf 3539321) (lf 101166882258992) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 102263909990407) (lf 118760410480728) (lf 286739)) (node (lf 88859811084653856798556166) (lf 9150611967044938924060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477229061658451976) (lf 139646433312840) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1728691) (lf 8191020978444014092300) (lf 1728691) (lf 1728691))) (node (node (lf 3020005381) (lf 1008900880973791243) (lf 8191327243009885143088) (lf 3020005381)) (node (lf 12819243183) (lf 136347495776296) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 134699301470216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 8781541968785162420236) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1144014369366540342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321423) (lf 1103490771497566246) (lf 15101321423) (lf 15101321423)) (node (lf 3440941) (lf 765702106673135638) (lf 3440941) (lf 3440941))) (node (node (lf 121506572230805) (lf 864776894657396764) (lf 121506572230805) (lf 121506572230805)) (node (lf 9371810785588751548590) (lf 9371981919621785370682) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16577781927) (lf 891787497707929608) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 114360215797792) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 891813892429758502) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 9371972926716181774420) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 7969687071156861091852) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 100064618528822) (lf 972891881070067792) (lf 385035)) (node (lf 11215841098488869093392) (lf 9150449846254446313516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 1103464381473275916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 765693303332274196) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 116554004594699) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559963) (lf 1008906379203444790) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401054597152) (lf 114362363633744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522871) (lf 891813891356016662) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 819740898920677404) (lf 2080595991) (lf 2080595991)) (node (lf 106115624304824) (lf 954868681233039424) (lf 106115624304824) (lf 106115624304824)) (node (lf 13355992207350703931434) (lf 7969741112153366380552) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3539301) (lf 118759604551712) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 1144000076319801372) (lf 7969930279830390702118) (lf 13221798021)) (node (lf 164929965760524) (lf 105558888153128) (lf 164929965760524) (lf 164929965760524)) (node (lf 14966972615) (lf 1117019159478976598) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 999889286625738764) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 954865381221548043) (lf 999907982081507398) (lf 1433759)) (node (lf 12550856883) (lf 1008900881645305900) (lf 12550856883) (lf 12550856883)) (node (lf 16711885013) (lf 134703328952340) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 7969741118750436147220) (lf 3244315) (lf 3244315))) (node (node (lf 12416360585) (lf 136347495612427) (lf 12416360585) (lf 12416360585)) (node (lf 12953559197) (lf 8265006138411358617658) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 882782501905465352) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 101165404782618) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 864776896133988380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 9371972915721065496640) (lf 14161633475) (lf 14161633475)) (node (lf 140203773452463) (lf 7305766411889671651336) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359091) (lf 792724804888559654) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605864921497911300) (lf 136347495235595) (lf 107764488994864) (lf 79791760605864921497911300)) (node (lf 8707709976289488486540) (lf 1035944469373550632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 9371981942711529554020) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544365527102) (lf 7305703363693911605260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456909) (lf 1144016568389681163) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 9150422830154240180278) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960373571738) (lf 12349038624) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211559) (lf 7969930269934786052116) (lf 3211559) (lf 3211559))) (node (node (lf 10537361555) (lf 1117018059967332363) (lf 10537361555) (lf 10537361555)) (node (lf 106115691405487) (lf 954865382698156090) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 8191020976244990836744) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 7674611231267590848538) (lf 3440973) (lf 3440973))) (node (node (lf 125905692565637) (lf 954848890023739420) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 126450683002952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007715) (lf 8781623031379431981064) (lf 1007715) (lf 1007715)) (node (lf 3391869) (lf 936845490522816560) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 85770966990876) (lf 999907979934023750) (lf 1106053)) (node (lf 127005875298467) (lf 9371981903129110954012) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174300739) (lf 1035944469373567060) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007253) (lf 882787999732121612) (lf 2007253) (lf 2007253))) (node (node (lf 95117487743109) (lf 94565113888779) (lf 909831590682116158) (lf 95117487743109)) (node (lf 16040452267) (lf 819749695953223724) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 1103475376321282056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 8781650055176219508748) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 123151745351691) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 8486457137089800208438) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862815) (lf 134703329181744) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 936838892513525782) (lf 3178801) (lf 3178801))) (node (node (lf 121506572181645) (lf 1008892084880736284) (lf 121506572181645) (lf 121506572181645)) (node (lf 9371806279240076607646) (lf 954868679756546112) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 131407143297191) (lf 765702105733611528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3318163) (lf 107763279904800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 999900283486847014) (lf 872488965)) (node (lf 102816082665643) (lf 100060390408232) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1117009263874359380) (lf 6375989323) (lf 6375989323)) (node (lf 17114783927) (lf 855760899175350284) (lf 17114783927) (lf 17114783927))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 891820491110137918) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 1144008871808401452) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 1103473177566429196) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 891794094777696276) (lf 3326223) (lf 3326223))) (node (node (lf 10256777031044682629126) (lf 1035944469373550603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 1026920777712959542) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714764496) (lf 1103496271203270726) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473723) (lf 891820488425783318) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1026926274868330560) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 7305676339897124077576) (lf 15906676909) (lf 15906676909)) (node (lf 3457383) (lf 108864805060640) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 100059182333963) (lf 7305703380186586021930) (lf 188423)) (node (lf 95119232770189) (lf 1116998268757737512) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 1144050653250650198) (lf 5436465225) (lf 5436465225)) (node (lf 2007277) (lf 882796795825274892) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 102263910219834) (lf 1071971073677705296) (lf 1187857)) (node (lf 12550824083) (lf 9371972904725949218860) (lf 12550824083) (lf 12550824083)) (node (lf 14967087307) (lf 1103503964429336596) (lf 14967087307) (lf 14967087307)) (node (lf 3375389) (lf 855785094202769428) (lf 3375389) (lf 3375389))) (node (node (lf 101165137297544) (lf 1035951068658057312) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356244535) (lf 9150449853951027707962) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 909811792090497050) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 9150449837458353291292) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 1116998268758081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958097) (lf 909834885995773960) (lf 1958097) (lf 1958097)) (node (lf 3506547) (lf 936839992964677670) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79174032212100) (lf 819749693805658123) (lf 972878686393663536) (lf 79174032212100)) (node (lf 3288719403) (lf 123151745466408) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1117019159479009382) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 936849886958714892) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14027202705) (lf 105562176667712) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 16443179172) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 6272586621870053474326) (lf 3326247) (lf 3326247))) (node (node (lf 6862900449933387776138) (lf 1117019160485757030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 1026922976333447226) (lf 106115691372703) (lf 106115691372703)) (node (lf 65427854647335) (lf 6124994647185017716744) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 909828290133966874) (lf 3178833) (lf 3178833))) (node (node (lf 125355399856260) (lf 1026906483659030556) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263053914246) (lf 1026943867054456904) (lf 113263053914246) (lf 113263053914246)) (node (lf 811059) (lf 666609712812425228) (lf 811059) (lf 811059)) (node (lf 3506557) (lf 13154844836) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 819740903416971292) (lf 1071975469576732760) (lf 1597573)) (node (lf 1035927981531652230) (lf 819749693805658152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436432397) (lf 8412724220483030745172) (lf 5436432397) (lf 5436432397)) (node (lf 8121147479) (lf 8781325796003048243212) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 837769595309211702) (lf 111063829250122) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 9150404810258172526636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 1103492968507588616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 738675011216424980) (lf 3293449) (lf 3293449))) (node (node (lf 5704425491) (lf 126452897726536) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 1008906378532274230) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 13154844795) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 7674593214670058078230) (lf 3391797) (lf 3391797))) (node (node (lf 990895282651873420) (lf 1116978477548240924) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 175926223028256) (lf 1035933474257174592) (lf 175926223028256) (lf 175926223028256)) (node (lf 2040039) (lf 891802895300214792) (lf 2040039) (lf 2040039)) (node (lf 3490145) (lf 999890383049900064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1035913685262712860) (lf 8191210143922015158310) (lf 10000343173)) (node (lf 837765199746654346) (lf 1116992771199516712) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 123152416637014) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161176) (lf 972854491231813644) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433745) (lf 100064887128118) (lf 7969885257028256448574) (lf 1433745)) (node (lf 11879686289) (lf 954857686116761644) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 891789700288266252) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 101166076821524) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 1117009265149542484) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221082) (lf 9150620988537844842550) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709823844560) (lf 972891876976427088) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309887) (lf 999906879482871830) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 9371765730346996776988) (lf 14966579355) (lf 14966579355)) (node (lf 11880144581317376917571) (lf 8412724209487914467392) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 61030076833839) (lf 107764488667144) (lf 61030076833839) (lf 61030076833839)) (node (lf 3457387) (lf 130855037943840) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 9060286504) (lf 972878685991010346) (lf 1237127)) (node (lf 97318390243469) (lf 123151745351720) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 9371972933313251541088) (lf 15101206735) (lf 15101206735)) (node (lf 1941693) (lf 8191102043237306908684) (lf 1941693) (lf 1941693))) (node (node (lf 5435957261) (lf 1035930175722176523) (lf 8191327255104513048646) (lf 5435957261)) (node (lf 20669939732) (lf 1144008871808679980) (lf 20669939732) (lf 20669939732)) (node (lf 14832722075) (lf 134703328968726) (lf 14832722075) (lf 14832722075)) (node (lf 3490077) (lf 972878684514615316) (lf 3490077) (lf 3490077))) (node (node (lf 118759605043336) (lf 123154631311456) (lf 118759605043336) (lf 118759605043336)) (node (lf 69823350956079) (lf 1026922976333332538) (lf 69823350956079) (lf 69823350956079)) (node (lf 2916453) (lf 6124985639985762959368) (lf 2916453) (lf 2916453)) (node (lf 3408201) (lf 792723704705843226) (lf 3408201) (lf 3408201))) (node (node (lf 15235063971) (lf 1026906483658915868) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1008922871206674504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941681) (lf 1071964472581406728) (lf 1941681) (lf 1941681)) (node (lf 3424633) (lf 101166479605802) (lf 3424633) (lf 3424633)))) (node (node (node (lf 352267) (lf 864785690750451723) (lf 7969849220534656024624) (lf 352267)) (node (lf 3154468903) (lf 1026943867054456872) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647124) (lf 134700107522068) (lf 186922681647124) (lf 186922681647124)) (node (lf 140203706269886) (lf 891820487754694668) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 9150449851752004452406) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 134703463301190) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 747680004065984534) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 136347495776267) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 8486511182484352008250) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563297027211302) (lf 7969669054559328321544) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375445) (lf 7674737332057157451802) (lf 3375445) (lf 3375445))) (node (node (lf 30239321546787) (lf 1144000075715493916) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177349128326) (lf 1144037459110920264) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267)) (node (lf 3408255) (lf 118759605174360) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p36997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c14580d48eaf0afc06a46b1816e474c09b46ad816e1ab435887e90fb21a5c3ab806d000e0fba931c061051a035292ac05524a9498617386c6a4bf0b9c8f5525d8aea171235ac0b70d6a496e3cb87c90b89495e21680550772495a92cc05524af100c1f85255800e01b235bc6b7016d494e02a8136a4a3166c0fb524f8b4a1062885c5252215493635680b6a497166c0f947d1a356083a37ac7f10fa217ea355c0930d561bd2519c35b1465492615e83b0a48f47b438c524581c2088c13c86c6a3b70e6c15951b98a4a1172363c0550d8e1e5c37a820d001e00148dc46c780aa1a7c36391da8ddb1bb410851bd816e46f40e85243848a0b0a920c105035e01fc19082e702c648bc36186cea383005405b91c10d091c1e3cb8706a387021c8e1523f83b609ba3aec7410eb948f639f87970da548ee023825703b607c2357c6af016d442e05b845d22161ab291cd213074548de8f781cca46b0af413751f3809647ca919c05501b2024c0369231a3da1a9a917c105026908be190822ea45b06f41478392a45701fc117471f8fe21c7a914c2a70745489e1ad839ca44b046c2598158a4471ffc399c7f10e65488602a80e10352073409a921f8d861b9a90ec7c70e09486e0de829907254866259853887ef018c22183c107ed485e38386ab8f2e1aaa90ac0ef04be0b0a8e8c08301de097c8e852138fbe1d1a908c641241f19543ee87f10fdd483639186fd8f9a1bf2905d18305b948262dc8598a40f0c6c1d75205a28214aa901c61b0c811f7e3f087dea4031ad405b51ff862a0eba3c0c7f10f0147f616482dc8cdb1894281866ca3f70b2416d51f9837a0e5a8fbc54321ed46161668365064d1fee3fe87fb230947d622380d48d1b03b434651f383b207c28f4c2c923d11c0e11880b723821c0a380c7e90e0147c60ea857504251bc63ec86f0a3df1b9c8f6c7d90d35469e02c8223234d47ae02b80b723a604ea8f4c2db22c60c9a398c7fd0e61479e16d9183a3061902050c0830141469e01c806a8e3f1c7c16d46a58fd61a92157d1a7055d43f62fd865521fa1f3a8f2c6950cd9478e34a9184a36317ec8d887a4a3a3011c04e51cd8fd61c0a376d1d10de11a36041803d01391a2e3ae80b70d1a1ada341c6ed0dea1a0c34586970eb647328f0c6b1016d47368e6806ea3bf1f643ab51dd8772129c1fa51db80d6000c09a51d9808244328ebc089088203528ead1d3016d1a2634480b68d871f6436151d38d8647463ec86b08d131a2435951cf816e1ad4158871b8d161c6a8e6c00707e11afe3f486bea34b01ac05b91a50d2d472e14c806105ee0862362c7c70da11a2634486c50269027e041809ea36b46d437651c9835e04d28e3c7e90dd9471618a83b48d9b1fac36651c383b6090a3a9c7e90ea547063f586aea37f1b8c0e751bda34a1b8a8ddc0bd05851bce36287c70de546e609a806b236f1afc8dac7e90d2d46ce37286bb8fd61aea8d8c7fd0f9d07ee04381faa35f1a2c37a51ad8ffe1eee3f887baa3571bd405b868b0d6907ee14a823e83e707cc00e81faa353075410642ad855a469e05b8717234b1fa435651a3817a02fc1cb51a180c20a640ec8218a33f018414c81d90435467603183c107f5466e00f803103e146660219104a32f188c8cac66b0d2b1fec34a87ed8fda19521c8c44f0a6d0e3e1c880cf071d464e06883928e5f171c33d46938d261cba8b1d1630e6146460f181e50c21463e317918d899e462e309831b0c99190e32187faa313187431f5187823605628c2c61b22cd460e3ee91818fe21c7a347c68f0fbe18fa8bfc7df0d1e1d1c1ce46438d2a1f6c321517d8c520fb4256517b8c6645e630983190c9945ae069851c8a5b1954296916b0fdd45de3198613062e1932348c79f0d221d2c1cf5175a23200ca8b9c52b08ce1e748b8c78308f945be313866c8e531ff4394516d8f0245ae3f8879aa2d3072c1cf51678c9e19b2390c721073e1a3c3a351658ff6458e3fe871ca2c30b7488dc65522361c828afc45b0a514576163820705d51f4e3e985faa2b71b6c3c1c7e10f054566317867aa2af0ea42f2865d0c9614fa8aac4ad0efe1e2e3fe878aa2a70cfc1a082d50479453e8a78610a2a31f8439042b985820ae406a45d38ba6198a8a7c02d005e15528a6c1e9052e08f28a5c34f0cc5452614a823aa28f0a4c11e51458c7e450e29491418fbe1f843ce513f8c4e0d74175513d896e44ee233847aa273006c01783daa26f07740ed8342a26b0cfc1a19133810e076c14a823ca263076c12a823aa25f0dcc19f512d86920d0a895c34d0cc544a603183f6a24f1d64892c7c70d890fe61fc91238b0616343085121818e0334019511f8abe447632a87a922371f843f9511983ba077c308511780c611241fb511588a60352889cac906922de2888c6130c5e1932887c05d01e601da886c05d00ed442e3f48776a213110c883c06307820fe2882c05d01ea01da881c05d08860fe2880c44307ed43fe32a839d0fde1fc43a250fd8ffa1fb287dc297047d43e60f0823aa1ef19042ad87dd0f4f1fc43d350f58caa1c443e687f4a1e71ff43fd50f18c42190a238c46f08e200ca877c64321db17b416d50eb8ca60b341ab8324a1d307841498220a1cf12ec22d90e29737439c25e84bf1735439e5cc84c7176943965dd8bc509762e8a871c3ed0811) (ReplayFast.packedGroup 6 0x48de1cd81ab246d4c5e0da82e7026908ce111827f03aa469c34b91c70e02499c11982e70fa547c613f81d523e14c560bb811709d14c4e02480a08bab17543314595888a14722c9c5930b2a1842988c5550c214c3e1318662a61b13f4331530b8c6e19e21e6c3cd07961842984c3c707b54c1e2e48678a26f44dc0fb5305a51a092a981c65321fd4c0621887a0a5ff017c0e080d4a5fb0eac33152fb880e01b497cc6a10efa117297bc5df0cc54bd602280a0a37f1afc8df52f383820a3c1d482f907194bc62f08662a5df0a0c8f052ed81a6118a975c017013d4ba60e2838ca5cf011404f52dd81de011c96e52e5864206c40b152e386a216d413852e186e2035296fc28f038a49d296ec25f01414b6e0e29114a5b3041c0a051f58382017c8fa52d78d4a1b9296ac305060618423a8c44f07fd0efe1df8750a22b0a7488a52d3889e0ff2968d1ef039d4b3e1e092cd889e44a2965c2c906494b263ea8771084d4b1e37181cd258b0b6c8c0874507394b0e29381cea58316241ff4015826e449400a52bf8886118a95ec5dd0cc5099e13382650cc54aee33b85d0a5731cc43f652b7878244a295ac2e306394ace1e083daa56300c41ee52af8c26198a956c03d01da4432955c4a702754aa63d091bea53b4a741c652a7804607c2952c31f07194a8e023809ea54344640fc529f8d0e1c7294ec29d0cf14a6e01e809e84db1d3432a426984da197c134528b8cee0a741ca511da23a157293bc56b07bd49663c885faa4a7011c078809ea49f04140d386a70d461aa436186cb0dd204d40b181cd05c60c7c1cc838ca49b03c4050524587820f7a919c045014947c60499217046147a632a91e58e9a0e7a1e3c3c7078a18428f1c179013d477617591db8e521c728dcc6950cd146163f7879f0a510c463b987ee86130c2430483108d5701ec35547d180b21f42376c0590dd945be32791e487f3018c1fc468b886a1a2a341c05b0d0508be03f822ea1cb10c48dc4b9b84f6476a3fec081249d1fe602d91f08fef10dc8ee47f58c9e478a3f9c07b24651fc65cd90e48fd706a4945407780c601da3f4c06324ed1f860d492528fb306a492247d7885e49623e9c65323d11f3632991848f97012c0f847c98c9e45ba037c05500dd01ae02a806a80e30154038406d80aa01b2039c05500e516c632885b08b5b19442d645af8ca216ba2d5c6510b5516a632885a882c701f40b1420d80b20832118c07f0461059603e816482d301f40b443f180b60fc2049c07b01250fbe02d83ee87eb016c1fa43f380b60fca0b3c07d02cd084e02c8212841f0164107421180b2084209dc057027504de02b81368273015c09c413580ae04d2119c07f0465106604084188cd3193c33443258ca60c92195c65306550ca63298328864f194c193466b8c9e19aa337c64f0cdd1f1e3f087d28f6b1f843da478f8fc21e3a3b0c7e10ec11cb63f0872c8df71f8437d47a98fc21ea23e2c7f10fad1db63f8876c8e1b1fc438646d98fe21b6235ec7d90d791e863f4924c8d031fa434047678fd21f123a7c7e90ecd1d363a7874c8e771d3c39d47278e9e1c9a38ac74f0e291bfe3a786fe8dc31d3c370479f8f421e7a3c8c7a10f211e1e3d087868ee71e843b947658f421d9236fc7a10dbd0efe3e683be8f7f1f343df47b78f9a1eda3b8c7cd0ee11d8e3e687628f571f343d546878ffa1a1a3dcc7fd0f711ec63fe87b08e831d043e547998e821e623bec7410ef91e5e3cb87c88f2b1f1c3ca47938f8e1e4a374c7c70dd11a163f586848cab1fe432a47ef8fee19523ebc7ef0ca91f563fa86548f9f1fcc32a45fb8fae17ea3a8c7d50bf51a1e3e785fa877f1d441df40158d0e0052342c68500291a063408014a46f038402a9236a5330c840d8828106cd499e02c9266a393041402b91c8a523069c948466d8c9e19b28a6c0872299451e0439146a293021c8a45131810e44c2880c0632201029604180a48433018410c441d81121072110c06104410876030821c8437018410d421f80c2087a121c087048508ee043823a847b021c11e423f810e08fa87cc08721f1090604382408923185c248414180be050204ec0830139028e04180a28adb18542b644978c2e125a249c6170925123e30b848e892b185c24a464d8c2619320bbc08502ed0fee03183fa87fb018c1fe51178792445a887c041221d4a5e07a91d8a1d3018487451f5853a47d294ac54d07a548de91b806aa52709140f8529180fa03fc0bd8162a51f0934946c7230e231f34388469b8d361f6438c91daa34f038c8d3419b869a09aa0ccc19b0cc20662917c1b1245e487c0e6522f83620164173922ea43b15ac1ee46d180fa1b421ffc06307fd46ae361873c8da305a4119921d0da11cfe3cb873e8ed71d043b546cb8fd21b2a8d4d1ab04251aae13c80dd2352091c355528b81fa04d2944c10900654a1e0ec9285853649c60309270a50700c41f0528183b207da93fc13d023143ee04390faa4fb0a5c2e846b3888a179205bc6b3016d49ee0a48312a483016492052798046007403b527781ee110c06a527581ee270622280d4935726ac1ae89c0a4e70e6c0e652718b16086a252c4a524df128487e526d8ea61a5a345c05501021a2c92b526b8d9a1d52934c5790dea1eca927c3b9249d1bb637680b6a4cf09fc8d452658eaa1da63f58768a3a7)) (q (ReplayFast.packedGroup 6 0x3bd67ad82e71de950de0618027028116062c08610a86b13fc3e45433869a020c00c8087005244aca18d32904e150be2da826ea85b1efc39b542b8f561562750c083010e02147118f4d03023a824c2c8bf06ca2612a14c2712837006401481f692d325a42d546938d26190291ac6610cba020c0439234a82b194c3e24f518ca65052739ce731ee5389e04180851c6e389a759c621285138dea0d8eb302fe38da713ce271ea150a6176863f0d271a4c3f35427804e0064099542586ca1fd2a11c9390986257aa10c083010a13ec0cf541fa2e21f3aa0ed3a108f53a9633083b49c4f3a940c08e26a83705ec0be8e029c7f05fc71f4e739ce605f47d254198526078410d5417851a502a8cbc64f0b76465aa0ac22d0fda1cc4192541383ce07a430854118c2207a41a1540f8f3614aaa06c07f04ee4802a05c1d9043550269268351013d499621a83b907ea499420c5407820a1ac2a02c081086e1e826a3c0dd01ce351a6f5c5230a4e37aaa01c0e301ca3fbaa00c0ef04a602829ffc1bd067205da9fec6230cd54fee22883fca7f30a2c11e53f7851609440ed823a8ff71fec3ed53f58a8a15729f9d3e901aa02141a153f1883e38129f7d20f21e14c8699083eea42f075404992172455058e0d7810502c54fb6147838ca463091c8d3923101254fae3cf87eea7d3021c14a80d4a7cf03f40828df4a7cb16d405046b180ae1ac29f1c1d524554f8602793df8ad607da9eec04f00654f6e2a893d98c72184293cc0d3018249e410d53d78376043c0a053b988924ee28eac1a923aa04e29eac1bd06720a541c653d38672452299ec09108524cf40c353d18b560d54115833ca79f03bc05053cda2a21d1a9e5c36d059e0cf29e3d3c707694f261aa83aea76b13e49da53c7a5be14fa9e2c20720554f0e2a1855aa783119c25a847ca72b1ec43d2538f88ce4e3a402c79f10094e3e25a866d08fa1e0c400497d89a225e627d8538926f13e4331489589f2123a420c10902ed108e21189790dbe01f403d88951082061c08d897d273a24da4bcc6df00f62254420807d030e4e3c4bc84cf024224da4bec895272a2102211c42312fa193c3f75341852a0e5246fc50f0839225644a84f72681225603e807b00fe0d441a5889511be0b2419593bf8e6e4ef6388824ca777132c9ce5341a71e25e430993410cc54ee61e483fea76f1b840c353b58a7e14e41da92df075d4ece2db8662a753184c9d453b188da123a9d7c5b30cc54eb630993ab86a24ea62da866287c7193c3ea43d987b2007c1f153a7809e0f8a9d2c2c70e4e0b6a9d1c64f27431e1c3f7539f858e0b6a9cec4f508da12429cdc5f70ab14e662368494a72f0d6c194538fa71e1f7c211897d0c9e1f3a9cac07d00f64d2a3b6c76d0f354e4e3f687b90b594e46261863ea71f108c901897ca71b1f543df85aea7171ee438553898e6a45448fe53878fbe19029c2c4b926f34de423e535780fa01fc9ab538389ee4dea9c0c6df0fdd4dfe3c0850326fb1e6c294537b82e213aa9bcc78726ef1f9431f53758c3618fa9b8c7df08fa17ac31f49598a9e1534019490188da13a23abc2b70ead20561a48662884724044ac85110846181c33c85c909e6205403c847326e2107427653718c0e19e42e485cb0cfa06f4490494b8b961724490c0d5117b118429d4423917a24dc040807b26e2115449084230ede1e0c89e894aa6e7172c06a5371920225649b7c4f30a2214ea45ec90112b2144427988bd0a754dae909839e917b24044ac8511117a19e42e485cb0cfa13cc40a807908c203540de84ea917b18bc4bc8637117a252c48089590a2213cc9b6936b12421dbc25f87df21e14db62668536a6d7020403d845508494da6212936788aa14ea9afc12d09214d6e36f934b8242061a875c715049925d625c934e92d31efc3ea490192ea1944875808100fe25a495c86550fda1b843dc85ad0b7219ec9ad890109ee4d7a4b4c9750ca24d04875807d010201fc32a87ed0dc21cec3dc85ad0b5e4d442dc85f712d219ec195861526b6237c331934b12014d960a9819ca6c71b6c37087df26c319542f3863ea6bf4d14420535d8fda0b24398832aa6b701f403f835506520dcc46f5359857a17929abc2c906554d069a087b912ea19443f65355852e4d4e0ed823ca6a3020403f933ea69f483c31f534d8d1e1b6a875d0eb129618bc4bc84bd0c3218fc3ee87bb26814d2633a833ea68b01f403d9346a1d7252c3178979097a18dc45e85fd00fa01ec03f9345120243c43ee86d90e6643ac46f934b0cc613dc9a4534b80fa01ec1a5934990824d1e0e58184a68b252c3178979097a18dc30c85fd0c1222f44a5934511be0d1c897866302e213d4420893708ce18fc3ee8781024211f29a2c07d00fe0b34195868f0e694d0e222846101a94d06040807f0b6625a44ba933f8a8a16ba8fcc295067247e299ec7710db94cee02c875b23be46bc99cd1e10016083a99bc08108721e8299ac01b03e14cce024809e86d70c841b55331809607da997c3f124da01ba893c057094e1fdc893813a8d4700ec02b80db265a1fac35f86a2a65b0604049532b84f60e6c1b353298c2a07da993c27b07364c96900873f06cd4c8e27d81a2a64349b4036531fa1023a4620290849d0f3a442ba8e86a63b06ec0878176a5af024c96b81cea63703cc98cc0432219) (q (ReplayFast.packedGroup 6 0x5286202849f1225527e4a488af040e2192a4ec0cd01921934a4dc62f0a39526610986f30275525e1ae87c9292b0e74a49c74d100d524627b81710339523e16e91510f39523627e83daa9170944161548986e6521e1a383b0a90b13dc3315483a87247f2a40c06100be0e0c1678312a8ff088c7f3547d840e247aa3cc4cf0c9651e2a3dc86507da217aa3cc5a128e6009400b83df1fed51de031805d1b8251d61119070a8e7005c01181f6a8e318a492c917ca8df16840fb546d80c2017c1bc8308a8d7033405d8462a8d312fc42f54318cb650c2a33c69d0eb2100c92a83eea65706ac995546584f21f42341c683041d518e305860f03d55186121823d28bf0b3ca2ec349067d516e27b81a2a8b327dc25e8a00a8af0a1c1075455a2420ffaa29c45107fd4aee06080bf2575514631b867aa89f0f44308544d84fe084aa25c1130281512602d8575010216940ea9449041e512c37b5449a8921c26118870928971d042e154498552202640485c2a6d74dac3225447831a2102a22c611288711341e8841ca8831f543df85a8a86f1ee438e53cb868e4f2aa19c025002e0f72763c05f00ba056274ccec31d8e127c74c542f80c2086c01480d4a84f0d1c33154258b8e508e31a8678a76f17dc16f52f58bd617b4a1e4fe989f614ea7f1c63706f219f27eec65f07613f362fa855c9f0b197c32e819f1ec34bd40ce4f5f8a8615642108f5d8ee61eb27adc0911d471f543b884289d430a9c1274e6586ba0e7a4b2c4cd2739257e02480a491c3408481885a5207122b6411880e91471f3c42ed15105b520be267864c9033131c9a7480f811a20bc4519437018a02e404180190052086442e88ad0406081c470910d0b3607d46cd8e4501b23c4c0428f6101123fec470880f11460314061807905ce3fd41cb81af0cca171c40c9002915b00640148fd103ea15ac816488b8f1612ba417c82f1d4220bc46b88ad011a226c4268091111608b44c0488b8106021c730482f927e20ba41ac62b0a8e43f2397c6350e5d20be456882f011a259406380b9005600647518928905f3d6c49f882f106a20bc046808300560064445809107b639d2448c089010a13dc27648859c2e107c79d482f9eb620ba41dc3b9238120be49f80830056006404383db105e224441d809112be3992417c08d1eba1934259893f0ca620bc442893988ce5072417c08d127e194c04180871ebe20bc49c8091045a39827afd3a11e1d3d7606380c301120214303862f0a3a13c2787c467096a11ea758d3eb0a553abe9d093c09d47118c1ed845b21413a860468089010a13cc27786071167134432648ad8ca63a8449f88ad116625d630f89749d4350dc04686210ca619543e287270fba47f431f811b0966056a2fdc5fb1c871e1c23d495f845a257a71bc091049923162dc83550cf521f67588ea302fa380243cc4f31d41023618d88c5011a21f441188790c42194c9084e3385ba1c9c3f3863e91cb020c00c8087005223660fb827091a3156c45fc7ab0e4521f6046887d10470d340418087057a50ba40fc2c705b9023618d88c5011a228c40f834f11ae236441188e50fba22fc46848e58106021427e812d0341235e1a79420917f1e041a784c30f8a020c04285f108fa13dc429c11b0341211e32888e4904743c425e88d6903f208c49f9427048a0064014809103e2020c0428e211bf205ec718481988721ad2404c79724011056756817d1bf10236a1b9433011a105440c94431c6510560148245003207c40628029043202e400c80871f9a202420a8fdc901302140438f5d018a00a410c8e36882b088c8868d9688274edc32a408d811a0c6c462822d0ca622fc31084f509e6508c9a7408fa23647ea046d43706362314a198245003200a442981f11fd2211c7af80c500520864044808300f2021c7578fdd288e3f8c7218fcd1f0a3c3c13c881f101220642098415011a023c0d4810503fe47027f4c8471ebe03140148219010e38de1d48e37288e207a7afc22d1d5f22fc310893f2846391e31f8e27a82a1f72423ce271c8e08b41228083003200a404294450b66211c0fa94409c8f09140438085246a3d72713c3a50756391c1228019005207c47af944728860c847134e47848a006401481f1018a08640418087103e3d7c71b8321130b391c1238fe890a70c6c46294332886022404284ed1d4213fc4c2881f284a214a4c2ce33045a2612750c089010a14442764985818a030c044808509da14441cb89851c4d38ce0438ea11c6605f40bf8eae9c673a8404180871bfa05ec71954478106021c721817d1f09511604480850cc618042775443927e509aa20c0911c4150fe26193718fde1f3c3c39370a867020c042819902363f868fe87271deb194c32a4e379fc23c3c1738fcc927f022404284f52865231647588c51eb6213471b84f309ea259449f82cd02420b7439287872782254271bc8eb286e3bd47ad884d118a0b3406280c30112020c04284ed09de2544236893f284e048416e87250f0e4f044b28511072e262c1b28e369eb713dc7ad543d88fa50ee16e94398e4e1e227afc083010e02147108f5d048e3d7aa19c46d09dd3d6e1a78083010a067a77ac7d31eb623140628029010a50cc10c8ef4a867091491ac019005207c27adc8c5018a0064014889b0fa608647ad81f70b6e48d4a194f5b810a) (ReplayFast.packedGroup 6 0x37b60eb89551bda054c266805d1b5e36faa69c171059e0cfaa40c637290137b64aa81d700c637b42998153099a36bca3d90a0a10f3edc2018fb89bdb13346f64edd8bc6421a6f6cdaf02a642926d7c025002e0f6a4aacedd29b22554a7a895692ab3b740eb94d912aa36bc02e8ded0b3651cc6cd4ded92aa054c0eb4daf804a005c6d7848b0b360f7a6d7c40300c2219c0a990a1205a178ca694955a9b23b740eb895508061014a7894ec92ab536476e88b512c20334064805f00ba536c6f68d7f29e653d44ab89450a3a12ac6d7863f00c601843ee87a712aa171c2cc54f587da2512a79c05d1bb553b6201806121aa41142f191431d215366a7a81d729e612cca6c8edd116a2584031806100be054ca3d90a1205e3cbc7d489450bc6187c838863f29da1f62a7ac1d729e6018c02e81531b8153cea6c806329b64332a6ccedd116a2584a6c81d6a9e3018401194e929c2219aa77c5ed05b9536e76e88b529b62582a76c7dd29d7460440f54df85ce42f2a6cd4d929b712fc4a254d9819a02ec2318025002e0f6c245806300ba008c6f191a9a9d235c26e4c06300c2412c6e490489ae34054203901283af018c012801703ae35c4774947d1d870f742b58ec29ae3017403181d71dda017c7738d709de3502495e4d719dba075c02e80631ad2018476685e322863b520ebc1d71ae251ac77851438446219a778c40329b135c60eb8405080635c47788ee31dde133493b8ec49de3017c02e8ee78a6605626b8cef11dce35be01280171adb13341ed43bd80ba01846af828704f235c42ec8d60877715d414391e123be0fd400883bd077647ac17482e51acb18fc34387da990f35b42008d6a83af01746ad805d1ade017c0ac81d70a6613346b5947d24ee35720ebc4b300be01746ab81a9190e01846af8d6f190a3b7406680c900c6014c45a8813128a14744b084d307da128c25583eb08da13d44ab84950c6a51ac6b580e90c7e1f743d389550c22166416286770dea35940eb828505ce46a24aac5410ac215644aa4edd819a02ec02e851f08b63b748a184631ad51d663ac91df224a47840048136a287147c8a154d7840e21b28a1c0cd01763b742319142a9931d943f249079092072c483514388b622d402e9143299237a28a1c05d08b6054c6e24edda9b6450c0a98edca287116ca6b84052286537aa73c7690ddd53963ec82e505b9538e1429260a9bf535c20294db08b622d4030802329ca25dca6f94e729c653a62b59330a9cf43542eb90daa9cb0184011859b2662538e43694e19fb2406c11185e31fe1537e20280cd017601842ba8463209d535e45a94c908b622d4031806121ba412c2f1908b0446535aa6ed18105c1536e22d946b29b33b8ca6c94731d8953662b58ec4a9af21b48a1d1430c89535601280170c2e18541ef8cce9dbb116c06680bb29aa118c76e54d580be01740ae88b509a6122c22d946b2141534e111906ea4ef009400b9276a8ef018c030902f0bc651da975c12508ee134a7aac56b28e538ee05d92ea9c5738ac7aa817f1c7538ae0c0817b1c5553462fc85ed09594ebe30a93aea99f186c33454cd84c60b0aa65c2e7050a4752a64c4c709762532a63c8b509a5531601280171e3d52f61a58392a9670334012841ca95706bca03517b81960324a594daf80c201746d7805f1afe18dc33886350cea52ac8bd8dd2a9670e941ca549d8e3e1f7278fc56707b922d645a8f1f0c9652f4267806300ba009400b949d29663702a4ec05d004a005c201949ca987192c031805d004a005c26789450b3e16844ab83df07da51ec6e054bd9e3e52f445384cf0c960184012801710be167c2d0891f07be5306103902ca97b017c78f864b0c8e018418782c5122a133c4888913297a1c9402f805d29760b72a5fd16d09014cbe0098005265d52f602f805d0f0e4f04a5dc11b02ad52461a59490a973119c8be54b7869a0af41da54b59222048441354b3880616841ef909ca96306a43d054a580be01740ab549da96236faa3ec06328fa100c770547d80ba359a454c8a910c151ee201909ca2f70b9c45d4f1f9e3e22d4031805d22f6527418c947b10ca1684a3e94a51bc551f600b802303ee018c80a840310bd51ee0318017004651eca3e84030b4207dc80a547d80ba005c01185a103ee368aa3dc5a100c2005c01181f728fa3f628bdcf1f002e008ca37901c9e3f51ec8bd8f1ea58b0b1c9624f1f9e3e22d4031805d004a005c2d0947d0802101c1ee8dd4a96316841ef54a1893e3c32a3cc06300c23f5278fc8b51b92018c03089150a4e3e64030805f1226127c77f4dc980c6018402e8401080e36aa45acdc9063251e4a3d88b5019a02ec231806300c2017c02e8dad1e3e528482454af80c23f5aa56d4ad122a12dc4a254ad896a1304489547b90ce217c25d8864916b51f42cf88b50976527aa3cd47928f552a645f82daa8f7018400b80230b4207dc7ec8017004616840fb859f28f601746d1901b044652a2a3dd47b10d552ae031805d1bde15d46f1547b802e008c0fb806328f64052a54c0170046178c2d081f71fe122a649a8207115122d645a820712ad526e06680c92935529e02f805d1ae952962cf885f07da21aaa3ec8a70b3e51f2a51c06300be01746f68d81093e3792856c2e525893726a3c805d293a3724a3c949d00be018c85990ad1e6a)))) (q (q (ReplayFast.packedGroup 6 0x5e40c08d5100ba018c05d8017013a091422c8d691b6d1166074805d00c6017c6be81a901fa04dc36186e70d8247340308dab0192008403f827f03aa1ac49158459063e073c0bb817b1b0d35a6031805d1b3e02ec00b825701391a1603f81d50d09358633283949abf017402f92249ab7009400b84f907b5356600b802304ce07c2254c4a900ba018c0eb811b004a005c76384cd07b637526abc1cf02f2060404f8d508953033405d8463095121ae3058494895301740318dc100be35f41328de30c9601740318de100be35f41328d8f1aae1494254886b12c1355e031805d00be35f413288b508b6258430f886b8c7e53242064265893a12ec25f88b512c1075e06680bb03ae118c6bf886b00ba36fc4358d7f04c90e9602e8d8c84cb3a446b041d79afe0e940eb826500ba054c6ad426583ae35fc02e8d8a83af35fc435805d1b7e35fc1d2806300ba075c0a98d6883af0e940eb84ff10d635fc6ac8d5704c9356629a81531ac109966bf83a51ab2075c6af82650cc5358602e947d1ad5356602e81531909355e32e85dd0a75221e02f805d1af50ef629a92bc84cb017c02e826502a6355a132c4a7087606b444382650cc2196c32f805d00a6005c011864b02a635041de81f100f6036c89580b7063a4494171813884cb005c011826503e1221e25384ff0cc214ec21d81ad0176005ca0486610a76221c2f1805d02a63582443c0e704f23c7c064805d0042221c1a883491dde05dc6a08d5900f6501a78fc05d29e60d2c7778d5c9abf35fc1d2806100ba369c0a98d5e9ddf008400b84cd02653a6e17387d89bd74b440354d7f9afe21ac1d28063213a054c7704d7f83ae0e9443584031afe054c6f54d7f80be3a6c2538d7e9bd7100c43581d700c2017c8508f2d205a37ac2f1906e9aff10ec030805f00a653547718e9b1d9651ac0db85350bc63bc47698e0500f637b2435c3a5004a005c1ed848b07ba35fc0eb80cd0176017c02e856b099a118c7778d571ab621ac6b54eef88063b12774c05f00ba06b40db8d729d87032c05d92fd261e0b0a6bfcd7f00c6009400b8ec29aff35fc748c153074937266b7946a9aff009400b8d7f07b5365639382e09aff0e9424594a49ae3009400b894989120f6a3e5d09d080a36fa1d2c7cb004a008400b83a509f613e41ed894902663b924aac61f0c7d252601080170266018c02e8ee1080a359a1d2d46b0f96075c27f80630046255429e8949074a3ba4031805f295a101c8658f41091a1274496494989fe14f402e8949295a1014200849b125a12346ec49498046252420190d529d2406a3e5c1d709fe1f2c6b889551b2a37246bf8537129135fe6e484ff00ba100424d85371afd3726031805d09fe017c6f08de31afa148424e853712893656031805f1d22372477784071e82422424e8d949ddf018c0118ee9a3524332748c06100be1014201904f1e8e37ac8464ded81c6088c13c87a10d621a5c001806a9bd7129c6cac22310c935c6a3581d7190f13fc29c47cb8f96178c4aac06312aa321c77584071dd1321e20284031ddd2556031805d190e35a23e5c1d709fe017401189550bc614dc3e58d71074a252424d84011aff25142918d909ae3018402f8d71080a100c7a394e1094e21926b8c0631ae1255603192f729e253e42f18d290806101486a494980be01746c98de91afe21ae29284a712890e9627f806300be01746c78de31bd635f424e894483af075c4aa8ded12923654201840510d60e942f1853e90d7536486c853121a90e964aa8ded0a7e25546f689491b2a3c7c20280cb0192018402f853910d63eec8518f3d208a3a4407081a90fb2088c13c926105c642ec8bd83a5071a19dc197832d21b63df4834843d0aea01f498fc1d50fa121ae0eb8ded12923654202802310d653a47f8486b83ae37b44a48d95080a0184011886b29d23f62435cded12923654111886aa19f0b84845c8bf0abd21ae2028025002e0f742eb859b0ad621ac2ba901e9e3f101484592bd1e3d422ea788d309e3f10142018025002e34f486a8f1f0cc536560eb89551bda2524031908b219e101c6ca90caa19f018c6ca90cc8f9709743e5508b9bda017c03190cf1e8625247e1806120961154204875f2302178ca72908aa19f37b402f805d02ba25244aa81d71bda433c011931f294e53a4a1994790b4221b4a348864a94f14c4031806100be3edc79b90411a521f6417392bd05c642dc288917aa63f178c0318023263e53a47f65479844651e2867c06329b6433a4a4cded12aa075c031805d1292529c6ca8dd4a94f0174a538d951bb5529e02e84011bb23656a6c853e929325540eb8ded129253b26a3c34902ed2526298805d1292351ca7c8ef11a9d351e02e802329e23bc4a748d489293018402e8023129236a4a748d94929353f4031805d0046351c4a494e91b3d252600b802507ba008ca7485d70b36529c24f894900ba15d46d24d4780c601742eb8d471baa15d46ef4d4780ba178c2eb8db9011601ec031805f00ba014c13c8d471baa35ec6c68ddf093e06a421e86b10eb200441fa54fd80ba376c02e802329d2368a778c0bb002e3bc2a7dc6f1041d53e602e8c9aa9e7032c02e8023048a08eca798d48a9ef460c40f54f58ec6103aa79c2471b2d53c601280170c2e18541ef54ed80ba3774a6dc53929b3009400b848d07b5) (ReplayFast.packedGroup 6 0x469c1118f371e861a5c34c864b238e1aec6d78477024a003c080820d1d6613344b0426588b2075c070803900c6018402f82e520923d0484480fd234e088c13c86971bd61afc28f87e104ca4374406823285cb11640eb80e10072018c030805f08b6073c37391ed0d7a01ac37282e9234e3c74172904085d3018c02f90811e4e0b9693b80fd08ee04920b1cee705ca116c22c840702c6027440d81d701c200e40318053004a005c20b80fd03520ba41d481cf0dce1af436181250fd611dc17183db063a433426894c285d3206c0b18459077e075c20b80fd013a00e408d80cb00c60ba41cc846908ee13f409281a30d72485435f9317200d11a60eb8459013a0b9440d8163077e105c07e82e9073206a40708063019602ec0298025002e0b0c2da85d907b634a485b90d10cc60a14173843309f61a2422d8812877f018c0308025002e343c1df9040882f018c02f8025002e338479b83bfa91a4bda174c0e10072018c0d49221039a0b9c37390b70d7a401c092847724ed0b960b1809d103612a422c81d700c6018402f90a920923d0407e82e507320ea4a6f922085cb032c05d82c30b6a018c69b948482c70a8404e881b095211640eb80e10236018c030805f00ba014c0ab815905ca0ba48248f411efe0efc0b1831f082e0e641d4922f2179105e01c805f00c63d04030904901c2032c06480bb20260b0c12f93f7048a3a2483580932482493c85e43bf835203f407086cf0d961b0c98b87eb058e4b1a174c4b3101611640eb80e10072014c6a8851f099a1344433882b106221240d6843108ce187c0e7863f0dce1b8c3ed91ed0d861e843c5806b09621fac10182e885cb202c22c81d701c2014c17282e9077e354428f8867035a10c495442e980c6018468782e920810efe0108063050a0efc9ff85d91af90efe0318d27216e0ba66b892f685cb00840648177063e018c030904905ca0a1413f90bd27fe41aa172c06300c241240708039002e008c80981f1048a097c1288e89242e41aa119c1a901fa038401c80530d2e1a6434e86bf0f421aec37487e1024a073c23b851f0a02531a04ec4a908b2075c07080bb00c6017c00b8179030205ec1198f411d123dfc0d4809d048a0b948e8901285cb00840648177063e017c0318f4100c241248448de1234e088c9308697217a1c049ff93e320d508ce0eb818102f2018c05d805f002e08cc04f8e18846705e40eb818100c602ec03080170466027c72c42338352075c07e817900421164446840702f6060440d80e10072018c0298e3b197e39fc65e8e8b1ae24bdc7378de1234e088c3ec92610d2e1a6417482e51cf21afc9ff87e11cce01fc11986850f4211a420b8549077d3786031802104f20a1413f907d27fe415a446c17900c602ec00b8e48903712a40eb80630176005c330881b0a7e22346f081791bc6392604f8e2a9bc311640eb881b0952198429f853b09fe219c446851f01c200e4031805f1bc63784035869d0dd2073c0d481a71df537861a78351019602ec6f04de380c6009400b8d471ada39fa446c4a90cc2206c29d84ff0a7e11640eb811b004a005c045818110ce06642728e911ada22326acc35b0fe92236031841f2191219e25984cd09a220ac418884908ce187c256879126ed206e254845903ae00e408d8ee71036219c0458181111a06646f1845b00c2018c82488171c92088c6b5825d2111219e2548ee71036075c08d806310ce06647158e891aa3116c41b48678cc2196c32f84591ab2392422d88670dca4bf46a84e4980c6404a40dc45900c601846a3881b1d12396422d8e49228639ba724c0630cc2196c32f80cb01764bf4161825d1c913b9e0eb8d878236529240dc1d70302351c446865f08b200e406480630042378c22d8e9102ee0d24199881b1b0e41aa748c06100c6412406580bb00460d2c1a8834f047641ac74882c321113a460c080e1007248c26f1c1a901c2032c05d92d7106e37ac122834f1bc30b0c6b586e4911b075c031805f1e5e3d0470c845b1119351e06480bb0042005c0c88d470139223632f80cb00c6017c0118181106e0d2c1a8823b111a3c8c6c3c2471b0d12a625481a900be018c0d68f4503ae017408d8ee728d512a606680bb0952118a6dbd2b50d45361e330865b00c635ac6b48fec9aff119ca384d7d850e09fc8364d51819602eca6646e5a8f2018c7f644a983ae12a4372805d0236017c6a881591abf14d47784d5180c6005c011932919fd1b960eb84550236017c02e86e5264635440ac84b309a220c4424861f0c7e1f8c3b184088dcb11640eb80e100721b9c8f6806b0dca1a94031865f0cb619846af932d048a51dc6b48d6b28f23fb26b5c017254d35a606580bb25fa0b0a6afc06300c239648d38d578bc639ba254c51f08b2075c07080cb019202ec0318021039e07440bc8181073212a471581771aa20d241978e7907360b0c7374d5180c6075c25484f303023544a628e7e9aa3018c65e8662895305e471d445980c601740eb805f193a35f407e84a91abe378c6c781a9026e1b0c37384591aae378429a8d6901b635426b4c5350a3e0174031805f1afa06a464e81cf030235467788d509aaf147c02e806300be35f40d480fd026e1b0c37380bb002e03a46ab445980ba018c02f8d7d03ae12a46c781a901fa04dc36186e728d63784074845b039e)) (q (ReplayFast.packedGroup 6 0x5132433c04b0265105e20b8e3f1eb1218627c8490906f18a430f862518f520ae1a182512269206e5f0812113bd205e090938e9027017407691149017101c293845c8feb03b494d476784a215ac380c1db03e91bae23684ea8dcb06fc42046bd8c220f1c35dc553006507fe30d81fe8d730e5c1ca83470685190e2c494528a6b07848a344599faa088c7f643bf87264c2c1c643bd89f64eaa1d2c3a5175212e45e243a5896a12f45d842e9869e0eba158c6050bfe182c8c88233851a086a104c61d23ed075e0eb8931097a24b20ebc4c3097225120b1c2c721f902762ba945680a70efc029805f00ba058c04e81d71af601740b1805f1eaa35d20ebc05f080651ac1048f551e2d014e0b18ee7013a075c11982b105d2197c02942e9877a017ca788cde80a714cc02f805305d206b479f8f551e310ba602f8f051eaa3bf2029c0390a66017c0308053074a3c1477f8f0b05d2178c21d8e131e0201ec06c822304f246921f4c69700d50e961d280bb00be005ca048d6f1c2d0e96070865b007214d428f805f00c206040e792d70dce09148f6806b1ad235ac1d282231e190e9602f8d6f1e490ac6119805f00ba058c644845907d20ac41d28d4300be01740b18233013a14cc6c08ee9087635cc0eb803b01b6060402e805f00c235dc02985e31af209e435786a5012635d41228d6a88b353144434233813a058c6b7820980be221c2018f3a83ff190c3344163877e08cc01280171ada075c04e8ee7077e07fc11994b302c6009400b845b128a0fb44ab859b07b9058e012801707ba03f4030805d00a6009400b816300f600ec6e48de71b5a364421a83b90352060406d83db08ee1334267812508b21ae435f868104121faa342d3eb0a5d058e6e4805d1b2235543428dbb1ae253c40b1468580ba379c21a808100c236b407e82790a02129c6b78d7129e202ec00b88b509a6120c27780a11a8e4eca119d4b304650fa629a8662846707fc02e82331bad0eee1969130846702741df81ff04660eec0eb843507d203f406680bb00c2017423185331b5236e46ee8279094e3634280c1a901ce1ac2254c1f10ad90fa61f480cd017601742318c9b1abd0fa61d2807d010201ec02e8c831a8a354c26f92bc874b01f403d807f0196032402e802100460ac46a28d4b066608ec1a88176856302ec00b9408846707fc02e8dd9013a07fc119805d077636e413c83a501ce06a40eb80fd0176005c22d82b107320e6c6e684a9039e05e40c0809f1a9d0ac613c80e703520174029802303a21b9c37583e90d861c6c03f807d262e0ac46da8d851b9a09149e944a9835203f402e80530dce0fa4361807f00fa1fac6da8d8508d30b8c9ea445981fa1e8435c92ea87d31b9c37186c30f420fac09b43bb813a01740ff81d71dce178c2ec8ddf087a08cc2ba83a5035203f400b8dd901d20eec03f807b1b6a50046a743bb850e032c064805d00a61a2435b82e305ce1d046e683ab8b8a0ea46b0423380c201746d441ff846607fc1df8061075637247cb43ab83fe178c0ff83bf1b9208cc04e81d7077e3b9c07e8fa10c96469c11182790d2e1afc3b3886d05ca4c5c3fa8fbd1f6221cc33b8fbf087a4972119c1ff013a075c1df80cd0176014c11983ab08c6038407e8025002e147c29984cd07760f6c0d480fd07d21b0c37381cf0302178c73643bb8a3e06a407080bb002e0ba41dd83e985ca3b72174d4f105d108ce0d480e103fe02740eb83bf01fa0184a358533099a08cc1f482e51a260ba482343e98a3e038405d801707771b0c37391e3039d08ce1df85330a3e06a40eb80fd013a01846d78e57208e06048df82e483ff027420181d7077e3b9c03083bb08b207fc11990431eaa52ba119c4030952014c1d5823302c63fba1d5c1a901c203f48d3822304f21a5c8f686bf238e1f841f683eb267108ce0d480e1080612a407e80531eaa058c84191a7044609e434b91ed101a478435f83eb0fc107fe20183ab03fe3d5474041ff880601840ff8f55208507fe0c0807b01c200e40298017004608cc03581ff0d821a94949809283ff06a4070803901fa1fac3f0820303fe0fa41f591c087570eac2018e4a8757100ca57864b080612a411991a71fde4bdc2ef83ab1ad209146db4233830201ec0d480e100a61a5c34e82330d7e1ba413c82850fd642b40e644598806018c8438f551f1d0eee0eb809d1dce0efc22c8063004a005c1dd8949210d0eee1df8d71077e3b9c32583bb09fa134a1ddc3bf1dce0274201864b1a5e018482181a901c212cc0eb80bb00a6005c04f8e8100f6060441b88490c8a1f943cf85290876129c6f683bb2106176486b445989e6133420184a908b211a42808daf0d0a51cc8064685819602ec97b859b05860d44342812110620fb441f4685925a0fb449a454990c2048440b4469895211a4280d08324ee3fba254d4f11a5911a61d592f688b31334201845900c2088ca57927720851166071803900d61a5c266840300c2014c22c8f55101a21948218fb907d609e4a5844599b5e100c8064417830205ec71743bf83ae046c76342e9a98a033405d801708c650246ad866285cb06dc132c4a7026d02c625b90cc813b027405841638bbe3b0a058c063004a005c7c6921d1f6d02760eb84590072018c030805f095202740b18265016206a40d58f2f1e3a3d04793840708b6) (q (ReplayFast.packedGroup 6 0x316c50684670396140ca35940e9d5f1944a308bb713a22efc0908eaea8c308aca588a0128d227dc50885030ffe18948b38de306aa51844db54b18ca204848b851738a0645ca40bc22b2192104440b8eff294e4c2c63e8a1918a6193c09084672441529e77f94a7024252bc63e93a18c9e4e8424054afa5ea3bf2a53ca19291b27ec50d861f26e3193c9a74817847208dc8648411102e13cc90c8f410ca24dc40908a0f1d8627da9b8c65126e231249a6c467283d205e7a0822b102e4ce4927d34d18b93d066388c4721b2283240bc22b0ca2493c0908817176e3abc5df48178456493c0908f4102c24dc440b8c7506aa0d74a308b38a6e319449b84f41a91a3d0462e524fa49e2802a46c65102424dc2342c45b0d0951f616793daa8f3072ca3bc5031d6151ce1e7841c902f205c6168eff0d1d4ce626184b9187e3bfc61e4817902e31f48358c66902f3bfc99c881718b951ae3c0847aa8d319443e250c989ee05c486451e5a3ca201a6a5cd4b0cf9519e25c89f491b3005c01188d8a8af0c740ab544d8ca251262a2911ca8830b1ca4e54338ca21514a2054318bae19e2a04d15b278141f683e863ea80f185c40a529b94322f5c0e5929aa4ff04a493f53eb81a20e52944c089091e12441e19288a7cb1ef43d493f4a7c7014c49553b780a6249a478c05311e14eae0298922a72746a413953918c3e3a02824c65120914e368a893b6a7170a540de8392a70b17a4968537b86aa459a91cd2390c7d4dde25e8c14a6bb12e461e534d896a312299cceff18e94cbe2fc82daa65b189c1ae866aa2c7458c96553298f0e1eb2987c6350b31415e82b8800a61712e42628bf0a5ef130c975c4b9187d4b5e1aa835d28c22d0a968c4c3269d3bf631f87dd23021e0477e52c7a87211f286bc35521ae18fa95ad49d0c894a9e9a68f2ca5370d541c18b4325271c8440f528b8c9e3efa8b8cfa122e21f3a93bc36d28c1497625c89faa2e317d48b8524f8ca23bfc3e28fa1141e1f742f49390a4831f143e787dd22a248dea778640a4630484509522f83960622912c78708fd48869d0847e9b17192c6c5521d8e3a0b6a90bc5471f412f7625e84c717b941f6a6e87dc97872f0c5eb8bb913aa119c83e52138c5e4c1a7bfc47b08fe3dfc0908a04a2f745ec98351e3903e4f341d151d58c220cd433e51d18cfa1824a2e51c18746484c32051b7975e3bfc5d550d988ce43628d4c01f03ed469e33e917b8bfa198a8a3c44d0bc9450e443815ca2830aec139513584da0e82898d1410a5d44be8b191fa8ff71fec31f512787da15e288ac5470b7616c287cc35b171143ae09093c0a1cb032c01950db8966193286cc1212159435e9099168a19313ac3008814a15b187c9c25089898212d45f8468f984627bc5d78c37183245a430f84bd0d1e1d1a843c121203541f6261812108fa1e243a6872722d2207c57e4817941e205c624506d8f121c9c40f506b9432205c629506983de15b282bc7df2405412632a8fa10e4e4eda823d15105b9406e3e79013a2a2207a7dfc7c50fba480a7dec6511dfe1f3c7d08c1f140245442fb812105b93ee602b91d49f6312d46294fa18ca24e327cbc31506111f4e1ad87d29eff13042618c0c9efb130c25a894c9eb3186c87b482780a6209a7aac48128720b827a3c05312213d060908f2d1e7f456c2404f2d8396060a774cf2d0ca23ba479ecc1509762f82796cbe509763062793d10d02ad3c960f0829304853c8e06781769e3f18bc33e4f19821204ca78bc4c1098612d45f94f058bca0a5c2cd85d09e03488c3354eff8ca23ba277ec47d1df717e416e4ef18ca64d72774c5452719104e09084129dcf193c30d934e9dbb483c3224ec38c3e4d3a6a8c1cb1aa13a4632893929d130c746924e81897a4d3a736c1cb0d09396613b94489c97036c96b4e4983860502355c0590d55202e072880a9c7f195ca184e3b81ca519a717c0eb0565386607081ce9c2f06dc893436b85020daa345c0e50d15204e04188129c2706cc0b44deb81e24f926f3c03b265908be140822e9aef03a48724b9b81ce2e6a3fec4350ff91fe614187f88fef016c3fb47f3806e1fca6a2c4f71aed255e27a8d4483c7078c4ab4767809e1d9a6f1c35d0f9137860e2928a9bbb03c4a0447eb80ae1faa6e4c0f300ed36ee1a3912e8563161415843bb852a0eea423c653108d36de14990f89adb027c0248d6c84b7096c6d64daf8b6a36b46d780c11ae6028a6d7c5b51b5a10746b9801f014936b66b08d810141363620e846d078612526c2c41d00620f3c9bd82409b03007400f8d7d847a034c20e4d7b8cba19e433f8607067213aa6bcc5750d0535de0b884ec9ae7197c32e8d7182e235be275860f068535b602293989ac302fc060823d1abf00c420e4d53810201ec03f8d611aa609346af87129ac301ec03f86510caa43ac6b04d6988a60a5c06a4d61810201ec2da85b311264d443e08d5f8ee6109a6adc46d1aab04b424a4d538b6a225a6a8c6550dc206126a5c6090679351e08d82e09a8b05c43754d438faa1dc42124d37849a4e2c9a84d27859e0c2a689c37928a1343e1aa945099c30a3410f4cbf8f4e1be265ec02d003607da356c6ad00020034990495785e608724a4c1d904392516307830e926346dc036488d807248da443d2d902bd21ce07880a28d074cbc341486d83aa) (ReplayFast.packedGroup 6 0x206427993931ade180c30a8173067a048477e8c7129be31f240ccc6702424baca57481789b6432440b8651103213cc9c986150faa1eac46c8bb5a7ea283a46cd2191db920663288a071412186ca33934e902f19441a4826d0112206440b84db0692432413691d1178a0484a5783a51769205e328834904da022440b881989e64e4c6b7861502c205cc209808b04de236440c4efda95e12cc25c84c50a6e1104230891327e5206629d84410ead205e32884db0692432413691d108222064090881718d619543ea87270f7e0b742fb85a90b3616ec63148178242194440b861b1dfa12e4874901b163d43a63288349059e44b419e816106aa104c87490fe902f048432886550e4e0b742fc90ad1885136e864826d09b6205c50c8a1b0986186c31f87dd230248e49cf89baa4732864261861b0c7e1f6c8798349059e0cf41aa866d13f5205e864834923a2205c5eb8bd902424bd240bc1cb1e0a31f43278121236e2d0c16783a10ca9136e1a4826d2192474426d8816a3ab02fc06982b7083a09bc00f809ea3a30af48a3826b04de10740238031013e02fc078935924a2174240bc651102e287432a87ed0e4e43cc8e8939f137947461a482cf067a0d5433689fc902f1944261934f0c36187c4ff44db8ca209b426d881702421fbc3c393c11775205e3288816a36f0d7494943a18dc21d340e58349225a0cf40b08355268e0e84874c08b054209ba40cd0c9103243a46348a050c9e3ec2874c65121d2512462e50e98ca24124a338edca09319447d8c6550242365240cd0c91032412463e8a190c9e04843f787871f621202824c4c3291a3c162619130903309b4864865110323c147bfd449141d3c1632884db28922f3226dc6510692072c32a81210e9a1b84796818902c2022c1a0826f06aa136a5e1c7ab27e9206632884c31db9205e090943e89b70a841d0426d845643241a48411102e18549c98819284a46dc8d3881509b6137c8e8835517861a3c7828f7f04da485c4f64f7fa42e2eb2136c26d22d13c1690b8c2084db19441364bc3a3a241245e18a1918ce048494d4bc3a09250945e18a051426130c30e8f7e978745c48e8835520923c141508bc3024248e41ce8b2f29d61d12824d42504561044874904929e543a6115841120d61944a1292171f424e14501506b845610448244f05a2e2185411b8349228e1074012802f07a24754304945d09a60c741c3867327e605042f280f502b9206640b8615272608e411b90c90692168483588150b36137c40c8c39186e27bc6118c310c363c145d782bd24ee2c6416386412a0229c2782cc390c36072c78282a123813c1661c8f0517c7131c5f248198b36168411584111032485c61948198ca2104490b8fa1184217a440c8be2a0d7205c30a9393047208dc86494ed29fa286409088150b36137c63b906b17ae0af493b9147168643a420e802f003e0f0c5478133040e3b2a835cc6718fa4b5c83554fd902e53b430a9393219253f4a7f550187621f6c10383550e520baaa7fca050986286c30d8f7f8c7e1f748c087811efd4bd6261861b1df948e609084c325ea48e2a7ed2f722630484a574f7fa65e3dfa782d1471e0a11548989374a9db205c30a93932192166c208822b209253b4a7954f9a28e1072a76c22b082241242cd94eca9e7485c50a54ed8ca2485c50b8a0325a3186c968504982424122a6ac3c3224210729c9c4f3102948e626181cb2471451e22091469ebf11d40ba84ea902f08ac1a484112726535440b92af09e6167c77f8c2318623d7c5f24817a9aa4e4c1a48817234e53b4a78cc39251630daa76c22b08223bfaa6ad393069208ac864841129aa4abc279859f1dfe53a45028a1313c63d7e22d8f5ea9d30484a72d11f28f253862f982dea9ab4e4c1a48817234e08ac86484111dfe535450d94df8c9e447aa6ad3930692205c15e91a7082208ac77f812129aa51e4a6f881f1685537e0909479103e2d1432787ef0f0e4c2c24053938692205c8d382bd21924e4c6158c73141a0484a6a8b370c4e536c63892af09e6316c40f87250f0e4f0462354db824253da9c9c349102e08e41159392a9b312e44fb54d5869253329c9c651057a10443f78e910ee616e49ac84550882109420e808b272553361b694c9862a0eb28d3c373234e19f426f92318c1236ea7a0c4410839205e11590c90692104440b9171236e50947a08eff246230dc1048c30a4633bfc9188a191686048440f94798e4a1c9c3c386550be211fa918ceff284a4c2c918544584122f42918ceff295e08249184f41a84a51147a08c2aa88b511490b8c28a88b194490b8a0b210e2cd28dbc6130c5e3c7c9578679066a136ca22517187063bee31b867c9dd33bec23f4eaf8ca245c240bc22b21920d242088817236e3abc77f89ef18723064a3c94c7186e4abc2798ee91845531e25f8be4a8f31894327934f186e4abc279947918453abe6178c2b182a485c3278625185219547d087270bee167c616934f05ba12fc40d4817847208dc11590c90692104440b92af09e6137c757859f29863bfc9d18a05096a27ea9d1c1212746422461f53a388ce12d423f93a318d1530ea619217188e12d462d54c398b212d46224eaf84563abc77f946113f6286ca35c4670c9e5072a30c12109021e143c387ab0fde503e2f7855c9d5f3abc5e58c4718e6))))) (q (q (q (ReplayFast.packedGroup 6 0x45c420886510caa1fbc3938773289a048466b881f153141ae1a391a68b53151c3ea862f0f7e19e42dc85a88d1f187432045f58d1e35c42fa906b13e6193c4f784110faa1efc6be89ed244a166c4f5522593de193ca24506b84da17d48358abf012230e42089224a0d717d4208865120d6166c2d092390f8a1f543ee87bf1afa480c61952398b42194461d8c350c3a16849088c3aa0d717d48355197808e0292835ca090eeb1dd420886510faa1efc6be944d185a167c6144a0994121dd2748c651242128263288fbe8eeb513461745f58d1e35c491c87751436193c2fa8a0d0b423efc50c45f58c9e17d450c87cf0f5215742a1859f142517d632787ef0f9e1e1c3d4855d0bea497423d477584da1a3c6b89239082219448358819083a166c2d08a09143a1dd450a4a098c2a19447488347284e13cc26f834106aa1f143ee8a091dce465c2618a029413285c50484c3231141ae3478d7124724b2432887d50f7e1044a248a11141e35f483552c99ae24a6e328944929b23b726b8c4f7069635c293bc091244948e6136904902421044563920981224822912c64f25914866233847ca41351e421382df0ee217cc3ea51d5879e513a563cadf0c9e1fbc3c3847f08ce2b1a3bac7d50f7e35f23b7c121084e1dbc3ba87830dc211fc9a5846502c213aa874ce91083936566ca86549f7b12e42618c3c9f431954774c7271dd12066018801f10313a4606980c11f7935f62a385bb0b51335e048842698ff36b466b48d9869605c427586010cc51a3e1368d7d0d1e236463f8e91187227bc32784f706964abc60c8c370c3e531c9a74e918456104477f8dad13d613dc66bc34b02e2067a63fc8d904da35f4347822b19ae08ac2088c7e99af2afc8ea8c3898ff194477f91d1157523661368d7d0d1e08ac20888d9068e31fc7488cd71f42286450d92af0c9e137c66889bb21934e9432a4fa19d223e8477f921720d7167c5054fa19dfe283a66bc8d91d2231fc1368d7d0d1e14d488b8cd71d5f286ca6f8a0c9d2313dc0b894270c0213aa66bc22b0822335c27984f70ca23bfc50892d11401335ea1386010bfa17fc27581711dfe485c7489209141531fe46c826d1afa1a3c6c0822b02f204cc63f906b02420d1c91c92af09e6137c668947919ae193c3f787872746120266bc81f168931fe2088eaf024236b429a911718fe13cc26f9479103e334459792f5168933461a382cf06da0cfa63fc399063e509c3008c7f19a2332466b8cab09d6195402d843b00f6058419c86e10e4e060c666881f035a036c14293249d5f048411586511dfe1fbc7d087870bea11f425984c326ba13cc29c48d984da35f43478dad0a6a08ac88b841124323abc46c90c9143231f427b834b02e2068432784eb02361fbc2329224a1933bfc7d08e91141e15042a385b909ee05c48748c6c91b33abc13692191afa1a3c6d6822b082223648648a0d24ba529a46cc4f7069605c40d088d9023652ba864c65121923b72874c5990c0e13aa757c26d243235f4347822b082243a47578bd71dfe2f32757c26d21d248646be868f04563abc91c52199ac2486420e8031079e08f414582970bca118c27992af066613aa91ccadd23aa31f290cc0d31f7b0b0c8a34eaf82f208ac20892771d5e13cc7de4eaf824214d411584111d5e4abc19984eb24720f3c20e844109a214da757ceff18ba48647575277882208ac77f86510242072c93b92170caa1b842cf818901222b4a93bc65115aa195404886e1031148e62088eff222e13ac303860b079e52c4a61841d089a16628eac64f23a3024487a824ca1d309b46be868f024252bc864c4c5097208ac208930b1dfe2fb246cc4b3082213ac1e7933911b210726bec02d005e35f25dac09125911a3e6c0868f006220661e883c309511a3e20e912103d2076c26dc3db0ad90e9602988a684db0d2404490c904da0e9495784df06820d0c16a82cf09b61a3c909841d004a007c3ab946f04d51a3e8ea91d10729136e05e80d1083a007c04f946f04e10e9626d8349219209b48ea8bb5284a352c8b891a706aa0e1c40c868f0ca20e944f88bb1184a43a432a43a58ca20e9491c89ed13d218749a789e7897a279a1d2c651175a18741d2934ea473194432a872721d24e7c58951e9839647a25dac4db176a53c2878d4c718312ed686484db0ca22ed44f989f10c364d3c4f384bf13b52ed632890c909b60d2413691d1176a2ec432a90e9184a4e4c30a944d18592ed63288bb50faa1f143d587dd21e24e4c30a93f5175543c65d9861b0c7e0e961d28ba6976b19441a48411176a13cc9c98603067a0d543f790ff0ee60a84137808b26d143a639383a1058a0b6a5dac651176a0b144514bb58ca219543e283a10fba480c6134921917e0b7a26dc349219209b48ea84db1a9645c48d38387103224845da8121143226ec97b8efda88243c25dacbb52536319a5dad2f7295d24861a4826d2192475426d8d4b070e206482491a722e2509404489210c2a205410f831d09be0d0c162860905ae4c1c20e8025003e0f0c3ab813304de1fd45da8a15137a53044cf4bb5a56a12cc0af49218ca219543ea87c50e4e1eac3ee8bb505b643bc16384c31369206604484f322f610740128920902f130ca5744db84da432426d88171032286450d864f24ba3b7246cc4410a6d2066864834923aa) (ReplayFast.packedGroup 6 0x116c606441b869213d423684eb1ebe255c30b80890d7a106c25984bd273a123c02683c3083a03048908d6d047209c41379119054227ec5dc86191a85106ea4680890d7a4d8c0b084f508da072c4ad811b1b1a125420d84411dce0f7460791ad08b63e3a4adcf2d254e411c36d46bd89ea11b430b8c6918b6256c327861b1b02529c9a78b2f09660824167939d18c2013435e49d583422afc4ab84f508da13ac0b08411140a275463e8a1917ae2b743278d5093ab10440d08abf08da13d44ab84eb02c228144ea84b3097a4e7408d89fb26e32b3c796818701222ab2567c6db0dc24544a70865493ab10440d08abf08da13d44ab84eb02c228145678a1b13aa186c9b84acf89ea11b42758161159e4d8e7738bd8959f3b9c9b1934715bd28166348a0524ee2b3a9b8d4c726e2286aa63c63f0fba1b649a793470c9e2b7aa61c8bf27855116a228bcaa3c7072c15391e2957f068455f85a12983133ca2754b18632349aa3ec35d0cd9516631c85530c21489607785e49aab13f46aa51c18a6a0cf210bc60b0c0e085a618d0ef0c121664618853505320d02877c343067e0a5411e4f7f8c3a187c6284217842e16626c0c7cf22a2123c24a84b3023653bc9a74d438396470255fcabf034213d48778617284e16cc4ab86511efe06848778abf289a13d430b94270b6616d43288ad501221044a278c05099a317422d8d42957f43bc0d0861709ea509c2d994b30b6a3d7c4ab9459157e186ca60861b09ea11b4328861708221f3c3ea91510f7e35f45058d81244a26da55fc46d09ea13ac0b98617284e48242d98957157d516687781a128b2185c27a94270b6652cc2da846d1ebe1944208861b0faa1dc4a53947d1b0252c4a60c54521ed52c666b8a98a8fb194430b94270faa1efc6be87710b6616d4a26947ca94f1f3c8a8861b244b207c912934ea8fb335c569545988da13d427581730c2e509c90485b30b6a1944208944d176a2b5aa27c4f508da123c9ce944987864d6602683dca4130dcc90450ef834213d49ac90eea8832054874c5b321d14d1e0489346a8774d3ca03c7cf208f17b4823536d8b6643a42d992c4a6b316cc87485b3280d43bea2681a112ae4d6423684f509d643bc3288ad5179a283c0b0928918ba35460488d50a1df06844ab846d09ea13ac944936d0ca21f3c3d487df22a24fd4a2c90eea6db4d6420881a10ca211b427a84eb25124db4a24943aa87f1ea42ac543b976a2aa29b6c1a10ca21f3c3f791510fbe1ea436f877327ea10449b68cd715994db623684f509d60584796811b092212cc8775289a6da10740188025003e1334944536d88824db29d2c5b525894da6259929aa6b316d40d092c589ea501a94dc11b27391af631c86bca44b046c2598490a3ef072c73251ad89ea11b48d3c04f0096125240cc5b3103143fe15390fea2ff4f0c60f517b8c260b3c3198610a1db16d49ac4e4fa2fe19026d7c2cf068935ee1ae92c49ae718749084d659afa46b43ba4c31843216625e1c72721d92b1e260847a957f51345084a098f521d1a4f7c61d269d1dd62dd86230cd11dbe1638d64884b2f0c3c2847a84db072c8db41a1882209b432b865d0b660684212942522e23abc3b78c2b18622c6461b862b23ed1dbe8bd91a7185910960d0826d0b6636bc2da865f0cba10449b4876f1872193c4f78abf01221f543f787110ee21b7c1268425045611546b78161030a14ec611852503e6393a3b7c76f04da06842d987748edf068413685b31411068613685b30b6a197432b8411158e5094757847903421dbc5068a19134f0824509476fa44a1dbc56e41a184da16d456384790cba195c75789a70b660684a268a0e834336bca598089289a068223cc65d1ae636142268d7a834345c4a1285b30cbe197423c817103424a6c08d8fbd295d4a6e32e935d1ae6252c6bd5209a96616d432f80890cfe352c22685cb1ac20352757c62f1e3e484c33c841d28860f3c27583370c212b1e13685b30b6a10449b4929b1d5e16d4563812124112b1e0908ac6a5371944a24929aa74750ec240529b84da16cc2da9369134e284432884110faa1efc6be8a0b2536167c50749a7934e09b432f865d012219443ea84130e2205846b7822b04994e4e11593ca934f513413685b526d219442d98fb1134d360631c808919a24f2c2738d81282651f401953858a0619a29b4c65d18fe35ca9aec173070e13ac303867ca6730b1c3158686a24f151c2dd9126a64b4ddc60f52f7917e0b8297ac50322dd4b5e83693c0a5a3119c963d2c7103d41ae25c84c517d52a7629a8d268beb184ca1345a98c5e19e2136c26d0bea41ac8748a9d22e250942d48c311632157461552c9858e49765e1872305b516a68b8841122f616a48d3c65128661f3c2dc91510cf218bc9cf8b1a8b531944a128411185216a4616517b8ca250948bd87cf28661f7c2dc86790c3219028bdc65118522c543159210a1d320648744a9d84da17d48bd9171284a2a748d38a13137628342aec543058e52a42ae51a7882245c48bd9425234e5094a268651141616a450751a7a89a11e63288a0b136e151c31582c70f9e058c9a7915108f20b728bdc4f7069635c48bd8d84953b17d48b8826d234e2a7291cc4271eba157254ec121082251e440f92091539489609092248edf02443b75225a61652ba8d3c26d0bea)) (q (ReplayFast.packedGroup 6 0x2c7c6c08f8f183e316c3288975187952c62e488529b034f947c78b1f1b02130c1a5817109ee3544a588c47166e187c16394c0a96319449f78ec3164136066158651069605c46a88c151b022c529f2cb1f08423e3c6168f8f084231c462e86510fde1e1c1a5817109ee31246b693c0987f4f94a89476f8c421dba60cc34b2a492c7e60c84210696390ca589525187e194458f4c3f987e2cbc25c8efc963f1f3c4ba9151273e2c7aa58c4210696319c62094b1166254960b88d50a963119c2a286512a49390e6118c251826151430f90f69833306472184c32961390e60c8421069605c46a8944d1686314c16384b508ce0b6c721872498331084a95834b02e235443f384bd18322c44a96c651219154ae1a58c370ca205c46a890c9163554a63c587daaa4f189c3168c429d0350e423f485385720ec2210c85308423e3c7408c1f2a4713f4a914e8188423e3c4298c5b0ca21f3c3c18c3d227a2fda429c421289a13dca918e8110a62cbc9cf87250f0e30fc611913d17f5142e05b87950a15470616791c11a4d54963e387ceaa4711b4a8a55198f8a1ffc31387c921fa0d54a8c5521858e0b7a3e3c2c70c5a1f1aa8fc161033954763b287acaa370a9c1255519858a0cfa8f2d1e50cd9545e6f19165a2ca4e7aa8ac12d099e1242555c5bb1555544e2a285aaa80f501c8b7442188423a0627b81710696542430790ef0686007463f8e810a3a0304050819ea823504487741a1834213b2a87c4b517d931fe27b817118fe13b2a84c4f702e20d2c9c184ef1d0250fa97acc2f182a189497a55038abe0934a70c7150f5d21762fc885c997f32fc114548fa79a0b72697c2070af51db622d918488433e3c429950908421db459b8c031856116c16384fd02e211b44ab8c4709de13fc28c84bb1b1a14a408d948e8edb1084a848f8f10a61944a87845b0eda13f40b8846d29c213bc259944e8edb3cf4a704421aa123e3c309834b289a544c88f845b02e213dc331950309fe34bc23684ef0822513c21084b30ed934be7c78613069613dc1ec92bd1a5d544e1a58be509fa198ca81817108da544628c950b89de04b46c655099f1e184c1a5847707b25424a88950b18055446a8486512a22130422d94e0aa23214ca87d0c9160d54368a8939eaa1311dc1ec861306965134a8588532a1207cc67e550b89ee130422d866329c217746975509a1922c2a212c4c10849541e1e683fea1a74354869841f1d055416926819eaa0713dc0b8847909d954060688462a6ff13049bf913ca9ff0fb47fc54fd854e3fbaa79cd6d08f953c6a1f84eea6830d0c9a0833ea9df188c5f748538706214aa4bc2a7292d53b6060851ca3670dcc8d954e18f8a1e6c0b884f7069614a427f819f1ade36b42765153872a454aa6cc64f0ca231f27c7c4f71f1d531e225841ca98335b471954b182e213dc1a58d6d157d52a627f8d44a94f076c9fc45eb8bd64d3aa4ac6212421523600e803107b54f662f5941ca51318542a593d88fcf1f9c393928905b551162f982daa51f4a3c16d4f178c42187458b439d854e0e72740c0c31d012f7e31b831c97bb2f7c78b8bdd288941ae9b6833c97bf2f7c835948c97bf304c61284bf17bd52365fe84b71881511660d84bb17cd12a6018801f0a9a12a2a20c44b089a16a2a1fc44b0a3950ee1a5819ca7a30cfc1a0808726d94dc6042808706814db616a82d700654d8e7c8839b1fe146ce1a0833f010e18248d95231a46249da9b0c373075d4d1e1aa867c8fcf1f9c9b052898be617b49a751b386e6454c1a082970cf5453619e914d0c21049609291b3039d49de1b9867ca4730f0c20e52098c3638ca8b9c61505aa153c30843118622108286bc4bd098e2fd2823c5470b764f449fe476d8eda14a27c7c34b275d3d7e09681a29d5f52543354e81819e07148a94d818c423a025ecd11903e1214e31982cf06962f6216fc7cf0faa454438882df049a022c4294d6d823606726a8c2cf07060cfa6a1c4b522e52f6619e853529612a769e5836d15392b7e30d862116892afea1d85e70be638ca502d20313f743dc3ee85f70e3d1af62f694a88837068427a841b08da4a24275441b834213d420d86bd068e4abc2d994c08d7b068430b84f50836269c7578957157e104435e84f508da13ac0b08a0515be286c4fd864f0a0643244dd81f30632400256fcadf0c9e1f3c8a887a917b22f2c4ea939b05bd2f6632787ef0dbe27547964adf97b227545678f2c93ab046c213c4cf2739106e0d08abf083613d423684eb02e6185ca1392090b6a255c2088a05084e31f450c927715b9109e27a846d09d605cc30b94272412255c2138a1b0c9e186c3e79151269e12cc4adcd472739109e27a846d09d605cc30b9427241216cc2da81610822256c259939d0236109c32787ef0dbe1dcc0c185270841256e30b84f5284e16cc2da84111dce109e56f8c730122109c91c87710bde1f5220dc1a112ae2afc27a861708361af44ad89a78b6a20524add42509ea11b4275816112b631c450c8bd718ce2b7463b93470a8650fc36d495ba84a256c4ea89a714192756a1284f508da13ac0b0937102364e746c684b3089a4c1c33f861921ae51124adcc5b0412318235ec5b32881106e55f81a112ae13d423684eb02c24db44ea85b5083631f450c8bd718ce193c3f786df1e5a046c9ce84b31cda) (q (ReplayFast.packedGroup 6 0x50549f7556389ee35666ac84eeaac32e549e78ef09497134c862835b0fce292a9e7d3cf15c1552eaa58ac0aabf129ca55555d972a0d5c5a3555b81de5502aacc35b073d555e1ce93cd23f512a6a958aab0b6612a2862cfc9218a0e6c84753e589ee11d40b793e52aa7531c27751c1aaa647029f2c4f7287613ac20e816f224147069f291c1256a30eaaaad16706b65462aa9c2c927dd54de0b684ea96ab19140ff87dd230247ec5aa51c1a38254daaa8c30502ad553e5328a7309822a02aa6ca6508b62a02555c59b1555552e5d88b71186e55261169162aa6318e456d8610a99f533ca9855138fba1c341274ae386b62b8aa3fcb812a262d8a525cb810a062de2521c03900d928d65208a4b06ae2962519ca43146628d26cdcd9b28fe3f42aa3c46d287555160509543817e02f41c95541959617929e7cc7d045a2e52555c0492a564f3c555553d89a6057a985c4cd0a7d35660c8866295432a840ff4adb85a254f2556c06101964c2a555d52b155616ccaa085e4955701249264aa1955635645504aa783860572550caa10b762a8a4f7c9ef154e3b9c56e85bb15b12aae5558aac954f193c0ff86952a6927be5538ae115b6194c4f75541aa56012456580a0aa7f0c74a94c13d02b12b2e05f80c10ba12b0e80f866720112ade5708ac3156e2b2c56d863f08ce54a48be553d85a600caa9dc44508c539660d68e5894870d741b28a42aa730a6c10d55378fce3042a9ac6690cde188c5c6835b17a537b602c8decaa6713f423684ef03164e72a98cb5706ca2bfaa97c45b0a5d54ae1a890578b661854a42432b865654ac82b82c916ad54ae1648b54aa4b0d6c8b392230651548623185e48657193c1958bd717a61a543ba432ba40607fc3ee873306562d565aa85bb16a554665c885bb1719544e22d8ea2a7df4fbc5c1551185924ad2a85d1fb16e55426307830a9e030d6c780832895cf0d6c1ae8ae6aa0b13145ad54f385b20f1a356c05b0d5953865a5836515e5533e1ae835b15dd53065b88b63096e2de2a54c4fb255d042e085810d0c2150ee27b84e8a2c747ec1ad9162a8230b241638ae8a7df2d948e08b729c4f389c9015165a2ca4cb29f2d2b518d54dde32590a0a383116c8e053419502081c631530b80be03241c98308a5eb02640cf4f7f8c82480c7bf52e18c3a31428e0c4c121a9454e27d8662a0af415ca6750f1813209ba856c4d302b13e3e1b792e09f0b303c25f8c549d874c2c878488180a622026c2c17109dd35b63118c4e91bf237c2774d45817e02f41ca4c7f88be11849f94c3987065142618c64f0ca230e24abc1a109f60d2c4ab860f0c06198c63f84fb02e213bca5988d709f60d2c0b893830a26143c7c28d8d08c230c263fc1a109f6180c1a586630c1e351463f81a09a8b0b3c30781a109f60d2c0b8938309de144c0449153017e3e1263fc511270530c69b2853e92af0b544ab8171034213ec1a590ef068650ec0cf801d28024934502c3b502a614fa4abc34b02e20d0c4ab93410696068427d817121de00740ce83430a6a00c463f850f2a0a14fc20e814702a613bc303830e92af068427d80d10a2636146a247fba9c2093a0b5c34b070e05ac19f4479870a172c33d442189f6252c33c42d5834213ec2888d4508f223620d0c7fb096606847c782d518b619442108c5d12ae183c162916102363ef460f897589fa12424abcc310ff606847c782d5084231747de8c1e8ff706847c782d518b619442108c5d1d8630f216ac1a108423e3c16a8c710ff612f462347fb92ae3e3c21081a105aa31c43fd8c3092af0b540d08f8f1856311c233842118e20d2c0b884f71ada42b216ac95727ca30c41a58171067e0d544ab950908ca13dc7c781a105aa25d432887ef25ea1e1ca7949759f7a4dda35ec2c70d7a4fba4abc97509fa11b48e042d585aa4f944ab42d58ca20b5427e846d02e230c49c184ef058a28123fdc4fd059e0b143078171270613bc22587fb023638cc30f8621164947060b895112705363615c83b48d7b12cc35e849083430684a60860f02e254249c1851909ee542a502c5190d7a1fee27e8d8c8d7b046c8b046bb8d7a156a2a8c5510d75068661881a1289a0b544ba8c690c36281216fc61b0ff5068661882df12ae0d2c0b8833f06aa13dc0b8861b22de13fc0d042df98620b7a445c88b0fb536061c186372381255e0b8895705a930c60b8895786960cfc30b846d12ae542433a941085bf0b544ba82df163f130c3f342dfa89a30e216ac97508423e3ca6c82df18ea2c7c307860d05aa0b3c3e287ff1672189c638834b02e213dc9c184ef09fe1dd43348c6d0b72445c6184b1f85be10847c7897529b231d462e87c50ffe0d2c0b8833f06aa2a7e3368c4885bf108416f944d18cd0b7e21089751b020b7c56e854508422b84a6c834b02e2334454f950915921194281951885bf25d416f8421058a536445142df9b0210844ba94d9069605c427b8cd1067e0d0c1aa822b2a260b7c58f8b4285bf0d2c0b8834304560cfc1aa84f70f8a0b7c77f87ff0bda1044a549166aa2754845a34d81884225d4a6c834b02e2530419f8d8106aa2b843e287ff0cda2b22a60c97527cb183ca844d81884225d4a6c86550e2a05c41a58343045651345eb951b151d35be3868744963f13dc0b88627058e0d2c16f916f045613fc6b74975a7ca) (ReplayFast.packedGroup 6 0xc3aaaac65305921a1aa8acda70aea370248ac053122951b618a946c90d721ac2b6496183ae24ec25a8960a997165ca9c4e2f84fa38ba6c2c4f71b094ec627e9514902707144094de781b6379a188c64f06214c9e27a93b0916718cc18c88b2906b194441a532180b2532a344c0570d1144960d593268eb3015c3ac4e3b835235623f0ce3b080644943f0801100064c82a55c07d295520160209174857714a44029166856b0aec15a80d4aa970dcc1d882bb236555263178679053a3c7a2e7c6350b9e19ea8c4d1892a8f13cca9f518989a246245a1554587da42aaa9fc5110a7146269b784b30a66133458c9189161554d609091fc9b1b0ae46c6865f0bc954a602683daa3132c9489e87870fca4624a128b3c90c3133443053738b924dcaa8dc37d06f603529b0c34726c1523ea4795588a57072c295514181324502859d0b3094e42aaa8cc0ed0141544e62b8c11096e30ea6f7cdef09dd2e7e5cf85bb1741439606290e4aa031834302830ca9831b3434c547f83324f5c0ab4aa18c362a82991c34f264550de2208462a7df0d5c093537daaba2f6a04dd52b01354b862a78d7e906f20dc97052b9857e550291ec27104e60adc121520f8a06461204dc59b01352aae1ad947e813718542d98aab09ee026c25992b9241e454c87493eea41f483c30a85b325722abc555923d1556483c30a85b325722abc04d84b309ee193ca608aa10a7213fc9be835b22dd4fbe236939d031a13ba907d28b0c2a16cc95c8aaf06223dfe9078f7ea79f08b412552b9a572026c2599305825a4e7295ccbdd0137166c04d432b899a14e204dcaab0c2a16cc04d8aaf06560c4476e923d97b62b845498b95279e0a9c98291fa8657026c4c2832a954b08b48fd94370b550cae04d8aab0b6618545578ee7154a193c9be832b06b60b24aab93ee97270b2491e4aaf8696454a4c2c12d12c921761f68c568e2b046c4b2432b96e21f3c42e941c8137026c0d083110656023c5ca432b83423b74188c6530ca22e4a0cac653011d026e2cd809b032a0caa04dc1a10c9e0cac55584f701363b9c552937d06221c541ad846d130a551c27784ff02c254043a287430e6643cc19385ed22cd26162b5923901a6034422090630726261495c431196c62e0422d831108221f145579546aa030d6c1ce82c927dd0c465b1845b06214ae6327950106b64ae4965550196c62924a7ec45b29f94df60478b56955f13fc9be4aa5954a2abc56c8add29730d6c31185bb28ff19aca0a87fea7df2924547835b1ea11c565c0954918cd0cae3f394d903422aac32a871506562f6c5708a93279e546a99ac35b07390cae99a87e729b22aac2cd81a109ee0cac232941d2a950caea6c87c50ffe0684a1d84ef09fe0584a9a832b0fa654626bfc5b31afd4cd655590e8a5cb418c2f250a7a126429433390a69bdf02246f7528f838a0cfa726cff11c9a091c7f2523d86b60c9a91dc5b3228e431a8e0c0b9018a0b0a8ddc51d09d9431e40c841ca0c7034c83150c5851608ea860c0bd2a0142461538228a0ef033c8dd506381820b0a829c1db04813f2e05f80d32a413bce1168ef09cb300b499a4def878600ca6bfc01d0062136a6b6ca6b040e30826adc13700121e826acc0fd026d2d5615e82728137026c555c4f7032d237e14a8242832f16cc1a7819684631694118472189fa4eba0cbc6150cc5026e04d8aab032b13f46ad409b832a16cc30a834b22a62f7404d41278e420b6a04dc195155612a42d986150696454c46f856d0a9a153c269809b255a020c0cb93b70066049c8514ac39b362992093c1272a7d065e04d92ad1586057c0cb881495874ab4041831d1586046c0938033295e3d1a561d52902b2017c01948df832a2aac25485b30c2a0d2c8a984d304ae0d2c9568ac311be057a561c257031644b4167831d21452ade6e39077044640d246fc31d02b20b3c17c833c895316cc30a834b22a606820cacaab2a5612a40ca84b312f213ec2d986150a1e454c0c8853f249a007c023841d0ada182c277419589522aac2d98615032a15b42a691530322237a550c8371ad9237e30584fb11be13aa525c30b029a0c4a0cac4a92a56166c2d98615008e49340f8802d09f64ab40459153032a14ec29f84ff0a26292c0ab8141154207640ee80472a8a0c2a525c4ff008e07c40ec81dd01160c740a68a4b22322a8630c8aa1156e2b0c31f8b95279e0b249474ac38fba1f6c8c0878b23f62e3c5b98b6529722dea550c64f15422d545d18bd716ae2f4c5d88bbb0592151c6bf4aa19542552c56195550cd12b0e3ff880123021e3c8fd8b79171a52e45b14aa1a4062a840ff85b90bca0a84a894a4b8c0e5514189488d8532086a254cbdd095254ac555859b111a2b0a4f7c29d0ba10dae07f92e5247a0daa446c04703e2076491d84f7255a05e492680a1017a03040779543159610741ff84d32382147427681610316292c1958d59218e42448298fcb1de637bc111888c86570cac4f74a4ba18a356452590c69ab3199c21f8fb520fe42fc831903d1cb24302561caab0b3654ac25485b30c2a15b49f7860b09ee3564a1d84eb083a510c0b680d3072651fc2698ac29ab313dca638d58a8ff27bc0b0947f06570cac7738bd7045a2d5aa3fc64f01163b9c3e9947ea7df182c27b9563083a112c22084eb02c2558432287dd09a6)))) (q (q (ReplayFast.packedGroup 6 0x1d7e07a805d038a2702375c43507720fba36bc0ff034e059235ec523035a3862356c1b725551a4e07a857f8a6654ea284c57f0a120bba2a5c4f50dd515063c0875e8a0f13dc9574369a06a0b9c84d4367a3fa50e49e041ff8b6a44aa0ebc07103ae0da4258891500a60d9c49584b300a6140c0ff85b90a0d0d9e2a081d706d212c41b384b3019a032428e891502a64f8c281888b00a6018402f805d0a0607fc3498f211f3e36c42a58ed08d27018c02f85750d263f147a28eed0a9703843f580391261150603881d706d212c4259891512aa1f6c87980530c3e0334064851d00c6017c16393e30c9e140c33681ff0b72141c2a082e70aea3d122a0c06300c2017c8268f210ae2142625186868a0f187c0318061123e16642a5854121ee246a1b3c4b3122a25543ed90f300a60334064851d0a0e0d9c495450789662454029892b12aa1f6c879805300c2017c33683550612229a1b3c0610a060d9c3364369922a014c9db95691169080e217868883af3b1c9f1811b019a032428e891500c2017c01080170046075c09981790406140ca5188b512c241447a480531f920da474d908f203a07c4122825f0fe63a521b4c50305be4e3c49d420383ae245408d8071125a0da42848507102e558ca56918b01960324031806100ba19a418c8053115e0e5444f88651f6a42fc81e8dd304060384356466980be01740ae4369922a22d47be94af12990d9e3349036841753ac3ff41d7819a032428e820b03ae01c448a884f0c4a11b427a84eb02c2046c064806300c2017c01084bd21be41447a484a310920da40bc92a702ee0c7c71982df05960a140da931723560d9a1b4c06108da13d427580c900be00843238177103a0b3c42c831283af22d42368915023601c44a683691062234c0eb82c924110da630d846d09ea13ac0b0864f0236018402f86bd11ee072c79691b706d21b5c45782c521e64dec18946bd8ede1af44574369a91e0b7446987250dbe3cb2038c071107e12cc02f805d0c920572038c915107e0da403841d78966191c0eb4071907e01c4303891511ce230448348e780e220fc259805f00ba05745ef894d122a0334064806300be558c28e8f0b093e3f12460c8c112992376a499558918312cc323896091771824303817127060d2c9a4484389ee05c41a59364907f20fc421884f916a4eda421c83f122a213c421894c909f213c41f89152ac618dc038863512ee181c18e88c1122a13fc06580c900c6018402f88dd1e5e40bc17388bb071a4e0c4838fa891bb018402f84a729ae3c6a427c915108718bcab7483f907e01c448a884f09ea13dc01080170266186431f87dd230218f402f805d10863c140ab892d0a062f7c4a048438042005c09984ff00be01740ab88310a06210c18e484f91ba20fa421c6371086213a469c8312706234a46ec60709fe52ca45dc06300be3cac2539094907f24540388619019a032431f87db21e622ec31c86370a3a20fc47f890d0eea240a41fc83f0c6e186431f87e50f3e14ac42787dd2302210e303938323f623b241fc6190c7e1f943cf852b0c721f6c879805305be0d6c46e883f0eea210a46ec6072706232a45dc6190c7e1f748c0805311534e7c453446b81fa11ac257489f91ee0d74457473d82e20d2c19f464789fa4d7a038c9150c8e0da439e80cd019201c428e956a90b30d5416f476f8192017c02e8021062a14141b68177025a055a39ec6471e8e12c430c863f0fba1e0489d45298a521154876450580c2017c7cb407180e2191c48a85050c3218dc31f87e50f3e14a477e845b114d1a4e031805d1bca15d46f84505922a0da625e84b08247269c0d04071922a191c038820b0962186431a84bd0c7e1f748c084ff024614141b488dc8a0b18dc31a88bb0c0e14149c184f5107e24d42a4c121103d048e02986190c6e12f431f87dd094e06dc27f81232ad62442282c6072965048e3c084bd278204840918607103a4e0c1b4889e8247014c39983990c0e018c0308d870a0a081c091904a8a0b046c23b839900be01742a484f72706056427588590246058417384a08963014c48944a185920c9a1b4c653272101c6038820baade2452038c6470c3218d431b8071115e0b1ca4f869305dd01c631b8635122a191c25e807111760b1ca4e895480e324542828647097a19941cc861900be0174250863f0fb61ca43c584b107da22a416382ef1d6615cc103820b0ede194c6458e3306d200e439e91ed00e122a630c84bd0c6e18fc3ed878b09620fb445344a18c6e18d427f806300c2017c23384a11e3a55ac454488b8b7207fa424c2df05ce222c4aa466980be0b9c79a46479092526c32386690c6e230431a8977129a2584031806129ae134c825412380c601740308dab02a63b347cc8121024603840e691ef00d92126323894d0cd218d44bb83ed124d19a648a949b0c8e261cab180cd0192147449d894d12c2181c031806100be239c8288f4921be212430c91670cd20b9c2ba88c10c7225da473d49b0c8e134a424c05f00ba1ffc39987812782046c090815710920c541a784f72706067446088e702c21f32323c6472ad955be0299568aadb18cc064805d0636450aa4dd3b7293655ae30384f5296752cc27455699226140c4955567893e3f62ab2c4fd2295558e4c38503129955862539036aabb018402f860d0c0a) (q (ReplayFast.packedGroup 6 0x3252657c61525013256a65859700620ffa353c7f3048a1a9c64a8d0b029e05246648cdb0d464ab465b46a78fe632bc3538cbf1933053464c4cbf8fe6184c30b8ca3197e2f72353ccaf028605246658caf057a050c0a58cbf02921fcc15b86a71a4932fe02f86590a7e14e422f81c323a51a9e32c865b0542091467b921504a2068c65c8d1501b606046f3803b23e23d1435386f124ce32fc9fa41398352127c09c4cc5885e149c200845c995f37243f986590c26185c122927f195e322464186a3190a054c65185e3198314fc5ee4caf9b9249fc0a781550bc6091466186590cb6068c30986170a7e33042938cd3195e33140c08c8113d212e45034cd399a64c6c6674cd3857e091435191d91969330e6618ce50d463352660ccc119a61a8c671527f8fe617f430182bf057a0914187928f197233743518ccb1e9300fc8864dc984be094c3f985d91b92324271fd2ad251d372671f803d1b9138fe30a85ff0bfa184c2cc85a29a7b03f43444d399a7234f2695c43f0f41340e226841c99ff05dc2754cbb808a04ca3f9c5e30fe632ec12f8cfb1a063d2467f4cbba4fe34b42018d2a8fe74aac30b824525c64bec71f8cf119761fcc0bc818110ce333a71fc2511c7e185430b804f07c14bee30b8ceb19f632d43f981790302331c978c04d02654b8e12f927f19f5474e30a865b057e16d43ab91d3010650a2961c617256314ec26952ab8c2a32f4017801b0c2a185c1ef8cfa9d13184c74440e581ca4bea953c4b917d94a3e309831d19314a0ea0c941704e138fe018801f1c7d3d260248f48a4ff185430b83d89a5732ec6949117083e34aa936c6b10eb249ae00883eea4930d6c1ae8ae88187030c06a4b7b822a05da571c35d15c52dce58e8b7306ae2eca594cb7b16520d5c5de5245888a430428e52378c4a53ba906c3190611482600e92829f4304847d041638c42058a8dec121246d12b628184ac831302440908188a377119c25c847c9e970224043808506820d14330860f09dd36c60909160882f105c6d84ead8106021c9714e239c46378a061c0c70186022404291ba9d3f02442144e318592523a20ac4151d3d05fe7188f4b02fe3ab241dc435107546de0438085059e44b2715c41f2065361e7158d86a3631b140b44d979b2e35241238d98a30716d41a4826ea2ab3c4c1738fd0a29b0314061880f071943de0438085070636ba86fc17d039d22b64569069810e0214834508f810e02141a48340a0d30d1c1a047f78fee49ac7095051806200bc16c504d8692413411c906aa09b00cc0ba93d0a07b16dc1eb9068859709c4077809e823b0b2c08e82dc99ff100c67f4fc98242263269cc4031a711c7e9cd871e9f8b491c1594f4f8c26185c5ee4f358c42460c9cf4c819f8a32047a786bb1e69320608d8fc50cb2185432d86130346022c7e484c3189240f488f852719013f2608d8fc50cb619640d1808b1f921854309904d189213145f6504d8966196429f8455207b10a47ae855e9f9318543098c3d0d7631027e2c6150c26185c60d86bb18293ed630a804103ee076c0f9865b0cae4ab4887826e9b93196c32b8dc9255a09ba7cfd26d0dd53e668d885589e8b18543098f45141d3e5e0da8d589efb150c88e4f358c2a3cd27a9c12113c93d3e3098617183604844fe4f498c2a185c9224f458c2a185c4f584c314013cd609089f69a5f18ac6974f2ba41a0892790c33b09c6453278ec2c70c56081c16d857b0f621c72785c61706a24c32782d37721a93bb611c912c9da300749584ec7837e4a3a75bc0310052008c00e834b20d53ad60ec93309d6711b4167817524fd3aae1bc83b29d53185c27a86629d4f133424b412581fa06a40924e958cba19841374e65807a546271cc04d091d2f7e89d846722a924c671c893117bd38e60c08bde9c6b181ca844b5397aa2d4c1b28afa9af310f46bc4e33852e090a714c44307f93896a8d867c9c47524c7324df19be205fc0bd8e389be338a40c08f529b0f361c7034de5803e44326d8ce0d1d5605f475c4dab9d4e05f475a4d879d6e05f47544bdf9c6a05ec712493182fe3d3a492c04117b123b62d289248dcb13e45ef861711da24c44fd848b0a72509c3724c8b843e086c17f919097bf27ec49884f911da122c29f8539009a185c32f92f1076207145ef836f298a16cc9a1802b07b92f7e27c848b0a721b9624386e509dd024e01b809293f723b424584870c8d27060828136926313e4476848b126214fa4cbc34f033d261ea09823a83c30784938497784f646f24a6c5850c2125061dc843507e124ee01b806c91db23b449ac4f9099a057c29c815909220c540e1944a9263110491c4921882213a2486c4f9261523fe00d88fe864f0b341934907837e05da481c64f280d159603f807d1c4507e62b281f891ff00bc1ee48f7806200bca7948ed89f213348cc853e91cf24842af48d3a05e0b9c84a48c181d24b0a457ccbd0281227e4da8997040e280a445c1e105260862432d33b07e2004e00680130fa10ac615894170ad921661e194c6833716d40cd485589e61444275484f8536087a35dc84f0bd21aea427c9fb0c8107e602781f89093182c27584ef07a2531a1bbc377076520fe3db880290630c541d9481d869a492240bc5b5284d1fae8c8821c8fb7021c041826910a91dbe01c80ff02f603840b294c100d9) (ReplayFast.packedGroup 6 0x4a3ea0b8df8a20701fc141843d00b6069435b875d0f421a5c2019102a4ab016c0d286b70eba1e8434b84030ade440e92a87d684630a0c11847598eb20fba695d2cd17d70f0470247e18d421df46bb41398272381c068937a84cb33746ff41a581d237da09ccd2b1c1649fc6fd8059034a04e46f981c10376070c7018df51c1e37dc142807d01d209946a084031d11099609c8df3029634ac70581391be637dc0e18e0f0a4a383429e840109362faa09ccd2b1c1610bc93f8dfb034a37dc0748139094e383c0e281bf1c0637d49f3828505ce4a3a09ccd2b1c1637dc21780e90fc235046508df71a56382c074910324fe37ec09c826526914e6e5a98d409a5734ac6a09389a52e37e29bec1551c1934ae6958e0707ee3812695cd2b1c0606f46fa807d038a383c0e08df324fe37ec0d2843b094e37b471f4d2b9c7e4df46f98df701c206ec6fa807d0386383c93f8dfb044649fc6fd828500b206942eb8b9b1c2234ac38b537da4fe37ec9be82231c7d4df693f8dfb034a538c0718e3ea6f74adc7025377a826090a9afc69700e54d261738e02a63f0c7c0b4531781ce37da132c1a5038206f40e28df327ce0994707530d9976380a985c59104354bee0738e3ea5c7502c6fc52c389f21252955c5e31c1549fe93f8df8a51f01f4344527f83b24f8470245db8bb637fa930c2e3043148563e883e98f4200141f451f1993e35028e9c1c10281471e6628df6a20733143be86c89bcb379488151b58ade0a4c6fe807f051a37fc14d8e1100ae09d4a0687a10f2e1b8c2e280d3019e19943338e0f0a3a147c6fb839b03a145261908168a21706d402b82e721f247848f586f1001e084a87cc00900165262877ce092772381a7a4c3a91bc13d162538cca9d6b06b46fb4e898862442a725c3391e4938fe2f18dfe9ab71de43bb86c31ab5376e00c80b92219372602e80f301a935fe6fb80b500aa019406b8e0d02be0bf417c8dfb1c060a140d587a100020392692c31f02f205da527c1ab04f61e82140c07f0502478205ac0b5149e348e0a68e00816b052c05a4d15888e19dc299851c816b32ac68a8e0b016a380c181830519e6381c21e83bb053a384268ac42f085a32647034a4f885632ac0af830105ea0be470180b51c1610bc2198e071c221624a8340b59bee383405a80f701ea37fc6a0815f07360bf418a83191bf6088c52b8a4f097e293205ac13f00be0b8c7068cab16a635040af82fd06020bd46fd80b51c0e33ce1e69100816b02ac05a842b080a10d421e8e091c22022406a8297052237f46ff81d5044633b610691b500e5339670082fd1bf5338e1e393dc99bb176470841e184ea09dc13c827d1bfa37ec0f08e1099b710046504cd382963832665c1411be5332689480c122190eee21d83bb1c1d330e075845c89bf0a5c226841d0062137c12189a70479330617e8e008e130a0c3844cbf85160b0c1288df899770bdc7004cb9a632381265bc07f263d32be6fe8ca9a7aa37d25c5c04f195606940d681ab0352069c7078e031be637d4222853300be0214087851d27ae19d4271830322322e2a108c2110dda471c00083e8994f088c6fc8d4119130fcc94b8e0a87e715d421e80eb193a350470081551c1a37dc66284010ef2477c1f883f3076e0ee424d8c889943383464fc1551c01327607582870446100c6bc43bb886a10bc7048e0b01121d7a157c27900b21f4415781d303aa37e41228dfd07764f4c8a4833521dd326688b8e08992f49846f94c919bea323e0d38df6991b50646fe4c899c12531c7074c859c02320e0a4814d1a8210147064b8f9bee069c9eb8df497170f1c0194b53829238022c3d389094116062c3858096a30d4404c81a28c8f124432388408d6703549b986b3260d24c66ed840321a921f6498887c969f43e45e64aed96a62e3c1ab8b4091832cec5e78357171522be3f98af906ca2d423f9c35d06b62baa354cb5306ba0d6c57646a7a99e4df2351caf706ca2d3a138c0e10399097e27b953684a700c40f28d7f07c1062e3f9818b191e062c1298155196e33ca129cced03171fcc15f82bd03160b8c9478f490bc60af4309818b05c60c74665824504a632e46f386a90dd206043f9928f0c2a348c12f8cdd02963a2467b88c1034a22ba12fcde70d521ba40c0803b0c26185c0d48e4b1182147c2698e8884a70af40c582e30fe638fa0c5c7f3048a32641388c89031632143518c8304be32420c5c2bd0fe609c464c8c890bc632849478cbf0d4e018495585fd0c06196c15f82b70b6a054c18682530b224a0c10d818b006210ac1ff42538bfa180c64c82bd0fe609c49478cbf02a60c3464485e319421a9c03092ab057e3274217818b0d4e1fcc1388c830bc6328465f8061198207148e9844b083e327a0c5c1a901d2185c04182531976062c64b8179191a01fc08291c90d121b0c14186e71952073c96d8525194d09c665f81510d4e32bc32d85b51986222c956827099871a9c6578cbf02aa32642f18061255619642fe86030cb6180415f85b5061a443401e827103464ffc66081c523a6112c2774cc18cb2184c9614caf808232ba64cccbf0fe6052c64c4cbf8bc6196429f8cbf1e9e349265fc6a70fe6185430982bd063a0bf465f81591d6a324265fc14f0c260af4353831d05fa091465b92ad198532de2f186590c26185c6604c9588a2))) (q (ReplayFast.packedGroup 6 0x1dc6f9807d035e03ec29a8688841b002c7038e11087a01dc6f981af00fa015c29a80fb05c60c8c6ff931711161abc6fe86cd2291002e03b8df30ae601dc6f9820d0d7237ec70082e71c061a6c6a085a70aee15bc17180570a6a00bc00d8021004e04e465586d1001637fc3f483a91c160e541c681a50cca18d49b685830b12184470881171bea01f435a400b8a6a4c5c2d385770ade1a6c6a08223196e37f403b8df3041a0b9c70182e3055e002c03e83991951002e98b82af0566002ca7d87188da30a3c14a8dff1bfa4c5c1118cb68d7316442bb469b805e006c66445d1818244a22d3c02f085644a22c0c0771be60084013813925be03dc701926305ce37ea2bbc02f07f50836106844f1c1e01dc6f9842b036e110c70581a501f614d42248e0901021a22106c02f225101be0378005041915ce0d48df687f31bcc4364323851a00b4930422f85c60872089c6d30e7e1c1c36786f103aa0b9c117820d054e4a6203bc02f00ee384408993e1064601dc70882911bfe0a6c6fd83f9053a380c98b85351c0205246a08c8300e61a6c6fb43f984464e6a089c0771c22044c0888cab0b0101de1fc8323021e37d403e8113022214d465580771bfe0a342b985770b4e448c70345a79bf6016421e86af0b27069495545778ae60c8c03b8dff051a37ec02c810f1bea0fe403e853521de1abc5a98d4101c237da2b9c10f1bea0c8c03b8dff051e380c1458dfd06420fe407d832d8d9a05a203bc0771bf600b408881131956380417e821d0b1e253203bc323017e006c1968223194e350403b8e068aab32246fc432d805e0cb4219843d1c164404703432d80b24c5c1fc8323021e37d403e8113022214d401792010e3646bc1968e03173637da196c0d3052a37f40ea809d065a381a1fcc10f19210cb665583f88647044c088802f195615cc19685551c220c8c0138021027215cc06a80d7105637ec0878df50a6a15d421e85768aab15542b987051c06044c088802f195627bc2b785931c0e169c1918027004204e42b980d501ae20ac6fd810f1bea14d421a8577991e321443245558646009c01081390ae6035406b87051c0620ac6fd8059021e37d403e853501f600bc01686771c1e06cc20e8e09086e501405b92010e2e1b148d78e13063e090c6fe926705c60e341cc82b9056637fa191c573022604440178cab06460cb61fc8e068647009c01081390ae6035406b87051c0620ac6fd8059021e37d403e853501f60c8c7088ca7087a37fc6fb81a71c0202dc97986c5263d0c8e0138573004204e406a87051c06044c0888cab0b020c8c6fe85d10222044c2c0802f005a19cc3088243047a155419682bf0b6a158c1394323805e043c08881130ae6009c010813901aa32ac4158dfb0b024f7406b87051c0601646fa807d0a6a03ec11585770cee383c0d980b70d6e1b143ca876b0646169e20e8e088aef04e435c84a585f23802191c1b3195a0ee470984190646169c4f78665094a14322b9c7051c0620ac6fd8059021e37d403e81110a6a03ec0138cad018210ac97d92711bfa1bdc3688e070fa238448fa8453089a382c7078e090366336c1dc80b723c21b148ef8e1319a61bac19185730aee49ba3e8cca71bfe380497983a9225a0b0a368c6f7105637ec97d92711bfa075406087051c06043c6fa853501f6113c22484511c1e382470881b30b4a1b4418f8cb91a82088c70092f31bfd1bde08781130dee381c227844909e11bde9f38e0b105637ec97d92711bfa07542158059021e37d403e853501f632b437b8e1108a611347078e090366336c05b91e10fa21b148ef85730aee384c375832324dd1bde0ea842b021e37d429a809d0aea1bdc65b875d0366334c70783b927ff112c70453e7a5f649c46fe842b01821c14701882b1bf6043c6fa8535004e110c8fa84451c0e38447078575036632da97dc1a51c164bec6fb52718e0a380c9388e0105f22e3a938d271089600b420d824299a710ac1f887d70802334c6a05271821e37d403e8535085620ac6fd8059016e1b149388e1123c2477c07d802d1c12090c18f8e131c1e113c7038575077232141f8527181f600b42298e0f24e2384a9eed3dd1c1e10ec9f0d4531c0d4f76a298e07298e10d4704530d8042009c09c80d7034a03542238e0aa1df10f421c90ee8e0b043c6fa81b106aa20ac6fd8111005a4c346fe81d506421c1411782451cb237e2382c0fb23621c12986c24328ba08f2415ccc1105549c618f8242905700b410c4535905609d40168219105614d470882892619336e2018cdb1a8114d64158275005a49c21a2d45d0a6a0d12415cdfb04fe37f413a802d0486008413f8dfd04f237fc1428e03005e006c013936d06720cb44158df8a69306e45c782f91c054b8e01883fa9d1306b47444c959c0a37e42b58ed0991b0e5433285c4842f0b4410b94588d9310cc21e84391c16381c70480890fd1165e14d858b25c500260da8057034a165c364869723da1d4c35f8135001200449a48e11192a381c21787d7050215bc64646c9834a32ac70283c700da100c703859107f5165e0da8057034a00040038003026a37e436486c3282e1d742b787d71c0e165c708934988660a248f052559c0606ac6fb450b893a016404081ad0862149c0d282790a15440e070806c85073ad421e828300fe495488185751bf6) (q (ReplayFast.packedGroup 6 0x10d4703858928a901de05580b3027201846fd87d91d36088c02982e31c0601cc6f0869d07321ba40e8851f00ed00866fb8d411bfe00842cb8dfa8043008409c8e9b1c064d0c03bc67708561472010c29b053a37ec74d8e028017002c703809d1bea008421d8435041a383a010cdf7004205a40538e0f022608bc03b8df30a6a03ec0d486b0804308bc0108dfb014e383c04e8df500ee37cc29a80fb09ca382404080a9022e384414e8e03036a497a08bc0a9013a37d40538e0f09ca382411780211bf6002c70380771be614d42ba910b24ca380c2d282951bf902a6069822f014e383c03b8df301f602a40d293171c1637fc2c08291051604ec7088dfd0d821da408b422f804237ec0538e0f0016381c11781a5262e044c7058dff01a61604148828b1c2237f42ba886d29ce045a117c0771be615cc0108dfb0016381c1498e03045e0a3c14a829d1bfe37f4708807f03aa15d46539464845f08bc03b8df3004237ec1198e0105c60a4c701800b1c0e127c70680a71c1e015c29a813923c21adc8f6874106420ab41578dff1e920ea46468e10855f088c15742ad804237ec04e8df500ee37cc02b8535005a32dc6fe833927a64f546fc93f7048a0e641568dfe8643081c1f6807323e10a4e03b8df3004237ec173823380ee37cc29a80fb045e1a22010c0a71c1e00841498dfd0536384403f8535051a37fc98b80771be6015c14c8e03036a1adc3b58117813a37d40058e0709ca1ff47044021813a37d408b802f00360084013802d1956086410d85852a6108be0538e0f013a37d4040820d89ca3822089c021004e04e406b81a501aa111470540a7805a029c6fd8113053249840538dfb02260a6403b8df3036e002c70384a7013a37d429a80fb041a47ac03f8e4b1bf90836016820c8227029c6fd802d1c06044c11793171bfe0a34106c20d0ade086a117ce030016381c07d80771be6044c35686c3014e37ec0db84a700ae14d48f582811bfa0a4c0b44113814e37ec1918dff262e0b8c03b8df3036e00b410e91b50431029e1178dff0016381c1198e110aea0c8403b8df3036e129c04e8df50a6a04e4089807f014e43e46fe910b05c6380c70083a906720e32190c00b1c0e01dc6f980fb05160a3c6fe8e0305ce0fe43564113845e37fc2c98112846708bc6ff80771be606dc0058e07094e14d407d8291261a1ac40b4c09d1bea00b403f81691bf908be03b8df3036e002c70384a70a6a03ec98b8df704663844358802d00fe37f41178e3284674c5c03b8df3036e002c70384a70a6a004e2ba8ca7002508be04e8df50016381c03b8df301f60c7c19c8e0305ce1ab48d5932a82d305d4121411380ee37cc29a81b70016381c25380fb0d61004e99d801307e902760058e0700ee37cc29a807d046637fc98b809d1c1e10ecaaf409d813a38440058e07022610bc08cc5d71c15044e04e8e1102d2380c33b82331bfe044c09c931700ee37cc0d7807d00ae14d407d86af0d9a0464171931f072d046603e81191bf601dc6f981af046637fc98b822f0ade002c703853501f647ac70086ed093e088c70682af82aa35020b4c2331bfe04646fd80771be60b9c0b44233813a384408c8dfb00ee37cc0d7807d0016381c29a80fb0042009c09c8291261a08cc06a80f71c1610bc700955f0d12383c17182e71e92380a119c09d1c2201dc6f981af00fa002c70380570a6a10ac2268453088e1adc7048e0f1c161d74157422f813a384403b8df3035e01f40058e0700ae14d46ff931704661adc3ae822f089a114c2238e091c1e382c157c3b9094e336c1f7422f8016381c03b8df3027202747088dff022608bc08c8dfb05ce380c1578e0f094e009c01080d5262e06bc29a807d00ae08cc35b87991596199428642af804e008495d80d4846701dc6f981191bf608bc1738e031bfe044c04e8e110016381c0108027027210ac21d80d52576383a117cdff022604646fd800b1c0e01dc6f981691c0608bc1dd8d410fb237da117cdff02d2380c98b809d1c2201dc6f981af00fa002c703853501f60084013813923d6129c24f8e0f1c1a4b6c68a8c9f01f105a60899317023237ec157800b1c0e01dc6f98021004e04e4215842f01aa382c07a8d411d3637da089c09d1c2204646fd80771be606bc29a80fb053a0a5c7018dfd0642044c0b4409d823237ec03b8df3035e002c70385350aea10f404e822f1bfe4c5c2aa82331a820b9c3688e02845f02740058e07023237ec03b8df3035e03ec145828f1bfa380c19082e70ff20cb4377409d8016381c08c8dfb0aea01dc6f980fb0042009c09c822f013a035c0d29317041a03547058dff05ce11142208e031c02383c70483a9254a1fda04ec00b1c0e10f408c8dfb00ee37cc0d7807d00ae14d490091af075637fc6538555013a0fa46a043ab80ee37cc08c8dfb046638041738e030016381c21e81af0a6a01f402b92010f2e08bc2ba8139075508ce00585771c0d08be0058e07087a04646fd857500ee37cc0d7807d0a6a03ec1718689041b002c70380771be603ec01080270272035c0d280d51c1611142208e0f1c2e382208cc02d041a046498b82331bfd04660b0820d023200b411782ae8233002c7038077005a10f4708829b04420b4c23a8118841b00b4106829919760862106d2fb1c06162c106800b1c0e38442bbc43d055f) (ReplayFast.packedGroup 6 0x37d469282708013045c009845501f2045c0048d4081530b8c0378df31c0606d400980d70182045c6a0805529c6088c6fc8dff01ee382c007c09d0f42478434486970de2000c007806d04263814201856f220e381a04ec07f045e37f2037c00b02720504672809d00de381c00981170152046407c40a9813a37fc13c81171a82088c0378e07001604e40a080b50026035c6428682813b002c09c8141013a1294701409d80de381c0058139028202d4171809d1bf602a42ba8cdc8153004c06b81171a8237e46fb81ab00aa38143b382331bf90276005813919820502037cd23001604e40a080b505c6004c06b80c1022e3504655806f1c1603dc6fb815f1bfe0bf417c830105ea37ec7019507044609e40d5856f042101be08b8d411c1a101c00581390282004c06b80bb017232ac6fb815f0a4e0c0417a8d7f079a1a5c64a8033006a01b2009c0131c0e01bc04e844f1d6a383a04ec01326f6381a037ce050026381c1e080131c0e44a40098e070892382404083fb0ade01bc054927f1bf609e408b8d4104464c5c02a921480df004c703806f1c2210e464c406f8166383c054927f1bf609e498b81171a82088c03780ab1c06004c7038063013a4b6a059c0a924fe37ec13c9317022e3504111806f0156380c0098e0700c604e4218843f086e382c7088e09053a475a037c00b02720692009c00b027201bc0598013034b02d40a0406fa4fe37ec0378e0b0232045c6a080a9044609e40d293170d0638142028e0d1bf22e2c6fb41a5a4fe37ec0378e0b023202a413c81171a82088c98b800b0272004c0a082e3042104662ba8118802701bc70580130233175c7084013823215bc08b8d41015249fc6fd8df300de382c13c8223262e04e46bc843d002610140298cb7094e38346fe8e0f0a66111428e93e90e5d0466054927f1bf609e408b8d4104464c5c02a81191c2215d421e84232429046608c806f87ca02a493f8dfb04f2045c6a08223262e04e464e806f080610bc70881a51bfa021c14b80d500be37cc2b9880d03c1069693f8dfb022e3504054822304f210bc98b84030d0615bc64e8e1107ca01bc0d28e03053a08342b98df325fe02146fa81b31c1e08c633b89ee841b49fc6fd807f085e045c6a08403015209e4111931703c301540f041a5a4fe37ec0ea807f085e045c6a08403015209e4111931700aa06940f0c7a126bd069608b8d41080602a493f8dfb04f2088c98b8ced036a0832089d1171c0d02a66ff80a9034a37ec14685910225069671f8e0b1bfe02a4031813905060694219842d1c223824148808901a906966ff8cdd1bfe07841188dfd04fe38fc70581a5022e350402a828b00fe4784378886d05c60a0c0548063001604e412e8e090112035414782811c0509766ff81e1046237f413f8e3f1c16069408b8d4100aa0974145c283046237f40ea8e011bfe02a403181e1027202cc92a828f075203542ec82c3011238441228e090b4a1c22141c2311bfa09fc08b8d411c0238fc70581a51bfe02a40f080550856113c22484511c1e3824708825d269206dc6f9425d8b4a01fc40442319bf237fc117c7671c0902a62f18e0b045e38240548dfd27e21d9c6fc40a99c0e078408b8d411c1608bc70492570eb646bc11880a91bf609fc436825d0d1608361718b8f1be502a670381e1022e3504705822f1c12495c3aa8769041a04e405487fd1c2108c61178e091c0e045c6a08e0b0806083409c82311bf602a493188ed1c2108c60f081171a82495c3aa91cd03aa09fc34585d91c224954118828f24850a061738cca84bb10bc08b8d41034a015470083a91c064954173823385021bc4436422f841a04e40448e071bf208bc15e8d6b057108be08b8d410bb238447058df90bbe32ac1178dfd0506383c119866304ba466ca634233822e35046fc822f1bfa0a0c26b8e0e845f0a2ca45420d9c0e078408b8d41041a19743308233052617642f18e111c1608bc6fd92830b360a6c704844b1c1e0a0c65f8dfc8537045c6a081a524ae477c3bc8e0507b212248e38e0c845f091421581171a8237e41288dfd050607541174293857a08ce0f085d91c22178c7059063052637ec1198df88527045c6a0840308560a1c70083a91bee380c0d5868b1c12112c7078d770cce496c3bd4233a496505a106ccab0466418c2ef820c8467177c655866304ba37e2117c7091c1e16949ff420da5fa38020f0c5d91c2207846fd85751c0e15bc8ce8e0483c315bc94741d1a322086a0b4c0f51bc904ee13e91e0822f04ec70881171c0e2fac321411782d237fc0f08b531be64e247058df7034a3284006c42f0352100424f8117001a49b209dc1691bfe07849c48e0b034a37dc5a98df30352015c219813b1c0e327c7068cc5093e356a08bc401022d04ee09d8e0103a237ec64c81691bfe4e247058b531be637dc285937c83a3164493c83fc82d34c6c702413b9a56383a08bc1a9093e1d62037ce071bf637e413c805b034a10ac060800b02720fcc708844d08a6382470780810772336c75a92010f4247848d7869723be0fbc7a282e300de47646a04113a5c64c2a004ce0105c60bf417b82ff05e637cc0048e02815737cc0da8c9681530a6c2c5942e814f0f043214077835a5012010cdf71a82008403b85da8043027409c8021052249d204ec00b0052006401580891c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc0074931a7023cb20d2c2a703491e2ea6191fa8a8312dc89e854108111dfe1a8893713ca0d4449889f113fa44f43bf878b0f0a1d8c25b84670cc22854873917d21c6281c27f936692630d441a689310692271c4eb89fd129a1c744a5893a929b1c548fe494b86ae26f41aa835b143a251631b85110cf924ee39890f308da12840b088550a96287427f862522cd24c6498893786a2166c5078349138e0b2416d87230f564fd450c493186a22854498835106923f844e3493186a2281c1a889fd02364e744f284b30692271c329845b0f9e1d84871490182b2443407980f5211923b65718b6491b319f43cf84ff0a55230618e815a8417082c6f148af810609a21c8c66108860e42442c21b28320a34134486d805e007c09948658c7a0c7241bc9ab105720ac41b89d8907744e4978483786ca26b20c1c121159e060a415c35b06ae26fa406c60d061920265bd914f02ed20160e58eb08fb33d9c7a68f631dee1f646c147fd975a16ec5d747fb8cc2197c424856c8ff3072c09092928fef27140908b6e8fd3404c36d47d1848609a23dad44309d11e560bd95588ef722bc460476f8c12180c3079376822304448e9476b852e13ba3b3c3650cd91d6e1b287c88eb304a40978032848f069c1234741834e1dba006c0e900191cfe0748cc48e5b18949c2436b805a0daa108c34f228107e62ff821083bf077c0fc471981b224ea0cdc2bd03351b5e0bd86d686ef0c541bb47178cca2a8230dc63d0c351bd62da86f48e1313d4480456580f61592383c0f126651c1602e88048e0713ec4a546f98b6a48f226dc5b309b51bde26693b486d7006c9f241b183620daa30dc61b106d1bd61a68b548de70d1c8d946f18a364d72377c4f711b11bb60f981f703b63a52369c04b22e9091e06d90de835f06bc4e04093848e024a368c04907860f72366c1bd27d11ad63038944837306e433386b48d931b24498840508023762364d0cd2196101c6ea42118c0a183410846c78532087a360c3c107b91ae6a8e90e68577140c15d412389ee048a356c5b51e151a6e39682ea8d17140c2b946838c1e181c93b84e31b75176e1a3954a8b4f171c6894597a40a25522c9c31b296d160e28c93068b030de41d64577869e47fa2b9c1cb1c4515569e18a092451154e312835b244e524c8b345359166050228ad44b25b21242285c4fb069e4f1c17445078236547a252c631231511a630a93b2889313e4195442d8c2e24da215d1ad254104e61a6813887f3183c16782d102ee37ba0c1c12103050fce04890f5049d0fa61a585068777154c12143ab84e609a41a48e32875301fc381432da0a20f32191c11b0b42167c5588ab325ee4f0a186c30d061e0a640e842278df2089a190c653059a1bd2180c7b51a5d0bfe25e895485eb070c28e42f386b619b2157c2b9001d0a760e2867708a6147427b829d069e068c2eb85d914090a7614e81c50cee13dc157817107250abe0cf899729790ab62c5884e853718d428a85cd0cf10a5e0bb81bf09d10a4e4428f388523091c7ef428b879a44a2141c29925d10a0694e867c84e30d5c1b28ba484cb067c022819c84bb020441d4233a81e1f3a117c5ab285a0c92109d27d13de0cf2055c34d015508461e683fa841f2b9c57a420d8a26097a0f0c6350c5e168a0d9cf871b12088c7c141a58ff6156a0ccc347075d04ee303860f061904e615e83ac82330d3c1a38176822f0484a4184808227092494682da816b09140d0409d86960272059c4b9227502769c1809d1b0902ae2da8ea8813b3b1ca1f406f838a1472010c0e70275004e77c817d1c29003e1a783b0801706f40cc4009a49a007c7a0400781d24c02002c31d0c960562001c00324fe37ec13c828704c9000e00181170012004c07c80051c12001c089400580de37cc08b8439086e0012004c003000e381c00980c1017e04e407b86c91c1610b47088e0907924b02003c06f1be6045c217843d0876382c002ce110042383a001c009000637ec65d91a11bf1000e001801301ae001c6ff800b07323f14001801301ae045c6a0806b001e0004002400b800600240378df3001615cc002400f80de15cc6f94005800e37fc001806f1be6004c06b80c1022e350402a87a123c246946f686970de20014039820f07da15bc1fe8e06801701bc6f9801301ae045c6a0807f00fa02b46fe8df508d21b1a003c003001201bc6f9801301ae045c6a08df703521b1c70082e30752001c03f807d195d001e0378df3002637dc0d480f71c16035c06081171a8201543d08697001e01ca001c06f1be6004c06b80c1022e350402a82231bfe37e407b8e0b1bee06a404e87a123c21a5c8ef80ab1c0a001c0018689040e1f5c00540ab8026035c06081171a8201b4007ce050806002e95b8e06801301bc6f9801301ae030408b8d4100aa380c0da80091bfe03dc70580ab1bf60b9c0078df88013002408b8d410166088c0058df903b237ea059c01301ae045c6a0806f1be6380c0da80ab29c637ea055c0091bf2076400980a9817e0862005c013017e045c6a08223043237ea004ce03015237ec004807d1bea0204704807f1bfa32aca0c8e010b0a18e417984e70c210026171806f1be606d400980d7022e350402a87a123c21b8c361800900de37cc0da801301ae045c6a08055001604e470580f71bee37fc8e4839b224a) (ReplayFast.packedGroup 6 0x232a00bc017106d2ace00b8ab29543005c5504af5802e2bd2369c0170da51d6600b875887f3005c1fc46cd802e1b32285c0170a15154600b8550855f005c1574ca1802e475a64fc01719c51ace00b86b2993b005c8264c99802e54c24acc01712b1030e00b80c2992f005c7124c95802e41aa15ac0170569324600b951a991f005c6c64c85802e4dca63fc0171f1d108600b842097cb005c63f4adb802e2b6a5d0c01726d92d8600b93d0957f005c9f946f7802e1bda3abc0170ead1c0e00b8702925b005c9a14913802e4b6a378c01725bd0ae600b82b881ab005c06a4033802e00ca238c01708e119a648980b3925a02ca23fc7bb0f6502ce37880b30cd22fcc465846708fe1e24393881f12c22c32059c6f100e21f143e787dd22a21e0c8de80b313b91bc6465834b28421bc2556c3bd12ad1bc600b84fb0a2222ec378842093c7046ca4849618a2245c2465c8cb011f01c404749558a222154a3984ec925b13cc268953e925712d4a0e492782420d9a491c7872375178643992250145083600b834f09ee144443c8fe9041a198c2f0846108be546c7ee491f97f23c3c5f74913923e2f74489491f80e2301448dcbf727222fb248ac0170c6e19f41c58420841b005c43c85110c0217f41068420922701c4488c7cf283a1ea47e648f1a62a13b22f5c5eb2839232e5af88b580e2447a454c543058e4ce490e48a789a214fa2bbc3790aed214e1218e33052a19ea3fcc61f17d91a468e1826e89bf0d341da40718c9e19440388c0e892b04844e68002846702944af80450929075e25c8bf480e301c432881d704661a443098ba117ca1fe478f84ff0a222fec091908909be278a3fcc65103ae2e841aa885317f601c434886130246278c1198be507061fe458548538a221a44279805e89bf17c409084de8d2308cc3288c0d1d8619441198be500e2214c090811b2922278a119c233273a133c3288c0d04664e7425987e68467046c34886510be60b7439191510f5608cc2d08c02910313d4265953e90a7194455f8c0c8d231a44195c4f50a220caa348c11b0ca230345fd8bf1097a2afa334cf5317cd14be28886788a0b1564994913a89bf11f48b6852a84070c6c9b041d7802e075c28d851900e20dcc834834710a5075e038923102e6005c03883730cfe41a41a394b0819349dc2fe860706e619fc1a38d4b246213cc26f84e880e3194c3288b6080bf134429c405d8d2214ba029c0171ae24e0c11c8aa0802f005c064831b002e032402f805d0406245445a84ff00e2075c029918d1e3e0dcc7a38913119652ec1b344b18bce17c49bc448182c24d92174d0ab206a15d485a42df869e0ed2064d3b709020b7c064801700a6244c4aa87dd230212c433494a51dde046c17491fd11960db416e82c7114d12c64aa87dd2302014c00b83151151120616f805f00ba2454258896109a60bfc7a387dd08ce1e048c3847c85bf12c430f82df002e01742408935062a046c02994f7114d0b7e00b8915097a014c44088a70a0a51b41aa892b2ad20b7a440c915097a3bf2432c4552289217e2368610904f3e2480085251ff9204623385fa8407134433441f1877a0282065c4f5273102ee1a594d280c70d5439e4061885e0fba012c5b71e15008e1a8826a802f0094413831900a6005c011859b1236513449140238b6a014c9db891f0b461a3c3ee918105c247ec46594810692026ca5a842d03ad005e0128053104e0c649db88f111021aec48d80bb01960b0c011801703e2018442f82a71f9e017c788805d1b32018c7f6881105c6166c48f868f0aea187410287dd1fe6393c8c085d7036a0b847f7940301fa080a413c053104e249c4538053002e008c489946f004a192c029885f00c6018402f859f123e081c7ea95671e19209e43280248b2f06b40e7436986d23cca012d4a5023600949db805f00ba165c7a3815d096652ba2cbc8f1004a4edc2408915294a014c031805f00ba057409684b3104e244c0e585971e06129c7d4448180be0174266815c819b133444a40c98192131425f892c8193244c25c8910804b032402f80610d6a55748bd8aad00a644440668025119622cc2678915116a244c7a3836709fe52d420e943a874b32147fc40c991e2032c0648481072a0e942cf8c8f06ba4f8a647c05300c2247c9e2885e991b18c43264481a22212cc02f805d0b42133c0ab811b1e8e12043c287ab00a64eac9fa891a99133fe47e88c858aea400a641c6110676261a3b7c2950edd2fae7f3864b1fe11056a3c82dd0be617e491042efa3b60bba0bdc17b082905fe2d2907282f705fc0c0817b1c41037e06f8e7701d639aa06fc0dd01be41d22e8c3c10ba12e6e020910d017e502c0ec9250971f06a40da8fb2971701ec0408e2c96cb31746248c2d271e31d25aac34906792d4e03f807b010239a257ac75909252ace3088aa188ea11cc0194a778972130c53b4a09886611724e7c04103ed04360868866939b219c978856c9397272c2cf89d2939720bc2d089d11396150ca158784905f0c64319882e939727344e5913d139d281602381f693b311842f249c98c9e194c5ca494b8dae53044a54837810e35a219bc1bd066e2dea415c837105627224e2c41b0e1102a6054910c9383179433c80f52a7526b622985e4935713cc28784ec929700e4070806a927701fc03d8e66926f)) (q (ReplayFast.packedGroup 6 0x140c6294eefa9e213aa75ac5b30ad9038e07188e09d5715ac2d14e9b9e62426417390329cef4cf45174e6b8122093a6d5d0b91b9a100c85b40039be236ac0014e4f8806420271cce3914bd392e88085989c7f16cc2a7856c9c73140c5334e039c06369a716d19f282e0eb2712c4f922551f2e3e590a29c47007c1fd4e03a05e100c8194da39fb2368c1118ff09b6701341ef42b387b21b220bfc27900d5038e07182231b65038e82a817f20f101ae07182230566491c0354dff84fe0a1c14290669b6b3b0c6298c37096e30326d4cdb51b510e5e1cb934e9bbf380c1d7458d8b1a0a2a6ebc251294d36d682184032081364e01c8037000516966da8ddf0b4a375a6c5ca7b07da2a32585cb0b2141326630683d297274b4c9fd85a892ab13cc4aa4b2f8c4a449a592c22d15812c2ea3d8dbe95fb362c6c94adf87da1502098c3d70262032a297c5170c6e13cc4b085110a5e23c4226841d12aa00bc0bb49bb8c6e14ba3cac46d1c120f0c2774551a7b6154464c42ff95be0bfa2f4cb930f2a47f217fc5e91e6a2bf45a289bb165e2c940e584bd05fe1f943cf952f16152b7e2f48f3523122b7c6ff9210968b17a479a8e2323122d145928985163212e49ba87dd0f0244f45854e238bd23cd45928b0b165e187c25e863f0fca1e7c3f1876322be13fc2818b45284a439c59e4281a18e2554a1d8607050117a62f486512422166c1cb45e98ca217a2710c4b3273934be2a385bb1a5d23962da88e49c2f18548a94e15985e12e46254e13a6aa19fa3b7c6091c661dbc33d486b8cc2197c4354dc396b212fc5b34db39b86372c2d28db29c234ab498d82729bdb166c31d48ed9bda23b219bc3370c21383e3db857c9c1b19442a28f989c1713d44d34e0988da554c2a54e0799c2213c2f24d4b99c2087c4278fca99530fec1e5848e993b0c54755489186e632a2029c89100a528261a692f4815f03ac504409381b2024a056c0af0159094e0ec8252866f182419b48a789f6229a1b5c02f06d5301e0598c06971701f45c5476f866a1dba088c303022125a63288968992b01548d243f985a60fe212ec05b04b902b605690f8949f039c5274007835a001a129c01d04a5191e236864693d3423c64e49e7a6e23252261c9e90986279a692c5b508592afe692841d01a221046a543378c1e0cdc42a47a98c220f1c243952883af075c25f84c518390e161c38385157d17a63e792110f5217a430f86210ab22c826ffc651231237fa701c15d1c06474a6ddc64f1b75381630f86211641380e0af810702b93806310861d16692f8e2618be29b0b0d342da8d8503352bb620d84ec8d531aa45764dfd8a361c2221fcfbd26490e5e30e8dfc855f02fc05e80c1072e0aba0dcc43f0371286e3278a1a9bff193c3288b449437194450d44ad88ce12b26fec61f0c422c8a49bc2bd126d1ed627987b49bf736141354df982424e8a3dac6050f6937de692939c866f144419b867c9be70d74533428182da144414045eb9be617aa6fac71d0e5244fa6f9c5f108f537be279876a924754d409089230e4937b625f84c518292a8e329865115451ed630585110f6a14ba0d8c1b120bd1d46a2987510cf1379607792e69bc318dc18a830a8e5b0ad41a683b08b97011c02581a287130e242e594508d2b1a543964dd989f6452a490cd7d09fe24826eac64f07e536ee3288a9094ef02fc9994a6994ee29a24f4d46713d136360e5952e9b13531c20d4d85a54609ba6c1c54f0eb135fe1468c8a8a2f18dc1c585169af316e4a284d71845647426b5c4f30cc507d6018801f03e935a66228c59278230a24edc65313b5356e1a78f5e827704ec0e84d4b8a96112c6924d4182b6057401f91049a573d844cb4d2588da13d4691c76b021213ba68aca1101222b5a676c0bd29d9217e30b885e99cb056417c815e99c749ec1854a6994d212f453543bb852a0eea66ec38901a9329e144827d20fd0dfe1bf838101a922f606a84f31179321e71c8490885711b42154c739fc6114c689419986da06625f4d1fb279a489a5a4c37923fd10ae30b842a95e3193c8ca4ae38c9e194463949db8ca22e1a4bcc467024250f248dcc8722dd23b69538be083af075c5f4481b86ca43cc39887c909fe0c9c0b0854a8a17235c28589788647206c4ed427186462bc4191827116910c8e476835715c62c3a059c0b31236463c1914881a8260902191c91b016620bc48d80b30c2e337427a89a7110232fc23684cf273a046c1918ca7173a298458389df23c62fda66ec91b016620bc059891b0c5e160c66d84f508da185c26793270c8e23dc20e84ee99b7146c78f81bd0a95334e1b983470c6e3f8c6898f212795332e9cf8b069993185cab24cc58c6e3f8c18a85830a360ae4755491b9236301403887d50f564fd46064cc1811e2d8a65fc6ad034132ee227828a99731cbc2d1491b8d7601c448d832b01651fe603887f9242132de2388490995f2d8c5d18357161932b607c8c909957428484f841f1ce932a61bc914d1921145e28b867c994f124408d90ce93bb23dc1ee491f95b60c3a465d051051520de28c867e9037279425c89dc8193144406440b3816622d45f046698c3e4842091c0ef014502ce0598123116a543c5fb4123816619a4091881b00e21f3c3d487832786167c48f481b80e22fb440d934c824719a430980b30246) (q (ReplayFast.packedGroup 6 0x24fc09889591ec2217c1ea8ada82db08542f683890b6618dc0f5861506d6160ca42830d1ec21fec00c812b02da064406a807500a10c3610a85ed07120c3497086370b06086c31e8bdd07fa134c206931b0bc6329476e440d861a18f45ee86450fc61d8c3ee81eb0342544485a840c861b07ac10a85ed0c6e145c43c85110841085670b81eb83d612cc3ca41eb8bd617b40f58215061a16cc5de85eb0bda07ac10a830d13fe0ddc2f54bbd9c7e15b42a6830693ff0f5c1ea84830c6e185456d85610c211e560f585ed0bd608541bb43038c2a18446c18490842b18dc30a82cf21ee11b4759885f22e6384c2a683d7060d07ae0f5861b251619043ee94691f0907ae181928b03d6186c31f87e50f3e27fc3f187631d2231e460790e718d107ae69f85eb03d616cc2b6860b019907ae2f583d507ae16cc21684f90c2a17b449f821512b200cc4d581ea8eb313341bb43078eb2032a10ac1750f2907ae16784cd09f211b43ca885f066607ac10a8307191605724ffcc43177a2fd46c689fe8fef42d43ee863f0bce4f62258c6530ca21fdc2584d09869235448b884d9134d2d9e25c950496b3119caaa440d96ce2d645b68a4707da116420645eb8bd618f42698bdd1a123b722f5c5eb0a5e17b22f5c61b1b6a186c31f87dd0f02400c2f58c309b6b18f47488db49bef034c8c94d2b88b2367a406c60b10190c0e2f683031063344c1bc85d910610dde6fb939d264e0f0c55f430386063c5c695906b06ed34ae833830286ef18f404d83768b030c540968d2b1cca057a1bbc3030bda0ddc2c08f17a516435c8658bfe8b030c542c043778bda0ddc6adc34f23890dde31e830317ba17b4181837709660c548e2865f0cc214fc6a0931d027a21244e687fb2332057a695c4fd1ab52d1627d834f1a550c0e2cd830289bf042c4e64303860617b45a284df0b66423c69fc3111db9137e18182bd060617b45a284df0c360c449a74b458bb2344a584c6151ad5137e18185ed27964b849fc43038b360c0a186c8471db90c0e1818b450bda0c3418a84de8b030ed42668449068e34fc42c9326861b17b464e83030bda16cc78b83b50b022c241d9830d1356437a186c6151d6a21ac305860d028e0c3286fc6150916120c0ab856125a92c2618185ed0b663c5c2c086051d6a122c4d59551076526b628e8595135916062f683031e2e48ec5848df6860718f42f683031e2e0d3c2c0809a860717b418185b7069a09ac18a92e102722a8e1b688de860717b478b8b09193a0c0c30a8eb50c161834302830d263a1fec1da43038c7a17b478b8b0925c2090418184d312be393455190038c364d3a584c34706da0eb24d5d19920050dd61b6881c86070dd42d983030c2a17b42b6860d0c0a0ddc30584f310924c7418a830c86ef0d1ca66430386060dd61a78b08860717b464e85b31e8a4c6441d85b30bda185418a8d6b068e44e41bb83b302ae05dc1ba8303060a4c2400c92ff228e26aa865c4bf18853c5e18a85ec968b0d3c39045ed968a17b249bc9371c2f18f404d4b098b66385a2f6cb090b3617b478b90889dfb081c72045ed8bda12e42628efd160517b677e859b216a1f7431f85ed0c3a37e44dc50b5a3021e04997847aa0cf4a2c0eb4efd96123bf431e84c506461884a6d4e8182423a042a44b098b361f9c8338b08a13f46049cf508f868e3aa2584d0890bce187458450898c821f748c082db0be64842840c547253d419e27c82ff20ce41fe1a68468a0d7178c486506785fe16cc30a84f9284e24342248445218e34fe2668df69613525459684c7161134ee5bd8eee994b01c46528d3b080634fa82fc0d102ee13c2138c20f04e20fb43545055a55a4c6c134504d8cc209ca809c5e7270d29de53b8242a0074c6caa093189597028c56585e09fdf13cc2754fe181222b027eec5d70d911f6e0418da30fb5384e4ac8ab28fb739343ed4d6f8bb235ba65dc5c7284a32ec9874cdd8716337241bd2531d29175615c85d5106d35be2eb80f9190934668998e129a23346465282231a21092e1258d6f07393d4688c9310906b119c41a48c5845a3d4446289689fb3504c42945cf86f6173a14ac5b5017e0adc14a8dfa9fab493c6164fcf8282146c2784fcd81222b225b7d2eb184512c6329865109622dba7e5cc5d141e072c5e64fc5896a2c6a6c5cd8b133d29a6534954e9f7b03dc2314d8b951e28bc5248a651b1608b40488e669f67033c11d4f99940e27c425a89fc9c9f11c44304cad995a0ec26dcd0831c9e36e242ec85d1821248649087749f1f348c20e94c701a221042754f87983630cc1f68be69ecf2d3c63a4f618cbe1fec2b6808512b13c867908c709a0b194c3288b909a0350c429d41fba1f607ec33d425f8a36097a649cd0100e234142018c929ebf145c6424f538f621fb27a4c61f0c3a3112594c4ff0e111a8e59492490d453d1ea278df69e8b2b2c4ec422181a6088279cc4b713e10e461c883fc9e5b42dc6e6840521752a9e55391429e432e241168ad49e0742ec85c8401216d32661e691212a0d2f1e06993ea9707150c2bc93950ab52c9661b8b2516e10f4e303860507a52d363078c9896532e0c5e383571665083e1078b2895cf007c018808915651a6e313866b0d362002107c20f06ca2b9c5a64b738c9e46e2165c2cb04d52b965b994e106b60d745724ef998ce) (ReplayFast.packedGroup 6 0x154e6cc8fed080a3fc2261c74d0e4e1cec2f4444d903236221e8c81d06390f3e0f781ed00650c26281855283d7181430681eb2a0109562618f9880e7038403941b194f612ec54040898b6602242b6919926361792044d297221e1792009c72f0cca02242d98615089a00bc1e183d1079e15b449185a10896431c27284d70a361444a9589a7275e099c895825500260e2431b940b0c220b1465781b1029e05540658bdd082e4ad43bf41b185c60c240a5814306ee21f45ee909b1dbe06c47bc4caf9ade5142009c72f1292050417f831d1df21dfc739902d1f4e0b9c00949238b6615b479a81ed089a0f3c0178efb0cfe106c2eb8e330bb254ac49187f523b23a5405e8cfe9247168440e831d05fe106c88b8923161632ba491c5b30ada166c4a4841b0b42445c6d58dcd1e9229944c88a4514ba0bfc49180ab14b53d267a4822320f53d2602a9027207640fc811807f04ee1f8c7ca444d889a107279ad19b218e1136a63844d0cfd3c5e6048c110b763032156c05b010210d48f04283855a0a0a11fc1a1047d1c0678b84fb20a60d2c9d785cb0e013c5e0d090529df319841e58b27167e2c341f6834d063a168c7fc856b21393bbe383854e9197232c8944ea7825a3a9a75bc5430af93ace0238ddd24a637aca424e09817e02f41c64d9f8b124fea6bac1d72a2533ce2d080b2946b1afc3a984a7087649ac1724751946a1d446cf849f1ae91d4622c822329410f361e68750946b3fb424f8f10946728cc51a428b851633cc704424b854e092a141d159050616a2748c88b19c209a2744c0bf25d9399e313891a909f1b1c42791589c2f18cc3264e15a5a64fec33c4e09889e14ea6f0c35502712c964f88f87164a3f8473343f393ca09fc55a43a99c520ff49fd92e484ff0a9c1f941d583aa09fc1d442b18b6e506410d82b1017e37ea6ecd419111a0cf2028c0510ad9153e2db854f03da15b2238c60b207a11c26e1c7650fdd36e660484b7186520fe281877484a716cc158825304350f2e96993b907f60f2c27445ab9812313c89e8c3288ff11fc2d547758c4a1dd441f91269b6b12ec22d8c8a95b711b430b91ad17b10c0e2369327190e0f5456d8302923f01040a5891e80a301444ac4da99b52284269dc60f1a7536a60908c2e9b0b0d246a84d0fa7ea08b43d28c3f0e6216e468792ca9b0728640908c369aff30cc0908a149a7f04845394d25958204844d44ba581662e9268ac4b5098229722acc55926523c3a67bc5030c4a4f248b7413b8c66184c09d830899a7193ca3b4cd184de09cc0ed8aa29973197c1da47178e2e459a656c5bb16e51ae635c93c28bf712dc2fd4c8b8c9e483a563cac70ab117ee23386290bf531a6260862307da140c5ef4ac78be22b1c3d64c0f88b64dfa5f1d00b201a100c6ce4b678c6e2d9a5e1c4f508da3bba5decef918f925863278960958f1e1c5634b6f84723ada5b5c60322a52d9e1c18d26915f021c45743df80860f7a58fc31d02bd2b8e5f18b6e92c31f3c9c6911c925b44a4880844f1fd1173628c85cd284522f601891a88a0f47f428384a080d707cc0354747846e03522f5c39905fd0cde35d806b02620cdc2f587470c3e484432086510fca1e7c62d8a0d097a36346014747826201ac35d83370bd61d1c9458c3d13ee312c8b48355188e1944908872f1e9117ae5db8bbf272219445e54337917a0cdc33485ea866f1aec0988653066e2b8a2f5d28b0d7604c42978c4a866f18dc35d813112c20cdc2f547478e8a1d1c80987c4866f185c23687b5066d22f603582fe90c3046c4304891a482179c2f9920a8edf079c3b7483189ea38223fdc08511791cb605c872c8fef13cc29f41b9851206e23f1c0e91d110c4e15e8d8485770de46f0421999a63342106c625057507ae6bf831280d707ac0358577026207ac035863d041a16d415e88230422003c1be837b0d6618d42d1420d826201ac10686bb034208622e3c9db242108360f5820d00d701ac0f585c70bab0de440e45c78c7a07ac03581310b8e18f409885d50336222c37a829b21da03c495f87e30e5e0eec98745d58baa171e2e385a28bab208c15e85b521da276422f8c9119710a6e1b9881c80d71aec0f5813100d603244ed8279a4222f0c32a40c9868e2d22035c13100d607ac064813104334224310819515d5032637980c90c2e0dcc834834702e613d42ea83b0819310fc3f3406b83d620c409881eb01920e6440787f70b9e0a6c39794250b8e0df444882b9125a2764647865d0cbe02cc29f890d02aa0f6465680a5003a007c01a8219225236e46d4827900d636723fbc1310fc718f42d147958bb219fa2f5c9c316d643645bb41eb83d64a2c09886bb15c61f8c62f41eb8d7607aa210ca7520922a420f5d28b084217ac4c2928b026230bc0f58c068bd704c450887950bd51f8e9c88c4a8f2b0d346924763862a06622f6cec70a3916061a682bd2389108635d842102624a2c2f687630fce12cc2c04763985e0c5467b8763163e317a3b1c34f238a177c6ec45ed8262108494585ed1a2a1d8c18a8e448ec7257c91980ca8bdb28442f5cc2f1c2a44c2210c6bb251604c479a8b3a881b46640a7849686d741448ea430d869e521210acb671b8507ae26287f68263166c098416d87aa0f5c49f8adb06d6256442f413183d654ac2f682150c6e07ac0b6872106d6)))) (q (q (ReplayFast.packedGroup 6 0x5f40d3858d0dae0594764810506b1163636a877d0e7d117624f835982863c6a0e4c0070392394c0efc0372066107c81888592059059e7298da7006e1c0c0ef80f90d9e1b9c150871902ce1a5a027c247083e013c7b2416780f600dc819842f00b6035c20f903109ca3d940be81a7039a059c3d083592605072638180d701da369c81681c91fa201b401c85fc839300dc8198007076e40bc816842f0e06035c34b869f0d421c6c3be845d0a3e3e4c077902501da00dc819842f00b61c0c06b80c1017a02e42c6902b0fae40e464781c920621b442b581310b422b0a0e4c27d0ea6016c4a093370ade07247178b9f174a23862b58d9a8faf19dc676458d86aa0e6c52783b311e50ede00380c11a1616349694007800e00dc81990370a4a3e4a13bc2772061001e01b9033000e394c4a282778182084e91c902c83bf1c0c8f68718800f077c8179037000e40dc81880811f2603bc812805b006e40cc38182130fc64082109c0bf1fa2095c9a94007806e40cc218870301ae11747c980ed1b4e00dc819870301ae1de48ef800701de40940768da7006e40cc0608d0b04f609f413b902b2072408420e8d61288600c41db8ae704b238cc3eb86730ade084a0efd03711c2077c81883c912f6394c0778a1492f740dc47081df20620f244bd8da701e62856812827d1a0640e24bdc037206610c438180d725f21c0c38c41df806e40cc218870312f61de48f68a15204a03bc07981df1ca5285613e80a7a072029c816497b8e0600dc819841f1ca603bc661902491c300dc81990370862238472980ed01de40944bd8da71f2600dc819870301ae001e02a87790eee47b4003800100d925ee3818037198640ca4a6c0371c55251620f903091c300dc8198855883e445c81847038e06030495b902c8e6306048df8e3a8e0700dc701902d0be303b42f88e528cdf052c78d45f1806e40cc060841f247240c201bc03703eb175c81c41df8e32369a01bc0372059013e2729030806f03dc812827d01ea369c02a80f11ca600dc03d8f9301ae342c1fb902f087a013c81a840522061a5c52787a1205606b40d381a9206e3d9478d8fd1021e03d405e80b9110e04441828c9f09c64462027c3f7205e10f407b902504fa16e407a8da700aa03c4729807b1f26035c0ef86af0d4a17c4027856b07ba07d41228de70bfb3b2424588128be301ec6d380371b3632520efcf9301e2394c07b902501ea02fc68581ad0356069c0d4903720563d9478d853309ca4f5c67684d909c60c1496a814707064c745a8898703be0a444708d9b1459145e31785a925d219ea266c7771015092e1a582cf02e202ec1a183550456092a250c1ed03de384a08bcc1b022e2de223ec1ab0f410dde5ad8bd3032a2e341bb8a1508fa1284619808b18c6072c6bf818302c2133459f8b8320351336a2f8d8506aa53648f4408b811611f2250c61708fa06547058b8c88fb2b641bb8a15094230cc6bf8fb116b62f4c1bb8a150c9e17c42f98c7b159e0b74392878708fa12cc26681cb2a8e318a266c37703122852250ca8d15b20ddc50a8b5b17a6128491481cb18c6133428b954718f5145e5ad8bd306ee285456c8507854e3752250cad916b62f4c1538377142a1d143868e6a86ef06545c68b830caa1c9c6a3949082d712cc1bb408b8b6a2d6c5e9808b06aa145c2dc816b0692128463d835d167e0b3c63b833d045630fc5848c6c894305ac2da834901160d54288867d0bfa35aa0b5c08b06aa2d6c5e98b8d06ae0d6c59f894518f5022e3378c3302d6022c5c68bef17da28520b5c66f186605ac50a850709421c0c33b917118ee2cfc090865120351c0e63d866f173105ae28383490b6a1284337897b16d605ac5cc8c7a82d719dc0b587028a0f2e34329885506a213ec3f686550e621c9c28348558cde30cc50a8bef171919be2da861709f220541de8758894316d428b8bf31866185c27c8815171a16e4250871d129912868798731094205842a5846d10aa13fc3378c7a97e730245f68a150a2e11dc0908bef171a2fcc30a8d1b199a21b40a781531b66514c7964bf386922fc62da8d6a97df048423b95350e4a1e1c6278db924312fb61a884fb275e168a2d5c4c30ca9145e2d1808b171a1854329911b077a47f408d89651afd022e2da83490116117c28b85e4811716d41a4808b0a2f062c6b5408b8b6a0d24216897b0bca276422a8b9918f616ac3c287890ee21c9c214808b04de08dc06a939f0a2e2cfa5ccc64f0f9e1e0c2d54b838ca231da3f1c2770fc52d6e5ad8b3f2a5a31da5adc763171a194c88d876323f62e32581c0e1255129766f98a3685670acc05949238c56188c5a348dda09e42341118de8902715ac1ec47b1937a048458d47518ea2368a3aec03901c9008e2da80228eab01fc977429d90260a72375c91301060a722bdc4cf14b5066618b81988ab7140c0d242ef858e081c177939e87a3081c1b2d39f054e3caa179c8dd05e508be1e8813884530d9411741a5834a2fb44918bef00e216846b98bf2840b0a9c2f441a5834a2d6c491878b17dd069618f89230aae02cc5fa923717de150c5f885bb14ba156c61f943317061e943d7822b0dd61ec437f87550eba34bc2bd91cd0d422c0c1028201279648ac5cc82a7034a1c6411449238b362fb45f8854501662fd47ac859f17e517a69e7928d23f5) (q (ReplayFast.packedGroup 6 0x480428187970bae171481c4093a33201b47b28077004a40c41dc91991b4e038402a800d086e06b404082ad0d5e1adc8ef87690f320fd420c850d0b7607d203bc1bb010a000413a80d5088e40e413e818c80db369c07080111d92015405380252062003421b81ad0102252c36b86c50d9602dc37181cd054a0632003c093206a03fc7b28085000e06ec0be80252062003421b80111d92000402a803901c201b434b87530e9e01dc13a80d5088e110c81c902f077225042df8418800f00340088ec91e3603646d3803901c201b434b8a35000d036606c81a481ff024c81a800d00223b2407f87410dae369c36786c302963c6c17280068127029c00681ad00223b2429180930072440c8f78e18814f0044764817903021c1c729400d804a40c40068435205e10e4053400d801a00440af8101252e3f42080c00d206a004476490330a4e04043ae8da682030394080400da06e06bc006810301ca04047014103a06e00042bf4101a55a394a006d037000215fc0088ec9206e04146d3803901c201b434b86cb0d7e47b48168025206206bc817843500b602040728e530092003478d80fd035204d43d0815d037e07147b2902b06c64a42006d037205a03947298049010606940d7902f004a40c421a83b900223b240828da70072038403686970ea60fc431491ed00b612cc04080011a1634340e1815d034e00340d58f652056043c9eb8913060a40e41e385710066074c340810102064964235415d81060094818843500b6020400087a104ea057406a902508a640e43aa940120410416082902c835f4b3c816417d8296369a012c0252059050e3fa83bd1cc900960128e5302860392012c0490002027c98983c307b6009436841438882084a084c463020f13e41ec40e5a05a0394082c0012631039681980111d92369c07287190d2e1a8420f86cb0efa40c4082903709ca3d9436b8f92820b35dc7c940e5a066215470140d99e3600441fb815b205e1a4cab0407381ce49ca027cf1b01fa0b92022c49b094e19bc81a4037883e0f6c0248e52802340b40279035008a01cc28f8001020a40bc02d801120661c1c729807b020e40c421a810901ca369c38c80d9006e1a5c34e849b093e1ba481b8f1b088a070c7c98aa7048e3d94042884101aa0dfc13a847d20550426082902f002240cc0279035080a024a083c01120660414817804f206a46646d38405009e004481991991b4e01143838e53020a40bc02690350e321a5c34e86bf0dd21e4c0a184770266041c0848f1b1eca127c0d74143809e40d4039851f0992126c81b84e502f90046082902f009e40d40228001085e10040e487790eee47b49738e530e32369c0a18f1b1f26127c0d4801082fb05f47b241c9820a40bc02790350e7e3e4a082c10507ee40ca082c10510aa394a0c6c5e320490416000804525cd013e022902d091620ea022cd0b00e6013c7298001008a07c2049d1991b4d013e03981790a3e40b40ee8da71f26024c81981df01b21c64027869d206e1ba42cb4093820a3d940c68f9303ba369c816807309f6024c81a848b0391024e04280d902f2147c00083f7205e101438c86990d3a1a9437481cf0d7a06ac81b902b088a1b34378902101264092082cf9303ba369c816804d00e6147c12386e723da1b0c38c81df020a40d4202902f2212166c360410580e6122c2999529206e051c1e08f1b205e041417241df9fd24b3c70141dda05a03960008151028603920e4d3af07b105f61238f92826f1bec3e740118ea61afc1f78011026d013e38c869d0dd2013a0aec001004209ec81c8913205502be1638df5103d01ce8168001009a0574817817d206a02bc81b849b00e502be0be80af206a2f740ae902f039240cc20081a508ba385c55341c9a22216540e18d4082fb02bc26981678b420f620b2c5a30bc62382039c1a5080a01ca0aec0af009a4aca072d31902b902be07280af205e04be09791170e1104be9679326815f039481a80af2066100468581a50936127c81b8f1b025e04a409681c325b23e4c2938919264e13d423683f90aa22fe40b2851d17fe114c81c85bb17f5059627a80b30c6e0c0a072c48b205902be8168001257e40bc2459035091a013468590c11d1254ec65090372062126c95e8ddd1ca600dc039d10d1b4d00de2028f9f0e31001e1fb902e800302bc72980ed1b4e03bc8128007206e3e4c01b90330e060394810800104ae366c3f0807281cb015403f87e2800302bc72980ed1b4e01540779025000e40dc7c981ad006e40cc292843100021834304860f01ae02fc68581e70476320c19a8f65205601f41cd8976815f253413b4007a05a001c2f88da6801b06ac0d4902b02223c6a003c0651f264b3c8178167009200047e881dd27bd000681681c9206a05946d3817d1ca63e4c01b90330a4e03bc8128055000e1c0c06b80bd0172342c1db902f085e077c81c827d015e003407287771e36000401c8a4f0f42221c7648fd12056069c08383051eca0f1c27186d283bf00dc81983b7205e10bc0be8e53039240d40b28da71f2603bc81280070e0603040ef910300020d6481586770fee01ba1acc055149e13320efc03720660edc817842f039240d40b28da71f261a843be880a82fb077c0034165a05a05942e8902e82cb03b47298f93039240d400380372066107c81884e51eca) (ReplayFast.packedGroup 6 0x33454986150b6635ac1a38bdb121a0a9c6ab40c58c2a16cc6b580cd050216842cd808b021e53640628a8f02f62b740ea834704fe2f5a0eac2810eb105ee140861509e605ce4d38758818b166c06685a1011608142a385bb0af21edc40187b30f7613cc0628920821f081450c89e5143a27f489387b30f021eec89e8d7d13e210445948774818b166c06685a101160a0427985b30c2a181c305860f0516081406281d50ada26ac0b9810f143228740e785bb0bb20b320b9c0c50b42166c066808b040a07542d9860b0ada26ac0ef847308da136c024804d25c20cac30784f30c2a181c1458475050235ac0bd84e30a76117c2eb85e303ba05cc98a87fb065e0a7a0b9c59b019a1684045860f09e61854303828b018a182c239846d040a075426d85b30ada01244d581df1ad611d4970804d050205ec271853b0bc6077429c84b308ca53640b982ac83bf182c239846d09b616cc2b68049009a4b84279861508ea168414080cd1ad6269c3bf817b09c605dc29d80cf0bc61f420eac46d05021854279810d03aa099c8cb41d5819a0a042d081d50ad611cc195860f09e61854303828b08da11d42cd808b04a60994042816109c60f3c29d84550bae178c94b81df054a34940488e7f1d0a15d472b42a5862e3b4c6b382231d95099625984f309da13fc001810f13e22f7c4fe41d588da11cc23a860b12520f3c0ea42538ad613cc236847308ea182c2cd80cd0b42022c14085390a7e138c22a82ab079e0a940ea40c58c1616cc239846d0b360a0423a825305ca179422f8f4509e6099429c8513285e03141ac8acb019a168422a94d90686022a1acc5b3079e4b8444287070ad909962cd846d04a616cc17285e5283211cc1958475050213cc30a853309da0d644d38f2304c90d662cd846d04a616cc17285e50b42115430580cd29b2022c1408acb06870cc40ea8f5b03bd0cc65608d2508290c5e73b899e845308a4608428183ae08562d0809a83af16cc30a8d6b069e54ac55784f326de144443c845f122a0a02066c6150b6635ac066834f05fe0cc49b78879137611847af40cd8c2a16cc6b58317019a166c10a834d05fe14bc30d86512516075c9a74215842a0bfc29783318b360c5c3288f7e842b166c06681310c7a18542d984f3284e39648cd832b1bde11941a185110c360cc410a8e271ae90d0e27985b30c2a509c0988e5923360cac6f7860708ca03342cd85391a0212cc30d83319dce18fc3ee8781230211eca85432b89e6531c7a0853a819b11b4066856b02610c5e18b832b062e11b4098859b0ad6186c44a92c30966046c83e43179d861f9a182cc7f06fe0bfa181c12108290b962cd928725c254e2166d0190ad64342156d41d1649044633e81110c210aae041800310990a9600181de851b4ab465542898ad62d341e742778bae14fa129c28d04a50996a05821b1dde09a2123cb63181a2ad411dc547154908de2a3847f0af108c63118eae84533c5c5b94213840a32b462942058c4618a462b41f58a9a15b20f8c21f283236ba0efc9f113fa043c2a041dd839e05ec1998fb302ed075655a89e501222f9c2d981c90929073e4cf810f1a5507361b894868393006c0178e5909b506ee1bb8a7b07da29920d7c6030662198a0d3c65b0c060d0a0cfcbdb18d6072c50e418d82e213dc4d388bb0c06160c39e92f5070905f61a7826f132e08e400340e98c4a140c23384b50c9e51dc9a68c8b0fde2dcc8b781ab01d21e4421982891a7a12ba0b1c19f04ca37aa0aec347046e0dbc1a0413583964dac322835511b21f92093c2070001043e4fe83ed13c904160908a008203443400d803f01cb474c0ad40d99b96088c83c40a7aa2a372a049c09301ca307a049c0d9014e184c0498ab90b3e3084080878b1a122da2081c4d922e10406053859f1842309c07fc64f1ef903660728c1f01b22c4a072c5a1014d038655582c922c61f4c5f4835b0b76170409381a705560752053cc230ca23094908861f182500de2a385bb006d024e0538c1f1c86029c0498ba901c22c4c0cc859f16d230848fd88bf22fd03860538c1f01b34b2461140a78b42029c613928b1849029e61180a7184a0364164925d183e166c610861d17ba391a06cc0a7184619440498ba916d20d1c1b9872f1842151c06c8b4916250366612809317520dcc3978c210c3a29ac9cf8d6d05de058c3918c130f6e128c2be40a79846024c5d482450c5e168460f92c916260c5c54e8d0f16d1024e053809321922c4a053c6511845024e611809316d21944053859f0b42308460f85472239029e6128fbf184e48441c1872f0c3a3082049c20514d501de7a9912680db167c4274061a786013e3d7872705b617cc88f404595022f146338ad1040a2e0201bc22d059a08a2012c61d124500463538fa4801b114c11840078672237a000cf9300223b24000800d035a001c81980e501d21494729902d266605e40e786e70d8600948178045009d0096003903301ca394c8168001266601240508351004a40c41e0803707ba13f42344045800e40cc81780451c0610040364045804a40c41dc91ed23be001c81980e900223b2403080451486369a003c00720590116022800c80db052c81a40078022001c8cc8156800f001c8cc8da700da3d940708055014e0094818800d086e06b404083f7205e024c1f680771606))) (q (ReplayFast.packedGroup 6 0x107e6468c4c8333040421a8037191a4c9c8368d68820304042d081f322ee323401b84350332433c0478fff097631120cccb2d18b2057e16388e6820316841ec834d02020d349d4848d02bd03966288b41186a302c23384b7258d00de0cc8037191a44440728429075d03960cc80e5191a00dc32785a1223e30a2072c4350332039401b8c8d024210a44f08c0f04510ebe50b8121186908a61148a0281cb00dc08d8c8d075e039460b43af991a00dc090842913f1066608d80e482034c6c1da40378236039420f8199191a44448bb8037088229d201bc037075e00dc08d91770202057a01bc199083e45dc64684370002081c1a3834d148e288c01b8a70875b1b1c67083ac883f048420f81992222111421489a0888b32348bb8441840e000421bc6c719c20eca20fc41f086b13cc0eb441f8242107c0d28435098210a44fa4435833232348bb84350852265221ac207000210c64a48ffe885345dc214441f8332119c327841f0b4222a4047441f8242066423391770b4231a420f8429869e481c6ef8101876a03cc080441f8c9e22a4500419982360664072c5a10c9a181c24988ff0922198407241998b4245dc0cc8b151602323458b8b110236184c1ec86b90126142c4d8841f27ae057c0a18df0833316848bb83d90332013c59041998b42323488891770332013c59a4199824210a44d781990a16150c2ac8b04885312dc851441f8236056a20cc121136d03968bb80e5075d105620f8415083201dc9458c55289a312a20fc08b0829106620c84b30c3e19a42f9929b2415106620a84190972107c3344419883210a4a2688ec8853106435d8c46883f022c618441980ee105620a8ae30ca209e220ace2102362242206d1fd03bd0fe664280d50cf60a3c2f243f59d7a35741118eba87e3366c585816287df116c4da43e9936626c456f89b887b753d43c2404f809e157a1e7c5b503e50f2e25d8c8a87730b1c8ee881e876f510420e43858f4e1c7a1bfc121098252fc6c64073835601ca1b1c9491d210abe30282ae86b3112c20d43438c2e38920bdc03902f5081630e82048657021c3ed43178c6a32ea172c64f0d290b360aa840c855f17fc40642ad817a1cb2155c0b9055d0a0627d89fb1d4d075e26888b30a7e14e455391051a82006c72441638556058c26793050559058e0b18a5f034a01c452d84671a2a50720b1c2ad02c6299c0eb80b282c70ab415588b3114e25f42688a3709fe0a040b1834f2a2e29320b1c8a709f6058ca544281946e0a0452282ab02c24f5c3e68d410e760c6c4038de314990a0615682ab06960b3427d94a90502229a166c2cd14ce297c0d282e5062e19b43ff9181146e0ab44f1881e862f0b34156834b05560d5452e920714990b961668a67034a38e431282ad01760d548b742cd855a02cc0eb80b3055a54ac0d042ad85ca0ab40d28e3905560c5c51b863314be0b34526899100e220142599178862f06944c882e514be0ab453382cd149a38e42b942e5932201c41728fb114b50b9615682cd149a0aac4598a5d146e134453384f905ca207c38e853921e650d2172c2ab09a24a6a166c1a513220b9452d8121059a12cc038934c85cb0b3415584770af50b3615584a514c61684047854300e24472156c0b30b420aae53282a580e209e213fcbfd18222d8c4f28ba303960bca0cccb0f011e168458680711f7d023e038911b1996023c0cc8b9c811f09fc603808f17c224741528bf701d20692152c27f160e301c03887c50fba480c4598c0484ff301c1ae82a5156201c487f8a60811f301c1558b9d055a2c1c1ae8627011e277c3fc8c05059a09fc5fb42cd89f2132c48d408f811e2d7c4c28cbe855b1fe44178c04855701c432a8727199606660478b5f180e01c40cc8fbf18090a961528b9d0ff2164c60242a5854a0aac2f58c048557023c5af85b505560fa44ef42ab811e2d7c1a48613054a2c1c2da82ab1ad62fda155c27f180d0a960478b5f059e0d2460382a51802188c60185bb0a8e0aac1aa833d045625a2155cc0700e24652152c59f0ff23012145c71d23f50a060b8816284ff156c2b9426ba6822cc2133ce4703bd099610381390d8e0002129c38b0ead08a6090809283bf094c5c0822903be2dfc30e863f0fba460416d85f304a62e041148edc83bf166c0ef42538b42077a114c1df045216845c0422996ba12fc5ba41df83be2e045ae8b7d0452157c3d68787105e2dd489e809284532df45748213a1164e7a0efc6bb16f907765bc8bbb1c62315a0eacfcd13f905ee01d8d4e811713cc045410f8b92321428d8c96819b116c2148f5d2785031644591a104d5022e28885390a22509426885a300ef18542d98d6b0502168403b936f0a2221e43da852f08be11842eb808912aa19fc9eb832f037a3244a23945680ef1684066859b01160a0408780c500ee3e1c0b9d4d91f6101de2d0859b019a022c10281730502043c181820529b230ec60d8077186d05ce2d080cd29b2166c0458c0d1e2e151c7a98578818b03342d0859b0116081406280cd0b42166c1408759138a13fc11440c58c2a16cc6b580cd050216842cd808b021e536406283ed10ba05cc5648c530b76151c5528b79138a13fc1094173848a0d3488985ab1775031627982810c2a05cc06685a1018a16cc140859b0116043c27983cb15962b8404887590b42) (q (ReplayFast.packedGroup 6 0x64e03e808103260c647bb4193810201fc0c9922d27164164153885a8327020418c9096815b0024077807d010201ec1c780ad053223bc450835d1ef639ec0c88193010201fc9d788db1dfe238a14cc0ef001202b41c7807d010201ec14c88c706ae0c9c7bd8e7b0e6e06440c987bf275e25cc9a88982853303bc056807d00fe05be8979396815b01f4464890f11f622943e6873b100e1d9c47c400980fa002427f816f015a0a6446488a50f9a488c3ad429988fa002427f816f015a0a64077849f06810a6603e807f068621ea0e2c49f119102b623e80ad001218cc30984e1110105be23e80ad1b6e03bc004844b121e227447781c502de0d5417a920c82df01f403f816f06510716477889d121e01f44638357064e05be3998745073a21d2056c0ef047e01f403f80ad1de22322056c0ef0012139403e807f015a05bc1c788a106ba3daa0b7c07d00fe12ba056c4ff00fa01fca92835b0c46189c3128f6b071e07141c982991ed23d8c17c80ad1ded0026077823f00fe05bc00480ef093e232417b838f11420d7483242f786324182004c00904b7167c211400981de002417b823f00fa01fc281862311aa3c0447c423f80fa01fc77888ee801305bc00480ef0ade4ee4248807b00fe24ec2ba8e51047e486c731423f872212520b7c00901de11f4309807b1b6e43ec9c5823f019e05bc27388810c6618c40a093b90846096c1b7847f092a39542ba8e78892b199c48788ef06ae231a23fce7d1d1e387c253820e84b713dc12d8191255d002623e8009047e09040698d5e801301f403f8f7100fe01f4077847d00f6002447d896703be223c9df9396801301f403f856508fa00247b785251e990bde03e808100fe23ec4b381df12ba4e5ca1685ac81df11f4309862f08fe510424a849b1e3e55240fd80ef06d61072077c38b00f20354171807d00fe15947b480ed01de0be417b87d88937125423f847d0c5e184c03e807f09361294257c3191ed112961b594c6893718bc0fd44958c5e11f40fd847f0922139478f9549037a0e441c6447f88fa18bc03e808100fe11fc0fd8f6c88ff11f423f84918c2606440c98d530cc511fe317808100f601fc0fd8e68872301ec03f83191cc10dc63df83e282fb13ec9d6817c86df397c74b85751d1905f600b84d102fa354ca54417d80f601fc1a588b3130a25f427f836f093e233c46688d5096e05f42ce950311b50dbe03e807f10fe222443d88770c5a5494045889c868721dc31395248683232445088ef292e216a0bec34b119a235403e807b08460e441f68e8b03223e0200bc01702fa080e268803682fb005c1a08d5312fe005c9a887c1040622640be83431279065e03d807f049905f60be884b00fa01ec9ad417d92fe11fc0cb801709f60d3c248896f26a21f0c39d935711d20dc41b781ff0b6a0af4301817d17ca02647f486eb0bc9124603b801688ff22644bf801704060d0603b896e840701ec03f8d36832f207424f88e9001e0a8403d807f1132044c061c2c50e79005e03e807b002e030c3098037032e133c4a389170126354c18688392696456c89e4197832e184c1018d530bea0c341a088511066303c414434189ee13d44164203868e354c754820312860c6c67b892e840700dc259807d00f612420cbc08100fe127c4718eff0b42236a0aec59d0845030e101884b09ee25fc06188e926ae1cdc3df9351032e25ba061c203109613dc1a7801700fa02040d0817102ba282440b8aed0c0633a4763844b0185080e00b89890c9e080c44c87ef0ee60d02101c0171312193c09c80ab127904e603e807b0825005e03e807b08fe04e400b88e926ae1cdc39c87710dbe080c425934b1aa624f41a0861709ea44ac44c43418102335a101c01711d24d5c39b87bf0406097e4b7935112fd080e1a786150929005e1a383730d06253c101884b02e222ec9c1825f068219ec2ed8016840701f403d8d531d5224f40909409269504e624d84a50406127c317918d00fa01ec46781212696456c09c44a5893e080c410449fa25e4d5a24dc613069e12566a9948482730c6c9b088cd119e04e446a447f92c611fc41c80370966463c03e807b012612460908f3f269511fe23e807d00fe068477881de88fb13dc9d643c187824d6223bc9e5161a2e8c608857317f911ae91f827280230e3c0084469863a32aa22ec65d0596197453b923c888f00cc5d08eec888b469c0fb444194ae267c0e58a80886f41c484a839b1f51091e1238376886b2dbc0d04429892e010c65b441f83b228121e7c64f21910f36309862f07990eb62b483ce806f0c6c01b426584e601043764221875a049a01bc5a1006e32348889177086a013c0478221083e0994214441f951629e420f8a7e885316840f985a1009e10d401b8c8d222245dc222808f16422cec59583ed0a0612ec80a92d32039107e41f8a8684432c8459d8b2b107e2cda0ccd0dd21c215d48274139896e4862080c3fb07fa00c411040378b4200dc646911122ee040412281f302722d041638cf922c104e6327896121922cd2080c435191a44448bb810116462d0459a8b2d15362cf49fa87a521e637843364101886a00dc6468199103e1c8c3d593f518c2066401b881f0e461eac9fa8c8d222231e40cc803729ba1ffc40f87250f0e1c8c3d593f5083e4f040808c8d0cda0d5409c93271579) (ReplayFast.packedGroup 6 0x79e0de81bf1e3d07163258b0a832f4ab413241938bae16a20bec4632a76484a0bac28d161505be325800082bb17bc56341398592231209ac207213e089a093c2911fcd04663058e4a821f11ac4e740ef8c6e18d410e80ef005a0462077c6370c6a33841d840b58c6e22b41d88795015b146428d82b8810318dc30393d71f9d01fe14b802d043a090414f407d964e049c53d407b8b9e173406a4079821e19ea00bc70119f5002603e8009002e01ec03c898324061f7436c896b00ee25749a28215108901ee004807b0f7a1f7c029407b801201e403d84230ca2166c7df897280f7020403f80ee80f3002400b839905fe020403f80ad0fba1ccc3dd8079084601ec1c180b501df151c2d7407b80f2108c05687dd0f761ccc004801707320bfc03d80b51af203ba03dc07b00f2108c05687dd0f76002400b839905fe18dc03b94510b72105460c80ef108a04d44ae40ef810201fc09c407b80f2108c05687dd0f761ccc004801707320bfc040807f12d605742a383831af216c203cc0ad0fba1ccc004801707320bfc39783830b36057200bc00900f203bc03e816f001201e490180ef002e01ec4b940ef80f203bc004416f917218840b7407b8b4e01ea0b7c641001103be2cd807b8d1e108a03cc0170fba03bc386807b00fe01e4055816f049a224a0b7c7bb0e1a01ec03f9351049a225a03cc7330db201e403ec6bb001101e6004807900fa020403d807f02ba24cc9a5883d09ee05c46a9942719621bbc3018ce919ce112c39e8dad060a095c108415da6ae236a077c0ef02ba05bc15e948902fa002409885b302ea4a8c92981878b36556a0bac6150b66509c0c281751715061626b841a82eb16cc15e834704de002409886150c7a01e419d81751bda12820bec937001105be0b78009095211340be81312266375ca43417d8b66020403d807f1cd2166c565416f895218542d9942706e61bcc0048131232e004c5a984d91a310576004813102270db49e583471bae5322077c6150fba1b6403e807b022616cc0ae834d061a3aa4077415d90f61c340cb41398a8e16c2089c7dd0e664d5a077c8cf2696208205ad35711c502b60048053882a191200bc009002e23ec03b86bb11f9005e00480170fba014c25e88f880a719140044017a8d22412004c0b5002e002402980ef00fa01ec0ae80178dba1c4400b80ad016a065c43f40b581de02b405a8113111e4d1436d878300a604e443b882f110643ac4444139815a02d40778113111e4d14a8686da822702d4056805300ee224c45988770b3e157421140b581de01ec03f8113016a04e40e5886902de4ef436e416f90ae03bc03e807b02de4d2c431416f80a6134427c853909fe4eec045811b041621d209cc0ef00fa01ec0c286db22a202d4089939f10ad02d6153811301de01f403d807f04921c3c38991510dbe4d149a580b505c222dc38a88aa82571c443a49228822702b408981f300a6020403d83191ff639143688ff68227168402940b5858e01ec03f82a702250026004801700fa01ec412934b11e902b624f801700fa01ec0778139015a23241a4812b11ea4d2c09087e8815b03bc05a8d5300a602b409c849f0c2601f4040934503961b6c37086df22a21e8c3a5881f0a920e7c08d83551e3e13fc29584b3273a233c40a84d909ae3d5a05ac053015a022c09c80ef00fa01ec05a87250dbe4d2c049815d93aa061a05ac08b103e15244ea8092815b04e407780ad00a6005c487815d016a259a0aed3450db6454440f85490236109c4a14139815a04e424f88ef0692005c48780ef016a259c9a2812b0db6250c3c181212782254a05ac49f015a23bc1a480531aa602d209cc49f00a6184c045813903be342445b413980a6127c3098d53027213d440a882f114104e6077849f002e04e446488cf268a048436d87832782235209cc0ef1aa6014c30980170692205408188a511564d1409086db0f064f04458410382063542095cd531d5103be00480530b3e020403f8423242e211205ac4f3255d02b600b807d00fe02b405a88e302de241205ac12b015a020403f9357016a3bfc46d40b5815a04ac9ab8017119203bc3278077016a077a095c053010201fc39b87bf222a096a077c0530012020403f884501de1cdc3df9351222a057441e40ef8012005c03e807f10424e5c41240ad815a0d243278053001203bc42293a909e602d44ae40ef8692193c0778053001201f403d93a909e613d441c8413012503be004864f00a6020405a88330a06359412d40b5a7024d12056c3490c9e002400b807d00f620942da8ea9082623d2029c0091096005c484805312c64d14370897f0ca21952029c08b1312193c004884b00fe014c8e8889880a7014c49e861709e601f403f89a71de223a2029c08b1312193c0048139109500260048053015a1c2c3dc807704bd02b600480b51132005c484807b1d4221ba029c009015a230c24f88e901760d5460c898901de2264a48811b0256014c27f890281df0024122849f034223a2056c009015a226405ac00902f21dfc040807f12fe3bfc82b896e815b005c0048909016a23a41ab955710dd002600b817d08fa06840e280ad001203bc0c9831900fa020403f8f7720ba4e2c84b835b047d064e0568633001203bc23e808100fe21ec0c98355063241746db8fab06160e6c0f390c520e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff43118b728413140c5d34201a89a2eba0fac077175607d45d881c7175a4f0c3d78727273e22cc57941f59756071c1048bac838f166c5d586bb0b3e2ec20e0c0930b422eac5cb86b9174d06c616389fd106a360a0c8c31d053105ae1bb826b040e3f145934137835609ec03986e9016d03ee1038629058e4e7c391871d0f6e1ca428440ef98ce2b442f481de808b168409b838900ee18dc03e85b30c2a2f742cd81b10322071c0fa81c1018201142b1940b2336184415d816b01f6176433c84e101dd05ae0608f4101dd03ee31b80450b3615ac2d981c702d6385407d85e4808b01dc1c4807d17ba166c0c881c703ea331431b81b1032201dc1c4807d17ba166c0e381f50b660704060804483eb00a491a821b0576470419541c79bb616cc0d881c1018218dc66281f4832318dc30a860f0c1a0644044892502da17242ec80b9193a01120c8c6370c1a06c42d981c7038203040c882b903eb431c07741918c6e01dc2cd8e1503ea15ac10081630c2a183c03e8bdd02d60e240e88ab705e2514407dc0fb0321080631b8fdd0f960bc433d41f58b6606c403b807d17ba183c30686150b3618dc1c481d1038e07040608131008a02941608da2838f01f400c802b246a136a0e0c3890c6e03543598c7320c506c61c581998a363bea0b6d1d926323ad20b5c6370c2a086422690f7070651442e480ee826f01dc03e84d281df166c03e85b300ee168470a84d317ba03bc23183f90a3619f41c581c105fe0c747998377216605aa077c07d00ee1684269859b1c2a185405f80450ac615aca0580ef01f6029409b81910cf605b470441918b723f74123416d9a0a2f742698e1519ca046c1f18465219a2f74a0f8f86826f01f403b85a117ba134c70a85b303420e7409b8383163d04de33d867d0bb23f7427f8d1117462ff440289e481f701f403b85a117ba1f9a077ce65252e2f7426990d2808b02f405f807d00ee16845ee84d30b3638549708131043608f41bb80a5008a39946e48e4d15922b745608651127101165ee84d31b463ffc2f185d9063a329433d819918720be402281590236116c5f3934d034902960b18a7314f655340dd854080ff0f540fa407d80fe2b6c2d9859b00260ea4874807d076638fc043c93f060d01f600990e90b66166c1d485a1014a01fc1eb83d51d5604c4043807d01de54cc4af40ef8b3616cc1d483d707aa3aac09880870ac201dc07d8089220a16e407782471742217a077c37701de04dc0b68bc5044e31020b6c16d29fa2eea0b6c3ed0976405209bca7b150206ecaa684bb21b903ee098837701f607f4a0c813701de39340b681b081df2b2456880ef15b905b67268d970fe210141538fec826f01c40b18ba3156a0a9c09b822481f704c407d807102c62e8c6cd831d02da0fca07dc0fb159229ec5dd82a70aa503ee1f68d2b151e2a04077d0e70ca2370a043c3771d5600a40438027010602e449488711136254414f931907da11646cb407d89124ebc03f86150ac2120c308848b0b42166c755813107aa0f5c00990e90b660ea44ff8ba10fd60d4c18e859b00ee13bc384819127ae13fca3f807d053a0222052c07f002616cc2ec90e9238241dc33d828f09ea11b475484ef065e0d4ca23838d1aaa27fc4ba407f8b6618d400983a90c6e0bfc317860700ee43a427a84ef0e124f5c27f86751a9601f618e837700fa0004135807f03760fb41038b0c80ff348479788d3161a096c3b6401388da108c20985610b3616847558131233a16cc66483d7014a0f5403b861509ea3aa44189427084e004c384807f0ce20222009c5b329f20e9c009407f927e331427a83770ed61c246fe802d01f619c428c80ad0cea03bc120807f01aa073c06b8d8b07ea34ac0d981811a92364c720837704d637fc7438201038e0972213c3d5106213d442f8583022a48e414b44238b6633242098615091a509c1ea84871f1d104e2d98cc90c2a13d423680cb284e348c40c8abe87c7012c5ec43b388de4a5213cc84704f10ec6263809282bb13040ae8910874309e42f385f323cd0e7630a84de802b4bc48564009801200521c9c0091a7903a600480e8837300240dc4021801200821c8c0090a010dbe004932086af0024344434380123ee21a0c0090d6102de00480b68677002490043298012473a037c4530cee01ba193d0a10ad63ff2182c0b926310bde2ba9070853f439410d423980ee31042da8349048a1c844fe825f18ae02ac32786550e9a2eec11c91f7164d08e61678bbb0c9e0d244a883e30caa1fb43df83a121e608e46298471208e4a241bb42918ca20d243ea87cf0fda1efc8a890f3053e0b3c17a8c57208e0a4217ac34902064eba14fd39f164d0a6603e83768523166c1bb425f959216dc30a825f16f2444c4d38c530ca23aa40818c1b210e2c9a12fcac9059201dc12f8bbb0156306c5ee8df884bf194c03b8c4123d20d541ab8b27022f166c1bb94510b72314c08b8c4924ba30fc3c582c504562d545bc41178ade01dc08b416b8ade1b1c03e41179882069422d8c530ca216d408b8f0b01563aa44fe8bbb069205ac73641179882069422d8bdd04be2eec14889fd0536045a148d52b0b45097e736911f13fa54ac624425b96622c9c25d8b0c84af506c756424d8a9e237a124cbc700dd08fe2678036844f0a9c108c3ed1fd9082e01b864b0765) (ReplayFast.packedGroup 6 0x18545508ab3022e0f4c04384d3027a05642f192531d1243042ca82431d2a23c20acd2b923b21b2209ec311034a19a413f411787f64b4c1fe802f20bd0226008856b0ac607b40f7859b00ee16dc30a8349011246dc1678ab302ca045c17d89e916aa0f4c1288e291b3e179208bc07700220d2404482cf236e07bc0f681650b6e166c5508117042a16842b5813d218205620b2c3590bda106a0acc13d0b2a3aa42788f192a7904f695c92a31955045e94b910f2a824762044c011001a166c2b581ed042a0d2415885a105fe166c18e800100ee01747d34083840e0b1c52b93ef149101760ac844080a3514412985e4802354ac008859b0b4204c41bb80770c2a014402e86370712514417a8e150b72176468281170c52020c5408bfd03be319c1f682c90a8e08dc934822b08ca09a40e892ad1a55020e2cd85a102620ddc008805100ba045c31482f51a0a3bec27f94510b7200340418ba313ca2d8c60681cb0592151ca348eb121fa1ecc24c857881071684098801100a2017408b845b00a2004402e94510bb222bc2eb86370b3638542d0813106ee01dc1f684bb21ba42a426989ff02aa2f8a02ec5a10262003403b805d143a31ac5ed8c1118ae12ec6c6879b28d231f202ec0770b4204c42cd837700ba31045fe8c6728d21ecc597405d80ee00342d081310b360ddc0418165010a04f422d81cb00ba0e7c0448bdc82cb1684098859b030a059478b82e4830b04c42d0800d17760d6c5bc829118a505962d0859b02620ddc25d850322be1e743b090e6810704c44f289fd107e2862028c00d0b4204c403b8355010602140288a1d140e27f422d811189760832028c077001a168409883550106021409e8051033e072c0b281110ffd059603b85a106aa166c1bb93fd0e2e16ec5de413d978a2f6c3f88bbb08b60832028c077001a1684098835501060214028839f0e8a0224088d46918cd02263a5879f001a02246c6823926d20772044c74b0f3e12eca97408597462ff44f28c11034a072c8f2408380a20d5400685a10262004403b863707060224682811101061dfc5d191e917f9020e0448011070618dc2db805100fe044455f859b0b4204c41bb82450efe097c1f68661011216dc028807f07f6004409e8165010a020a0b2c3d713fe32da041c0831b0d04f60448561002218dc02882d110bd04461eb85b70c2a4ebc22e82cb090a504a044c5b700a201fc2a7808680a300442cd85a102620ddc00680770b6e4b840528bdd09a622340288637070638540448eb5049a182c2a6813d255a044437c826905d219e4330877f057e053ca63910d082e006c14b413d9b46178c3648ba317fa27940e58fba8113004402883830c6e4b8403b85a109a620ec429905519c90146008835500ee04c42d0859b014a2f7426992e1111a014441d85610b6e0594088808919c901462d0859b02620ddc1028011001a01dc2db8eb500a207e49568da31ffe0a842f18185027a3c5a0b2c7072ab64cca008c5a1001a0c74008415986ee09ac1038aff039626f2008c5b700ee166c6a580110b4204c41bb800d02b24c6c98c8e1123320d2477c85e51b3e3824000820714ae06ec21b4159802204c42d0859b00ee0004135815902ca0d4439080a482cb01dc09885a10b360044000826b02b20034220919d03763ea20acc00106ee081c0b28b0d08b63ff20a2c50314f500462cd854f043a3ad42a685a1001a0c7400892ad00ee04c4a958159028a00041bb85b70bca098c6f28ea9030e081c3d88ed8830f267c69f8ed882b34ab42f18d9b08823e9a0a2c5d90c860fc2008d52b0b6e01dc2a7811102b2178c75a854d0c0a166c10e81310b420034234831d1b121074000923d0b060042028c5b700ee153c08881590bc60a8475a859b110a085419b85a1001a061c0288355028a0612028c6050c1a01420acc15904d1051675a854d0c0a183410a83370b42166c03b85e3028a362420e8df700a30144185414583f20cdc78b860b195604f40a7815509262f74869413d8d92054c269886b1d510146302860d0c16185467181eb1496051409e81f90d9224a40284187842a0cdc2d0859b040a0dda0c2d4d9030a2f6c0cf9134830b3abc3358bd728d21ffa0acc273069217947448242822317641d5401186ee0d2477c8011040e110204fcdfb1c66007404f846a802b4ab437a400daa5616dc30a834d0cc6044415e800d1d2a0c4c1208186801b52dc18a881d02b216dca9580ab00ee16840c2859b0dea0034956860b08ea15b48e98014830b056441181ef03da2a842cd800d822220748fc85b7057a0034278914713dd0566088834d0c2a01dc87690c1057a16dc4d680ab0b42134c2cd952b0cc6207414a823d06ea061419c863b09e2182ca258089073a0562088c20102221684117411186e60dec30a81ff015654ac088823d04830af441b819a82231854a9580ab06f6208c0ff859b057a01dc2db85e50b4219cc00684d3047a066c74a81ef03da158c9568aa1073a04440ac423d91be470c97042278d5a01f210cc31919f2447a104cc4d0412513462242098b4207d2100c5d5008907d61d08376838f4e7c9e6922881cb0ebc07241c184022eac2d081c105fe2ec20e0c201175608240fa81c7175a01140e08209176208045d580530fba460417a91fb169508265d981f5012608240e38bad1766)) (q (ReplayFast.packedGroup 6 0x261a0d6c0210fd5069e01087048217008408541a5804220520d1c02125f9064e0109426831700848c841878042504a0c2c0212579060e01083c682cb0084895414580424462092c0210cc503760108610816b00841a68bf0815f2c2c00b409d840e02ba01ac9a70043064c01080b5029e051400b8165096602748828149255a00d467a8cb5030e33646638ceb01ba147c0c58181024902d605a809d0cae179205ac0b5028b3ed401040b580424ab40108193029e055400b80b50cb2196c30986170346331c6758cb51a0e060479c8c80816b02d400b814502cb064c01081551f6a341a0a2c4bf190102d60c980210cb2185c00b8155029e335413b80b4804300840b2844f259e05120b2c185002e185430b83d9034a008430981830a66134a010c6150c2e061400b802102ca0f640d2cd31080a34a20b2c165088619643009129079213a20c3cf4f1a0d008630a861707b205940c98187030a184c30b84d30042117c0a2c615028a33ea010ccf1035a027468b80551a52175c21d8d3500421b0c0a68cdf094e054c6ac8cce8327185430b83d91a39062e25b8c80830f185430b83d91a65061630a861707b2326a0b2c165013a195c2f286590c26185c6cf81852562328a0c2c0170cb2184c30b92b11a71060e6948d2d0806326a0b7c5890b4505ae201801682cb196425985371e9d058e203801682b3106458a4145917a44a2059d0c9147d027630a8617031607cc1ec8cfa811f10fc7ea40859e5a4414781407182a24ab443e40638ade088200bc0850b420a940318071011e33040d08171013a0f645568017034d027630b8aac811f01c427b8063156a026c9d7859b00fa0d2c1bb8c0d00d62d8c2a3813880e3023c58680712191023e4f2808f174633040318ab500e235c49e5408f80c62ad4042804502c6304428389e4810b22d404740639982303400880b3010a30445d1809d02e213dc57684ff00e21f143ff8de3161a0b3c031409d981a004404280b3069216d403889e50f9e1e0c7d08be7085a271427f8063059e11da042c08f0b6a021405586ef17ce27949fa81210f5a1ebc3c38ee8810b0d3403186030b6a003415e8d6b016607344d6406382b20d2427f806317fa0274042833f0e7a05844f28ba3039601c40c18931100a4da45f3409d802202ca042c355028a027404241598b6a0d2476381a51252003415e80ab016626b45f383d909e6143c6b584671a3a056463f836d08c22c3429f8e81108627920acc349067a0ab43a34063834a16d41a4842d17ce119c03b80b31822189427f80711ad6180ca0e916f0606018c1914145834a13542da86010cc6269c1a8834d04fd04c6045806d812602cc79e8c1502622c5453683a1185a01ac036859f1852385410383ed027b05bc825413181260e84616859f063201ac70a8c2919e630541f68d211e7a116c8c290a909fe064a070c5a1182902d626283b0814b16d41a890f10d6502661a8818c80d7022c02ec05d0c6e01ac17f40819686314c6c192d680bb0174317863506ee18dc58d8a73040e186461b8547273e1c8c7c38e0e80bb0384317863506ee02d431b86190102004402e80a501322de45648c5305de17a4779823b05460aa4093c5bd295502661638d0508ce02645c89081273d0266233820701322ad456e83ed0a8e0c843d9857c8133119c10382c723f60d944bc87230e3a1bf43949555044a45742a382a106aa28640078bd680bb2c9c5778b430a8e0174145408181c200440d080e1002218140e480e10b6618144e6862f0022134c2268081024e0dcc04c41278c5e18dc46040e18c5e02d40708c2d024e18bc31b8b39058e31244bc88bb141d049e3178117832a2e22070c0e10c5e18d42ae837681c318bc31a83770a8602d431b8b1b0a0a2c9a05ac62f17b902b63078b7b20a2554a04cc347016902360938e4481131a441394079a55a443c74a406b80f20384035808d01560224338842b066d022620a80791a261aec702808913b64d3a046c0e109fe022403c808b022e175435d8e05087e099c31f87e5103a1e7c33b852880d7038428d8519011201e42bb806b011a203c056408d84ae0ad2035c0e1082a01e42bb86bb1c0a18fc3ee918109ee0d3c28c84ff0112022c00783b5011a32440358b510132046c0a7840d10ca03e208bc07900d5038603c8fe30d765094700807901121aec2e3408980f20a6c03540798c2a022418680e1068e0dcc7a59427016a19f426c85db00f1038620a8013096200342cd8045072d02262b48130802713d483f8012810701dc2d98399063a020c04d82272a9e54ac1d484d3037642aa041c163147e01dc540899f01062a4c043837f14e5021e008807c810705142b9405d8c522d6202cc1b7068100960aa891e8023003403b85b70b361684008802500b20d2417a8949063a0bfc000952b1d52017426980a502d63eba02cc3a12a5601dc00685a11a0a06540ef8b6316ae271c5bc845b097639b2012c5a1001a00442cd8077048a0854044808712920c7417f800106ee016402e8083004a2d1c57f8aef01c228fa043c089001a16842cd8117010e104409e83770622446c8fd8b91172a0dc46be413d86223dfa08bc27906ee23ac4c589812972242a043c087042a0044044859b0c1e0b4c08b8288810f022410a85a1001a00442b5856303da07bc2cd80770b6e) (q (ReplayFast.packedGroup 6 0x31f46da8c5281030e840408c6700ee0e844ab8a19011e2b7404883a104262d0c9c99502810f0e84547408187422b7428f81a1143202049e5822b0742004ca6c91d081030e845a183a1002653648644013874206a40438bd700260e840d9818d0312319c0408c3683670e840d4808704022f5a0c4c0770351021e1d0818d1432022c63381cb010e06241c1872f06ee040c56e8045011e155454741b18122033400b41038692040c01a4189874206c41d0818d14322d0c0d98c370a921c9436f81cb03d2062456e41e98742013c008808e83670e845a18087274a01f41d082c7011e228c9cf85ef11a1021e1d081a9010e01dc633408787422e440c68087186e360c1b38c52810f021c0d441b18116319a0d4c3a1009e023a0c6c3a1031a04de5c891fb0e4e341432a402597360092073c0e7026d043e956910f021d04f64fb8121182904e63a88c4a825b33740cc80d482470d440d9411d8c5e0fb425d8e15027903ae2d08c58816f02dc03e806b0b360ddc6928d830242151c09c8b70816f01f42cd8377008a1ec40d889f0814b12dc00b408f811e02941168bcc814b283c0758a0f016e2b5408e890d08aa029463a864f1eb502de08e808f179a243427c80b717120b240528c7512e20d3437b8315059a2ce449a811b05ba206c38e411d9892029462e816118e902de05280b6822f0d74733408f811e029608b80a5179a022c62e811d141e31c4a34879b024619449ce811b1b29048e2598d8d002d032625d8cb30d09029605280c917123c840968123141d04b6052812c82470b2456a82db0e461c4471b40c9814a2b541cc866506e60324397825b16720ddca448a0f024633840488a8903e63bf2052c2bd291231c42ea8b3903da2e241648c490ca2005c0d480a5033608ac7928853042e1dbc0f4846509e6088462e83770976151c3e394710e6a13fc9a38324835313d403540a5814a173c2d140a58baa0af42da834d12e2470c13780a50b06022c0558239046e134c3fa82b2814b0af4052837d001d02de05b8c5d18ea31240b0cdb5002d02de0478bcd068e31d43278971023a02dc37b831520362ce208ec117141e03ae1818c2c811f058463a81fd011d02de08b8224811f0c7c1cc8117141e25b462e8fcb03520d841af8c490a06189432787c519a614b45b986550e8a12cc04784330e4e0e8c9ce811d01d6046c05b91b1126106a608b83991f9631741cf874321e62a7a0b0c39918ea045c5c48f671892058462e8fcb05e505863128117141e130c403916709fe07bc7f78161035107be08b8a0f0592193c2368db1185906a60f7858710c230b20a2c14503ed045e0d4811718ea0636045834b031a06820d4c1a9045a07f45e641a9989208b45e68c5d04a2094c3368b390ffe460440f811b292206a2116c22d04ba06540d08b8884bb05e40dc424b88b6005a116c399045a2ce49cf87250f0e092a116cbcd0b022f341168763171108b6638831f0732096c332834f045a0b048e282aa845b2b541168b4502c23bc212dcc75179a04b60458c7103422e24117865d04b60d3c56a812d033a0584779425b83423c845c4834f18e22b54047806b03f607cc7798fdf09023f92129cc5d04a2312433687ff0352094405d83810cca05c4a488bc302362d92128c66507320d547b3835d01762ce2125c281185a005c89e8c4883fb2a2427981fd006a2b541538d7b0a0e2ce41258a0e844b283c08d812112ca30b20fecb8907322d3caab8ad5059213cc0f58a0f0986201c624862522ce13fc29c8449096637e461641ef8242161a0dcc77f036716d40f741a9a82a2e220a6c4871b6501a613e82870449015602a8cfd223d015600b855f0f5a1d9422a8055081e12cc3d787270aae256c1ec4055802e157c0dc87af04a2015437f822503fa01a403285e30bae3fcc7f38287087a054c0a683f503663c440d48213072501561118251002e06e403480550aae094c7fb8fd30c96168c2b7858b02a605348088ec11f163c5413e843d035203f41c8833b0726128c2558797058e38342e1425385420944032855707b23b4412985a30c96132c12b8d9a84a709442ab83d90906088c00b855f0f5e1c9c0dc80690bae0b8416d8213058a094c7ed827d087a00040a68f831e1a06a41c942538b0a163c06e4251802e06e4202806900aa01942af87ad0eca094c3b984550aae09442f18da31fe23ffc76892852396407c6539009087a3e449b181ab026e3a7c19441b9802e01942af87ad0eca094c3d7872708aa155c8058ff908123b442f18fed1a5606e42d18319043906e62b784b31da20f647fc801700d2015403282a11a56162c8e59019200e167c39781b9202e491403286e5063a0b8417e918684a7115400b83e51c520fdc20585e30b22094c7f542579d12086a129c2231fa509466ce900b080a403a126d00f201a100480542478d92005a122d0452086100482042438cba4132083c1070a7d014e5dc8053289a2eda029c5a11776014c3ee94691771089e113809a804300841b542418042277211ec0210659050e0108142847700842e9423980423aca11bc0211195074601081d0845f0084186422180420c5a10bc0211fb108160108f5083ff00843d441f9804232620f7c021290907b601081fe83d700841de41dd80421b4a0e6c0211011072601082168377008447b41b78042) (ReplayFast.packedGroup 6 0x3c43fa81c480a301e405e806f0b06040c042882f00220f64044831900f638541c482e300a203d42eb906f1cea028c7a08ff72816470c65e88670002416c07181771db221f40bd86aa814700c445e885304d1014603c80bd00de20bc00883d90632444400b8103071216d403d81c500a2052c09d867711e2107401888bd0755022618c9111105e01ec70a80110cc2239400b8103071216d41ec806f00f2065c0e280f10111021608180110116013c042409f9f52192c7e1408580262e1c62d8a0d105e30ac4938c4680f318dc2c18389025901d60ca81de80df0afc31b858319ba06643ab402980220d244724027847a0ffa010c0b500f2168403d808b002e2e4c01481f30042336c860809e804302d4317802900f62e4c03c85a1004245642eb806f010a009c1598075190902169d88f4680eb07cc00b807504820932037c0b5005200848ac85d700f216840f98037050601ec5c9806f08ea11cc2369463004e0acc01980751909008605a862f005200dc03c85a103e601ec0108b93002e160c045914d1c1205f41fc865d0cbe0214236809f87b20932042c4ef039a191c15992ad221a00fca2d4029816a18bc03c85830052027c8ac914d010a0ae49f6408580f202d42d081f300f6213c325809f22b200a43178021002e01bc04580a3015a382475282df197217844e08085039a13ba042cd9b08ca0212056c08b00f602d401085a107b2192c5c9801702fa05d2051c4cf0169027e05a84cf016a168403d802107b22e4c00b85d70c960a340e24029816a008403c85a1011602f466d81e70a3643041ec84ed09ee192c0518caa804318bc01083b6804f02d42d083d90c5e01ec04580290032009c05c82d903f205f400b910d023102160468a23145a289c2128a2880f301e404585b500de02d4317858302fa3ef474480f11d2a05942eb851680f3027c05a862f00f604340428078813f02d431785a100f61ab423684f519b6073442484eb015a217a042c23d28a501e605a85a107b2005c08685b500de18bc077941b117a32f409383b7013e47640878079034e021405e835109c64c52086c5b5016a43b42f282b70a2d021605a85a1197a22f4a0d83d90116005c03d884f0b6a18bc8ec810f002a01040d380bd06a23824086944b00060a4c6558155010a091417383ef07d1049e00b80b50b6a4b74956811f813e1792077c0b50b420f6400b806f01de4ab408cc1c5048d03be0cd80b504d20adc2ec851680df02d431785a100f6085c0fd876f10a611cc23685b5079a00740ed806f22b23c7c26a84e1255e09641f085d7002e027c65581550499027e0e28fdc80df02d43178217011607ec42982350b26145c03793d51c1216d423983b709da198427b85d9013d03166cd808d144a289c51586b9145102de16482c704bd02d603d808b016a16cc6a580b50022005c045807b00fa03140fa80130a8e0b4c05b82910502077ca08828b01de18ac2fd8f1d1de60aa4151812705dd02de045807b016a004403e80b7018b01ac0fa81b3052a081c70a82dd09a62f7482540b7816a004403e801708b616cc03d81f50116130405b831d064e0ea426985d705d102de05a80110b6608bc05b8f54816b023c03d81f529864e7c8fd825e81573a243af407b8b36167c0d4406984960ab202cc5e508a2091a006c0b504ba0054055800d057a16d41ec805909a605ba02cd0c1069a16d40068823057a168c2eb80590e5e169c03d837303c2173406280f1046e16641dd826e80b320742eb800d0b460d342da82bd00b237eca9d92bf286e01a40e48aa280d3222c8fc84f10c0e11cc08c405986aa02ac006808f00264fd43d787270dfe1eb43c387a50f721ca487983d9069a0af42da80d701e209bc37a846b19a208ac0039331187e4cfc0018439031a0ab415881ed0472207c7878069058e189c3e4811f00b20bb200ac34d001a16d4087801482df17940b78246817703b413240878796005a009c189011e004c166911e810305cc04082a50026080405d829d06ba0a5c14482cd010d02ee14b82890026020415282cd0532098c05d8355010f43fc04342998026020416682a50f8a1d141009335010d0a5e00982cd052e432414e429783d60b8c150801304020a640748296816f0e8405b408f8742023a12ec3a104b906e61d081b881670e8405940ef874203ba0c8c3a10321020e1d0808285eb0e8469f41d587420752179c3a10661073e1d081ce833f0e840cf42f187421ec2172c3a12a990b761d08f8685a70e8468242d187422722166c3a129b10b2e1d08c1a85830e8459342bb87422de215ac3a117890ac61d0899e855b0e8450342ab874226a2152c3a117ad0a861d08c36853b0e845a142998742319a14bc3a118a50a561d08b1a85230e84540428f87422a4a145c3a115a10a261d08adc850f0e84570428187422cc213fc3a117b509f61d08b9484f30e8462b4277874231aa135c3a1168d099e1d08c3a84c70e845c8425f87422bba12dc3a116e1094e1d089d684a30e844e3423987422872116c3a1159108961d08a7a84430e845174201874231f20fec3a114ad07be1d089fc83db0e844de41b3874229ca0c6c3a113e105ce1d08172826f13cc01a4081874204dc0408173943230dc009817281030e8412e8080826f02ac040c3a1010204da0c4c3a100ee319c00b83a10026)))) (q (q (ReplayFast.packedGroup 6 0x3be345829481d747ec05082e081c7406c16040db80e23f0206acafd1b2201d46c740cd9b7e05ac84e40c981d207ba062d04703e902ee1e7826681730bc4002826b0c9e3652024c04904cd02d684782d081674d64247408d85ca0232058c1631b8102b65148a1f259228b2055c0a510210286128812104b502560f48956810307a40d04049824208e2007c2f50561001e03b8203001a07cc0038715011e0f647fb8213062a0bc2003c4fb069e061427d834f02364c8c0ce80ab015a0ed4007814311ae1c54050801d003e01242e58095000e531c4899157010224b480685a502d6402a050c34f023613ec0ce8171069e046c99181eb015602b41da800f0142001418a91a2815b13ec1a7819d037e235c28782b8815713ec29d834f0309026604c84ef022a241a051c9f713862804508830913a1026e27a81af09dd026627a84e8812f3d6c145408d84423d6c15840898a0601ac295401787d6005a041c3e7002d01f622b801680eb100400b4071880a005a033c067002d01b61f6801680d712ec00b40658982005a02ec0db0e6101462d08ed0809f272c1294045878a053201fc5a1044d00f60988c2e806f001410a400980ae0022010c005013500660908d42801711548cc800b0b3e05a42eb9105252e007400c801f007a00842368af4804311548cc800b0042167c0b485d70bc64a5c882801d007a00dc00b8065007e013c028900f002e12dc02281c080a300dc1f68211202a12dc0e082a7026a2a52027c017009e0fb4805404f94de12dc807403f8016167c2d0803f00ba168453c800501fe29f2022cabd054e3faa01fc0050b42002c010859f0bae11540b49297220a007401e8037043a00fc02291991642081c7e94045966a2b4c6378bc90c9e0d7487f403f88aa002c010859f02d2175c94b9105003a00f401b820900ca00fc9e187af0dfe014c8488a96807f019409a403d843a005c03284b30c96052c26784d1007a3224104403d9912001401e8c35162e024c8aa8110807b0f6c89e4021801600142cf85e3220a4a5c9568015003a006401f8243006a4eb40108429233205a4014838f200900a600b820f04e202c45724021a20a006c268864b233200a4038890702ee033c0104029871e20ac849402181ea430465088f0801718cc2cf85e3220a002c94b92ad003a0c641218269110a193401a814b11be4832005c03f0b4207cc31980050b3e175c2f1816911660c6432684b30296002c06782750b2a2fac7fc8ebf1e263e24800843b01fa129c1c8400b863218cc326814b116600f400c801d03e6086c906830f0d6a1d7c16781b7011a002c1df8d5b1d4a34ea005c03f007a06f40058071032a268a002c005008a008404c8028808b0114002847d009e01142d0808b00a220bc0364051808a16840f982190089013e022800508fa011400b808b0b42013c03a815d03e601ec00b8195170a0c645c994ff16ed0116028802100d601140d440799efa023a035c25d0009014600281790372013e16a80048053001404581a10041001603d808b000a00a40288079002e013c03585a1109e020c0f98bc9177e274457c8aa908b602441038fd710e63902035c01700520084028800500f6022c0fa85a3063a01f40358479043e064470a84d317ba5512041c04f002e01e4002802900f6022c2d0884f0112020c56980eb1416072c0e34089936e2cac54c81cb01220a9c095824e8107081c1e88acd023a2b1203cc07901120144002808b010616845298a21131e06c4528408380a207f203cc02900f601e40418005005201e4028831d03e633e40594079811200a4002807b0116168400b8b93012e263450f8a3b00f228e204bc0170aba28a44cc8a7f0396024422d809714f20fb406484bb10e6437204bc4b30c96133c73683d91a3d0226014807b03ea168402eca3d04262a12028c029004200141b986f300a252242ec85df0346136433f405180524d840104029800a01ec022805d0bb200a41bc820b0b4500a6014805d04760014022807b06a6168c8b882cf0706001402283890c6e01ec028864b16ce0d1427181d080bb01ec002804528a20e0c02e81f3105e0c64042c3d91fed01e604880cc80bb07d404782d31ef900a6330865d000a01141c4863700f6022c00b8e1500ba07cc2d1864b1b0207ec01494511a2619e427a858309aa17841ec81d100f202e404285e301560312042c5e501e6071203cc08b05865482014c5d90bae001431b866100ba01ec02285a30c9636040fd8e15002e022c41783d9038a052c014838b0cee01e426e81cc80f307cc3468071011a209c4d2405d80f6001402280518c6e45e42d14029871201ec325813a80230f6418c80011eea029c7d3906f1db2088c4a540058b6a022c002863700ba4b14010400580a2008423c8029006a0d2400885b500f2160c14d80850cf619f42eb85d90a36136406a945d017603e416b8097028204cc0028156810b0144010803500f2160c23c8029069200442da807b070e07a406a87570176005c5c983d9023e160c01483870eae11e406a8035069200442da807b0bae03c433c918304e6135419a88bd040901e602893a5004101be4db8999040e282a028c01100f6168c417801107b20c64888807b1c2a005c045858300a2006405c8463221a0712028c82f00220f6418c911100f6385400b807900a2) (q (ReplayFast.packedGroup 6 0x418a096c0152a8504ae00a8d4482530c6400341278c92001a08fc633000d04763188006823300545e04115802a2f2a089c01513a5044600a8bd0821f0054529410d802a0702085c01513a1041600a838e820700541c640ff802a0e5207cc015179103be00a8afa81d7005457c40e3802a0b0a070c01514a1037e00a8a5481bb192c00340cf8c9a001a065c0151551032600a8af6818b00545e740bb802a2f5205cc00703b2012c4a4829f0c66042a05bc0070112192c9ce8ee310263b12054c007263202fc02180a9043e167490440b581160f62059c007079e168458a40ab807227aa050c0391325026601c89b0812f00541244053802a014a04ac4f508da02cc9ce4089800e16840038ffd0112133c9d390a08123140c047c005010d0226003859f011242bc85480711b8a4ab40038015215e01c46e290a1263641d488880df0b42193447f93190c6602fc05e80c11f5a041c6a2821f0a3a050484c90b11e623a6c13d843b093a0d0a044d19d2141004e27a846d01120034045939d091e04a4a248012811b001c3258fa68117133c0034089aa46001a043c00701122684043952314e90226003808714ea133c94d801514b201a4541808914622b3c048922e8113021c53a80890d5a2682044c015000e16d46dd808714ea01a45418a5909ea47a40d2882f1465021e53e80691506119c25a8dbb283901a66dd800d151601a4043898514e9021e003800d15162a442a288b314820b1c53e862d01550206268800680d32684040806928c229d2040c9a10842001c259882f14824e7408d8dbb203501a6003882f1482132c94d815e80bf001c02f8c430b42317c417859f15062ccc63283852a4e01b410387b31d6d017e00385a118be024c2af87ad0f5e1e1c393939f05b62ccc2fc86330632436c23d403d89ea4674654403980d2020402f803d002a024c0e0868b000e168401c8b14807b001400380810079017e00380810116017c01ecb1d0b42167c01e855d1869017e0438015000e0704a8b84f309fe017a043c00701021684a6f8b14810300540038069038202040028a751166024c03581cb19a5020600380811166024a040c015000e01a403581c1039618cc18c85a10b3e0204295879b0f3a1e8c8c0878f0e9a48a41cf8355010e0b3c693941916aa33bc88f8aba810f01ac8fd82db16da01b4a684081800e16840028503007a018461a406980d20202042c0751a550206070800680f3001c2d08a6c80d3537c0028c1c8073513458c4015800e0c6c00385a100f601e40348399010207cc65e93a7069a005415e88671db236fc716906f007205fc000408180d2021203fc1050125002e00580068037006c0bb800280f30d3c1da85df045d01de6b1816b1db501a611f800680cf087c10e80cf005a0502031d0bb1b9a01c485b40499b7a426c0389095233a424a01fc167000d00de003859f07f900864cc8a5314fe28ec1368a8a801b1684003c1e9001a001c02981a9000a09fc03b81610569001e0d48077000e13d42368021046600140068037050e09e413b819f047201ac1258091196639b201bc0210092193c01f80368093193c01087c50f36012401086550e9a1f54388808d1b2a0a9c914824f030201a2024c22d055602241454021804206a201fc64f010e07547514037812e0ab2006c1a90b360032009c4f50ed500360068005002607d41cc800700ee00dc024919b23e60fec01f919700f201fc245815302a2000405780630bc6175c06c806702fe0bda03fc0050026012491a80370b66012c72c895923360fec03f808102da443caa040818ad6091a03fc005002601dc0038037007e16cc84790c10b2a21042a54079851e089414882e5010d01260038013006e13d400385b30326008403f8abe806f001400380130b6602d403b81f5006e012403f83fb09ea11b4065939d0326158404680790346055418a863b1a96037469581cf013201b42088bb5045901e600384f508da08cc0fa8e4503aa01b47fc40639a9a370403681d48093001c009856b0195004e00281f5059a01e2007c0cf22d5001e047800f0102001c04a8315016e001416888a2801f0254003800f062a00140098063009202ec14a406381fe038a024d3c1096a1e249a687272889004e047800504ee0f3c140400f812a001c0028049062a0f3c1784007812a003400781f3014200140648095001e02841a38007022602e4031859b03e9003e0508095001a33e400287cf0f8a1f546ca91510ffe1efc0078049273e0b6c1a382f1058a2a740098639018902860478095000a0d3c040819504fa077c67b82ba801f06540504007812a0014147864f001e001c6ca400f836608942338095000a0a3c327829114d2507c67b834f001d03a632784670c4a1a1a064c2d10caa1c9c0754095832a043404780050192025416880e904b50326047810d000a03240778303047207bc12a946a81df099c049818d01de0b2a064c1e9021a023c00282f30192099c04980f90319032617183030472032415640e98f8a1ffc13e80e903bd023e002808f04ce193c03b8102811f001404787271dea043c3278654811f47ec03b808f000a537c087c27d0606025411c410d800a09fc32781c100a6119c086807712560ad2086c64f0207447c04740e9857651f407440ff8c9e09e207cc64f0f8a1d140e592290365) (ReplayFast.packedGroup 6 0x5e00484b30132539400b80051675005ea72801700422c84075801983960062021c0090966028400293a1010d00a603d800b001212cc08d8029000200cc05080419f9204844ca889f133618b4036809117bd00ce000800909660014019809902b201040908385113e26cc4df878d00da18942564041824226e2019c207041208a407285032a2e018a014c21f043a02fc00e8f2680432cac9688c3c802f27dc4db92d71401002e04080098052008400b807b1c520034005845f08c2002408485388043005c298816e802f01ec04480170042010c8ec92352336396402080030065010e7ff80751ff246747fb402180860082011c0011fea0e940a1402180f60084005808900460144079931b00ea015a011c00d009204d4011802880934764020800303ed008e00585b50bca14f422992ad24fa09a2010c07b004204d400b80891c52002400685e30b6a175c067802913b2181c22f810907b23b4401a8445020a366c02440218096010c010888b001a01ec2da841f02024ab470380230e0e0022025c04300960d8a004c0092145015e8868e232139012e08e80ce8087047c067403780020364053857528e900a609a805b0096002c0448029263233b402180cf0c0e00341ec8ed111fe13d402b402980ea033c08f8135213a00dc0b4802880b7012c09a800d00f6033c00b8607011238a4004803f21823b4447f84f5190e165402bd4d509d1012e03d800d00a2012c2eb8089002e428c98c8043000607dc7ff40518bc6022400b931b2145012e0288017011238a485185dd019e047c02581351a963a2401f90c105d213d428a80ff06d228f2028c00b0bca0eb47ff404b88622ada01dc1c302a900b6849906f07363e9a00bc02d002e467405890aa805b428c0b18dbe805301d484e8451089e4294853852100bd005e03a816b1b8d002684e80711b7d001e004800702c601d46e740099ba242f403890c2800f374c0b590be800700c405f80c101ae000c07a80f301da0014006807b07fe031c095821f0052053c0a4802d07be02cc04287f70012001c01d8016805b000c014814f09ea014424b4029801a033c303802909ea3b442474029800601ec06080f5005a02f4063814102b60014095803107fe00341ef8029005a000c07a801d0fee04cc025812b086900ee03a852706aa00b400e806b012610d4099803b00b6015c0548ee080b7024c01d80571daa3b341cd82e70191015e0d5805d02423e5c737921f00e500eea468f36802f005c74e8e1d1e86027c794401780ae005c8148ecf1cba026c825401783560a1417380171dd601f41c9401785ce0a140d5842f015a0dbc1c988131d31001e00b80071f463ae47848f9d085e09ec0da80fd05ce0d5a00bc0751f6e204c7c64009800603b407a80d703a602dc00b8fc71e0e3e6c71e8fc100d62e3c07e828500760d040418008802f000c07680f301ea005c72d8e931ce2386c173839b021a01940644017800603d405b801d0302034c03590dd1202005c02d80e680d70294035809281a7060400180f301ea523479d8f970d861b9c0399082805300a404240b3810a04ec05680a502c902b686a8ee5219a42147dd8e83013f016c04dc42f0302039a042d0bb217201d485b4063821a0484089404b829e04d2001c00301360304018807b07fe02f4002800d013e362428e87088007026c016801d000a036c1a58133000633940954003801a4824060803100f60ffc031809b048e001406d834b005a0074099834903e602fc07880d3009607c40018a1b010a447c4cc404b813601ec00680db01aa033c1a481f3017e0ccc02594630252087a025c09b01b60d2c0168333018200c403d83ff001a48241238349000a027c06a80cf003a04cc0f980f101a6062c094804b016601946d18e4d015902ce01c89f329be02ca025c1f300be024c025808506ba038206dc0c1006201ec1ff800d2412091c2ee809b003a049406d89e716c2035426e818681b70014063812a81ab02f408f81272285034e060803100f60ffc07b8051048d026e04d80c7823e04a4067409b801a026a04fc461020e091a04dc0bd000a01ec05f8103018200c41ff805100c6025401440859a56368c0388d9c80b303540b1816b000d01260b68048809b01640428da2809728e44da812107e901166c880db1f8d009e04480b7029e054c01381610a7a2434436883b259a091a013c0b70112054c01380b70096013404481270252003402283d907ba06ec1e1809b0305012e04480b702a60014025802780f6009c0028dbb1b29009e04480b70cbe04a4093809f029e08740f1802703ca07fc123409f8112053c1d6900d0ace0f042ef805991ba34ac0388da0804f506410f86c703c60cf40698026809702dc02c800d00950166044814f025e091a025c089016e053c123807b07fa0224094814f013e031c02c81310096403204fc10521aa42e409d806502cd012e1a4804b117a32f41308867088e063c092402180f6338200ac0150041001e04f800680a301440034029802a00a206ac0d5000d00460088006814700540514171802a37da0b7c1d7000d05b600a8a3282d300545e34167802a1a8a0b2c015041d0586453800682bf4eb4003415d97d6001a027c015009d055629a800682a33c14003414d802a1dea0a1c0150d5104ee00a8ae4826b44440034131802a))) (q (ReplayFast.packedGroup 5 0x2a6455582a715d608c41aa801301860b6a009c64f2235003e006800e8023003403083cf001f0024075400b8002018403c4007804a081c1ae932d0d3620042fb83008007043c1ae8a3a8003005c27a80070002000c1828496800f005c27a800d0012006c009800500f600d401e81f3003e32fc011811b08da123c0158097248a33b4007800b000e009c071801119260e6c00a81ad0099005608d8009002a3df406f402ba8921c2200fc017001a025448685d70bc6112403d8009006200ac017801f1c9e087401d811b0026005c27a8035000a00340f9807b007a00248678037027201a201bc02d006d000e04584f5000210a424b8003263100de6d2901900e2407a016c3cf005900ce01992c9022100ce0408116805b0094a6f802980f62cd2012c00d0b760f3c004864f1efa2cda011c08b273900761ae862305d6427c3954001829e000200dc1270001005e06e800080233fb403a815c801701640224009825200060028009010201ec004808b007e3fdc00680110012022c000811f274e07cc45e941b07f6009405780cd0016051c76c8029003a005c16783491bb200b401140178022000400488bd023e506c012808b274e0fec05780cd0016051c76c808d0052011c09f84b3002e006c6d4807f027a013c051839b041900b60008009096638d400b8355005900a6000811f00520512016cda900fe083409e40118012022c000811f0aae4e9c45e941b07f60094057802d002200a69408e35005207cc01a834909ba44da008c0090116155c45e802d0c1e000408f941b004a4e9c1fd80af0016051c2f185d703e600740238033006a0d246ec949109ba21f4008944d142500ce02380090aae000445e811f2836009404593a707f602bc0058147027e178c2eb8033002e006ca26899d006e284a019c01d04ae02ba016c0010aae22f4004811f2836009404593a707f602bc2f18145008e008c0058147027e005c00d804f005a00a6096817108c5008e08f82cf0409005e02381f306a2516a005c001001222f408f941b004a32f40ab8001055e047c0ee80b90d69000603d800b0012019c0a581470102022c011800d000200a40208033292213dc0af81f3002e366a020c009096601dc6b18ed90112088c40985e302b900a6014800b00124f5c0a3814b000a5244082816d1b7a3dcc76b894b1f4900a603d800b0012019c0008081011612cc05080410085008e1fd83fd005e03440a0400b80163fdc00680b50011002e005800d024607ca00bc0050bb2005a005c0090116002a00bc1050045002e006800b00f600a400b8049007202ac2ae89ec8093002425982c727450086029809d0411) (q (ReplayFast.packedGroup 4 0x401694df22ca000c01440018016001c0008007000a13ec001800900f603bc01980ba800301ec000810d000653a4089400b8016092c008400b8006002c00740118006003e03d811880170004086806500020f64003810d000601ec0a880df00aa53a40f981230225001e001807b01f1000e0018123001a0004007800700160434030810b0242152438e8001058e04342b78005018a008400980e8801f002c030800e80170034004800b00c215bc008806f136e0b1c00e80051421004609180028017000401c8121000e000c030800d000a002c0048b3b0c56081c1dc814d002204dc62f4011800200e4002800d02424b5c625400b8c9e1f140128623001a000c03087ff265a19ac00487f316420004996800d0072006409b8b2a800f000c030800b011e003400380091475001e006810f004a4cb43ff91810a92048c4cc40038002018400180070142023c006864f1f622662003c061001a00140088ad70196001c0048a9880230184001800d000a002400a801700222cea00bc2a7001a00149cf8d7b0e4628443888e6a802b0024030800d000a031407580530c9e009407d80138a8e0452008c507136d000e0048003011e0184006800515ae03141e88b3a80070184311802500220034004800315e100460068011079e009431180610012) (ReplayFast.packedGroup 0 0x6807b000a000c004800118de084c5a040018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36997 : (runProg 6 (evenMask 217) (s36997,get4 s36997 0) p36997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h34 h38 h46 h54 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R (R Z7528 u18 18) u28 28),(R u1 Z4 1)⟩,⟨Z921,Z5036,Z921,Z921⟩,⟨Z1823,(R Z5693 u100 100),Z1823,Z1823⟩,⟨(R u121 Z2952 121),(R Z6891 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4206 u100 100),(R Z7705 u34 34),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z5895 u80 80),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3317,(R Z7011 u34 34),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z395 1),Z4451,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1377,(R Z5444 u100 100),Z1377,Z1377⟩,⟨Z2406,(R Z6375 u18 18),Z2406,Z2406⟩,⟨Z3517,(R Z7191 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z663,(R Z4716 u117 117),Z663,Z663⟩,⟨Z1591,Z5570,Z1591,Z1591⟩,⟨(R u116 Z2640 116),Z6761,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,Z7379,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4067,(R Z7568 u28 28),(R u65 Z25 65)⟩,⟨Z969,(R Z5060 u84 84),Z969,Z969⟩,⟨(R (R (R u38 (R Z1945 u34 34) 38) u46 46) u54 54),Z5769,(R (R (R u38 (R Z1945 u34 34) 38) u46 46) u54 54),(R (R (R u38 (R Z1945 u34 34) 38) u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z6918 u18 18),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4315,(R (R Z7743 u28 28) u34 34),(R Z296 u102 102)⟩,⟨Z1182,Z5230,Z1182,Z1182⟩,⟨Z2200,Z6010,Z2200,Z2200⟩,⟨Z3359,Z7056,Z3359,Z3359⟩⟩,⟨⟨(R u26 Z459 26),(R Z4495 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1461,(R Z5475 u107 107),Z1461,Z1461⟩,⟨Z2459,(R Z6543 u28 28),Z2459,Z2459⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩,⟨⟨Z703,(R Z4920 u84 84),Z703,Z703⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5594 u100 100) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6801 u18 18),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3763,(R (R Z7436 u34 34) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R Z7605 u34 34),(R u65 Z64 65)⟩,⟨(R Z1074 u117 117),(R Z5101 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5800 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6946 u18 18),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4362,Z7783,(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),Z5275,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,Z6082,Z2253,Z2253⟩,⟨Z3424,(R (R Z7087 u18 18) u34 34),Z3424,Z3424⟩⟩,⟨⟨(R Z545 u107 107),Z4586,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1497 u125 125),Z5502,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z6713,Z2507,Z2507⟩,⟨Z3613,Z7273,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),Z4966,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5633,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2842,(R Z6841 u28 28),Z2842,Z2842⟩,⟨Z3808,(R Z7469 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4150 u84 84),(R Z7649 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R Z5132 u84 84) u100 100),Z1115,Z1115⟩,⟨(R u120 Z2076 120),(R Z5843 u117 117),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3209 126),(R Z6972 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4404,Z7845,(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5312,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2332 109),Z6206,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3458,(R Z7145 u34 34),Z3458,Z3458⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨Z1563,(R (R Z5528 u100 100) u117 117),Z1563,Z1563⟩,⟨(R u116 Z2589 116),Z6737,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3654,(R (R Z7310 u18 18) u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z849 65),(R Z4997 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u102 102),(R Z5666 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2920 120),Z6864,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3861,(R Z7503 u18 18),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3898,(R Z7535 u18 18),(R u1 Z12 1)⟩,⟨Z928,Z5041,Z928,Z928⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5700 u100 100),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4219 u107 107),Z7713,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5181 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,Z5962,Z2173,Z2173⟩,⟨Z3324,Z7017,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z418 65),Z4463,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5449 u100 100),Z1388,Z1388⟩,⟨Z2411,(R Z6387 u18 18),Z2411,Z2411⟩,⟨Z3525,(R Z7198 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4731,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1597,Z5575,Z1597,Z1597⟩,⟨(R u116 Z2645 116),(R (R Z6779 u18 18) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3715,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4075 u100 100),Z7584,(R u65 Z29 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5067 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R (R (R u38 (R Z1950 u34 34) 38) u46 46) u54 54),Z5774,(R (R (R u38 (R Z1950 u34 34) 38) u46 46) u54 54),(R (R (R u38 (R Z1950 u34 34) 38) u46 46) u54 54)⟩,⟨(R u57 Z3032 57),(R Z6924 u34 34),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4330,(R Z7749 u28 28),(R u7 Z304 7)⟩,⟨Z1194,Z5241,Z1194,Z1194⟩,⟨Z2208,Z6026,Z2208,Z2208⟩,⟨Z3376,Z7061,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z470 76),(R Z4508 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1471 u30 30),(R Z5480 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6602 u34 34),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3572,Z7244,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,Z5610,Z1637,Z1637⟩,⟨(R Z2740 u54 54),(R Z6810 u34 34),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3778,(R (R Z7446 u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,Z7613,(R u65 Z68 65)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5113 u84 84),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u71 Z2016 71),(R Z5805 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3106 116),(R Z6952 u18 18),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4371,(R Z7797 u34 34),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5283 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2264 u12 12),Z6118,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3430,(R Z7097 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z580 76),(R Z4602 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1535 126),(R Z5509 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),(R Z6717 u18 18),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3617,Z7287,Z3617,Z3617⟩⟩,⟨⟨Z768,Z4978,Z768,Z768⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2859 120),(R Z6845 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3824,(R Z7483 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,(R Z4163 u84 84),(R Z7663 u34 34),Z160⟩,⟨Z1123,(R (R Z5148 u84 84) u107 107),Z1123,Z1123⟩,⟨(R u57 Z2097 57),(R Z5849 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3232 u64 64),Z6976,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4415,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,Z5424,Z1361,Z1361⟩,⟨(R (R u109 Z2342 109) u125 125),Z6270,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3472,Z7153,Z3472,Z3472⟩⟩,⟨⟨(R Z625 u45 45),Z4675,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1577,Z5544,Z1577,Z1577⟩,⟨(R u116 Z2599 116),Z6741,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3663,(R Z7333 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,(R Z5671 u100 100),Z1767,Z1767⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3866,(R Z7513 u18 18),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3927 u100 100),(R (R Z7545 u18 18) u34 34),(R u1 Z16 1)⟩,⟨Z942,Z5046,Z942,Z942⟩,⟨Z1871,(R Z5707 u100 100),Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u125 125),Z6900,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u38 Z267 38),Z4228,Z7729,(R u38 Z267 38)⟩,⟨(R u71 Z1165 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,(R Z5974 u18 18),Z2185,Z2185⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R Z4474 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R Z5464 u107 107),Z1392,Z1392⟩,⟨(R u109 Z2430 109),Z6435,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3531,(R Z7204 u18 18),Z3531,Z3531⟩⟩,⟨⟨Z686,(R (R Z4909 u84 84) u100 100),Z686,Z686⟩,⟨Z1602,(R Z5582 u117 117),Z1602,Z1602⟩,⟨(R u116 Z2649 116),(R Z6788 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3722,(R (R Z7407 u18 18) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u107 107),(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨Z1046,(R Z5072 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5779 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R (R Z6932 u18 18) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4335 u107 107),(R Z7760 u28 28),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R Z5252 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2213,Z6038,Z2213,Z2213⟩,⟨Z3385,(R (R Z7072 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z484,Z4562,Z484,Z484⟩,⟨Z1479,Z5492,Z1479,Z1479⟩,⟨Z2482,(R Z6614 u34 34),Z2482,Z2482⟩,⟨Z3589,(R Z7252 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),Z4956,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5615,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2745,Z6815,Z2745,Z2745⟩,⟨Z3784,(R (R Z7453 u34 34) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,Z4119,Z7627,Z87⟩,⟨Z1103,(R Z5120 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5810 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6959,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4384,(R Z7802 u34 34),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),Z6142,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3446,Z7104,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z587 76),(R Z4616 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1546 126),Z5515,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3627,(R Z7298 u80 80),Z3627,Z3627⟩⟩,⟨⟨(R Z783 u12 12),Z4985,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5643 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2877 u117 117),Z6851,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3835,(R (R Z7491 u18 18) u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4184 u84 84),(R Z7690 u28 28),(R Z165 u12 12)⟩,⟨Z1127,(R (R Z5153 u84 84) u117 117),Z1127,Z1127⟩,⟨(R u121 Z2119 121),(R Z5858 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3254,Z6987,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z364 71),(R Z4422 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z5431 u100 100),Z1368,Z1368⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z6318 u34 34) u80 80),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3501,Z7167,Z3501,Z3501⟩⟩,⟨⟨(R u109 Z635 109),Z4688,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1582,Z5549,Z1582,Z1582⟩,⟨Z2625,Z6747,Z2625,Z2625⟩,⟨Z3675,Z7340,Z3675,Z3675⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5019,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1788,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1788,Z1788⟩,⟨(R u57 Z2943 57),Z6882,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3875,(R Z7518 u18 18),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4052 u84 84),(R Z7551 u18 18),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5052 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u45 45),(R (R Z5757 u107 107) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3018,Z6910,Z3018,Z3018⟩⟩,⟨⟨Z287,Z4247,(R Z7736 u28 28),Z287⟩,⟨(R u71 Z1172 71),Z5216,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2191,(R Z5990 u28 28),Z2191,Z2191⟩,⟨Z3352,(R Z7039 u18 18),Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z4488 u100 100),Z436,Z436⟩,⟨(R u76 Z1430 76),(R Z5469 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u109 Z2441 109),Z6519,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3547,(R Z7212 u18 18),Z3547,Z3547⟩⟩,⟨⟨(R Z699 u80 80),(R Z4915 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1606,(R (R Z5589 u100 100) u107 107),Z1606,Z1606⟩,⟨Z2665,(R Z6795 u18 18),Z2665,Z2665⟩,⟨Z3757,(R Z7416 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨Z1054,(R Z5095 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z5785 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R (R Z6938 u34 34) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4347,(R Z7771 u34 34),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),Z5270,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2245,(R Z6062 u28 28),Z2245,Z2245⟩,⟨Z3412,(R Z7078 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z518 u12 12),(R Z4576 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1487,Z5497,Z1487,Z1487⟩,⟨(R (R Z2503 u80 80) u128 128),Z6638,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3595,(R Z7266 u34 34),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),Z4961,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5621 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z6831 u34 34),Z2825,Z2825⟩,⟨Z3801,(R (R Z7463 u34 34) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4134 u84 84),Z7637,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,(R Z5126 u84 84),Z1110,Z1110⟩,⟨Z2035,Z5838,Z2035,Z2035⟩,⟨(R u126 Z3205 126),Z6964,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4396,(R Z7812 u34 34),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z5305,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u109 Z2325 109),(R Z6178 u18 18),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R Z7129 u28 28) u34 34),Z3452,Z3452⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4655,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1555,(R Z5522 u100 100),Z1555,Z1555⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z6732,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7303 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),Z4990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5649 u117 117),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6858 u34 34),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3854,(R Z7497 u18 18),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z194,Z4196,(R Z7696 u28 28),Z194⟩,⟨(R u7 Z1135 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,(R Z5865 u117 117),Z2140,Z2140⟩,⟨(R (R Z3258 u125 125) u128 128),Z7002,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4435 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1373,Z5437,Z1373,Z1373⟩,⟨(R u126 Z2386 126),(R (R Z6363 u18 18) u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3509,(R Z7178 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨Z1586,(R Z5557 u107 107),Z1586,Z1586⟩,⟨(R Z2634 u52 52),Z6753,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R Z7358 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z915 u90 90),(R Z5024 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1814 u100 100),(R Z5688 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2947 57),(R Z6887 u18 18),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3879,(R (R Z7524 u18 18) u28 28),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R (R Z7530 u18 18) u28 28),(R u1 Z5 1)⟩,⟨Z922,Z5037,Z922,Z922⟩,⟨Z1825,(R (R Z5694 u100 100) u117 117),Z1825,Z1825⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,(R Z7707 u34 34),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5177 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z5954,Z2164,Z2164⟩,⟨Z3318,(R Z7012 u34 34),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z396 1),(R Z4454 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1379,(R (R Z5445 u100 100) u107 107),Z1379,Z1379⟩,⟨Z2407,(R Z6382 u18 18),Z2407,Z2407⟩,⟨Z3519,(R (R Z7192 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4719 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1592,Z5571,Z1592,Z1592⟩,⟨(R u116 Z2642 116),Z6767,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,(R (R Z7398 u18 18) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,Z7569,(R u65 Z26 65)⟩,⟨Z976,(R Z5063 u84 84),Z976,Z976⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u46 46),(R Z5770 u117 117),(R (R u38 (R Z1946 u34 34) 38) u46 46),(R (R u38 (R Z1946 u34 34) 38) u46 46)⟩,⟨(R u57 Z3029 57),Z6920,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4316,(R (R Z7744 u28 28) u34 34),(R Z297 u102 102)⟩,⟨Z1183,(R Z5231 u117 117),Z1183,Z1183⟩,⟨Z2204,Z6014,Z2204,Z2204⟩,⟨Z3372,(R Z7058 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4498 u100 100) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1464,(R Z5476 u107 107),Z1464,Z1464⟩,⟨Z2461,(R Z6550 u28 28),Z2461,Z2461⟩,⟨Z3568,Z7231,Z3568,Z3568⟩⟩,⟨⟨(R Z704 u80 80),Z4923,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5596 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6802 u18 18),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3764,(R Z7440 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4106 u117 117),(R Z7607 u34 34),(R u65 Z65 65)⟩,⟨(R Z1075 u117 117),(R Z5102 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2010 71),(R Z5801 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6947 u18 18),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4363,Z7787,(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5276,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z6086,Z2254,Z2254⟩,⟨Z3425,(R Z7088 u18 18),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z574 76),Z4587,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1498 u125 125),(R Z5504 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),Z6714,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z7274,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),Z4973,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5634 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2848 u56 56),(R Z6842 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3809,(R Z7470 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4151 u84 84),Z7656,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,(R (R Z5133 u84 84) u100 100),Z1116,Z1116⟩,⟨(R (R Z2078 u100 100) u102 102),Z5845,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6973,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4407 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5419 u100 100),Z1341,Z1341⟩,⟨(R u109 Z2334 109),Z6214,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3469,(R Z7147 u34 34),Z3469,Z3469⟩⟩,⟨⟨Z620,Z4667,Z620,Z620⟩,⟨Z1564,(R Z5530 u100 100),Z1564,Z1564⟩,⟨(R u116 Z2590 116),(R Z6738 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3656,Z7320,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4998 u100 100) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5667 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6865,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3862,(R Z7506 u18 18),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3899,(R (R Z7539 u18 18) u34 34),(R u1 Z13 1)⟩,⟨Z935,Z5042,Z935,Z935⟩,⟨(R (R Z1841 u34 34) u52 52),(R Z5701 u100 100),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨(R u121 Z2961 121),Z6896,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R Z4220 u107 107),Z7714,Z247⟩,⟨(R u71 Z1158 71),(R Z5182 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z5963,Z2177,Z2177⟩,⟨Z3326,Z7018,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4464,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R Z5450 u100 100) u117 117),Z1389,Z1389⟩,⟨(R Z2423 u45 45),(R Z6410 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3527,(R Z7199 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z683,Z4732,Z683,Z683⟩,⟨Z1598,Z5576,Z1598,Z1598⟩,⟨(R u116 Z2646 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3716,(R (R (R Z7403 u18 18) u34 34) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,(R Z7588 u28 28),(R u65 Z30 65)⟩,⟨Z1023,(R Z5068 u84 84),Z1023,Z1023⟩,⟨Z1977,(R Z5775 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z6925,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4331,(R Z7750 u28 28),(R u7 Z306 7)⟩,⟨Z1199,Z5242,Z1199,Z1199⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z477 76),(R Z4510 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1472 u30 30),Z5488,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6606 u34 34),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3574,(R Z7248 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),Z4952,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R Z2741 u54 54),Z6811,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3780,(R (R Z7447 u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,Z7614,(R u65 Z69 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z5114 u84 84),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5806 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3117 116),(R Z6954 u18 18),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4374 u100 100),(R Z7798 u34 34),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5284 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2280,(R Z6130 u28 28),Z2280,Z2280⟩,⟨Z3441,(R Z7099 u34 34),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z581 76),(R Z4603 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1536 126),Z5511,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),Z6719,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R (R Z7293 u18 18) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z774,(R Z4979 u100 100),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2860 120),(R Z6847 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3825,(R Z7485 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4170 u84 84),Z7668,(R Z162 u12 12)⟩,⟨Z1124,(R Z5150 u84 84),Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z5852,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3233 u64 64),(R Z6982 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4416,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5425,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6294 u18 18) u80 80),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3473,Z7154,Z3473,Z3473⟩⟩,⟨⟨Z628,(R Z4679 u117 117),Z628,Z628⟩,⟨Z1579,Z5545,Z1579,Z1579⟩,⟨(R u116 Z2602 116),Z6743,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3670,Z7334,Z3670,Z3670⟩⟩,⟨⟨Z859,Z5015,Z859,Z859⟩,⟨Z1770,(R (R Z5673 u100 100) u107 107),Z1770,Z1770⟩,⟨(R u57 Z2940 57),Z6875,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3868,(R (R Z7514 u18 18) u34 34),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R Z7547 u18 18),(R u1 Z17 1)⟩,⟨Z943,(R Z5047 u117 117),Z943,Z943⟩,⟨(R u38 Z1874 38),(R Z5754 u107 107),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6902 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z268,Z4231,(R (R Z7733 u28 28) u34 34),Z268⟩,⟨(R u71 Z1167 71),(R Z5192 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R Z5975 u18 18),Z2186,Z2186⟩,⟨Z3339,Z7027,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4478 u100 100) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5466,Z1393,Z1393⟩,⟨(R u109 Z2431 109),Z6438,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3533,(R (R Z7205 u18 18) u28 28),Z3533,Z3533⟩⟩,⟨⟨Z687,(R Z4911 u84 84),Z687,Z687⟩,⟨Z1603,(R Z5583 u117 117),Z1603,Z1603⟩,⟨Z2651,(R Z6789 u80 80),Z2651,Z2651⟩,⟨Z3729,(R (R Z7413 u28 28) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4087 u107 107),(R Z7592 u28 28),(R u65 Z34 65)⟩,⟨Z1049,(R Z5088 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z5781,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R Z6934 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4336 u107 107),(R Z7763 u28 28),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R Z5253 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2242,(R Z6043 u80 80),Z2242,Z2242⟩,⟨Z3386,(R Z7073 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z491 u90 90),Z4567,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1481,Z5493,Z1481,Z1481⟩,⟨Z2485,(R Z6618 u34 34),Z2485,Z2485⟩,⟨Z3591,(R Z7253 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z4957 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5616,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6819 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3786,(R Z7456 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,Z4120,Z7629,Z88⟩,⟨Z1105,(R Z5121 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4386 u107 107),(R Z7804 u34 34),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5298,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6150,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3447,(R Z7120 u34 34),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z588 76),(R Z4619 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1547 u90 90),Z5516,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R (R Z7299 u34 34) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z811,Z4986,Z811,Z811⟩,⟨Z1706,Z5645,Z1706,Z1706⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6852,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3837,(R (R Z7493 u18 18) u34 34),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4186 u84 84),(R Z7691 u28 28),(R Z166 u12 12)⟩,⟨Z1128,(R Z5155 u84 84),Z1128,Z1128⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5859 u117 117),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3255,(R Z6992 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z366 71),(R Z4423 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6334 u80 80),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3503,Z7169,Z3503,Z3503⟩⟩,⟨⟨(R u109 Z641 109),Z4691,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1583,Z5550,Z1583,Z1583⟩,⟨Z2629,(R Z6749 u80 80),Z2629,Z2629⟩,⟨Z3677,(R Z7353 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5020,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1790,(R (R Z5678 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u57 Z2944 57),Z6884,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3876,(R Z7521 u18 18),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R Z7557 u18 18),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5053 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1908 109),(R Z5759 u107 107),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z3019 57),Z6912,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z290,Z4248,(R Z7737 u28 28),Z290⟩,⟨(R u71 Z1174 71),Z5217,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z5998 u34 34),Z2194,Z2194⟩,⟨Z3353,(R Z7045 u34 34),Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4490 u100 100),Z440,Z440⟩,⟨(R u76 Z1439 76),Z5471,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2443 109),(R Z6534 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z700 u80 80),(R Z4916 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1614,(R Z5591 u100 100),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6796 u18 18) u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3759,(R Z7418 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4096,Z7600,(R u1 Z40 1)⟩,⟨Z1070,(R Z5096 u84 84),Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z5788,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u107 107),(R Z6939 u80 80),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),Z4350,(R Z7772 u34 34),(R u71 Z319 71)⟩,⟨Z1222,Z5271,Z1222,Z1222⟩,⟨Z2247,(R Z6070 u34 34),Z2247,Z2247⟩,⟨Z3413,(R Z7082 u18 18),Z3413,Z3413⟩⟩,⟨⟨Z519,Z4582,Z519,Z519⟩,⟨Z1490,Z5498,Z1490,Z1490⟩,⟨(R (R Z2504 u80 80) u128 128),Z6639,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3596,(R Z7267 u34 34),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R Z4962 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),(R Z5623 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2836,Z6834,Z2836,Z2836⟩,⟨Z3803,(R (R Z7464 u34 34) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4135 u84 84),(R (R Z7644 u28 28) u34 34),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R (R Z5128 u84 84) u100 100),Z1112,Z1112⟩,⟨(R u38 Z2041 38),(R Z5839 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3206 126),Z6966,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4399,(R Z7814 u34 34),(R u7 Z336 7)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5306,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R Z7130 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4658 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1557,(R (R Z5523 u100 100) u107 107),Z1557,Z1557⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R Z6733 u80 80),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z7307 u18 18),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),(R Z4992 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5652,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2914 120),(R Z6859 u34 34),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3858,(R Z7500 u18 18),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4199,(R Z7697 u34 34),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),Z5868,(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7003,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z387,Z4443,Z387,Z387⟩,⟨Z1374,Z5438,Z1374,Z1374⟩,⟨(R u126 Z2390 126),(R (R Z6370 u18 18) u34 34),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3510,Z7181,Z3510,Z3510⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨Z1588,(R Z5558 u107 107),Z1588,Z1588⟩,⟨(R Z2635 u52 52),(R Z6756 u34 34),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3694,Z7364,Z3694,Z3694⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5689 u100 100) u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6888,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3880,(R (R Z7525 u18 18) u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R (R Z7531 u18 18) u34 34),(R u1 Z6 1)⟩,⟨Z924,(R Z5038 u117 117),Z924,Z924⟩,⟨Z1827,(R Z5696 u100 100),Z1827,Z1827⟩,⟨(R u121 Z2955 121),(R Z6893 u34 34),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4216,(R Z7708 u34 34),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5178 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,Z5958,Z2167,Z2167⟩,⟨Z3319,(R Z7015 u34 34),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5447 u100 100),Z1386,Z1386⟩,⟨Z2408,(R Z6383 u18 18),Z2408,Z2408⟩,⟨Z3522,(R (R Z7194 u34 34) u80 80),Z3522,Z3522⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4720 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1594,Z5572,Z1594,Z1594⟩,⟨(R u116 Z2643 116),(R Z6771 u34 34),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3712,(R (R Z7399 u18 18) u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4071,(R Z7578 u28 28),(R u65 Z27 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5064 u84 84) u107 107),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z5772,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u57 Z3030 57),(R Z6922 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4319,(R (R Z7745 u28 28) u34 34),(R Z298 u102 102)⟩,⟨Z1187,Z5233,Z1187,Z1187⟩,⟨Z2206,Z6015,Z2206,Z2206⟩,⟨Z3373,Z7059,Z3373,Z3373⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4500 u100 100) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5477 u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2463,(R Z6554 u28 28),Z2463,Z2463⟩,⟨Z3569,(R Z7240 u34 34),Z3569,Z3569⟩⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨Z1633,(R Z5597 u100 100),Z1633,Z1633⟩,⟨Z2735,(R Z6805 u18 18),Z2735,Z2735⟩,⟨Z3775,(R (R Z7444 u28 28) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4107 u117 117),(R Z7608 u34 34),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5103 u84 84) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5802 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6949 u18 18) u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4364,Z7791,(R u71 Z325 71)⟩,⟨Z1235,(R Z5279 u107 107),Z1235,Z1235⟩,⟨Z2256,Z6102,Z2256,Z2256⟩,⟨Z3427,(R Z7090 u18 18),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z575 76),(R Z4594 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1499 u125 125),(R Z5505 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,Z7275,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R Z4975 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u56 56),(R Z6843 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3818,(R Z7471 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4154 u84 84) u107 107),Z7657,Z141⟩,⟨Z1119,(R (R Z5136 u84 84) u100 100),Z1119,Z1119⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨Z3211,(R Z6974 u34 34),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,Z5421,Z1355,Z1355⟩,⟨(R u109 Z2336 109),Z6218,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3470,(R Z7148 u34 34),Z3470,Z3470⟩⟩,⟨⟨(R Z621 u45 45),Z4668,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1566,(R Z5531 u100 100),Z1566,Z1566⟩,⟨Z2596,Z6739,Z2596,Z2596⟩,⟨Z3658,(R Z7322 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z853 65),(R Z5000 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5668 u100 100) u117 117),Z1765,Z1765⟩,⟨(R (R u120 Z2928 120) u128 128),Z6866,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3863,(R Z7508 u18 18),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3903 u84 84),(R (R Z7541 u18 18) u34 34),(R u1 Z14 1)⟩,⟨Z938,(R Z5043 u117 117),Z938,Z938⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R Z5703 u100 100) u117 117),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u121 Z2962 121),Z6897,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u38 Z263 38),Z4226,Z7723,(R u38 Z263 38)⟩,⟨(R u71 Z1161 71),(R Z5185 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z5966,Z2180,Z2180⟩,⟨Z3328,Z7019,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z422 65),Z4466,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R Z5452 u100 100),Z1390,Z1390⟩,⟨(R Z2427 u45 45),(R Z6411 u28 28),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3528,(R Z7202 u18 18),Z3528,Z3528⟩⟩,⟨⟨Z684,(R Z4906 u84 84),Z684,Z684⟩,⟨Z1600,Z5579,Z1600,Z1600⟩,⟨(R u116 Z2647 116),(R (R Z6785 u34 34) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3718,(R (R Z7404 u18 18) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4083,(R (R Z7589 u28 28) u34 34),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z5069 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z6926,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4332,(R Z7751 u28 28),(R u7 Z308 7)⟩,⟨Z1203,(R Z5243 u117 117),Z1203,Z1203⟩,⟨Z2210,Z6031,Z2210,Z2210⟩,⟨Z3382,(R (R Z7068 u18 18) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z479 76),(R Z4554 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1475,Z5489,Z1475,Z1475⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6610 u34 34),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3575,(R (R Z7249 u28 28) u34 34),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),Z4953,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u128 128),Z5612,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2743 u54 54),Z6813,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3782,(R (R Z7448 u28 28) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,Z7615,(R u65 Z70 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z5115 u84 84) u100 100),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5807 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u128 128),(R Z6955 u18 18),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4375 u100 100),(R Z7799 u34 34),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z5292,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),Z6134,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3443,Z7100,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z582 76),(R Z4614 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1541 126),(R Z5512 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z6721 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7295 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R Z779 u12 12),Z4981,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2868,(R Z6848 u34 34),Z2868,Z2868⟩,⟨Z3830,(R Z7489 u18 18),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4182 u84 84),Z7672,(R Z163 u12 12)⟩,⟨Z1125,(R Z5151 u84 84),Z1125,Z1125⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5855,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3234 u64 64),(R Z6984 u34 34),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4418,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z5426,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6310 u28 28) u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3498,Z7155,Z3498,Z3498⟩⟩,⟨⟨(R u109 Z629 109),Z4685,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1580,Z5546,Z1580,Z1580⟩,⟨Z2611,Z6744,Z2611,Z2611⟩,⟨Z3672,Z7337,Z3672,Z3672⟩⟩,⟨⟨Z897,Z5016,Z897,Z897⟩,⟨Z1773,(R (R Z5674 u100 100) u107 107),Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6878,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3873,(R Z7515 u18 18),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3955,(R Z7548 u18 18),(R u1 Z18 1)⟩,⟨Z954,Z5049,Z954,Z954⟩,⟨(R u38 Z1877 38),(R Z5755 u107 107),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z284,Z4235,(R Z7734 u28 28),Z284⟩,⟨(R u71 Z1169 71),Z5212,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4486 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),Z5467,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2435,(R Z6454 u28 28),Z2435,Z2435⟩,⟨Z3534,(R (R Z7207 u18 18) u34 34),Z3534,Z3534⟩⟩,⟨⟨Z695,(R (R Z4912 u84 84) u107 107),Z695,Z695⟩,⟨Z1604,Z5586,Z1604,Z1604⟩,⟨Z2656,(R Z6793 u18 18),Z2656,Z2656⟩,⟨Z3754,(R Z7414 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4088 u107 107),(R Z7593 u28 28),Z35⟩,⟨Z1050,(R Z5089 u84 84),Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z5782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),(R (R Z6936 u28 28) u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R Z7765 u28 28),(R u7 Z316 7)⟩,⟨Z1210,(R Z5256 u100 100),Z1210,Z1210⟩,⟨Z2243,(R Z6046 u18 18),Z2243,Z2243⟩,⟨Z3388,(R (R Z7074 u34 34) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z514 u12 12),Z4570,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1484,Z5494,Z1484,Z1484⟩,⟨Z2491,(R Z6626 u34 34),Z2491,Z2491⟩,⟨Z3593,(R Z7254 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),Z4959,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5618 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6821 u34 34),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3787,(R Z7457 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4124 u84 84),(R Z7633 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1107,(R Z5122 u84 84),Z1107,Z1107⟩,⟨Z2030,(R (R Z5813 u107 107) u117 117),Z2030,Z2030⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z6962,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4387 u107 107),(R Z7808 u34 34),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3449,Z7121,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z592 76),Z4650,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1553,(R Z5517 u117 117),Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6726,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z7300 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R Z4987 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5646,Z1746,Z1746⟩,⟨(R u120 Z2908 120),(R Z6856 u34 34),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3839,(R Z7494 u18 18),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4187 u84 84),(R Z7692 u28 28),(R u76 Z178 76)⟩,⟨Z1129,(R Z5156 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5862,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3256,(R (R Z6993 u28 28) u34 34),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z367 71),Z4431,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R Z5434 u107 107),Z1370,Z1370⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6358 u18 18),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3505,(R Z7174 u18 18),Z3505,Z3505⟩⟩,⟨⟨(R u109 Z644 109),(R Z4695 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1584,(R Z5552 u107 107),Z1584,Z1584⟩,⟨Z2632,(R Z6750 u18 18),Z2632,Z2632⟩,⟨Z3679,(R (R Z7354 u28 28) u34 34),Z3679,Z3679⟩⟩,⟨⟨(R Z913 u84 84),(R Z5022 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,(R (R Z5679 u100 100) u107 107),Z1791,Z1791⟩,⟨(R u57 Z2945 57),Z6885,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3877,(R (R Z7522 u18 18) u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R Z7561 u18 18),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5056,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5760 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),Z6913,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z4251,(R (R Z7741 u28 28) u34 34),Z294⟩,⟨(R u71 Z1175 71),(R Z5218 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨Z3355,Z7049,Z3355,Z3355⟩⟩,⟨⟨(R u26 Z446 26),(R Z4491 u100 100),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5472,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2452 u107 107),(R (R Z6538 u28 28) u34 34),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4917 u84 84) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5592 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R (R Z6798 u18 18) u34 34),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3760,(R Z7419 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,Z7601,(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R Z5097 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5796 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6941 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),Z4351,Z7777,(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z5272,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨Z3415,(R Z7084 u18 18),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z522 76),Z4583,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1495 u125 125),(R Z5499 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6674,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3609,(R Z7268 u34 34),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),Z4964,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),(R Z5624 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2837,(R Z6839 u28 28),Z2837,Z2837⟩,⟨Z3805,(R (R Z7465 u34 34) u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4136 u84 84),(R Z7646 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1113,Z1113⟩,⟨(R Z2055 u56 56),Z5841,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3207 126),Z6967,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4402,Z7823,(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2328 109),(R Z6194 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R Z7132 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4659 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1560,(R Z5525 u100 100),Z1560,Z1560⟩,⟨(R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58),(R Z6734 u18 18),(R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58),(R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58)⟩,⟨Z3651,(R Z7308 u18 18),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4993 u100 100) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5663 u100 100) u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6860 u34 34),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3859,(R Z7501 u18 18),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4200,Z7698,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5164 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5871 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7008,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4447,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z5439 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2393 126),(R (R Z6371 u18 18) u34 34),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R (R Z7188 u18 18) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z654,Z4707,Z654,Z654⟩,⟨Z1589,Z5566,Z1589,Z1589⟩,⟨(R Z2637 u52 52),Z6757,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R Z7373 u34 34),Z3696,Z3696⟩⟩,⟨⟨Z917,(R Z5027 u107 107),Z917,Z917⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5691 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2949 121),Z6889,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3881,(R (R Z7526 u18 18) u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z7532 u18 18),(R u1 Z7 1)⟩,⟨Z926,Z5040,Z926,Z926⟩,⟨Z1836,(R Z5697 u100 100),Z1836,Z1836⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4218 u107 107),(R Z7709 u34 34),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5959,Z2171,Z2171⟩,⟨Z3323,Z7016,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z415 65),Z4462,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R Z5448 u100 100),Z1387,Z1387⟩,⟨Z2409,(R Z6386 u18 18),Z2409,Z2409⟩,⟨Z3524,(R Z7197 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4730,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1595,(R Z5573 u117 117),Z1595,Z1595⟩,⟨(R u116 Z2644 116),Z6772,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3713,(R (R Z7400 u18 18) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4074 u100 100),Z7579,(R u65 Z28 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5066 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R (R u38 (R Z1949 u34 34) 38) u46 46) u54 54),Z5773,(R (R (R u38 (R Z1949 u34 34) 38) u46 46) u54 54),(R (R (R u38 (R Z1949 u34 34) 38) u46 46) u54 54)⟩,⟨(R u57 Z3031 57),Z6923,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4322 u100 100),(R (R Z7747 u28 28) u34 34),(R u7 Z302 7)⟩,⟨Z1193,Z5234,Z1193,Z1193⟩,⟨Z2207,Z6018,Z2207,Z2207⟩,⟨Z3375,(R Z7060 u34 34),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z467 76),(R Z4506 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1470 u30 30),(R Z5479 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2472,Z6574,Z2472,Z2472⟩,⟨Z3570,Z7241,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1634,(R Z5608 u107 107),Z1634,Z1634⟩,⟨Z2738,(R Z6808 u28 28),Z2738,Z2738⟩,⟨Z3776,(R (R (R Z7445 u28 28) u34 34) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u117 117),(R Z7609 u34 34),(R u65 Z67 65)⟩,⟨Z1079,(R Z5105 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3105 116),(R Z6950 u18 18),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4367,Z7793,(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5281 u107 107) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,(R Z6114 u18 18),Z2259,Z2259⟩,⟨Z3428,(R Z7091 u18 18),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z576 76),(R Z4595 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1530 126),Z5508,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),(R Z6716 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,Z7283,Z3616,Z3616⟩⟩,⟨⟨Z762,Z4977,Z762,Z762⟩,⟨(R u65 Z1695 65),Z5637,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2856 120),(R Z6844 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3823,(R Z7479 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z157,(R Z4162 u84 84),Z7659,Z157⟩,⟨Z1121,(R (R Z5137 u84 84) u100 100),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z5848 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,Z6975,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),Z4414,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5422 u107 107),Z1358,Z1358⟩,⟨(R u109 Z2339 109),Z6246,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3471,(R Z7149 u34 34),Z3471,Z3471⟩⟩,⟨⟨(R Z623 u45 45),Z4671,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1574,(R Z5542 u107 107),Z1574,Z1574⟩,⟨(R u116 Z2598 116),(R Z6740 u34 34),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3661,Z7332,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),(R Z5012 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1766,(R Z5670 u100 100),Z1766,Z1766⟩,⟨(R u57 Z2938 57),Z6869,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3864,(R (R Z7512 u18 18) u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3918,(R (R Z7542 u18 18) u34 34),(R u1 Z15 1)⟩,⟨Z940,Z5045,Z940,Z940⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z5704 u100 100) u117 117),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u121 Z2963 121),Z6898,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u38 Z266 38),Z4227,Z7727,(R u38 Z266 38)⟩,⟨(R u71 Z1163 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,(R Z5970 u80 80),Z2183,Z2183⟩,⟨Z3333,Z7021,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z424 65),Z4467,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5453 u100 100),Z1391,Z1391⟩,⟨(R u109 Z2429 109),Z6422,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3530,(R Z7203 u18 18),Z3530,Z3530⟩⟩,⟨⟨Z685,(R Z4908 u84 84),Z685,Z685⟩,⟨Z1601,Z5580,Z1601,Z1601⟩,⟨(R u116 Z2648 116),(R Z6786 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3719,(R (R Z7406 u18 18) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R Z7590 u28 28),(R u65 Z32 65)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z5778,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z6928,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4334 u107 107),(R Z7759 u28 28),(R u7 Z309 7)⟩,⟨(R Z1205 u56 56),Z5245,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,Z6034,Z2212,Z2212⟩,⟨Z3384,(R Z7070 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z481 76),(R Z4555 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1476,(R Z5490 u117 117),Z1476,Z1476⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6611 u34 34),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3579,(R Z7250 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R Z4954 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5613 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2744 u54 54),Z6814,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3783,(R (R Z7449 u28 28) u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4118,Z7623,(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z5118 u84 84) u107 107),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5809 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6956 u18 18),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4383,(R Z7800 u34 34),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z5294 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2284 76),(R Z6138 u34 34),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3445,Z7103,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z586 76),(R Z4615 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1542 126),Z5514,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),(R Z6723 u34 34),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R (R Z7297 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R Z780 u12 12),(R Z4982 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z5642,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2869,Z6849,Z2869,Z2869⟩,⟨Z3833,(R Z7490 u18 18),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z164,(R Z4183 u84 84),(R (R Z7689 u28 28) u34 34),Z164⟩,⟨Z1126,(R Z5152 u84 84),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z5856,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3235 u64 64),Z6985,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4419,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5429,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6311 u28 28) u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3500,Z7163,Z3500,Z3500⟩⟩,⟨⟨(R u109 Z632 109),Z4687,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1581,(R Z5547 u117 117),Z1581,Z1581⟩,⟨Z2613,Z6745,Z2613,Z2613⟩,⟨Z3674,Z7338,Z3674,Z3674⟩⟩,⟨⟨Z909,(R Z5017 u117 117),Z909,Z909⟩,⟨Z1787,(R (R Z5675 u100 100) u107 107),Z1787,Z1787⟩,⟨(R u57 Z2942 57),Z6880,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3874,(R Z7517 u18 18),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4050 u84 84),(R Z7549 u18 18),(R u65 Z19 65)⟩,⟨Z958,Z5050,Z958,Z958⟩,⟨Z1883,(R Z5756 u107 107),Z1883,Z1883⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6909 u34 34),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z285,(R Z4239 u117 117),(R Z7735 u28 28),Z285⟩,⟨(R u71 Z1171 71),(R Z5213 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z5982,Z2188,Z2188⟩,⟨Z3351,Z7035,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R Z4487 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5468,Z1427,Z1427⟩,⟨Z2437,(R Z6502 u34 34),Z2437,Z2437⟩,⟨Z3545,(R Z7210 u18 18),Z3545,Z3545⟩⟩,⟨⟨Z696,(R Z4914 u84 84),Z696,Z696⟩,⟨Z1605,(R Z5588 u100 100),Z1605,Z1605⟩,⟨Z2658,(R Z6794 u18 18),Z2658,Z2658⟩,⟨Z3756,(R (R Z7415 u34 34) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,(R Z7594 u28 28),(R u1 Z36 1)⟩,⟨Z1051,(R (R Z5090 u84 84) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z5784 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3057 121),(R Z6937 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R Z7769 u34 34),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R Z5257 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,Z6050,Z2244,Z2244⟩,⟨Z3390,(R Z7075 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z515 u12 12),Z4571,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1485,(R Z5495 u117 117),Z1485,Z1485⟩,⟨(R Z2501 u128 128),Z6634,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3594,(R Z7265 u34 34),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5619 u107 107),Z1659,Z1659⟩,⟨(R u126 Z2816 126),Z6822,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3789,(R (R Z7461 u34 34) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4131 u84 84),Z7636,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5125 u84 84),Z1108,Z1108⟩,⟨(R u38 Z2031 38),(R Z5816 u107 107),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u126 Z3204 126),(R Z6963 u34 34),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,(R Z4388 u107 107),(R Z7811 u34 34),Z334⟩,⟨(R u121 Z1280 121),Z5302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z7128 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4654,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1554,Z5519,Z1554,Z1554⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3645,(R Z7301 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),Z4989,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,(R Z5648 u117 117),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6857 u34 34),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3840,(R Z7496 u18 18),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4195,(R Z7693 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5864 u117 117),Z2136,Z2136⟩,⟨Z3257,(R Z6996 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z370 71),(R Z4434 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z5436,Z1372,Z1372⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z6362 u18 18) u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3506,Z7176,Z3506,Z3506⟩⟩,⟨⟨Z646,Z4702,Z646,Z646⟩,⟨Z1585,(R Z5553 u107 107),Z1585,Z1585⟩,⟨Z2633,Z6751,Z2633,Z2633⟩,⟨Z3689,(R Z7356 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5023 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5687 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),(R Z6886 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3878,(R (R (R Z7523 u18 18) u28 28) u34 34),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R Z7563 u18 18),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5058 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u38 Z1928 38),Z5768,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3021 57),Z6916,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4314,(R (R Z7742 u28 28) u34 34),(R Z295 u102 102)⟩,⟨Z1177,Z5220,Z1177,Z1177⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨Z3357,(R Z7054 u18 18),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z450 26),(R Z4494 u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1447,(R Z5474 u107 107),Z1447,Z1447⟩,⟨Z2454,(R (R Z6539 u28 28) u34 34),Z2454,Z2454⟩,⟨Z3564,Z7222,Z3564,Z3564⟩⟩,⟨⟨(R Z702 u80 80),(R Z4919 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5593 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6799 u18 18),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3762,(R Z7420 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,Z7602,(R u65 Z63 65)⟩,⟨(R Z1073 u117 117),(R Z5100 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6942 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4356 u117 117),Z7778,(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5273 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,Z6075,Z2250,Z2250⟩,⟨Z3422,(R (R Z7085 u18 18) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z525 76),Z4584,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1496 u125 125),Z5501,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6675,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3611,(R Z7269 u34 34),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),Z4965,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1680 u34 34),Z5632,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2838,(R (R Z6840 u28 28) u34 34),Z2838,Z2838⟩,⟨Z3806,(R (R Z7467 u34 34) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4142 u84 84) u100 100),(R Z7648 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5131 u84 84) u100 100),Z1114,Z1114⟩,⟨(R u120 Z2064 120),Z5842,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3208 126),Z6968,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4403,Z7827,(R u7 Z338 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z5309 u117 117),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R u109 Z2330 109),(R Z6202 u34 34),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3456,(R Z7133 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4660 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1562,(R Z5526 u100 100),Z1562,Z1562⟩,⟨(R (R (R (R (R Z2586 u18 18) u34 34) u52 52) u54 54) u58 58),Z6735,(R (R (R (R (R Z2586 u18 18) u34 34) u52 52) u54 54) u58 58),(R (R (R (R (R Z2586 u18 18) u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3653,(R Z7309 u18 18),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z847 65),(R Z4996 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),(R Z5665 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6862 u34 34),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3860,(R (R Z7502 u18 18) u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4203,Z7701,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5172 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5883,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7009 u34 34),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2401,(R Z6374 u18 18),Z2401,Z2401⟩,⟨Z3515,(R Z7189 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z657,(R Z4715 u117 117),Z657,Z657⟩,⟨Z1590,Z5567,Z1590,Z1590⟩,⟨Z2639,Z6760,Z2639,Z2639⟩,⟨Z3707,Z7378,Z3707,Z3707⟩⟩,⟨⟨Z919,(R Z5028 u107 107),Z919,Z919⟩,⟨(R Z1817 u107 107),(R Z5692 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2951 121),Z6890,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3882,(R (R Z7527 u18 18) u28 28),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36997 ok36997)
