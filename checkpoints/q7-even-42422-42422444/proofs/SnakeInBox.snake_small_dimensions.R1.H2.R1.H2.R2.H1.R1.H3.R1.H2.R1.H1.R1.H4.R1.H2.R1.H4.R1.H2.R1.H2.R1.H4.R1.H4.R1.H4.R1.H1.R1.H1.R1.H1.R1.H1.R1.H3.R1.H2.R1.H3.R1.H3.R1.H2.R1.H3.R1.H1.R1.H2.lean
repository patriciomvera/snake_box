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
private def s31255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900883591462956) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 8412670155297269645356) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 7305541231908302716936) (lf 16040714443) (lf 16040714443)) (node (lf 140204310257855) (lf 101166881308704) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269899) (lf 1144019866924613643) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 1116992771199942710) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005339) (lf 8781442887394336833544) (lf 14967005339) (lf 14967005339)) (node (lf 3408169) (lf 7969885243834116915238) (lf 3408169) (lf 3408169))) (node (node (lf 10403111059) (lf 139646433312779) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 8486529200181396406336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029808365639) (lf 792723703766319116) (lf 61029808365639) (lf 61029808365639)) (lf 3424599)) (node (node (lf 121506572181645) (lf 1035913683316555804) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 126450951569494) (lf 1597507) (lf 1597507)) (node (lf 1007699) (lf 6272586621870053474326) (lf 1007699) (lf 1007699)) (lf 105562176487435))) (node (node (node (lf 1204359) (lf 100064618528822) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9372062976718496792620) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 738672811387830280) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 792724804888559654) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 139646433034251) (lf 253969) (lf 253969)) (node (lf 483379) (lf 1144016568389795898) (lf 483379) (lf 483379)) (node (lf 69825498701911) (lf 7969885227341442498568) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 909828291610361904) (lf 3309873) (lf 3309873))) (node (node (lf 10256632915856606773254) (lf 819740898920677404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 123151745466440) (lf 12685107373) (lf 12685107373)) (node (lf 16577781927) (lf 7305676342096147333132) (lf 16577781927) (lf 16577781927)) (lf 3457381)) (node (node (lf 6375596055) (lf 102259413696552) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 9150621013826612281444) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108019663920054450) (lf 7305676347593705472022) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 954848891969896476))) (node (node (node (lf 172037) (lf 954865384644313146) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 100061330079798) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 765686706262507528) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 909823892758544432) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 1144030862645379156) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 8486529196882861523002) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690018385) (lf 828743704692031500) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 972886383511928902) (lf 3522875) (lf 3522875))) (node (node (lf 14564139145) (lf 8412580074508629049372) (lf 14564139145) (lf 14564139145)) (node (lf 106115691405471) (lf 136347495776328) (lf 106115691405471) (lf 106115691405471)) (node (lf 13355992207350703931434) (lf 7305586274501646270484) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3482023)) (node (node (lf 12013838499) (lf 116554004594728) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1103500665089097736) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 909811792090497050) (lf 16712130791) (lf 16712130791)) (lf 1144000076319801372))) (node (node (node (lf 1630343) (lf 1144016568994218042) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1035927976699150390) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 828753600028393480) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 1071975469576732760) (lf 3391773) (lf 3391773))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 954868679890862144) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 828747003226963980) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 8781623070961850581072) (lf 3342663) (lf 3342663))) (node (node (lf 12550627475) (lf 9150539909450900865052) (lf 12550627475) (lf 12550627475)) (node (lf 9371810785588483047582) (lf 9150611997831264501844) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144045712428351662) (lf 7305658332095684329492) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3391869)) (node (node (lf 56627600613411) (lf 1117019159478976552) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465227) (lf 972868787232243750) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 891813891624452122) (lf 1007723) (lf 1007723)) (lf 126452897726504)))) (node (node (node (node (lf 155659) (lf 94565113888779) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1008900880974135340) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 5682263782215928414216) (lf 1712209) (lf 1712209)) (node (lf 140204243140798) (lf 111063023042592) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3020038157) (lf 9328836680) (lf 3020038157) (lf 3020038157)) (node (lf 11215841098488869093392) (lf 864793388808405050) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060556353690) (lf 936849886690279432) (lf 122060556353690) (lf 122060556353690)) (node (lf 3195179) (lf 828759099868315690) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 1144050654123114616) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 9150620994035402981440) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427854647335) (lf 909817294078165004) (lf 65427854647335) (lf 65427854647335)) (lf 3277145)) (node (node (lf 990895282651873420) (lf 1144000075715657756) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624729795) (lf 139646433312854) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 101165136347158) (lf 679987) (lf 679987)) (lf 126452897726475))) (node (node (node (lf 1335435) (lf 1008906378532012043) (lf 1335435) (lf 1335435)) (node (lf 164929764409356) (lf 8264979114614571089974) (lf 164929764409356) (lf 164929764409356)) (node (lf 48933972369429) (lf 7010438362724686807048) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 936839992964677670) (lf 3260681) (lf 3260681))) (node (node (lf 647179) (lf 1008922873824018516) (lf 647179) (lf 647179)) (node (lf 12550856883) (lf 954865382698156090) (lf 12550856883) (lf 12550856883)) (node (lf 12913153249393488019486) (lf 7969930263337716285448) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3473717) (lf 7305766433879904206896) (lf 3473717) (lf 3473717))) (node (node (lf 12282159251) (lf 819740901202378780) (lf 12282159251) (lf 12282159251)) (node (lf 12684992669) (lf 136347495612488) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 891813890684928012) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)) (node (node (lf 14966579355) (lf 105557948629032) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 9372063007504822370404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023543) (lf 972878684648833046) (lf 2023543) (lf 2023543)) (lf 85767678558219))) (node (node (node (lf 10000375941) (lf 102260353220619) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 100062672257078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 891787497707929608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 104465954013246) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 126450683002891) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 1035930175990972474) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1585320401457315920) (lf 7674512144379207122956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935))) (node (node (lf 118759605059720) (lf 9371810766343270563868) (lf 118759605059720) (lf 118759605059720)) (node (lf 140200686117023) (lf 1026937269984608340) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676909) (lf 7305604288900155785236) (lf 15906676909) (lf 15906676909)) (lf 3506547)) (node (node (lf 15235080355) (lf 116555346772008) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1103466580496564236) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781943) (lf 765702106941571098) (lf 16577781943) (lf 16577781943)) (lf 100059182333963))) (node (node (node (lf 9740205138888510980100) (lf 105562176667712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 8412724203990356328502) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 7674593206973476683784) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522845) (lf 7010555472807673069606) (lf 3522845) (lf 3522845))) (node (node (lf 11879456905) (lf 1035953265466703883) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 954868681233039424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 7674539165976971395084) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 18143888236557) (lf 1035913683047989276) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 9371981933915436531796) (lf 175926223028272) (lf 175926223028272)) (node (lf 1958065) (lf 891813891221798932) (lf 1958065) (lf 1958065)) (lf 3506557)) (node (node (lf 56628540137507) (lf 7822239236948668891180) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 1103496271203270726) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 7674737332057157451802) (lf 2007229) (lf 2007229)) (lf 139646432772107)))) (node (node (node (node (lf 548883) (lf 837769595309211702) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 9150593961442522431532) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396644407632502259728) (lf 6493920521460625080328) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 972881979022753824) (lf 3195139) (lf 3195139))) (node (node (lf 95117487743109) (lf 125353386082376) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460911) (lf 9150449853951027707962) (lf 12953460911) (lf 12953460911)) (node (lf 1843421) (lf 7305766411889671651336) (lf 1843421) (lf 1843421)) (node (lf 3375405) (lf 909828291207708714) (lf 3375405) (lf 3375405))) (node (node (lf 5704425477) (lf 1026906483658653724) (lf 5704425477) (lf 5704425477)) (node (lf 105015911211163) (lf 9372062987713613070400) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563297027211302) (lf 1071946880663797772) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408225)) (node (node (lf 2214846491) (lf 837769590141796392) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 747687708163620886) (lf 2007251) (lf 2007251)) (lf 819740903148535836))) (node (node (node (lf 1597603) (lf 100064887128118) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 7822284278442500816950) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406036) (lf 8191029983444245594120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 855777398695116842) (lf 3195149) (lf 3195149))) (node (node (lf 1187979) (lf 1026937269984591883) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 1026922976333447226) (lf 12550824083) (lf 12550824083)) (node (lf 17114603743) (lf 8781650052977196253192) (lf 17114603743) (lf 17114603743)) (node (lf 3408183) (lf 7969885249331675054128) (lf 3408183) (lf 3408183))) (node (node (lf 12416376981) (lf 837755297430192156) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956091) (lf 1117015860944044104) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040039) (lf 7453340366678639755276) (lf 2040039) (lf 2040039)) (lf 3441003)) (node (node (lf 53330676293661) (lf 1144019866924613672) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457193447558) (lf 1144050653250650218) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447)) (lf 1035913685262712860))) (node (node (node (lf 1105927) (lf 1035930177937129530) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 8265096208204882935862) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 765702105733611528) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293463) (lf 118759605174360) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 139646433148939) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1144016568390074426) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212113) (lf 828744804203675660) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 1071975470918910040) (lf 3506497) (lf 3506497))) (node (node (lf 32437539397651) (lf 1035913683047874588) (lf 32437539397651) (lf 32437539397651)) (node (lf 140200551866543) (lf 1144030862041071700) (lf 140200551866543) (lf 140200551866543)) (node (lf 69826438291535) (lf 101165002129428) (lf 69826438291535) (lf 69826438291535)) (lf 3424633)) (node (node (lf 125905692565637) (lf 125351037157416) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 1103475377529241626) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 25233924214) (lf 828753601236353050) (lf 25233924214) (lf 25233924214)) (lf 9060286504))) (node (node (node (lf 9731907717) (lf 1035933476472012864) (lf 9731907717) (lf 9731907717)) (node (lf 12819226795) (lf 9371954895824997842998) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007636) (lf 7010528434717234380808) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277089) (lf 936849888703545382) (lf 3277089) (lf 3277089))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1026926274868330560) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 765688905285763084) (lf 15504007331) (lf 15504007331)) (lf 3260753)) (node (node (lf 1279039888305635340) (lf 8412724189696705167388) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421881) (lf 1026943867054456918) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906513073) (lf 7674737328758622568468) (lf 15906513073) (lf 15906513073)) (lf 3408255)) (node (node (lf 88859811120685952419553286) (lf 8265006130714777223212) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 5534653800828964536328) (lf 7449731143) (lf 7449731143)) (node (lf 134156258083004) (lf 111061680865312) (lf 134156258083004) (lf 134156258083004)) (lf 837764098019508268)))) (node (node (node (node (lf 1138821) (lf 100064618414134) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 9371972904725949218860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 7969660047360073564168) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 972888576092618784) (lf 3350935) (lf 3350935))) (node (node (lf 774698310208405636) (lf 9060565064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953460881) (lf 1026922976333332538) (lf 12953460881) (lf 12953460881)) (node (lf 15101304989) (lf 8191210127429340741640) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 7674737340853250474026) (lf 3506477) (lf 3506477))) (node (node (lf 14295474325) (lf 6862963500321660567580) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844155546) (lf 1035944469373550664) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577847527) (lf 7305658327697637818380) (lf 16577847527) (lf 16577847527)) (lf 3539297)) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 6778691657) (lf 9371981940512506298464) (lf 6778691657) (lf 6778691657)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603)) (lf 864776894657298443))) (node (node (node (lf 1409359877) (lf 1144014369366392843) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 8486367065097252634678) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106587207) (lf 7305604282303086018568) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162383) (lf 999892586771234858) (lf 3162383) (lf 3162383))) (node (node (lf 1695889) (lf 116557561544788) (lf 1695889) (lf 1695889)) (node (lf 20669939732) (lf 8412724206189379584058) (lf 20669939732) (lf 20669939732)) (node (lf 17114587343) (lf 738671712144621580) (lf 17114587343) (lf 17114587343)) (node (lf 3391803) (lf 909831590682116158) (lf 3391803) (lf 3391803))) (node (node (lf 14564139159) (lf 9150422815860589019164) (lf 14564139159) (lf 14564139159)) (node (lf 96114251527134608856825886) (lf 1117018059967332424) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 58830516477995) (lf 8191246158425383026700) (lf 58830516477995) (lf 58830516477995)) (lf 3244399)) (node (node (lf 1335331) (lf 125351037042728) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 134702523547656) (lf 5973286983) (lf 5973286983)) (node (lf 7986798679) (lf 765696601867157530) (lf 7986798679) (lf 7986798679)) (lf 85771235967004))) (node (node (node (lf 581639) (lf 102263910383674) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 9150539923744552026166) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 909817293809729544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 936857585150722118) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 1035951066443415563) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 1008911876090298432) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709958095064) (lf 8781325796003048243212) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211591) (lf 7969930293024530235454) (lf 3211591) (lf 3211591))) (node (node (lf 10671595675) (lf 8265096193911231774748) (lf 10671595675) (lf 10671595675)) (node (lf 7084410014100092207262) (lf 9150593983432754987092) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114718415) (lf 972858889278324756) (lf 17114718415) (lf 17114718415)) (lf 3539321)) (node (node (lf 125355399856260) (lf 1035953265466703912) (lf 125355399856260) (lf 125355399856260)) (node (lf 614413) (lf 134703463301190) (lf 614413) (lf 614413)) (node (lf 16712130745) (lf 7453250302382673575962) (lf 16712130745) (lf 16712130745)) (lf 123154362794024))) (node (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 9371972910223507357750) (lf 16040583343) (lf 16040583343)) (node (lf 14832787659) (lf 7010555456314998652936) (lf 14832787659) (lf 14832787659)) (node (lf 3227943) (lf 7674701309857208188966) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 1117019159478976523) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8412724209487914467392) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 936825693675978764) (lf 15369789605) (lf 15369789605)) (lf 3424597)) (node (node (lf 103914386186389) (lf 8486529180390187106332) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624304824) (lf 1035953265466703958) (lf 106115624304824) (lf 106115624304824)) (node (lf 974947) (lf 7674755343157132083220) (lf 974947) (lf 974947)) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 1026915279751938092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 6272523563778688778248) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544902529086) (lf 936839987327189024) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 954857684640038923))))) (node (node (node (node (node (lf 155653) (lf 1008900880973791243) (lf 155653) (lf 155653)) (node (lf 162730942472230) (lf 8486457131592242069548) (lf 162730942472230) (lf 162730942472230)) (node (lf 14966972615) (lf 7674476113383164837896) (lf 14966972615) (lf 14966972615)) (node (lf 140203773386943) (lf 891809487940616224) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1400971) (lf 116557292929096) (lf 1400971) (lf 1400971)) (node (lf 26941055115281) (lf 1144014369366818870) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966939803) (lf 855785093397463048) (lf 14966939803) (lf 14966939803)) (node (lf 3457321) (lf 8191246172719034187814) (lf 3457321) (lf 3457321))) (node (node (lf 12013723795) (lf 139647305891946) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 1026926275271098432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 56631493189671) (lf 101166076755980) (lf 56631493189671) (lf 56631493189671)) (lf 3490135)) (node (node (lf 846763051944411276) (lf 9150620974244193681436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 1117019159478976598) (lf 581699) (lf 581699)) (node (lf 1007667) (lf 828747003898052630) (lf 1007667) (lf 1007667)) (lf 9060286475))) (node (node (node (lf 1335431) (lf 100061329932299) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 837769591081353270) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 101166211170342) (lf 3178761) (lf 3178761))) (node (node (lf 647185) (lf 116557292945492) (lf 647185) (lf 647185)) (node (lf 417811) (lf 954865381355978810) (lf 417811) (lf 417811)) (node (lf 53332690001951) (lf 8191246156226359771144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375413) (lf 936849889374634032) (lf 3375413) (lf 3375413))) (node (node (lf 10256777031044682629126) (lf 7822239228152575868956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 125351037157448) (lf 12685107357) (lf 12685107357)) (node (lf 15503777959) (lf 7453250294686092181516) (lf 15503777959) (lf 15503777959)) (lf 3539301)) (node (node (lf 6375858207) (lf 954865381221548072) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 9371981942711529554020) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040053) (lf 855785094336987158) (lf 2040053) (lf 2040053)) (lf 954848888546885643))) (node (node (node (lf 9463472261) (lf 954865381221548043) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1008906378532159542) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 792708304429383688) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 936845490522816560) (lf 3326223) (lf 3326223))) (node (node (lf 1433735) (lf 1144030862041055243) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1026922976736215098) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018337) (lf 7010429357724455305228) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162431) (lf 999907981276201030) (lf 3162431) (lf 3162431))) (node (node (lf 101165137297544) (lf 8486367050803601473564) (lf 101165137297544) (lf 101165137297544)) (node (lf 140200686117051) (lf 139646433312840) (lf 140200686117051) (lf 140200686117051)) (node (lf 109412288176132714901618730) (lf 6272586620770541846548) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359091)) (node (node (lf 15235063971) (lf 1008922871206674472) (lf 15235063971) (lf 15235063971)) (node (lf 5973352521) (lf 972852294557827080) (lf 5973352521) (lf 5973352521)) (node (lf 16712130743) (lf 936833390257373210) (lf 16712130743) (lf 16712130743)) (lf 1144000076588236828))) (node (node (node (lf 1122313) (lf 1144016568389681163) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 100062672371766) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 7010510420318724866056) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 8265096213702441074752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 7010456379322219577356) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 6862900449933387776138) (lf 9371900838335818137628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371806279240076607646) (lf 9371972926716181774420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1958125) (lf 8191102047635353419796) (lf 1958125) (lf 1958125)) (lf 3416479)) (node (node (lf 30239724216359) (lf 136347495776296) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 972874284790382640) (lf 5436465223) (lf 5436465223)) (node (lf 1007675) (lf 909828290133966874) (lf 1007675) (lf 1007675)) (lf 136348502523944)))) (node (node (node (node (lf 286731) (lf 1116987273641295883) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 1026915279752052780) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465225) (lf 666607513789169672) (lf 5436465225) (lf 5436465225)) (node (lf 140203706269886) (lf 114361557975072) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 3020005381) (lf 123154362794056) (lf 3020005381) (lf 3020005381)) (node (lf 11215908654132681310224) (lf 8265006138411358617658) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122060556288154) (lf 972878683709308936) (lf 122060556288154) (lf 122060556288154)) (node (lf 3260715) (lf 7305703380186586021930) (lf 3260715) (lf 3260715))) (node (node (lf 7748434236364146507923) (lf 85766739132444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 9371981922920320254016) (lf 103916399583387) (lf 103916399583387)) (node (lf 13208400242012121219142) (lf 936838891842437132) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277151)) (node (node (lf 8117414155484147122316) (lf 9372062967922403770396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 1144050653250650198) (lf 14161600707) (lf 14161600707)) (node (lf 13651140118577370775602) (lf 855766396733489174) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 85770966990876))) (node (node (node (lf 1597579) (lf 1026920777309929483) (lf 1597579) (lf 1597579)) (node (lf 164929965760524) (lf 8412553067204515938358) (lf 164929965760524) (lf 164929965760524)) (node (lf 5973385237) (lf 7305586267904576503816) (lf 5973385237) (lf 5973385237)) (node (lf 3293449) (lf 972868789983707174) (lf 3293449) (lf 3293449))) (node (node (lf 647199) (lf 1008922871206674443) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 9150539925943575281722) (lf 12282388643) (lf 12282388643)) (node (lf 12913288357932668928030) (lf 8191291192222633558024) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506485) (lf 7674701315354766327856) (lf 3506485) (lf 3506485))) (node (node (lf 12282224791) (lf 9150404801462079504412) (lf 12282224791) (lf 12282224791)) (node (lf 864795044787617948) (lf 139646433149000) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870067985174806694) (lf 909828289194442764) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 12819095703) (lf 105558888153128) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1117019159479009382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523817079) (lf 999900282413105174) (lf 8523817079) (lf 8523817079)) (lf 1008892087498440732))) (node (node (node (lf 11074117765) (lf 102263910219834) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1116992771199664182) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 909801896485847048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 108864000524358) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 9150620990736868098106) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457315872) (lf 7969660049559096819724) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408193) (lf 999913478834339920) (lf 3408193) (lf 3408193))) (node (node (lf 118759605043336) (lf 954848888547246108) (lf 118759605043336) (lf 118759605043336)) (node (lf 105015911309487) (lf 1035944469373567060) (lf 105015911309487) (lf 105015911309487)) (node (lf 1957999) (lf 7674539170375017906196) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 12013887651) (lf 1117009263874179112) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 76974068596748) (lf 1663051) (lf 1663051)) (node (lf 1144050661371723958) (lf 792723704705843226) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 102263641554984))) (node (node (node (lf 79791760605864921497911300) (lf 105558888153099) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 8486511180285328752694) (lf 12819243183) (lf 12819243183)) (node (lf 15101272277) (lf 8191102041038283653128) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 855785095410728998) (lf 3178785) (lf 3178785))) (node (node (lf 14026940553) (lf 125351439925259) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 9150539929242110165056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 7969687071156861091852) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 15944730714125) (lf 85769021210652) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 1117009263874359380) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040730801) (lf 936849887495585812) (lf 16040730801) (lf 16040730801)) (lf 3539325)) (node (node (lf 56628540203047) (lf 8412535047308448284716) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 972886379418288198) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 7969885237237047148570) (lf 1941725) (lf 1941725)) (lf 819749693805658123)))) (node (node (node (node (lf 548899) (lf 837769590141796363) (lf 548899) (lf 548899)) (node (lf 102816082665643) (lf 8486529189186280128556) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 828743704423596040) (lf 15101206735) (lf 15101206735)) (node (lf 3227907) (lf 936857579513495584) (lf 3227907) (lf 3227907))) (node (node (lf 95118293082253) (lf 125351037042699) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 954865381221662778) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810645) (lf 7453340364479616499720) (lf 1810645) (lf 1810645)) (node (lf 3391789) (lf 972878685991010346) (lf 3391789) (lf 3391789))) (node (node (lf 10182981046450943836164) (lf 85769020833820) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 116554004594760) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911075) (lf 6272640659568023879692) (lf 16040911075) (lf 16040911075)) (lf 3440993)) (node (node (lf 2214846487) (lf 864791188308672552) (lf 2214846487) (lf 2214846487)) (node (lf 1017928978064261315) (lf 9371972933313251541088) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 2007219) (lf 765702106673135638) (lf 2007219) (lf 2007219)) (lf 819740903416971292))) (node (node (node (lf 7158066364012550996100) (lf 1116992772206690358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 864791189785149494) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109332) (lf 693629111553441800) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244301) (lf 909820594223661098) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 837769598262853778) (lf 102261695627322) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 7969930285327948841008) (lf 3424567) (lf 3424567))) (node (node (lf 14563860629) (lf 837755298369716252) (lf 14563860629) (lf 14563860629)) (node (lf 69823350956087) (lf 1144037459110920264) (lf 69823350956087) (lf 69823350956087)) (node (lf 2040037) (lf 8781505939988143390732) (lf 2040037) (lf 2040037)) (lf 3457387)) (node (node (lf 10625612834976808796176) (lf 116553870278696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457663250566) (lf 1103463281693196296) (lf 126457663250566) (lf 126457663250566)) (node (lf 8523800679) (lf 7674755344256643710998) (lf 8523800679) (lf 8523800679)) (lf 1035913683047514123))) (node (node (node (lf 73735) (lf 1035930175722176523) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 8412670160794827784246) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 792723703497883656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 122058140057694) (lf 3326231) (lf 3326231))) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 9372062984415078187066) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025179345) (lf 7305586270103599759372) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522881) (lf 1071978769453793374) (lf 3522881) (lf 3522881))) (node (node (lf 85231410240267290920763402) (lf 85769021095964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866527) (lf 8412724220483030745172) (lf 140200551866527) (lf 140200551866527)) (node (lf 13503516619794991923246) (lf 855765297221861396) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251)) (node (node (lf 94569074278532) (lf 136347495612456) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 1103492969715548186) (lf 113263322349706) (lf 113263322349706)) (node (lf 206716307161176) (lf 6494019610548032061466) (lf 206716307161176) (lf 206716307161176)) (lf 116557292929064))) (node (node (node (lf 79174032212100) (lf 1035933474257109003) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 14967087315) (lf 7305676339897124077576) (lf 14967087315) (lf 14967087315)) (node (lf 3326241) (lf 972878685722574886) (lf 3326241) (lf 3326241))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 105560230510656) (lf 16711622839) (lf 16711622839)) (node (lf 1035953273856082082) (lf 101164465258508) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293521)) (node (node (lf 1279038238836817932) (lf 8486511165991677591580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 123152416637014) (lf 106115691389105) (lf 106115691389105)) (node (lf 1712305) (lf 7969885233938512265236) (lf 1712305) (lf 1712305)) (lf 3441023)) (node (node (lf 88859811120685952352403462) (lf 8412580083304722071596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 5682227753418909384712) (lf 7449862223) (lf 7449862223)) (node (lf 2089087) (lf 101166210138144) (lf 2089087) (lf 2089087)) (lf 864785690750451723)))) (node (node (node (node (lf 1204357) (lf 954863185621057590) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 9150620983040286703660) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839167571) (lf 8191020976244990836744) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 972891874627551264) (lf 3449251) (lf 3449251))) (node (node (lf 774704907479523466) (lf 136348502523976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 864788446912544912) (lf 1035930175722291258) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 8781505937789120135176) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 7674755355251759988778) (lf 3522861) (lf 3522861))) (node (node (lf 14295408773) (lf 8264916049926136627228) (lf 14295408773) (lf 14295408773)) (node (lf 846779546229620890) (lf 116555346772040) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16040911047) (lf 8191102043237306908684) (lf 16040911047) (lf 16040911047)) (lf 3375461)) (node (node (lf 4228112411) (lf 1116992771199516712) (lf 4228112411) (lf 4228112411)) (node (lf 827477) (lf 1117015860944126048) (lf 827477) (lf 827477)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795)) (lf 85770967253020))) (node (node (node (lf 73733) (lf 864793387331960843) (lf 73733) (lf 73733)) (node (lf 97318390243469) (lf 864791191127326774) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 7674539163777948139528) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 101166882258992) (lf 3211535) (lf 3211535))) (node (node (lf 1302667) (lf 1117009264881107028) (lf 1302667) (lf 1302667)) (node (lf 2523156) (lf 8486511182484352008250) (lf 2523156) (lf 2523156)) (node (lf 17114587295) (lf 6124985642184786214924) (lf 17114587295) (lf 17114587295)) (node (lf 3440955) (lf 936853188446388286) (lf 3440955) (lf 3440955))) (node (node (lf 12416360585) (lf 9371783744745506291740) (lf 12416360585) (lf 12416360585)) (node (lf 96114251522628260181950494) (lf 1144039658134208584) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13355992209000575549514) (lf 8781541968785162420236) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3285391)) (node (node (lf 2886000675) (lf 126450682888232) (lf 2886000675) (lf 2886000675)) (node (lf 4899528713) (lf 855758704245981192) (lf 4899528713) (lf 4899528713)) (node (lf 7986798647) (lf 101165404782618) (lf 7986798647) (lf 7986798647)) (lf 1116978478555529244))) (node (node (node (lf 1122439) (lf 1116994971229945914) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 9371900852629469298742) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 936838891574001672) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 972886382169751622) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 123152416636939) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 1026926274868215872) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709958095056) (lf 738675010679554060) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227975) (lf 7969903275824812474438) (lf 3227975) (lf 3227975))) (node (node (lf 10537361555) (lf 8412670146501176623132) (lf 10537361555) (lf 10537361555)) (node (lf 9371810785588751548590) (lf 9371954912317672259668) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114718383) (lf 101166076821524) (lf 17114718383) (lf 17114718383)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 125351439925288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 663565) (lf 118758262661208) (lf 663565) (lf 663565)) (node (lf 16711884985) (lf 7674611231267590848538) (lf 16711884985) (lf 16711884985)) (lf 123151745089547))) (node (node (node (lf 352267) (lf 1116998268757737483) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 1035927976967716918) (lf 1450033) (lf 1450033)) (node (lf 14832787611) (lf 7305703361494888349704) (lf 14832787611) (lf 14832787611)) (node (lf 3260711) (lf 7969849215037097885734) (lf 3260711) (lf 3260711))) (node (node (lf 10403094675) (lf 1144040757645852683) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1008911876761583680) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 972854491231813644) (lf 15906676901) (lf 15906676901)) (lf 3490133)) (node (node (lf 103914386186381) (lf 1026906484061798428) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304816) (lf 125351439925334) (lf 106115624304816) (lf 106115624304816)) (node (lf 974931) (lf 7969930269934786052116) (lf 974931) (lf 974931)) (lf 85771235328007)) (node (node (lf 1035927981061849222) (lf 94565114118188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 6493884492663606050824) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902398014) (lf 999890383049900064) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 954857688331354156))))) (node (node (node (node (node (lf 286725) (lf 1026915279751708683) (lf 286725) (lf 286725)) (node (lf 162730472685576) (lf 954857686116761644) (lf 162730472685576) (lf 162730472685576)) (node (lf 16040714439) (lf 7969624018563054534664) (lf 16040714439) (lf 16040714439)) (node (lf 140204243271902) (lf 104465953177632) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1663115) (lf 116553870278667) (lf 1663115) (lf 1663115)) (node (lf 35737416572945) (lf 9372062982216054931510) (lf 35737416572945) (lf 35737416572945)) (node (lf 14161633435) (lf 891813890416492552) (lf 14161633435) (lf 14161633435)) (node (lf 3522857) (lf 7969930279830390702118) (lf 3522857) (lf 3522857))) (node (node (lf 14161207443) (lf 1144050653854679160) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 9150611986836148224064) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 65428391780423) (lf 855774098549620748) (lf 65428391780423) (lf 65428391780423)) (lf 3178841)) (node (node (lf 990878240020267148) (lf 9371981903129110954012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 1144040757645852758) (lf 614467) (lf 614467)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091)) (lf 116557292929035))) (node (node (node (lf 1597575) (lf 100064886964278) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458380) (lf 7822257256844736544822) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728659) (lf 6493929528659879837704) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 891803996690890790) (lf 3211529) (lf 3211529))) (node (node (lf 253963) (lf 116554004594699) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 8412670162993851039802) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701903) (lf 7969903241739952013320) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391797) (lf 972878686393663536) (lf 3391797) (lf 3391797))) (node (node (lf 10256777044239291965446) (lf 8264961085922410414108) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 126450683002952) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 7305703363693911605260) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 10671579287) (lf 1116994970222805032) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 1117018059967381604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 891813891356016662) (lf 2007269) (lf 2007269)) (lf 954848892238331932))) (node (node (node (lf 10000343173) (lf 954865384912748602) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1026920777310076982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317907527) (lf 101164196823048) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195157) (lf 972874287541846064) (lf 3195157) (lf 3195157))) (node (node (lf 1695879) (lf 123154362794070) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 9150611983537613340730) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 1071965575314260038) (lf 3244351) (lf 3244351))) (node (node (lf 118757323341960) (lf 864776897476165660) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200686117047) (lf 1144050653250650184) (lf 140200686117047) (lf 140200686117047)) (node (lf 1941733) (lf 828747003763834900) (lf 1941733) (lf 1941733)) (lf 3391859)) (node (node (lf 11476983971) (lf 1026937269984591912) (lf 11476983971) (lf 11476983971)) (node (lf 5436416009) (lf 1103463281961631756) (lf 5436416009) (lf 5436416009)) (node (lf 17114783975) (lf 972862187813208090) (lf 17114783975) (lf 17114783975)) (lf 94560953106443))) (node (node (node (lf 40134925950981) (lf 105562176553024) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449600047) (lf 1116992771199778870) (lf 7449600047) (lf 7449600047)) (node (lf 12691792317210438565960) (lf 7305658325498614562824) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3473693) (lf 7010528451209908797478) (lf 3473693) (lf 3473693))) (node (node (lf 11879456909) (lf 1144037459110920203) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 8412670166292385923136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 7305604284502109274124) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 1286173) (lf 1008892084881113116) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1035944469642133588) (lf 1581121) (lf 1581121)) (node (lf 16040960177) (lf 7305703368091958116372) (lf 16040960177) (lf 16040960177)) (lf 3441021)) (node (node (lf 56628003282983) (lf 1144050653250650152) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 134703463465030) (lf 6376005711) (lf 6376005711)) (node (lf 3113082) (lf 972878684917268506) (lf 3113082) (lf 3113082)) (lf 136347495235595)))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 1116987273641639980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 738671711876186120) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 118759604551712) (lf 3162371) (lf 3162371))) (node (node (lf 3020136461) (lf 123151745351691) (lf 3020136461) (lf 3020136461)) (node (lf 106114751783085) (lf 8412580091001303466042) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960373571738) (lf 999900281473581064) (lf 120960373571738) (lf 120960373571738)) (node (lf 3309867) (lf 7453277332776530870314) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 954848888546983964) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 1116998268758081600) (lf 105015911276715) (lf 105015911276715)) (node (lf 13208400242012121219110) (lf 972867688861466636) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)) (node (node (lf 990895282651824268) (lf 954857684640038952) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235342531) (lf 8486529217773582450784) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 891795194289324054) (lf 2023669) (lf 2023669)) (lf 85771235426332))) (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 8486340043499488362550) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 7674521149379438624776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 792727003911815210) (lf 3326217) (lf 3326217))) (node (node (lf 647215) (lf 1008922874092453972) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 9371900854828492554298) (lf 12282388627) (lf 12282388627)) (node (lf 12913288357382309134366) (lf 8781587002582412951560) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522869) (lf 8191210149419573297200) (lf 3522869) (lf 3522869))) (node (node (lf 819742003734659206) (lf 9371765730346996776988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1026943867054456904) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 936849886958714892) (lf 1892581) (lf 1892581)) (lf 3359083)) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 113263053914246) (lf 1144040757645885542) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495)) (lf 1008892084880637963))) (node (node (node (lf 11074183301) (lf 1008908580441292858) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 1144014369366540342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511405016791359471638) (lf 936823494652723208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 111063023779914) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 136347495612427) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 9371981919621785370682) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401054597152) (lf 8191020978444014092300) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440961) (lf 1071971072872398928) (lf 3440961) (lf 3440961))) (node (node (lf 1269787) (lf 85767678918684) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 116555346788436) (lf 105015911309471) (lf 105015911309471)) (node (lf 69826438324327) (lf 7969687075554907602964) (lf 69826438324327) (lf 69826438324327)) (lf 3375481)) (node (node (lf 15235113123) (lf 1144030862041055272) (lf 15235113123) (lf 15235113123)) (node (lf 7181295691) (lf 1103490769752735756) (lf 7181295691) (lf 7181295691)) (node (lf 2039929) (lf 101166076870682) (lf 2039929) (lf 2039929)) (lf 102258474024971))) (node (node (node (lf 9740205152082650513412) (lf 1008911876090232843) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040468655) (lf 1008906379203444790) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 6494019600652427411464) (lf 16711885013) (lf 16711885013)) (node (lf 3211553) (lf 891813892429758502) (lf 3211553) (lf 3211553))) (node (node (lf 14027202705) (lf 1117018060974129252) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 9371900858127027437632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 8781343810401557757964) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 18143888187405) (lf 1116978477548617756) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 1144030862041235540) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941713) (lf 972878684514615316) (lf 1941713) (lf 1941713)) (lf 3359103)) (node (node (lf 88858040197222780681601030) (lf 8486322023603420708908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 972891876976427088) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 93469494558752) (lf 1941693) (lf 1941693)) (lf 819749699509993516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769595577647158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 1026915280154820652) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206673) (lf 7305577260705321746440) (lf 15101206673) (lf 15101206673)) (node (lf 3285391) (lf 972886377069330464) (lf 3285391) (lf 3285391))) (node (node (lf 6346382602072256233604) (lf 126452897726536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 102260353335354) (lf 12953460909) (lf 12953460909)) (node (lf 1810589) (lf 7674701293364533772296) (lf 1810589) (lf 1810589)) (node (lf 3440941) (lf 999900283755282474) (lf 3440941) (lf 3440941))) (node (node (lf 14295408787) (lf 1116978477548240924) (lf 14295408787) (lf 14295408787)) (node (lf 855787295844221098) (lf 1008922871206674504) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007367) (lf 828753600296828940) (lf 15504007367) (lf 15504007367)) (lf 3490145)) (node (node (lf 4228128799) (lf 100060390408232) (lf 4228128799) (lf 4228128799)) (node (lf 696393) (lf 1035951066711900256) (lf 696393) (lf 696393)) (node (lf 2023651) (lf 792723704437407766) (lf 2023651) (lf 2023651)) (lf 837755296490422283))) (node (node (node (lf 1089541) (lf 1116992771199516683) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 8265006136212335362102) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098999269653364884) (lf 6272586614173472079880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260685) (lf 936842191987933226) (lf 3260685) (lf 3260685))) (node (node (lf 1302673) (lf 1035944469373550603) (lf 1302673) (lf 1302673)) (node (lf 2523186) (lf 1116994970223034426) (lf 2523186) (lf 2523186)) (node (lf 140202833862863) (lf 5682263784414951669772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522871) (lf 8191327243009885143088) (lf 3522871) (lf 3522871))) (node (node (lf 12416376969) (lf 8412553052910864777244) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705591) (lf 1035953265466703944) (lf 69823216705591) (lf 69823216705591)) (node (lf 16644882660) (lf 7674737324360576057356) (lf 16644882660) (lf 16644882660)) (lf 3506539)) (node (node (lf 10625756950164884652048) (lf 5771952168) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177349128326) (lf 1103464381204840456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523800663) (lf 7969930271034297679894) (lf 8523800663) (lf 8523800663)) (lf 85770967531548))) (node (node (node (lf 188423) (lf 1035930178205564986) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8486457137089800208438) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 101166076723208) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 130854233079918) (lf 3162395) (lf 3162395))) (node (node (lf 3288473613) (lf 1026943867054456843) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 954868679756546112) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709890961617) (lf 7453160222693544607756) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 1116978477548503068) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833775) (lf 8486511196778003169364) (lf 140200551833775) (lf 140200551833775)) (node (lf 13503584176538181550126) (lf 891794094777696276) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)) (node (node (lf 125355869642914) (lf 1026943867054456872) (lf 125355869642914) (lf 125355869642914)) (node (lf 663627) (lf 16443179172) (lf 663627) (lf 663627)) (node (lf 25233924184) (lf 828755800259641370) (lf 25233924184) (lf 25233924184)) (lf 116553870016523))) (node (node (node (lf 1138699) (lf 105562176831552) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 1026920777712959542) (lf 12819226791) (lf 12819226791)) (node (lf 14967087307) (lf 7674611221371986198536) (lf 14967087307) (lf 14967087307)) (node (lf 3162407) (lf 999900283486847014) (lf 3162407) (lf 3162407))) (node (node (lf 1812111379) (lf 126450951569419) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 1116998268757917760) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 855760899175350284) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 1279039888305586188) (lf 9150593952646429409308) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557171377) (lf 1117015860944044118) (lf 106115557171377) (lf 106115557171377)) (node (lf 130857723101360) (lf 8191246162823429537812) (lf 130857723101360) (lf 130857723101360)) (lf 3473791)) (node (node (lf 127005875298467) (lf 864785693569187884) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 630578716770140168) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 855775192826560544) (lf 69826438225983) (lf 69826438225983)) (lf 94567060275244)))) (node (node (node (node (lf 1335429) (lf 954863182198259723) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 1116987273641803820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1745107) (lf 8781316786604770230280) (lf 1745107) (lf 1745107)) (node (lf 3514795) (lf 999917870841004064) (lf 3514795) (lf 3514795))) (node (node (lf 774704907278172292) (lf 136348770959432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 102261695512634) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7453376393276635529224) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 8191264189316566958122) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 6863008536317934354460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 1117009263874179144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911015) (lf 828755799320117260) (lf 16040911015) (lf 16040911015)) (lf 3391845)) (node (node (lf 6375596059) (lf 1144014369366392872) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1144037459111002208) (lf 1630279) (lf 1630279)) (node (lf 1859763) (lf 7674593214670058078230) (lf 1859763) (lf 1859763)) (lf 85766739034123))) (node (node (node (lf 1409392645) (lf 102263641669690) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 9150449851752004452406) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 90169080545288) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 855780697230000176) (lf 3244303) (lf 3244303))) (node (node (lf 1433739) (lf 1117009263874179083) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 9150593969139103825978) (lf 1499191) (lf 1499191)) (node (lf 1144037465621381278) (lf 6272559594774731063308) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473723) (lf 972881985465417790) (lf 3473723) (lf 3473723))) (node (node (lf 14563844233) (lf 864776895194464284) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405495) (lf 1117019159478976584) (lf 106115691405495) (lf 106115691405495)) (node (lf 13355992209000575549482) (lf 8191327223218675843084) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3309935)) (node (node (lf 11208532131) (lf 136347495497768) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 1103490769484300296) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986667575) (lf 855768595756744730) (lf 7986667575) (lf 7986667575)) (lf 1116978477548142603))) (node (node (node (lf 1237127) (lf 1116994970222805003) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1008906378532274230) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332425) (lf 972867688593031176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293467) (lf 972891879727890512) (lf 3293467) (lf 3293467))) (node (node (lf 3288604689) (lf 123154631311456) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 105560230395968) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709958062288) (lf 6125012663782550487052) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260743) (lf 7969930297422576746566) (lf 3260743) (lf 3260743))) (node (node (lf 12550643867) (lf 8486457122796149047324) (lf 12550643867) (lf 12550643867)) (node (lf 9371810785588751548574) (lf 8486529211176512684116) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140203773452495) (lf 909817294615035924) (lf 140203773452495) (lf 140203773452495)) (lf 3219847)) (node (node (lf 125355869642884) (lf 1117018059967332392) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524299526156) (lf 134702523793446) (lf 182524299526156) (lf 182524299526156)) (node (lf 1121531563521802424) (lf 8191120065332397817882) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 125353386082344))) (node (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 9150620988537844842550) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832722075) (lf 7453277314084833198088) (lf 14832722075) (lf 14832722075)) (node (lf 3309863) (lf 8191210143922015158310) (lf 3309863) (lf 3309863))) (node (node (lf 12013707411) (lf 136347495776267) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 9150593972437638709312) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260004) (lf 747687707492532236) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539285)) (node (node (lf 121506572230797) (lf 9150611967044938924060) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 1117018059967332438) (lf 106115624272048) (lf 106115624272048)) (node (lf 974899) (lf 693636808134836246) (lf 974899) (lf 974899)) (lf 9060024331)) (node (node (lf 1035927981531652230) (lf 1116987273641525292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 828739306377019400) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388959) (lf 891806189405683744) (lf 140204310388959) (lf 140204310388959)) (lf 94567060389932))))) (node (node (node (node (node (lf 548869) (lf 1035922479140667403) (lf 548869) (lf 548869)) (node (lf 162730942472200) (lf 9150539918246993887276) (lf 162730942472200) (lf 162730942472200)) (node (lf 16040845519) (lf 5534689829625983565832) (lf 16040845519) (lf 16040845519)) (node (lf 140204243271870) (lf 108863999754272) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1155085) (lf 9060401224) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 7822284280641524072506) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060556353738) (lf 909828288926007304) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162411) (lf 8191327237512327004198) (lf 3162411) (lf 3162411))) (node (node (lf 12013756563) (lf 1144050653250650123) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 9371972915721065496640) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029808136231) (lf 891802895568650252) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)) (node (node (lf 990895282651873428) (lf 1116978477548781596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5033746499) (lf 136347495776342) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 747680004065984534) (lf 811059) (lf 811059)) (lf 123154362793995))) (node (node (node (lf 1204363) (lf 1008906381149601846) (lf 1204363) (lf 1204363)) (node (lf 164929965760554) (lf 837769592020877366) (lf 164929965760554) (lf 164929965760554)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 909818395200405542) (lf 3227913) (lf 3227913))) (node (node (lf 385035) (lf 116557561380948) (lf 385035) (lf 385035)) (node (lf 3691405347) (lf 8486457139288823463994) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701855) (lf 8781559980984648679432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424565) (lf 1071957878195994672) (lf 3424565) (lf 3424565))) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 7114244168) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 855785093665898508) (lf 135805726941383) (lf 135805726941383)) (lf 3408231)) (node (node (lf 12819095707) (lf 1144016568389681192) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1144039658134257764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007253) (lf 936849887629803542) (lf 2007253) (lf 2007253)) (lf 85770967367708))) (node (node (node (lf 11074084997) (lf 102263641784378) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1035927976699035702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 855758700152094728) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 1071953479344177200) (lf 3227925) (lf 3227925))) (node (node (lf 1433759) (lf 126452897726550) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 9371972912422530613306) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 936859785516154954) (lf 3309887) (lf 3309887))) (node (node (lf 118759605059732) (lf 9150449837458353291292) (lf 118759605059732) (lf 118759605059732)) (node (lf 140200686117039) (lf 1008922871206690900) (lf 140200686117039) (lf 140200686117039)) (node (lf 1941677) (lf 7010456383720266088468) (lf 1941677) (lf 1941677)) (lf 3424627)) (node (node (lf 12013854883) (lf 1035944469373550632) (lf 12013854883) (lf 12013854883)) (node (lf 5973286921) (lf 666609718919331852) (lf 5973286921) (lf 5973286921)) (node (lf 17114783927) (lf 747687708432056346) (lf 17114783927) (lf 17114783927)) (lf 94567328481320))) (node (node (node (lf 9740061023700435124228) (lf 954868679756480523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702699) (lf 1144014369366655030) (lf 11879702699) (lf 11879702699)) (node (lf 12691900407449987498056) (lf 7453232278088559411208) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 14026940557) (lf 1035953267681312868) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 8486457142587358347328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3440973)) (node (node (lf 18143888236565) (lf 1026906483659030556) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150621005030519259220) (lf 35738356162593) (lf 35738356162593)) (node (lf 1958097) (lf 855785094202769428) (lf 1958097) (lf 1958097)) (lf 3473789)) (node (node (lf 56628540153895) (lf 819749695013699628) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 108864000188486) (lf 7449747535) (lf 7449747535)) (node (lf 2007277) (lf 7453340374375221149722) (lf 2007277) (lf 2007277)) (lf 136348770959400)))) (node (node (node (node (lf 286739) (lf 1144008871808172043) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8412724198492798189612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223433) (lf 6124985639985762959368) (lf 6510223433) (lf 6510223433)) (node (lf 3187075) (lf 891817184522125344) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 123154631229512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 8486367067296275890234) (lf 11879702701) (lf 11879702701)) (node (lf 122059885199514) (lf 1071957875511640072) (lf 122059885199514) (lf 122059885199514)) (node (lf 3326251) (lf 891813892698193962) (lf 3326251) (lf 3326251))) (node (node (lf 5704491029) (lf 85767678656540) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276699) (lf 1144019866924957760) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400238163494748198) (lf 999889286625738764) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342687)) (node (node (lf 1302559) (lf 1026915279751708712) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1026943867457142880) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 999881586956828694) (lf 2007267) (lf 2007267)) (lf 774704906874748956))) (node (node (node (lf 1597587) (lf 1035927976698888203) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 9150422830154240180278) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269854716114) (lf 7969669054559328321544) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3178765) (lf 101166479605802) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 1026937272333533268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 1008908577555529786) (lf 12550824099) (lf 12550824099)) (node (lf 15101321423) (lf 8191327221019652587528) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 7674737344151785357360) (lf 3359031) (lf 3359031))) (node (node (lf 10134659209) (lf 7084387479601361141788) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 123152416637000) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711999717) (lf 7305766414088694906892) (lf 16711999717) (lf 16711999717)) (lf 3391851)) (node (node (lf 14966841503) (lf 1116998268757737512) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 9372063008604333998182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147479) (lf 7969885235038023893014) (lf 8121147479) (lf 8121147479)) (lf 1026906483658555403))) (node (node (node (lf 738671712145571973) (lf 1026922976333217803) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8707709976289488437388) (lf 954863182332723254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 972852292208558088) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 114361558663248) (lf 3277079) (lf 3277079))) (node (node (lf 1187857) (lf 136348770959446) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1116994970223198266) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025212121) (lf 8781316788803793485836) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473729) (lf 999917876880851032) (lf 3473729) (lf 3473729))) (node (node (lf 32437673631771) (lf 1026906483658915868) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200551866551) (lf 1117009263874195540) (lf 140200551866551) (lf 140200551866551)) (node (lf 61030076833871) (lf 765693303332274196) (lf 61030076833871) (lf 61030076833871)) (lf 3408249)) (node (node (lf 125905692565667) (lf 123151745466408) (lf 125905692565667) (lf 125905692565667)) (node (lf 7181262915) (lf 1103490770289606676) (lf 7181262915) (lf 7181262915)) (node (lf 206716307161176) (lf 6272640667264605274138) (lf 206716307161176) (lf 206716307161176)) (lf 102263909990440))) (node (node (node (lf 9740205152083120300038) (lf 1026926274868150283) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 9150593966940080570422) (lf 11745452199) (lf 11745452199)) (node (lf 16711950553) (lf 828755799051681800) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 909828290939273254) (lf 3244321) (lf 3244321))) (node (node (lf 936845489248239752) (lf 1117018059967332363) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953526455) (lf 1008911876090413120) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 90169348980748) (lf 15504007363) (lf 15504007363)) (lf 3244369)) (node (node (lf 1279039888305635348) (lf 1144000075715493916) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 9372062998708729348180) (lf 175926222913568) (lf 175926222913568)) (node (lf 1941681) (lf 7305766418486741418004) (lf 1941681) (lf 1941681)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 9150404810258172526636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 12349374496) (lf 1810621) (lf 1810621)) (lf 837764092583575563)))) (node (node (node (node (lf 1106053) (lf 864791188308672523) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 9150611975841031946284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751184) (lf 7674512142180183867400) (lf 123159329751184) (lf 123159329751184)) (node (lf 3318163) (lf 999907975236206624) (lf 3318163) (lf 3318163))) (node (node (lf 702640716170477700) (lf 126450682888203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879686289) (lf 1008908577555415098) (lf 11879686289) (lf 11879686289)) (node (lf 15101305045) (lf 7969849198544423469064) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 8191210146121038413866) (lf 3457325) (lf 3457325))) (node (node (lf 10537312389) (lf 1144000075715117084) (lf 10537312389) (lf 10537312389)) (node (lf 855787295844221082) (lf 1026937269984591944) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007335) (lf 7010510422517748121612) (lf 15504007335) (lf 15504007335)) (lf 3514795)) (node (node (lf 6375612447) (lf 954863182198259752) (lf 6375612447) (lf 6375612447)) (node (lf 827465) (lf 9150621011627589025888) (lf 827465) (lf 827465)) (node (lf 2023635) (lf 101166076837910) (lf 2023635) (lf 2023635)) (lf 837755301926486044))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 8412580088802280210486) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269854716052) (lf 828747002958528520) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 3293453) (lf 972870989006962730) (lf 3293453) (lf 3293453))) (node (node (lf 1433745) (lf 116555346771979) (lf 1433745) (lf 1433745)) (node (lf 20669939732) (lf 1144016568389910586) (lf 20669939732) (lf 20669939732)) (node (lf 140202833862815) (lf 666609712812425228) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359035) (lf 891817192172601406) (lf 3359035) (lf 3359035))) (node (node (lf 14563860617) (lf 837755299711893532) (lf 14563860617) (lf 14563860617)) (node (lf 96111964126363120197550110) (lf 125351439925320) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 7969885229540465754124) (lf 61030076604459) (lf 61030076604459)) (lf 3539307)) (node (node (lf 10625756967207516225552) (lf 123151745351720) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436416071) (lf 675614719150833672) (lf 5436416071) (lf 5436416071)) (node (lf 8523800631) (lf 8191327228716233981974) (lf 8523800631) (lf 8523800631)) (lf 85769020735499))) (node (node (node (lf 319495) (lf 102261695397899) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 954863183674900534) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 891802895300214792) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 909831589339938878) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 1035951068658057312) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 105558888218688) (lf 101717107859607) (lf 101717107859607)) (node (lf 1013431976714764496) (lf 7674521151578461880332) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 7969885257028256448574) (lf 3162439) (lf 3162439))) (node (node (lf 10404224882845061103626) (lf 954848888681562140) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551833759) (lf 1008922871877861460) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114718439) (lf 936830091722489876) (lf 17114718439) (lf 17114718439)) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432397) (lf 12349374587) (lf 5436432397) (lf 5436432397)) (node (lf 16712130777) (lf 7010528444612839030810) (lf 16712130777) (lf 16712130777)) (lf 9060401192))) (node (node (node (lf 106507) (lf 105560230330379) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 9150611981338590085174) (lf 16040452263) (lf 16040452263)) (node (lf 14967087259) (lf 828759097586614280) (lf 14967087259) (lf 14967087259)) (node (lf 3211559) (lf 1071957877524906022) (lf 3211559) (lf 3211559))) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1144019866924793920) (lf 136352328261814) (lf 136352328261814)) (node (lf 23891583074) (lf 891789696731185164) (lf 23891583074) (lf 23891583074)) (lf 3391829)) (node (node (lf 86322065875085) (lf 9371954881531346681884) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 1144037459110920278) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1007735) (lf 8781541973183208931348) (lf 1007735) (lf 1007735)) (lf 3506559)) (node (node (lf 819750800901554310) (lf 94563771940908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 738667313829609480) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902529118) (lf 891803990382395424) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 94567328710700)))) (node (node (node (node (lf 1597573) (lf 954863185889493046) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 1144008871808679980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 675614713043927048) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 765703207124287526) (lf 3547567) (lf 3547567))) (node (node (lf 139275) (lf 139647037456456) (lf 139275) (lf 139275)) (node (lf 450611) (lf 1116994970222919738) (lf 450611) (lf 450611)) (node (lf 53332690001999) (lf 7674737322161552801800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244337) (lf 891813893100847152) (lf 3244337) (lf 3244337))) (node (node (lf 47832446984211) (lf 7084369465202851627036) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559227) (lf 1144030862041055304) (lf 12953559227) (lf 12953559227)) (node (lf 16577781959) (lf 7010528436916257636364) (lf 16577781959) (lf 16577781959)) (lf 3424613)) (node (node (lf 4228112407) (lf 864793387331960872) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 9372063005305799114848) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691)) (lf 85771235688476))) (node (node (node (lf 106501) (lf 102259413696523) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 954863182198407222) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 747672307484590088) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 891809494249029680) (lf 3260687) (lf 3260687))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 9371954898024021098554) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 936857586492899398) (lf 3506491) (lf 3506491))) (node (node (lf 14564139157) (lf 7822284264148849655836) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405487) (lf 1144040757645852744) (lf 106115691405487) (lf 106115691405487)) (node (lf 13355992209000575352874) (lf 8781650055176219508748) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3342703)) (node (node (lf 11476967587) (lf 139646433034280) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1103496267042521096) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114800375) (lf 891797393312579610) (lf 17114800375) (lf 17114800375)) (lf 1116978478823964700))) (node (node (node (lf 1368199) (lf 1116994971498381370) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 1026920777310191670) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 6494001586253917896712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 999917875538673752) (lf 3375389) (lf 3375389))) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 1116998268757803072) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709823844560) (lf 6272586616372495335436) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293511) (lf 8191327255104513048646) (lf 3293511) (lf 3293511))) (node (node (lf 12550660251) (lf 954848890023739420) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588751483038) (lf 1026937270387376212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140203773452463) (lf 828753600833699860) (lf 140203773452463) (lf 140203773452463)) (lf 3375485)) (node (node (lf 30239321546787) (lf 1144039658134208552) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 101166210834470) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 855785094605422618) (lf 1040507) (lf 1040507)) (lf 125351036780555))) (node (node (node (lf 1155211) (lf 1144019867529101376) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 9371981917422762115126) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967005387) (lf 7674638242969750470664) (lf 14967005387) (lf 14967005387)) (node (lf 3326247) (lf 7674737338654227218470) (lf 3326247) (lf 3326247))) (node (node (lf 14161191059) (lf 136348770959466) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 9371954901322555981888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 765702106002046988) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 103914386137229) (lf 9371972895929856196636) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115490054320) (lf 1144039658134208598) (lf 106115490054320) (lf 106115490054320)) (node (lf 1007715) (lf 738675011350642710) (lf 1007715) (lf 1007715)) (lf 102263909990407)) (node (node (lf 8486322024707295297670) (lf 954857684774584364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 7010393326728413020168) (lf 14966972619) (lf 14966972619)) (node (lf 140204310388927) (lf 909820588183601184) (lf 140204310388927) (lf 140204310388927)) (lf 94563771711499))))))
set_option maxRecDepth 524288 in
private def p31255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412632b86d8a063017c81850478a1619f43935045870e40a27d1cfa3015d410e12d8f80a0831b64371c75d0dc53e9e0418267019918e602980af0c721d6c311806b000a1d1236dc297019918f60578fa70245001e05786390c7a1d6c3a586230db601a400383a4a07f017c13480cca05f014c817503d857e194281dc2bf1f8d1906057864120731c3439e8554a06b0f840298387206940de0299035877e0e9a819c0af0c7a3f2403550318a460eca817c00700d1190e32180aea05b014c091502b8a5a0762814c53707a13c062628f00a04f18e40574f838a5a07523a2cf8303dd19f63b187450b1518de04786370cf926461988990a04b0a541bd50239f921a7a810c4bf082d407e06b820104aa19427d7c36705153e3e26284108ca3014c328870d0cfa07b400780051f1d1946029862b0ca23eba7d1cfa303e13e460578f91036d407607b819900f60bec15f81532016193432c4f95802a02bc7ca86108d1b1c343464f9781063e5a80dc1bf04951b8636486e0a0331b1c386865ca02f012c11981bf03a518ee31d80ae9e0302bc2088f010c7140567f8836ea0273f2c0d95011852a092a7cfc1bd1f3d3f3e0268fcea01f014c068808f00d240367e48632a01703dc090420d85f608327bcc05f1ef140260d3826b06bd401e03d820c8d4b1d8c352500585020dba801c33106d14006086844f02893ffe3b886b98ec61ae27fec05301ae064c0d981211ff719343374ff9834e09d41af4ff7889e13627fac68d0c6f1c3431b4ff381ca08ec14d4fb380fe039411d8fb29fe31d443664fef8ba23fb62f2874f0ec61d827f5c6a90d071d043414fe99eca0ada7f3c54b0a553f9617a83789ef309a47bc4fe39e52132a7f0c5ab0ba11d463a987509fbf19040574fdd85de0de237bc7630ded3f6e15082b68bf716d425085fa9fb30a8415a4fd7834e0d8a7eac4e30e393f4e152833506011db63b7876d1ecd3f461fd80cc8c33038c30c4fcf837a074a7e2c2a11f891a2610780af1f2a1a22343c75b0d0d3f360dd850703e519e63a586789f9719bc7e4c74b0c4d3f0602b82011f813f1e02a80af1f4e049a7e2c2b503920c0235bc76f0d6d3f0e15a8f659eca174204cc07f01313f0601c80668d4b1a9415a46318eba18c27bfcf7f05113bde2c585e51dee1d0a7dfc6210bf53ef63108f669f67012c04a4fa58eba1a227d1cfa50cf119d602b8fb28c3301fc02180948c2f1b8405786190c85183e33a867d0c1e185c31186df1f453eee31e80ae9f473e8c0354fb987063ede05783a70c7a3ed63a586da9f6706ec0f74fb1870e111c1d54faf80ce000c0904fad808e3c0a7d5c08507ea03327d4cfa7015d185630a80ae8c9b1d2c3264fa78c9a3e963a5863c8c2b185431f46a18c2e1a827d1c007074d19263ad86489f43019c7bec0af1efa188a7cfc27500be0b440fb465b8e76196a327c6d70cd5185630a864f0241025e03f80969f173e2c33a4f9d833204827cdc75b0ce93e66177837e8caf1d7432b4f97837e087a36bc75b0dad3e563ae863a9f2719ac0da4f919efa19aa33dc64f0e7619ea7c7c12100ce3e363248f8b8eb6188a7c4c66d0c8b1d7432241dd810607727c3c6170cf93e163b8872f8ec61cba7c1c67d015e185c32041dd84e2086a0eac1d5003a07727c0c1bb03d90a1e1438f7f815e1a747bec75b0c713dee02f82751ef306f40fb4f77803e00c40e94f758b663dce2fc86218eda18843afc75f0bc90d7620184d686b70d74063835a9e8b03241af46b58aae181a30fc61f0d6907267a286b6838f071c0e485a09ee316fc7b7c46d1edb168c17a85dc8ba7174c3b64f6b8b5a173a7b4c10d02893d9e2d58f489ecb1d3c7b1c7630d49186e30d87510b9d3d863a8861b0d9a0da22e9c6210e9a174a7afc5b9074211227aec5c31eb7168c17985dc9eb306bc1af80cb09793d5e2e185a305e2177230ec7150c3a1b441b54f55838600ca7a9c4cb08361c4c7a8c6f908593d3e2db85fa8d5f1dbc3574f4d8dee1d8c3884f4b83620daa7a4c5df0bf51a9e353836b0c361b327a3c76d1e8b1dbc3514f43856e3c3e2f28f0f0d4d3d0620784c89e7f0a7c0f382c28e8f1d1c2c54f3d8cc61be63a986f89e7716fc30346ff8ede1bfa79cc31706320abc10c4f379e6e168214cc7530d4d0a4614c82910199158e2b185f09e6f00b401784f29e6b073413982189e670c9c2f84f3184e2085a797c26f04313cb62e78f2b89923ca63a887530e253c9e2db8333058507060e081bf06353c9618b831b1e47020c0df827104313c860df8231042d3c7e1a183169e3b0c8418d46c38eb61b0a78dc3250be10eb603083ac9e331b7478bc73b0c9d0ebe1d78f158a2a147c2d04f13817e03140194f118bca1c7c787c7530ec9070e0e081c30b413c3603083fd07593c2e20380cc9e1328341908ab49e0f168c2df85dc9e0b016c07480729e07016c0394f018eb61bb277fc05b01d601ca77ec05b07ee0eba77dc3f707593be62f283690ec21d8c3654ef78ede1d7a77ac27304353bce0e282168e3b174427b874f0ec61c72778c5e50d2e1d043b34eef8ede1db2776c5b10ba5108620f842100653bae2e98ee98afa0ad2773c5e3054a0cbc17f4ad99dce116422d8ad89dcf2b5c2318aee9487290c520846314b9290e22c845b14853b9657a8afd08ae2b7a771c1e70405) (ReplayFast.packedGroup 6 0x11642e3882f0b1a01e403b807b21d221cc776874f0cc21ae4773885321de17c424a90eca1df01e403b832321db1ecc875c1b102e143a646485bf11f211642e385a90b1a166441788c921d2214c18f8f1f0be2057424987b3116a106c2e7874f0dee043c21650e980f201ec15283050c361aea873c3f9082a0332872c07d00f6151447488f521c713942a04fd784e20c447eb46df80ae1b7c7da8f871f76002c0f750d58036074a19dc2fb067540d61d3903500d5320686a8c7904ca3202870c055088e1dac78c8126a1bf00f402a80d321ba1d84324862ea1bb05b404750db84ae0d9c19b50d98b4a076286bc25706ce3f7c3638336a1ab096412b8c9aa1a712640c650d180760eec1d390cfa06a01a2866c3bb078e3ac2865c1a50202058a849c08f212606d2809c367032a404a864c19f057e0482863c1630212121a2b2c5650be1149e1fc84bc8a4b149429385a0a18b13cc2d050c3893617c2860c5c70c090e361c6838b0b4142fe7c581ee847f08fc04c50bd8ab218120e0c1c103b142ee8058226a1730f9436a50b780ba06ac06650b586ea17c2859c3c900d242c631686f5082142be2b785f0a15b012404c50ab835609ac1b982d306b142a60658416a14f005c04b50a5835e0d62851c049012d4266072804b2131428617d819b02a5427e1948547049942761a080cca13709ac0d79050a13308ec04c4f0b835e3c2a84bc3830749425607c812c9fa306ac02e8fd0a12718c4336509188060ed2785c2791e15423e20183b2a11b3f2c0da508b88060eb2844c2a105fd421e33581b3210b0ad47b186cb06d1420e28d83b4a1030fdc20b507f8ada17c2121c243048217c283ec6030ac141ee35b875ea0f30af417b50778b4617c283ac04301c63c0a839c447024d3e4e36a8f92a0e310ac0895053a0a60d62837c02303a541b617c8358a0d7012c04b50698386076a82fc6130d45414e13c8604a08b0fdc1da50378086025a124c6d30bc9091612485ed048940b6301827906c140a6381858aa04f012c31ac0e7012d18ce07b81910c6618bc31a864d0caa19c4090815303660af417c836506b1407e0738098a01f012404e4fd38bca3f36369836a9f8b0b0c7dfc6af0d453ef631085f69f631d9438a84c885c70b8c2cc82ea8c6f01dc31b474580ae1d127d1c0571f453ebe2ef8fbe875f01841d7461787d2185a307c0590c1d083603d820c9f1f0f947c74f4f84ae3eba772c07d20512b6603e90448edf01647e6476b87d63ec23b4c5df1f791d9e03b900e8ec72b6477247618326417a039c06100e51d7603090528eb7064c81647538326407a3a5c3e3206d1d1e2f18fc48e83178c7e9473f809a074a39ec5df1e9d01ae029806a80cf014c033406d80a601b2034c05300d101be029806e8a8717842a1453f8bc214fa2a0c5e10a8114f62f0853c8a77178429d415380f2054a0f6c05703d9083e03d820e82ab01e40aa415780f2055a1d3c059074d023e03b808e874b01641d243ab80b20eaa1d4c059075107ce02b81f283df015c0f741f180ae07c2093c055024d048e02a8122824b0154092412180aa04821e8c07d07a117de2ef85f685ff178c17f43058bc60c12181c5e306050c062f183008bf3177c2fc473b8ea61d1a394c7530e511c063a987008d671d4c359471f8ea61c7a38bc7630ec11a4e3b186928cc31d8c33040158e960052383c74b0e0d191e3a586468dab1d6c813460d8eb61832369c6d50da51b0636a86c08d5b1b54356469b8daa1a6a342c6d50d0919a636a86688e2b1c5c38a47038e2e1c0a37dc7170df51bae38b86ea8ccf1c5c33347338e821cca395c7410e551ba63a086e88e431d0439046138ede184a396c76f0e591c963b787248d931b2439f470f8d921c3a37ac6c90de91c36386873c8e171cec38547098e761c22338c73b0ce118463ae86108bcb1dac2f247658ed217923b0c7610bc91d263b385e48e871d942f2458b8e92162a309c7430b15005630980148c23184400a460d8c1a0052809c0d700a6404a833c2fb0336097419b506584e20d0c10f504380ae410a7cec0f700aa3e72818c3f7206117ee2ef85fa9e6b020c79a4f2f81063cba798c0831e613c860418f209df7018477d409d80fe02720fbc05f03ed0f4e04283d283ff017c0ff41fb80be07ea0fcc05f03f107f602f81fc843f020c10f42178106085a10cc0830431086e041821a9de7020c779421d81060872218c5a7086104b602e812c812b01fc04a409b80fe026a27ec5a509f910de2d384368867169c219442f8b4e10ba21ac5a7086917762d185dc82c702040b143b180c20ec21d9c06107653c361c48f0c9e0b011c782506381d63eb27e8c2791fa141862758392a027404c033500b8d521a5e3a086968c4f189c3a5869f1f5d3f0606c8fc0830b0c941234183830a17bc0c14ffb8336402c7fd81b2a017066c02b82bf20150ed603083b49f03193436246c78e1a1b1a372c6c90dc919563ad86548c6f095406a8f81044618da82fc0f30241417604081a920a1413602f904ca0b706f40ec4ef581063bd282cc2730ac118fe1fc8574815f18fc0575057826a0bb280ec05720394156011801d00e5414e07683f701994146076892f87f2033248ec91d066624ba827c2210511413628e81f8888b1114825c4411ded40d636b86228c2f014c03e86172069)) (q (ReplayFast.packedGroup 6 0x20c04090111b911f0e1b883750f86088400c802903a6372c8e291c105f6354a3e1c221003200a40e980bd03ee01fc04187931b9633d417d8d05044638f23b4c2f5117e38c48e080850102122c6a7849d1a861e4c3b487c29a8733c41058d429a9f021404084b10915350e05e80bb010a020424584b106c646b46a94cf18106350c678816902d6353a678cd4300fe020c65e816719e1471603f808319fe05a46f651c3810a02042f885910919470647191a8a37f023466d51b588be44363b287430df64432718c07f0102060c0868d7f9fb61ab42f185e499eb38c46c982bf1c3d238e0428081092646d245fc85f106e371c3df8cf50922124c47188bf054a043c15b86ab0df643944674cf590be46e46bf8dc70f7e20dc15280bd0176021403f808109161234467841d117e46a408782b70d561bec87288e309620d8c484833519e9371e24a8dc6a37b10b415b91bb8d5a1bf26e5c07f0106020466d8dc90446372a8dac41d0919371e193807f010206226bfc7471b8e20dc05e8029010246d40fb8d7ea36b0884808c0190052074a6e3c837017a0064014880d0e8e07dc6e381d90a9240448da4dc7810235fe6e382bf1afd46e605d80270259144e28985a0a36f127439e51b5864a01fc00c808300523c6c86c824ca367151c12551b18e661af26a1c07f0106020466f8db902da350a8d7c7330a7946b64188335120546ae00c802903b123a6474853c8c3f187c2e850118bde17ac03f80832021468e2f18716a337178c8cd4d279a4e377a6a9c07f0102338e67a8ce2858b16c41624cf5a346354c0b58cf499c7338c6de42c5858a173c30fc61f0eb146a6013801902391da619a876891bb22e422f88dca34f01fc0408499031133a60b6816719d146967a887429a8f17bc1bf4ce39a8e05b467151a382ce05a46614cfb82d633ea693cd2702d238128d0c26f038a07e28cfc269232146764e2839713653dd62ef854d1ee9466e105875f0d6e0bfa8ccc1cb039a16828cbc5a1039a0c6a8cac7110995464e03d82531fbd46460de81f8a31f407c1948096a0830fa41c383ab20820f428c6c0f70c79462e03e83eb0da9462606a80dd17e9461e26184c71955461606c80db1c8508be072822f0131460e0d3831102c546062d985f8a2ff0f146b5517d880a0eca8bdc267043145e6133822d037e085a3b6c76d0e9945de8b780cd01020c6a8bac39b072a2242867cfed1dd90b2686783a485830b042be82c89feb06ec0478ff5200d054e0cc80f702a545ce1358358a01b088c7e0900d011d45c638a8764a0e30104838516f810609c4066516d81e603dc65a516b8a8e02628b4c6110c4918f602a863ca2cf088c8b2c1bb200d13be27791638b9216828b0c0cb0172415682a81f8a2bf0694080812ca2970ff48a54fa983263ea4092515d834e0c441388358a2b70c4479851598a7a0cb41048314a2af0a643665155867a0aa418a5153865a0de2896c1e71cd5449e27184f6a1cb106c228842c91f71c9438d48b5883622d247cc7150eed22d622885fb085a1be43b94853892e17c23d9c497085d1b9e07d8162860b1b9c47c866700f201dc18287b302e604344299133116923e63338077060a1ecc03c8173224e23e4236810f1169214e182912d0f651b9e37388fb0bbe1d92403c27106c10c16182849521c90c1603c807700f60ca4191880710a60a8418291518d7a453e34b8228a29b11a489950e5a24e23e42d190e50be1452e1c483b4a29319a40b951478a9217c289ec5a32279451620e842ea28715142f851418b4644fe194913d8a8e17c289dc5df0e9144e614f86ad056944de37d8764a26b0a7c15a5133892610da898c41d086944be1988302a24f449c3a886e711f6177c3a1512d80f201dc83d512b8ebe1cb429f512988be173a893c6e71fc223ea892c7490e661502891c72d0d2144863a885d0a23f1274244511d88aa444e889842ca1f301e403d90f8a237125488a51198cce1d9288bc711099144560ae8488a2271bec888c7570b9d443e2d585cea21b1d44216857b0b9d442e27684eb0065236620e84868db70a3c36d4873864217c2373c87311b212c437385970c0a1564248878900ea108c88583d30915442e2cb86050ab2156c30481a7112d44262ad8559112f033420a84da8dcf1b9c45a8395112d441e2ad80cc9193124425884da8dcf21cc46c84b109221b9c26d482f9fe20daa373c87311b212c437386050ab2156c30484910f1201d420a80cd034e1222373c5bf11f2171c41788c910e6236425884912212441c44b86e708b61d44776510988d6135a883c07d00ee10241ee510187ba102426d50fd823210c2877c66720f7043c0b94ee78d3608a247ac45521e523a6399874890e723d42f08ee700fa01ec474907b0bca1d7c334872d0a7e152c30390fd10e6125488048e991ea17848728ee700f201f403d85e50ebe19a4360872d0a7e1504871854b0b0e23a430383050b4a43f442985f121de21ca882c13f030d440e2f285770b9d440687487b2a1ff1d7c15086b7060943f603c807b065a0c0c1a18852a1f70a542ba50f985420c12872d0e50e5a23d42f0875ea1ef09cc87ac1bf0431438e03e807b21c543ce7f685cea1e3186c3314ee79dce23242df88f908b216a42e7874f0e5e4392876c601062d43a603c807721d53b9e46485bf11f2) (ReplayFast.packedGroup 6 0xf14030805b076e305240dc81b0fa5209e41382eb00c2016c6c391f305e6239c3eb85331eba47f46504f5d802e008c0ec80611cb60efc3e848e780c2005c01188e71eba0efc29981d91cb53d7602d8017004614cc0ec8c5c91cf14cc02f8017004607644738e2a9b0f209c00b802323ae397a413c8271eba361a842c29f2109361e6c382eb0786239a868c38321a13676030805f1c49361e17587dd00c2017c44584c71bee017c02e8887087e361a3eec06100be016c1de83c918c90bae8fb82f305d6209c3ee80c50166105c030805f00ba016c6348d9d23ea39fa901d2031116114c462520388a2117444348278fb21f4422b87d68fbb239c298882708ae231a175c2eb0fb947fe41882b48fbb017c00b80230a6607647158017004614cc0ec85310fba016c62e8e5d040247fa3eec7e1002e008c0ec80610fba396a900d023051147fe00b80230ae614cc0ec8e44903722cc0f3881a904f209c0f388d6a3e3031406091f0a3fb14c43e883a10fc1239e40c853111cd47ee41388d703ce1f628fcc06100ba016c6578c31087e328a8fbc2eb00b647cc64682eb23e601740308ecf1d8636ac8fac3c1087e221a463c8c71042079c3eb51f3818a03042ee91f18b7e12f2769c1f30cf6049a42ac05d00b630c415f8c9885d7176c17580c50182017c25e8e7505d6215406080c5097a176c0308ecb0ace3b0c2838ed290ab11b4298853310a947be199873d23db0da48f5c6d30ef147a624a815d030d479e15b82990e254796116829aa3c70d0c8f0c31f06f5477e24a85f0a3b3017c02e834f05520bb28eac2011c75239e0f3889485d716fc227846d0bb60bac8ea47dd8fae0e843e842eba3b216fc29885330fba40a488b82eb10ab2254459839911cd0bae0f3885505d5445e0308e4a90ab141c42a42eb80be017488b82eb10312156030805f00ba016c42a83a10c060bac41047dd8fa21f4c1cc87dca3bb018402d8c8523b7080474f511780be017444388831116225444885b90836079c2718819069e0ba441e829d0bc619f488b51d980be14cc7119029802e008c0ec4f5f8b7240a47af51d78a6607628eac6050ace3b2a8e9c05f00ba0d1417151d1818a473e0598416a39b18a436e83bf205e0e9286dc19521b5472e12a87448c1f183c0f751c9843e08648e3c2a9238b0c8418b51c3892a06328e0c38307720e928dfc26303dd46e678983b4a36710141da51ad8a46464283ec0b9016e41f28d4c5c70c0d469e12c80d51f75455603d807918ea0c4461d514980aa06847ef51378722168285fc25b03e542b6082812c8d1f42b433f420f841e1a3c856c6c90aa50f3e1e78552905f20bc2ea4e3d82f21b9a718c5a11c5b10041c883d29c3f1d24399853a9b9b1cb43514dcb863e45526e3c05d00b605126c9c05f03f200a40664d53863e17c26a7c5570b8a18126a2c587057115ee2bd857d237933be24c84da99af171c1a28608917317b41bd48ad8bda17ac0c490ad030d229e140822a911f0ccc1b5488988d644ca42acc8f07763b1240fcc61077639b240ace631cde14dc73b480d8f1a1da23f8c74305320ad23e7c46d0bb91e7e85f806a8eff118c879476981121e7c40a91b9017a02c403f8019005207dc3e787f103c6079c42a8f030a5a075c62a8d0301a2365c0408dcd010a393442a877f102a02f405d8075057e39241b181990be6155c3b48e548fe31fc4042807f0106398c68a8e6f0446399c2b987fb87aa39c23dfc6ff08951e7e3cf8cef0f3e1ee440f8089101a1efc04687fb041623fa3fdc07f0106347235ac5c50d691e7e471879f114e0e5444447f7810a020424a848a8f4b0f641ea8cd68f3f371c471879f111e0e54456479f91c61e7c3fd83950fed1e7e04488e30bc601fc041879f0f4a22e4046820b1a391e7e89b90e5021e0e543cf4cf5a2e2132a678d13721c933be0448085010212442468597104b11bc2ee481f8bc633bc471881f104a23d62d788f499df46e404485b10bc6179438b86ad0e9e3f6c2e7810d089e051a46ec08d045122fe2a5832d0c0d1fb66a88d4502d233023cbc4911a9d022617a88bf01121e5c3c687ed0b62178c7f74859856e1ab43ac85ce909b01fc00c80830052212e0ec824c908b13dc418c7210d511e5e04487f10f1b0c9403f8083052a46ca3bdc29f056d022617a88bf011220543bd83270f7221343c688310e9e1e5c422483180fe020424d811903151ee619391a68f2f1bdc193845f0e2e01fc0408581085a1254086818a8f27178442c478d9dda1164425477b8f2e238c8d48221003200a404681d300fe020466d8cb902ce33ba3b4c3ed0c810f3e3868fde811346e47188089079e1e348e08cf0879f00a4110801903a602f401481f7016200640418e1f0ed20f3c71647698102020c6e480bd005207dc67a43cf84023c0c62843cda2921792044c08905ea22fc10585e3106216c4249849111ba43ca045cf0f1fb102268dc82f5117e38c4110801900521da40e98e3d0f72372c05e802903ee021403f80750106354c71691c51c6633fc70f8ded1b2609543c9877b0f1a0f341e780890116064c07b81df1f2938f63dc8dcb017a00a40fb808319eb0dcc67a91c50f25372e1058d53906216c447188dd1a87173c3e1d1a30e9d1ee63e18d430416088403f8019005202048e185450f72075c8df4d438442))) (q (q (ReplayFast.packedGroup 6 0x65c1b88d6917ca17c45e78c2f8042005c235811c979f005c011832903a6445a1b8c0d709aa12fc030805d027e2f3c6a085f11b6a0dc42b98d65040235dc0b28c2e86e32f3c85a83711aca35ec6b74c2f80c202cc00b8095198a01746a08c2f01ae15cc1958d65040235dc81e81691ade0c246a44db580c201746a08c2f179e035c06180c11e360c842b98d6504021d4c81e82bd06b235ba6d7c0611aaa04fc7034d9d818a473c6b8c3c507761cfc0308ebf027e35c26bdc2bf0ea535de84680669ae70f141dd8d73183201842b68d709ae70f14030856d241132be02e805b032e068460f4c2f80be01846b0825504c635942b48d76983304fc39f48e78d5a0aea3eec3b9078e321239fc73f0042005c3ee8499092e306408e88e6983716bc2e74c198042005c08e806100b60ee41e38c148fbb47443ee48e780c2016c60c83bb1ae51f76268849d00c213743ee88e7078e32ba3eec49d09ba0ee41dd8c2e8e7f134424e873f18361f746bd8d9d09ae30ba6cecd7b093a016c1de843b09ae3ac26bdc06100b6127402e8c9f194230ac260843d09ae23123eec06100ba36bc3ee8d9d079236b4757843d1af536be02f805d07820efc7428db51b5e3aca814c0d90402095436a863d0c46000c0334daf888e35ee10087d6983747442688c17893a136239fc73f0ae6018460b8c1b1ae60f246b84c1b87820efc6bd4c1780c2016c60b8c148e7f134424e805b004636bc2b984d70e7e306c4738c2f08760ef4758c8c50986313260dc05f00ba306c1e083bf1b6a485422387d69837018460d4daf80c242bc908857307760f145f44c2f80ba016c6278ca9185e131422388c491cf1274030805d00b631246509187185610f446244d189a20eec4734c8d83761d12473cc8d09a2239c1e38d9d80c232be1e28edc8ceb096c33a473f84721cfa473c4d1191a0184657902911ce385406b805f1d0247dc01d8d9d00ce08042b990cc9b3b01740308daf1c2a064c06b805f1d02030c06086290ce206dc1b285731d621d4c1b382bd1dae12c41b04caf878e1342652c2011b39239e03083c71dbd1346646806100b613444738ca1180b0f0c64f48e780b60ee41db8ca889a340a44738c8d195e47dc2684bc18642058a268cbc109a2018402d8c05242248ac1dc8c00980b2f04030805b0ae630141dc8c7a980b016c043918900c2017401183b9007e30ac6248193180a424c110873f18ad3016030805b0042005c0b28169023a30e424087b297830314268805b004a2f049158c0507a60f64652522b8166005c915521b8cf207ba908c06100b62f041dc8bbc98a3030c02d80230442085c6288bf6a41b3d943bd4c5184463142657c06100b632bc1dc8ca2991b40a4473805b24224834269813f1919483690d83b711ce484402d920ca45305741548316915f45d41cb88aea437484491a88e6a3b3171c8ec5211a052239c1dd83c500c2486c2699210a437018409f9208a42304fc7615029a3ee4844814923111ad40a690883bb00b6486c296902918a9486e90d813f11cd486e90883bb242248a490d52318742231290dc0c50166016c1db921aa42348dc4739211089e47dc08f88df00c2017c02e813f078a48247368da51c0e23142b985af1d3e173c9188752a46f239c908923580c2016c09f8c84a423018402d921124523282908c0c50166018491483c5242148ce2be82b6a45347dc08f922911bd48c63a7922f9ec61dea916c2bf1da948a622d88c48fbb018402f8e810fba39fa60dce5b07923962473c061183648a44738d70a453016c0308c1b1aea01749129228a457463c83f5229a3ee306c02d8061182a017c6b085731aca489e10087d898370eec60d522589a6051260ec05b00be303c1318255183a15a460852238b9e184c3a64c1798320ef460b4c1b80b6306c02e8145243e134c910c8e7182d487e08f8471241710742498434a3ef0314059805b097e103c90591f7082e305a90ec6dd1f6a3c5c7dd8009024547de25f91f68fc7079c3f1521b882e32a2909c4e509ed47de06280b32416105c8fb48798f7606c443c51f7881e047c02d921323ee32a2909c05b081e483609f8c88a4174834909813f241548663718676a42f098481e52138776484a90ace2b1cba08042b98e44a427047c8fb840f023e018402f8edd1d0215cc75882011e55484620b8edca41f3d8c15d520d881e031405980610776105c6b84f2b8fc63cac2ea520b80c2103c8e8920987763afa8eec06100be39b42b991dca14f02cc8534dbfa41236fc0b58cf6a41305b40b38ce4a40f16242be8448a28716948a152058b5617da8fec23d053547de2318457119545a608f847098670c8c1af4bf5818a00941e94bdf83324632413c6a50e9d162e1d18c0b17de05a460443a387462fd40b58c32874705b40b38bf285d7098c12a8c8f0ad231da08fc2eb104e176c08f806100b60edc153c3c51909047e41391fd1032221c2de846d1106106c44585db23ee1e0c175806100be017402d80510fa214c429988951122079c2718e6d18c236645ef83a301b6047c2c5803b054e45a403451fd80ba209c2ed85d700be0ba414e888b08da220c44391f70d56017402d91f5056d40d60098005206947de02e805b0df643948fac10d028547a619191e8a3e70c9414a837e9ebb220c087879a9b0f017402d814291cf) (ReplayFast.packedGroup 6 0xd941b98ffb1da918ce01c805d00c236b402f8e7f01ae030c06080b31cb20a6c11d9179044234d474c808f203a18cc76a47ab832603cc06b86590caa19348648761053e421a3d0c40b05d60f1401080c102c60be4030805f1cfe1e84130825b1daa460c74c47a180c2017c73f80d70072005c0118e5903a6088411d822d1a6a3fd474c449f832603cc06b803900a2188c31286290c921b5432286710eb6044c0da8427097e127c8b4478f881a102c17580d70166018402e801702ca05b40b388011b5a34d46f48193012a08843c78fb31cb11e3e01080c102c60be402e80611b5a017c73f8eaf0f1e3f04100903d0c463b54343918322ca3a623c7c06100420954130825b1d52460c745456d881a102c17587a10ada059c1e280611a6a2f046f4456d881a17bc2b684db093a137c25f840b05d6035c01c806100ba1e3c4008dad0f56064c6bb4801878a102a3d5c3270652030c0598c0e8f4310342f7856d09b6127426f840b05d605b43c783c518291e3e227846b08de1e843d387bb083616bc2248703222115b6206840b05d600e40868c190f1e15b4043816d1002060c608840f00be018473f878b183a08045e682391d5d15b62068c190f1e0bac08680610ada060c6df8d35081e1eaa2b6c5ef0bd217b42058c09183a103c3ec856d216a235a60ec0611cb11e3e205806100be2f043c78d351a32103c60e92271a49307603085ef0bd217b406180b3216a0a6c11c8d0698330bac5ecc10d1b0d1e3e175816d178220042f6840b0072030403080211822103c60a816306420c2c3c78bd91d31305602f80611cfe030c059802306460ca419382171d32305414d8eae982b05b406b8039201930460c980d7018602cc84987ab1aee08841938c0f85362f342b6480185d6018402e8da51b5a334c2078800978303040598021002e05ec5e08094900317b4061806100ba008c0b687ab06460ca410b88011b422f661118bd8881b10340c9805d00c2065c6d882eb00b6043491291d0881b0314059840d082d077e32680f30ec2077c00a4c01a0f2437a5ecc5ef0bd201845e68bbd1c7d235e06180b323f915b665280611c7d1036175840d0ada016c086805d11ae051426a922a91af018400b802321b22f622b6c2eb021a017402d88d721a615b40a2846b179f0e543d048d788160bac06b80390cde3f24033866d0c6201842f685e90bde235c86e822123ba2ef45e68ca51c7d2f3600b906e977b030c05990b50535235e030805f1a323f042b98d24881b12fc20582eb01ae030c06080b300c200840da81b702ca05b41b2840d1b7e058c2b68321061234bc1b3829b1a4915b603082eb08161034248816d11ae0f1c69b84d30ad9235e0308bcd0be110360b290a68817018402d82eb00ba2ef461580f308162f3c6508c490326048c326866f081a235c64f84d5181e034c6004c0f89aa12fc02d806100ba30ac0c98bbd036a05b4600d22b1801235e25f805b00c20174615819301e6048c326866f0166005c06f88d6881b016c030805d18560bac2058c49032603cc091864d0cde474464f80df081e06d40b2816d1802016c03080b3002e0254110840d181e31ca206c0df00b6018402e8c2b032603cc091864d0cde192c7d2805f18ca0304010807b04b606ec31e9007081a0be40da816302ce30e2607c06100b6315c606c0b3002e08cc04a461180f606ec3084c0b8be60d825e7c05b00ba4002205c05b00c22f3c64f840b078632823c3c6470cb1102e1758787179e11ac02d806108163122604c0170046090c0e9440b80b6018464f80df00ba30ac0c980f300be3194457852d00a2102c1ca878511661f4c0f281e70c292f3e3c3805b00c22ef4175810d018a00946e384d5245630041e983d91939235e0da816502da025c6004787818a02cc20b878691a7166c21a478780b6018464f82eb00ba30ac6248bcf098a0f9406f819301e6017c632878700a20e5c469852d11ae47ec3ec82bd03ca18525e7c06100b60174615837119420bac086921e86e310f422b845b023e237a175c0c501660bac20b837100c2016c5e78c85076e32225e7c371179d301e030805b189a0edc6244bcf9832301a5dcc3b718d11cfe1db8c0289a30edc63f42eb86e21cfc17584d100b604fc60547fd80ee095406a864289a30bac1b8805b18890bae5e783710e7e1344030805b032e1ff45dc8c8507de0edc1c18c8909aa3024175922b17f90bae02d805100ee034c17586429813016c0308c8500ba309c22383ef0dc20eac2838567191d1ff61b8873f00c2016c3fe813f18291ff639f84d1093a0dc4604856d0ff9302626a813f180d2ece02e805b076e30b23fec3710e7e2ecc2688bcf0ffa17c2603c05b24412ece02d813f176515b62f5856d09b52f9602e805b176a0edc61684d520fd1ff602e805b0ffa04fc60347fd888e0fbc0cb87fd17ca17bc2f485ed00b6014400b80230bb604fc5f78c1d03a601dc0698f1b015e0bdc78b82bd02492f9600b80230482074a3fec447093a17bc26d83ef032e02cc00b918f0bde136c3fe857300b604fc60847fd81ba09545f280c100b600843fe8329064230bc0b18bef181201dc8c64be580b631441918c2f18192f3e1b8873f00be016c630813f181d0dc639f806100be0eec1b88e6d027e35821b8c03b07761cfc26880611ae635c46ce84d51b5e)) (q (ReplayFast.packedGroup 6 0x23541cd88aa916f17ac03b807b116d30360249130981702dc05c8219180f00c41e947df8bd601dc03d87df116f301c2a288eb04521a5414c839b116e10745fd47df80fa01dc03d85e10a8e30343ef8d231822012c04e85e51dce302a608c07b00fa38ca3efcc0d0a8e1a1c3ef80b7043206fc2b787c580fa01dc684854501c61f123efc547181a15143ef81d500ee01f46844c0f880e09cc06647df8d0e151404c801d0086012c10c82670f8b01f403b807b1c4e303c3ef8be50f89303e62c82011c8130362a285470bda01e403d83ff07a600c400f83910712120c0ed8dc900f201dc343821d043202dc138827301320c5c6768ce519ba1664283852b0609302e2f585470a8a20141cd87f91813107408c8434980f151c4044c038bca19a40b84c018b320c525fdc43517f3043415d4bf382ba1e825f8c1bd03ed2fa63a486e907b92f96114912321c52f3e15482e497830d148d44bbf84d207f25dec02d00360762003c007000200341644bb9837a07ea5dac59f05d12ece7c6806895c700e480948eda12a052a46bc0e70135183e81a860e918b06ec85f48a9809a047224fc49f19f6371242ac497086120062dc85af0b6a2eba3f0c31b045a3c923eccb17021e253a3e9c10f11691eae071903683af06fc0eb47a1883a12221b8c5ab06e11e2e1b18361063e0c6a3c2c51b23651a1e0e28f2e8c6338941008e3e8c230d7c86083588bd3126489f45d38ba62b8c22a8afc8ba7114422c8aea89a306f40ff44cf864e0de2206c5950b1e166c0e383a384d207e21cfc39f11521164451439f88be11544624095853e3bda028c507237d00562068051002a025406280b30776105c5d94051812a0eec02842eb840209547d0408f8c46019a028c3a300ba016c00a8095176a133c0ef839f09a22fc402e805b002a0e8c04a84d3186232bc1f78c1f05d600f4069816d00b6017402f8c2300a215cc61282550c7618c40478c2104422f32267c5ed17c90e8e04a801507762eca1bac6f70e2213321b8c5d30bed07a68b884cc802b2fd400a41df89aa17c200ac095081a1a1c1b885e906ea0bac07983a30f0a0fa41c380f300be016c0288041002a30fc6218c4704aa067c86482bf0c2a192c8c486111882405c61e4015808203cc02f805b00a2064c00a8c7918be432415f82610c96185430880d318da2fec80b8c52802b064c02080f3018a02cc02f805b00a2037400a8c6306ce095c2679021036d005606e819301e60314060805104aa3eec30a878103be00540f4844710aa134c25e86b50fc11e1602f805b00a2312c6338c7d1926064c06e8255057e18541f88567194d19161838f2087471034343837105d602cc00b8645231e0314059841709a611ac1d147818326037431e43a38bda17bc0608021002e008c45783a30612121c0b1859b06521cfe0e984fc8747043402d83a303062f3a322c40d06e20314059841709aa11ac83f85a5115d17a606280b3082e11ac1ca878489a301e403b807b0186030402d802100460e7c5f98bf90616085c1948162873f02cc00b918e86e31a1c04a805b06e20e7c03b80790e7e2f041db8c3a873f0dc404a86870f16016c1ba84d104aa301c06e819305d603cc028839f0f4217a41c180410c2117a602d8c7518b608c45e64371812a1a1c3c5805b06ea134412a8c19180e03740c982eb01e601443d0838300820dc42f484cf073e06cc308816502da31d439f8c0d18b517a602d802300f601e43c08c7518760bbc1bd90651fad0dc63c5825501ba030c02d802306ce32541b8807b22aa087c63a437180b601041c181930f1603cc028839f0c8a184463a85e906e10e7e325839f0c751e861db80948c670af48ae45e980b600840b28167230630ea267c66f0cd6193436a839f873e048a1bac687081a306404a82eb0ae6301c2ed84cf0ade016c2f485ef06ea235c5de86330e7d1e262aa83731815133e04a805b0d0e0bac60c840d0ae615a43d083f10f16141c2ed8c0704f603cc1db8383177e42bc3c4852d0f56133c223840b0f1f3c641d544cf812a0edc343840d089e016c65584cf0f1e3cac3ec47ab80b6005c03d807718ea08bc601478f85d6025434380510f1e0e5c47647a1876e32b23c4c0950d0e0bac60c840d0ae61e2c2ed8c0704f6014428387890fc223dc3c7c2630a0e0fc41c1804103be1ce42aa8fe10eaa1a0c103478b80be016c5dc468787760252319c221180115b63e9810f0f15127e0b6816719d51036175810d1b8d102e0d08153888e048a04ac40b00c2054c04a8e0300c215cc1e28e12812b0bac030805d02a63634079805f1bee102c06080211f82095431186870c924324707840d02ca025467b8dbf2306058c6fe82f922cd0256175840b02a60184206816500be37dc7e0862b0d42095410080d90166005c8278094881b018402e8d8d01e6017c6fb8fc10c4a191401c8371872a044a0a9c40b00c20174206878f02a60dc40c983c51b590dc620582eb01ae00e4030805f00ba200473f8dad1d5e03cc7e0820104aa188c6bb8649097e1d6c1b88edd0efa127a0a9c80102a61e3c2b6840d08160bac030805f00ba3afc73f8dad01e618cc1b28373245a3ff2319c0c301660a6c2a3806117d2477a0a9c27b0f1e103420582eb01ae0434030805f00ba016c02881430f42200473f8dad1bd21eac0a982f90c66) (q (ReplayFast.packedGroup 6 0x11f46788531073641be8378d3516f611445c7506f971a11445bc4cf1873633c45818b7b174e2e3c4bd841b03621284837919499e3178484a8af112822be40878cf0a12b08248498971209e259c4bf84a10ee216d47a48c23065a472449350938bc2043c2c24f5389423d4a3e9c39b0fa531ce2bd85cf0e9e3d8c639906ea11b25ac4c485af0bbe43ca3e9c215042635bc1e587d309223fdc74585e1211a043c4be8c5112cd42362f0908d16fa422620d91a48fa73a2c10487d31a323d467a88b909d172e945bd8d7112f51f4e10485e11d16043c3e98af119e22be23e9c2091d16043c844814d211a1f4c5d4832d0666472453b508d8bc24432844c5e121122e445be837507b60f32745ce8b12e142262f0810f221907a620781e889df0aa42775087836241e62508cf49e9f0e3c1e94ed99db20edc76b47d38fa62d8463e861a9a33117c22a8b7318fa2dc23e9c7d3176234645cd47d398fa3d3c3e98b90a0df1bdc216810f209e41961cd897aa09f178438b4d6f892a05746b74fcd9f9a1de2600cc010c1140de22a89649097005c011884aa06b0bdc0a1502d8bc21394788cf1109ed407614f8826a02f09e42ba4e1f8bc2139470f50158ace1812809cf3d21c92bee57d85cea01b169c4394eb3930e2c340d88eb2a003005444f4ffd802a226a432c01510c93fee6f8824e9feb16bc6254d0b8bc2342a6a2c2991a893fc613881a706bd3f062bc8f1e9f530cb47a44f8fa02a173a7c6c45916913d462288b7c9e9f31f45d44f2f8b6e0ccc2fc41c983924222795c5c50a553ca622a8461164d3c9622f8f2188aa2dca78fc45f21e53c662e7874f1ec61bdc63a4ef3a37610b2773c8270ba93b968788cae9d670cb41a78a811d631a9c3bd4e9d8bbe34022c2ccf70b0a1d0a74dc33d23913a6622a896a8b0b16147a84e8b8bc231f438b8cf712fa1d3c2bc91289caf1c5c3a1874f053248cc2e84e41836205d271cc5db188938d61a682e69c6745fc6094e278d460ad269ac4e719ed2c4e22c846316252bee907874e928b2bec5868af3128a106c69a4e1388920edc2644e0f8b7e42f26f4cde92179380e2d0830d0c1137fe304859923890dbe1b78ff10ba137f65748c7d15c935c620d8d709be3007c0ec4ded8c1237a62c685f09b9310042ba4dc588363592476c8ed029136d6149824e9b5f09241b64dad9e5213326d0c1c91fb11db63b685ce9b3b0e842854d8d89ce15342a14d77821e43921bac451021e06c41ba90e49ae7030c0194d71821e35926b7c4890b2221ca6b2c5af2239357622e8451164d186e5ab895f15d22dac5a68f4b0b5e116430d86cc9a83043c6834d3588be043c21686fd0da61ab47a5877b14751f4e4be87d316f9349637e86ad0ef534664c387d3170d34460e884fc9a17179467b86ad1a89342614c82b69a0f1d0c682c2990ef5340638b874f1fc133fe2f08c7d0e8633dc5a989710532161c08782b699f701547d44cf78bc24492676c2ef05c533ae198874699cb117c22888ca99bb16ac38e479b802a1e6a66dc015110532be0d8816e98cf32bc2f08c6719a72d2422b8b16995f2c6c22b8b4c995b3c0c0a14cab838a09bc10f4ca78b7e1822652c0fb0239327e22e845f08a22ca264ec57504e614b42b04c939ffe17e263ec5e118cd31d62168c738b120ada636c5e321fd319e2729124879b043c1e64c5f8bbe16ac8794c599fda1752628c5af21e5300e0d88c02989b17848954c4b88b243ca624c1b103d1310e0699092988306b4096463780ae18da61fc0db239930f603b91a69877035c0da4c398342438219dc25d0675185e06d86168ffb015c3fe4c31833a055a616c0e722d500f601e90dc841b09741064c2b81be3e3a613c0dd1e9d30961f68ee495b30fa456c476f84be1dba3b5c0590ed51d9e01b8766981b12546064bf389262fca611c3330e7930860d7902c983f039c8c7423f81ce08fa3b0c0550ec13076074807297ef0c7c78f440d8a2e1032322c2710c891e4e2f1879295c709bc7794237846e076a3e2c54703b61f1405c8c1901351f162a381db07a6306400f809c83b7302c45b809881531f14054807700fa151c2a281d51a1102a62a387c500ee01ec2a280a90172302c1e98031003e076a46ac3d300620e3c88a821c815302a43e2807700f6151c2a281d519fd076e0ed8cfe8153151c2f685eb0bce22dc83f80a8916f007400f88a18432032c1e940a99e0602a23efc5eb0c0a182c2cb8311091102a62a380a900621f7c1e980cb043502a62a386870a8a1f1404f80a9014e01dc10c81db019609cc13383d30712342c6838d1117ee33f468083bf0a0e080430747df8fbe1f1403c8077006206fc1e9840107fa342c6838d1117ee343c66d83bf0622182c68285f5114122ae283860e8f8b1f7c4558ae301ce17ac26d80e5116e151c03e807700f615143e28e9d1d3637fc262880317ca23523e2c0b7116e1a1c10c81bf0f892b8e2a38099009601f403d8e33013201240258043003a026c343821904e2099c0b2807d1c8231646ae8e271cae08045718df0981b057424548ab8fbe17ac60680b901ce0f4c018801f071e12242a38c0b013a05dc21a854503b622aa606c5eb0a8e026400e801f009630341e980cb07ea08644554c198bda17ac60ac15d182312242cf831a915717ac03d85451c7238d426d8ded098a) (ReplayFast.packedGroup 6 0x17842e9896115d62d644b585e48ba717842e98e9912ba25642d690f308b2255a2e9c5e115ce16b42e990f29d3317842f286ad12d644d4528496383623f4a043c36f010e436244bd0951699021e6b7836f0bc2021c4b189610b5643cc4ab845b1295021e2f08d6f06de0c84124896f010e2bac2f2896b16b2437c2d2902d16c1021e2f080870e2e1d3c44b90df0b4a37f65728ad5872e2b5244bcaed0b56173c2e9c5d315c1021e2f083210796225c24890df0b260c5419687651df21bac13d824b010e44024b5c6ad06da0a7415a48978bc2225c14e87f0912f17842f2871706da1d3c7f08b5a86df0c846b782491f820dbc6008cf11bda0d4c2bd889712d6043c4c389291e4a2bbe80e8eec92d724947598b9a924b3c9487f4897864209246b78fc106de30041a9857b1b5a37b46788085112e169443982f708fa0c6c14e8599056242f41e98025003e1b6c08e824b0f5624941ca8954924b3b9c227814a912f17842f287170d5a1d3c4a282b51dd60a7c22f89248af702142488de907a6009444b447988be43fa1b7c2491ade0dbc23c857b130e26242ef8e9918b1212e1fa84d68af735bc1908fc10af6124486f8c110b2616940af8315021e25ac685457b9736043c79090fe88f30dbc6b784790bc215ec24890df0b4a25147fb8c588af717844ba89770b5640dc87944798bc20c8412480850af611e41b783211ade09244b78afd021e43fc2e98aee88f317841908249010a11e42bdc49121be30442d2814d02be0f34043824b109615ea4b5d0ff089e115423084d707ea105444391768af7136c1fa86da88f317841b783211ade09244b783cb0af6043c23c8b9f0bca1d243568733056e161c29d852d0a9a2e5a23cc10f0bc211e42d58f1908aa25ac6838a5c92d7178419082a91e3a0c540a6832d079a37f477c4479821e17842f286ad056e16246b28b7686df35bc124836f08f2261c4c4845f0b56173c3a78f6312d644d4494496b930e117c2d585cf0e9a3bbc19082a9062a0cb42fd896a88f335bc190896f08f22c34587810f1f1d11e60d887d31762177c0878dff15020aa41b685e486df0c841248d6f12de0dbc23c4fc1816e032c14783d30496380e00f809692df0a546e4824704960f4c0258031012e02dc07390fb2056158223cc5e108f2262c2f2875f0d5a3bbc4b79135125525be19082a9062a0cb42fd896c88f3178422f90f30b5616bc4b7436f8bc209241b78479021e1d9437d90e515e911e62f084789bff0ccc758436d8cd21b4c0d883211e3a0c540a6832d21d60db46fec08704f6092a2bdcd6f0af637f41cd8b8e9bfb37f41cd8b909bfb17846d6903718b136b62f08b558bca043c473457b9ade15ec5aa8d0b87362e925aac45f211a1f4e22f910c8af709246b7857b0fa625161cd897c8fa70dbc3bfc39b16090dbe2f083210362179408786d30cd232bc0ba814d010e0c64125832d06dd15ee2f0845f18b111e608791b486df09ec1b64249841235bc19083cb0fa6169486f836f1a9e37f46f6887308f211f46ff832d0af6186c3bf8945049234d44ae49459a6a2b9a124c2491e951dfe69a8b5484931784124457b9bfe342c2bd89871736043c759457b9a1636b46788dff065a342c3bf827b128a043c2bd836914da48bc3654d0b9a9e08241e58e031a1643c274dc36b0a960cb43054e0384120f2c64e85e11a9e34d467b8fc112e5327610483cb1a151dfe67885a504260c846e483d3004a00bc1c88e030b32471423882f706a617fc8bb812d0aea03ac0a4436f8fa6169486f8215042635bc190853321c221cc296847d0efe2db45b5895f16ae2d942d5836f15d20a5474d8a57053e174488889c886df2db42d581b1193a09ec1b74c9d96da3274887c46316351dfe296853304120f2c3bf8d3516cd1dfe2f083cb1a6a33dc5aa85790efe2c62870d0e1221e44561ca8b40a21f1f4c87085a521be35bc8878daca2230dec3a681e7065a1abc1614f8f88be16ac78c457b821e117c2bd8f8ea21f3c94886c10f21ff15ec57d4dad872a254a64ecdc9193a10246d6910ea1c31f4c2d290df1ade14b41e582091a1643c410483cb1a1614b487050f19a6a260a870c5e11a6a26144b98f1f8b563c7a685c10f1a15437e24888729f1f117c0d88f8e9b930fd46e44ffb884a058424447d384120f2c3e98ffb18fa43761cb8b1aa1b32db4869ce9d16d542fe2c182b89ff70e6c3e9c3210fa637b414a8d6f1ff62d7c5d3897b021e42fc53a85b7219a2e9483b8491171e1dec35586fb21ca2dea866c10f24193fee19087d3042a08247fd50c188aa259a85fc321215d3fee2f0829507961d9462686eb0a9643ec20483f507ba0f4c0438ffaa15f0cf4853c2ef06ed37b61a18ded0c1211f4843c59917ed38c61fa83d28fa708246b7832107961f4c6788dfd1a9e38c463e839b16d62d94745c4e30b5a1c72718cd4f1c623a2c5af4e319c6234d45ae4e318bc234d44bc8d4114e537f62d185bf194e41dc302830d08f238c2678c34f18cf171c30445858bc216123e9c2091ade0c841e587d31bfa33c463e895f16da2d34843909516d641dc2488c6716ad425622d8b1aa10f16d42ef90f316d641dc248908716ad33c65b18b5f169234d42ef85b516ba179467b86ad0b0e14c45b090f3056e116c3ec47d3842a084c1048d6f06420f2c3e990770922))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd4042839b0129062e2f58c1911aa10043ef409599e2353c2a285ed0bd602540ae818b13ce04343bf90fe93cf17ac4f38c1922121f7a64ecbf50a8e17b4042860b180210042ad8c0b019928562df8ca71c1e18141e98e2d071e122418785a088531784043873f0a8a151c2f685eb07961d0c14c8fc1021e33c468c8e1f0a9618142df84288e7f021c2a28547079627bc39f90650a8a151c2f5839b174e285404685df021e1d243b286e90df60f745bd840921ca3e3a39fc39b010e15142a389ef0e7e25fc2f083cb0e921ccc30d8979193a14c44be473f8e7e021c2f685eb1f8302342f08749079a1a5c0a68c11041208a24b5c2091b951cfe1cd80870a8e25ac2f0854514321cfc2988a168e7f16ac39f496b87960e6c2f085450a8e28644b58a12916f172404286eb1b96121445b919909de00ca4fbc4a10bed27be2f585d31831279e0af83530912165c3044429821e279c3bd86ab0d5a1bec3ac842908363594216845313f910a6506842913ed279e08789ef13ce118487f4f8f89b62e3a7bac29f0b76184a7b5c4e70a9a3672792cf8d16a5384e38a87030b6a384a78fc4a11f5d384e20d84a11c253c6669290e49de7106c776cef30ef53ace22a8461164133fe3438bce98eb0a6437c8c748a77168c6a9442988c23bb21b7c5bf0c09021e043836f19fe16142148cf11a9e14ec5b28a5716be2116271884522693a6614f8ded9bda1aa415a453b99e20f2c6b78de90a7537b6272872109ed37a62f08e1f0e86152c14c86050b7e44d452c453b8bc2353c1e58b5d0a762d826b7c5e11a9e35bc3a18e1f0ea2152c30285a90ba135be2f08b5d14a616ec7f745858af62562214c08706de35bc2c29065079633c46b78d4f0852353c1cd85e112f214ec4be4429873602562f08979124e139c2dd829f0e860254879829908520ada6b7c495064630546f488d48b0b0dbc67f8cf1010e35bc087839b02ca285453a808d0ef6161435683d30bca00bc00f809d023a2f1a6d6c10f1e5243fa6b7c36f19e217842f286ad0736043c1ca877b148934663bd89ea99ff0c7c6f6453b89ce1d242df87330c0a152c29d49778b5a17421b7c36f12ee2db467f853321a533fe1b7897721ba2d7a4bbc36f079617844bb852d0a6633fc38b87490e9e1ccc30d8fe116cd33fe29985e116de2da42d685331fde2dba4bbc36f12ed33de025809c92ef2494425c84b079617843a487330c3640b45b0853116b9249642585e11a01212e8168b6286df0dbc60a8925109626242ef839b12f614cc68089869097021c1b78c15124a0f2c2f0884b0af60f4c296853312ee262c4b5898292ef16942f08585063e354c248847d06320cb438b874f12ee317c7ba845f12e525de4c2897708be3daa425c36f182a249467b85e10e921ccc1e5839b12fe25f430d884a99ef305464ec5e10736430462c4c15892a0c8c60a4925810e36b464e857b07a624942999114924b169408785851aa612444924c9d9b5a0e6c639c395166d313620d842c94030e3c89b496b8e921ccc30d49598b0a0f4a473c8e70bc91dfe22a845f16e11cfe8798461073627e22bdc031003e15ea2c2c0cb0172161230dc4e70a9a14ea2e9c1db0e7d135e191815d091216442f8436f810e174c1b784d70c361dfc5b6895f0bbe12541919077169a2dac2d7909521e51dfe10483cb18fa076c4ad84950e7f0c8c0ae81888c37135c04385d306de082439f82090796186a39fca0512b22db230dc5e118fa228450044d7810e174c1b782090796135c18f861b0efe1cfc4b58987131241dc2ef847d0dd624a44b7d1390bc925ae3bf894518fa34d4425c53112f11cfe26b877f0c36021c2e9836f0d0e3c3439f90648eff12540ae8d530b22122239fc20907961cfc24884950bc231f44bf8f1f12e11cfe6a985910b1a163c244815d18fa34d46268fe712f1186e26b80870ba60dbc45b81db02ca047464e810f07960e6c30d46eb863e0aa419e83168c3728545d385df011a17943b28ccd178a19a43758d5302ea0f7424884c5171d135e04385d306de1a1c1048f0d079625ac26b861b1a1631f467b8c4d12fa1384273854b092a05743bf8ba08c37135c04385d306de076c104861b0e7e419230dc495064605740c5861b021a43fa39fc5e10e7e31623bfc52b0b2e122226bc08712d6174c1b7884b0efe021c425896b0ba60dbc10484d712dd25ae605896b07a600c41c7821904ce09cc2ba8417092241dc185848892df28744ac8bb092d7032c2c2c29b1b91135e0b28209079625bc26b849119fd135e087868704120f2c2c29077061612244b5838f07a60fd423784d68b0b31f45c88ff70b0925be1e5820918fa178408781b112de34d42f286690a6205d40468a1292df178450b85e5011a19a40ba496b879631f478684890b2e166c1c7909320de0f4c200852a92b3177c450c08d1de208a2425c0870ba60dbc0b2810f18e61cfe230845504120f2c7948c7d1645186e22783cb09120e3c68c884b07a5174e016802f11410dbe45b836f006215ee1c8873e86df0f4c78981cd037e13f2124c0151031021e19080851ade0924043907708fa0c6418d82af05520dbc2bd8e0f07a6009400f86db23ae091a2bdcfc112de0d821b7c0b501920f4c00f809723ae0932043c36f064235bc1248fc1010e353c6008cf11bda0cb41a9857b0c36) (ReplayFast.packedGroup 6 0x45546088a75166e2d7c207829f09362fcc5bd849d08ae44c4264810d23cd30468aa8c73201a3bac2f09145081e45646089163889e3f028acccd318214556639902d072e2c6c604c49b181131ce806839b18e60e6c2f0915508ba103c60851559dd645164b78a44a27f0a6489a5139871a0ed289bd01f031144ae0648416a25314b45b351258742392a891cf61085944761688314a22f436424648078636201c18b51158b662c92775c34f1dd5444614091eea11b0d0c8464c118e2e1c440ae84950646132424e81891822076c2454f3986c23ce2881c5df0bc22ec2806c495201944061ff83d2a1f73d8442c50f1837e45ea875c5b11fdd1d662d284e922c515f63ac86ad0afa0ad286fc58305693f562d885ad14a90da614083689d6702ec7ea4c9f8b8e0bda589ceb3193e2c4c86f50e1a17e0c52759d0eb1d664382875cb4716b2116c58a50e19662114c5ba50df969e115c58e50dd87fe10041b750d987fe12f2869c323030d430618b8319010642fe15782b10065423618c8317010616648465087a10e421284ac34306f1424e19686088eb31d64881457d8b0615f4879508d86863ce418c82730c0d3cd618a8f350b413e260898f89036942161a18608a0df16ac42c50658b4a0abc27685a0a06f11642318b2aa03b139c2a691592301403619191429fef04640c64fe7a3da17e27eac0c7035e3ce2625c5b118953e3e0e181d29dd7170c15483231dd53d8608681869ea70aa41a783169df311447a94eeb862a1a1c7f34cff9b960cf467f4e9b8b5616c45414d099d3615dc2c18858993b3f84352c71d0e9e161c3524b0f8afa47fa15cc08709260ae420e8f8e8573021c7fb82b8943f11b421748b7821a1ba623691328573021c37482b909261074244815f0b4e354c64e8547029a2fcc45b8bb1130e3d8450e48b789261074244815f0b4e354c64e8bf3116e26242ef85ab0e860a64879844f17f244ca45bc493083a12240af85a71aa632740a68b0f0b4e124c6a98547083a317c50f808d1df23fec0b942b9810e2fcc37484930b4e22dc6788d09057227d62a388728573124c20e8489029a27d44c38b0d173628745408eeb053e0ae433149f59a9e3f544fa897b1d1626024fac493083a12240a6900d13e93f565c78e8b172934262a28fd4916f1ba40438bf309261074244814d116e2ec44c38b0d1736177c3b28667195e0434899844f1892103c5a048b7892610742448bf3116e2c3e227842e916f423445b8b0f029a124c684900d821a44c2684ccaf1dca342433148b7892610745ce85df116d27d67fd8caf02e602344fa4ffb8cc619a414c90bf0bc92c3e62f8b0e9ec3177c7b048319062449a374c0870dd23fde2368fc09fcf0bcc5e74f85866617ea68cc0e50ae9342e34383148f8b300c2cc852b0f8a1a1c13a831898070c6c18b827104312fa62d685af170922de3a18299085e10d4227810d246643ca374c6e9010e10742498c030b4e354c2a28bf30bc20f2c45b897d0e8631f415c8209053e372c49548b7810e300c374902d116d0ae614c8ef9057122de24985a71aa615142a385e1142e02341e58fc1167211ac5c8840f17d11ba660180870b4e124c6a9854517ea151c7fd8bf31a321ba42d5900d0b56124c20e85e10b4e0f2c3a1874905321ccc30d8979116e342c49346e9883a124c244815f0b4e354c64e854517e61ba268ccc03010e34642d384931aa615145fa8547083a12240a68ffb0bc20f2c2d585e50cd23fdc7f388b71f0a4036272871c9f0b3e144f54fe78bc2169c6a987490e66186c2f286690a8a151c8168fe69fef1d0c14c85ab1a171dec68590f29fcf3e145094d19883a124c244815f0b4e354c64e85450a8e05342f0902d1ec2286264ec3431939300e04384931a32300a7eac8730b0b15142c24eeb811a43aa74dd0f31b5b1d0c684c57d1a1134662a285850a8a4032601cc03010e2fcc7758d19072e255268ccc031dd634641cb8ade9a33021c20e84931f1e300c77583cb1a320e5c5984d19883a124c244814d0bc234640d887171c3e1b2c74d4c03810e2fcc6d6841d0926122477585e1142e2c144be814d1f1e2e440468c029ec31d9404686671ec13bae04385e10e860a643a88eeb1f83124c8a24eeb889e3baa7c7c46b085d3e160468f6182e63be608684349dd3151c6b74de9889e343a6d6c547010e35be249900c9a33178438b86cb0eca1c5433381b1195e0434218844f1892132c68c84a116fa387c2fa836a9a33103c5a24d0f821a44ca685c10d089e10c260cc1b1111d2d96249841d009a10d22bdc5450af528561408ef893df168c15485c30b41279e2a390fa92bf3d842e8494585520c72492c3332109212e2d68fee8fbf186c7c284288f8b07dc295471f8d5a3ba2374d02d12fd179e38f86cc885315342d985f687bb0a7c9114095836237fa043c3cb010e179c2f58545012a0f746a78cf1142a10a45af8b6514ae2dac2dd8fd4885335bc6f48b6087bb025404385450f8a151c2f685eb079627bc2148b6d0bbe257c502808d0e921d9434b86e90cce08a41ee8209081230440a6817109b62d5c26281d51a1d1cfe6628447199910a62148087012a15144254429812a021c2a28924812b021c2a285470bd6179c39f8a15031602548328dad1a15025604385470e7e062c2f585e7142a10a42a289450f8a)) (q (ReplayFast.packedGroup 6 0x391468682231c6d488605880bd0535487e25e848aa42b15ec1e9520981964822908c267042d44ae05a912aa41302e414d51ff837e08728fec0b70196434a8fdc20b18d9435601690d4a3ef03cc09151ef852a093a8f6c49523a9479e138821ea3ab151419391d4a3bb126c8a151d58b4a17c2747cc6f07763a3a353c6a705693a966458ea5040239ca8e8c5450b4a0c8c5c1808691ab200446a50cf8bca1ab47ec90cea39f0b9409c82eca14309d40fc501984f2158219dc0f52142406419d5195a32a28828e6c44717bd4726569832f150946fe0729196a36b0cc41b54eaf86d2455c7ec4c7f98fe0eec7574f13892a10940ad8f1322d344042464f13892a3acc24483d302b63c4a79cc159091126c64de89cb08ba275a4d3c9bd081e275a4cfc5c9230216824cecf3922d1264e4ce89a7065e26c24c8c99f1322264a8d7cc5523aa388a8d3c0b7016a0d7a8cbd1830ae946565d8820b15a5463e238814aa31b11ac26f518185564602625c05f0186312a8c4c1ad0291461e0948144a30702dc05c8560a3030ab4019517f87f2105a4cfc333066a267a8b5c27703f140a602b9028a2d32a4419a8a3ca2cb103c26651378652448e2a285a523bd44261988f491ffe0c0a869c4170ae9433e5558395153d42761508ee6a01b3f645564f8d8b3e0b92649c33119260c0a513c3310666289a7b0c4611529001e02c80069e8f2a1c19a8a309e730ccc1988a2e9e532aac54f845315693c7e24c90769dd703f407f85a09d67125424341c99fb20cc40e447c38f863f826b2cf471e5d31464eb81e7172d312e02e80c106be0b8a5f9c09303112fa62e88fe117d12e862d68b84970712642f84b6d8126092a5adc33f2139225e79488968feb00543fa48f582ba123246ac5b317051ee605b80b506c1174e209841522ed12be1a791a88637177c2f08b6c845f021c24c8323045e167c2c985f10ba612640ae848d17ea1ee424c832302ba446c25984af115a327420a831a8ba7021c24c8593064617c42cf88d50ba6021a46ac2a90b3e021c24c832302ba446c24684b3010a3ce405b88ac8ba712c488d431ba20a137a117c18b0ba6057404384990646300c18d90d303120074117901f100f0dfc09f84de8ba70c8c0ae831b11aa201c191808709320574601801d030e0c6c34380310ba612bc89b84df07a604cc09f848d0b2e0ba246ac0870932032425988d518191a6e34d822a8e770d442ad8606855f126488486048317021c24c84b1181a062c26b408791ea113c043900d055e2e3c2f0873b17222d6c2cf829d1e8604343bf8b53093610c25adcbf311ea021c80682af0e762e443bf8b5291eb021c80682af171e178439d8b9118a22dc2157c0870e7640341578ba511ea11645bd48f591ea403439d8087055e2e945ad8bf291eb0abc043900d16be2dec20d873b174a0c8c0ae84951ec23592157c8f518962fcc191815d062e0cb447a9165083212548068087055e2e842f087651e3e1bec8914ba18efe3e32587c29f161e433a47acc0911e90abe2f082af17e60a745d04b5b85520a745ad810d10b216bc2d88a62993b0a441bf4b0f889e2c3c2184087810e30247754ba1961e2d6e24d9130961f04347a147c5961e13da043cbf3010e1f1415788f5173a16ac64e47c5810e23d415787c509ca33723e2c5e116b61d0c14c8eb28edb16ac3b6408797e61f145d0832302ba0c5c196849502ba16ac7d7849d010d1f165f987c48f7f1efc3a64bfb8e860a645fd4d0b869e171c6854ba182ba2e841574bf382ba2e8619183170b4e10745f991650c0245a23e2c2af11ea1f145b9c45f0af91f168168b6c855f23d439d900d22062dcc5d4916b0b3e167415782a90e2e1dc453b85b7174a0c8c0ae84952236123424e84290bee2e842a58f0d0f8945ae5b9873b201a23d48818ba917221c5c3b8832302ba0c5c19685fb16f93bae47a8c4b8b3e45925b9c39b0e7640b45b548f59dd62dcc625900d16a62e3c2f088f516e143ee2ac8c1098973bac8068b731896117c191815d092a3d4c8b58b7b14ea16bc14f90faa2d717848678c5114bd312e5af85e1064605747a98b491896294a775cb730e7640345b0900d0e762e945c885e10eca1bec191815d092a2df47b090e49d670aec215857c87bb16c41ee4e99864645aa5b9ceb30e760c8c7758e9922d62dcc2f0917e96e72dcc536845515dd45fe3a188f5053244d452e4e998e760c8c5cd8b751d3229bc8b5c15d1ea53a6620d84e50bc23a62775cb5716b22d1c27285af0e393ace1cd873b1d660c8c0ae8f530afa11645a68a4f1dc717844b74eb386462dac2f0815d1ea625bc52c4c1185220dea528c7230d0a3b8a39dca51182240347598b5309361cea759cc11201a29441ca8b2c94a3304452884950e760e6c5ab44a9815e1c2c2544d0b8552342c5e74e998b7a1d0a528c4950e763acc6088eeb07363a64528473b883a45aa2dec29f0b7a1cea7e6cfcd0bf545c66118f479e8e44d28b5c11908da10c26d6cdad1f5d30466088eb3892a057419191650b3e300c18d801d0ba63acc25e80b9013206228b4d1971805021e043848aa2cf114459145d3892a05742e9848aa2cb12540ae83232236123475990d89e3f2d8c5a485b51e3d1a6e34d8722a2b31d2427291aea2ab455c15b514583ce1432639c40f1f6130468068eeb18e6) (ReplayFast.packedGroup 6 0x113c220839e80db193c036859711161f2c3d888788f9701b4327844f00ba016c0a48c9f1196222c06280c100c2017492984bd1b1e10fc70b47b18f62232a3e0d1eb23691ec6227844111bd1b162cc859702ba446c19190ec8c9f193c36286ff823e3ff2362c64f11161b1437f88ca8d8b1ec4327888b24a6171c03685c511ee165c17b88331116127406180c100c2017c02e87c11b4a39b415f86c506b2446c43c8e068f83017c02e84470fc636623d8c88b0dff16fc92f464f8c9e01b444587b1092612540108017023a16a42e7874f1ec6173402e805b0dfe1f4c0a188a30942327c46046ff8042005c08e849d00ba016c0a187a709421bfc17b47b18f62193a37fc5c70dfe1f023dac7a72236211a3d8c597093a2fd2362c06100ba368c2238eb68c9f222c03685a9018a03042e7874d1dde193c2e485c7097a1b14438887f085221d2362c6c50b8e16a42e787570e2a48f43e0874f1ec61bfe2cb911b1fb22182362c5a90b9e1d5c38a923d0b921d3477780150eda0cc436287b108521ed2362c597223620f2327c5a90b9e1d3c7b180150bef44d440c44cb90d20ccc41044c982ba0c8c18b4441893643f2036c88b0bee0b1403680c50182110425e925a88930cb43b643398182017402d802105de15b419e81630232050a036c6c5029a1104036888b0bee16a402e805b20021124177856d065a0cf47a487710d72050c19c810d108e22d4420444999b60f742e685cb09fe0d942d485cf08361d3c3a687570dee3bbc37f87151c2643947b3920508921324265810f070606541f880df0366193c1d346c5818a030422084bd0b2e00941e9848e8c3f132420489e68adb017c02e8cec888301b42fb888b088216a42e385cf0eae1c542648aef081e2062251c06100b6328c2838cb08883222c162c45907b904464fa808680db222c2fb806d03d60f742d485c508b2173c3a78f63093a044422082c510a111062e385c5105a165c220911b09261ec4459844d821e1dea088c0150b52171c22c85cf0e9e111c0d0849d0222496c44144418b2e2fd2088c6f708b2439408781110b2e1e4488d82c51021044600a86b906ca165c030805f17b211040f381111d011106086842706ca017402d856d092a446c0a284890f9604440a682bf06710f7600a888686730a8418042c58bc63fd2036c06d03d7497c445406d8bee16a42e285c700da208414f88c70c3e0b1a036c5c70b8a222c2fb845900da20b414f8827183501b644584a30bee11642f983650b52017402d84410b9e1d3435786ff089a0e8440d829f058e0b1428181e703d60f742f18bb710b20ce401c86c51f9201b240dc5a908b2171c2e7874d0dfe11341d088188883171c2e2849d00c2017c02e841b0882366c92d881a920b152c1b847bf8eda0afc3df8c1a8f77017415f8daa8bef1eec8f8925d0bee171c41985c511ee232c46f806100be1f8c2388e808223018402d805f18ca04fc6b08df7021e044442dc0d703663f2c03447bba4ba232c2fb85c511ee0e8444d45f7911647c492e890524a6031406084bd1176232c46f859700c2017c02e885b1d0e36dc76f87bb0b523d242fb82bf0a0e20cc2e488f690b747c492e84708f77017402d87710d721bdc872810d021e050c3dd82ef064e125488d81871066216c0a68740a4bb175c92e525f802a496292ec5c30182016c17a88eca3e33ff48f8925b8b2e124c5facbf5090d496644384a1113d495e21f8e2aa4ab126c7995253920a1284465525180be01742ce859505d1493e2f182a10c25487663085071909222e00a888aa3a70bbc8e948d391a613f246fc39f1176114446f50d78a5245aa47ac49511e900f6069803c95a3177c56848258b860bcc412461580aa185261fc19521ad1d6e02a921c85930f1401d8068800730fc1df8f170eb6004400182c897bf01e45ef48f9808e3d52149c4c911f23d22146c293051a0332926c34306f60a4c846524b8b7e181413c8ca68abf17142af8606a487490c924c4912489491e1d08ec0a48b12c426c524388d6295c1ca8a48a483043c7ed4c9d852232742f685749c370f5470d485588d62152883c559220d405e1359016a47f0d241a380cca12b0c7c84a5155a2aa46d291ec1b1099536d60498db4a4630204042848c9d9f3b3c2238ec0a457038c04c51ed97162d142298b6e9ae702f46b951c98b3a165417346258cae18928d1c3f5082d433e19786a6a17747245884179a26e05e25d0c4ed244d20064008ba09fdb0a5c8cb424d849a093c147821e9e5312847d841798a5a05e246ac331234505e62d2854523da1254867844f245623545c1858502f123567f685a50a8a48ac91c91ed217647b47f685a50a8a48ac91c90cf089e12542ef8f2911aa136424e923106623eba0bcc41d226605e42464fed9d3a16942a2922b24722b445f4cfed17d1089e1058226a45748ac867844f24770464899522b9626433a8cac46b09b1433e8f685a50a8a48ac91c90cf15a2316485dcb11144227945699195050242ec7ec50cfa45648dc8674dcd84163f646e6853ca19f48ac2a285a52472317c2ef90cea4730c8c5c152378232222291ac10d11112b462f185e115a148ce2f1808aa4573024915523181162a42916c3310b6615348d1c5f923461dc2915c57d2206021c86752278a8a13f2912d2090ae9488e0d783169a1b))) (q (q (ReplayFast.packedGroup 6 0x330c0cf8cb303f63b7e16b8cc09d6b0e0c3a5420f84be083a743c267053608b465c4e8385a23302646c07b191939ee15e8e1d997a385e8ae8cb49c2307c47d18f9b0002023a6ffc20119722fbc6cfc3a920c633221d4c50707e203846e38bef198205046658cb71ab20ef43778fb5074e0ea41c083870876367a6fdcccb1bef05046604dc781c2098c10083bf10a1300e1f483e3198e332404284a48c8b095402b87451efe06e40dd8cb9044232f4322915b1e620c34601479f8002002c3cf4dbf9e1a331a6ddd03d196536de2418db1996a36b60c88cb69b47468465e4d9f998e44046664d9b9982363e09a813917de0f046654ca9996e06448af8cb48a3304d466045138a32144a566c3290126063231fc0cd220e18fc85e47ed876e0eec65447e38fc61fb242cc859159a0cbc53f4ac794f22c1c1978ac6951b2a2c51b833515192a2e1998331145528b642c8333066228b24cec99d217528d651a8335151506ce06b81b29b0b2bac08789469af3125479c4d759aea35e41ec8cc89aeb0f6c6b1c3d5198d14a620290d70a5200c41da4d61832610fc0924d5987c6131c1de84109aab01147814d4d81e61852635c07b18d535261f986d49a7b10041e94d1182c61222676c0490239339606d90b299c311545914af78c7a1d6c55bc011074928a61988333145102fe05f80cc820f041c0b14aad94b62ab41978aec94cf2adc533832f15ed337e2da911499630bcc17149038bbe17844814175811a043c0ba4ca3883611542164821810a020c0408319063a17bc2cf848c893f127c4104c9f80fe020c84f482d905a308a05fc0bf01760214040921e98d7097430a4151854245520a7c14f02a23e5261dc08301020aa478e481b9b7e206a5fac65b02ad2f662a3832104952ede6cb82bf1c4502f605e80bb0ed20d624a2c08301020d3c4a24b0f82d206d2406c80d151f020c0408a8e9617020c040832106312a3e18f83188ed71dac8248c30947300c401782b292eb0c844ba821521c125d60198161218124be2a48d10920b036403448f7a0460a2a465c5b11eca44d2463c5870569230606d82c8917725d40878b58916b16ec8a248b39fd6080a455c31309023cd2447c5a70652430a43fc1a9244521e61a2837c90eb169c24985f090e303cc0c98f8890d317ac2f7824a9023010c91547e390d21f8c408486982da2042430c5971f1921665858a8f066a28e2428c3f11155211e139821e90830fdc1d94833a47e1822416d1eb111d206e40d8cc4904f007c7814821999635340b48d58903735540b48d48902333cc0b38ce08fc705ac6dd47d7808e3e3a16cc1fd03f20b640e347d381ee048a3e5c32703111f1e8cc8216838b071482647c584ae3e423dfc5170b411eee0ca8d848f6b00dc03447b18b6216bc5204431892e11ac0a584d9028a10c417781ad21591e9e24b918c86030a9418047a18352058a3c8c5df1b591dd603d807919bd1d9e73682bf1d6d1d860e2826f03ed1d3636f83a70027003400987448e3b10348cf84fc830b151c0c246ff892212c424446a584ee07f22bcc6a50af21f12352c6a50ba1197e06c920100d5193e2cd8489091a0e4488045d98e561dd2295c2ef06f9144619290248a03151c6a944e980a640ca270c08300fe09143e344cb87de4702253c3e3087e4702252c0eb00b606bc49744a387d20e1c1d2447981ea06440aa44498986065c61d4443834241ca220c0eb09a645fa1cfc511073e0b1a1b8c4930f410cde24a9076858b3f6c8dd90e483d7151c78d400780da001c0f583dd11160054162889f089e005425083710a960cda162c441000e07ac1ee82c5089e031406084bd111604fc80084a1120a005402f805d00b612841b884491b3e37ec63584431ac51126030805d0a0e128c70b8db11aea110e06b876100722eca220c06d000e07ac1ee844f1116306c3a68eef002a16bc06280c1097a018402e829f2002177c25085fb06e2152c19b8441057e141c6d8444180c2017c02e8e831b3e14041cfc4430c250cde2d7806100be225429584e909c21c7444842c5889e222c60d874d1dde005406280c1097a0cdc162889e866f113c4458015113e306c3a68eef002a017c02e85fb065a0b8c40c42c580be128416285fa83d7222c00a8ffd24b2047a0f1c3e30c29001e6e39001021a031406084bd1116017c02e8021002e008c0f5811d02ca001c25091f9023e237c7438db7002a38740f18d7b1d6a397c0e9822104761d9c69e41e389421db445a88ba800f07ac445810d00da228c19b84a7094a11e492992031eda030c060806100be016c19c82f3002a20841b084cb0fae384476b8e7b192e078c06b80068673017402d8148866f222c08f8ce521fe232a162c7bb1ce90a8e917877083d7031406084bd03d60b14036888b0dfe16d420e84930912053408680c100c2017c02e802108b23b7c7438db708861efc19c81651dca058c17c88590eda0a8c130819f21923e0419b433980be1074249848901820174010844102c61e44154844905d90b1608f841d1116043403688cb058a1e9c3da839f054241ba162c5ab083a124c244814d0bbe043402f805d067221a40d88caf1bfe0b1432f8821053a3bbc7d482ec86730ce45878820858b455415b87b50d56199c657406d80da193c227805d00b617640a4406d9116193c162806c873f) (ReplayFast.packedGroup 6 0xb40fb426184c2094401681f704c21a1c667826523591f861df8f3917dd1a1e1308251005a413218ed1c50d0e0c72130ccbb04b632f4128802d043e008412d8cbd04aa32fc1308cc3005e006c01390bf06220c1c3f08cb88347068c65482d31985307601883b083eb065c78041f3837200c400e84ff1b460af40fa8cbb183a098c0f98bef1f36188c77d8d491991368e0168003025935d61b085f30aa92ece1f383f107da33246628cc7010a1d72294c2770a3a480a008c19f00aa35846a486231f921b5c3248121001200445d98ccf0a5233141f1874b1f1a13fc6d14d499ac20b225d9c3e704ca3eea482ccc3032a32da3adc03b07060fc41dc84ff074e1b843168573120a32fa329c0d700d1097e84f83f104be01ec3ad86530a0e32ec3c7d19f1971194e03d825f07e201646b086430dc21b5431183bf0ca51d6e02c8d610c861b8436a8623077e13fc329d02f0e9518e61db8fb882a71d6c1d2412587124702091d08b071235d484580eb104d003e001825104b240f465f4003801e2fbc0018d49199233040a083c31995003e0018d49078a3322001cd491992003c0018f90801f3524664818f196e003c66181ab034e06bc659916d199a0494665843d02461e3c32941258c724552007cd49199235840a98bb3196e049465d8057031e09840078cb3035a3c04666400f824a32ec02b8d49199235845d9818f04c23eec33c82bf03e6003c30a4bb380063314064807d198e0e241d646399a9233246b08125197618e403c8001001232d40d281a71966330c5d990c8a1fb18b43c7c6f5185518e60928cbb24ba333c3c7925d199e35246648d6102a6049465d818f0c72080487e525d9a9233246b081251976015c0c78263240b3eec7e482c8a3f33d9465f4d6181be32da0a9c4ff0006331406483b28007352466481251976015c0c78003196606ac0d281ad198632d46668cb704c201e406f815317de0efc7804153800632cc09b81529ab30edc84b41539a9233240018cb3196e06b466684c5199613741de843b1641000e6a48cc907c6049465d818f196e037c0018447199a06bc0d48cc3196a45b413082bf23f1000e6a48cc9196e0f8c06f800317de37ec65b8d491992037c6ac8125197635840a99204a4b714645f74f9587de3e546624d499a922fbc917d063197135260928cbb00ae063c6a48cc3034e06bc65b8cb5199a035c03c922f198a3e542b98cbf04aa0804929c03b1f413e561f983eb1f2948be6a48cc3034e32d403c81af199a06ac65981251976063c1f78447205241ba6a4d06f245e32cc65b80d7034a32d403c81ad199a049465d8201024a32ec1308057031e159c6138ccf1a921a72917c125197648bc100906ea45f049465d818f242e0364837522ba332087a911c62300dd481615f8cc2a3e30be40ab51bb81ba32da0a9c18f0356069c0d78cb322da054c66651ad9d06330a82ac52303f104960928cb30a3246b2092d1bb235a415427f851d0a46333c66283f1057a32dc9028cc9024a330c8f8921f81ba41ba902c3f10706037c1db91f1074e330c36e81a7035e3c5c8b684431999415605a80c720a9480e8c88cb8a35b46b465b51bb818e46ea900c573199146b68d68cb8a3e3063c13283f123e2111c66681a9196a45b48fcc0790c2947c63ad8cfb00f6003465e83ab09fe46828d6cbef01ae031c8d69191198a13fc28e8ccf07e243428e0ccc707aa33228ddcbf1197146d62b58cbea3270af40fb518d8e8a023e36a8005011d45566fb8beea28b06ac096511584ae099465f8ccf01da0fec81f4d599ab21bd4329478f84aa43f2092c27501d632dc0c990491e06129400e8ccd070607e422384ff0f1e049277ec8271df943f62b48cbea1db13fc1378cbd00f609a465f8277199e015412891930daa1c3433585550196031c2f985f5199a12f425f8cb706ce06da870c2fb02ad435e0cf8055057e3b4c7dd8fc70cf2003c0f94ed38012002c76950c386ce1b543358fdf0d8e0af416b90db20ce32cc17c8cb50c2a06cc0788fea85bf064c0ca8cb305be330a860ccc72296331285dc373184142ce2238f30a13f065c65b4f0187ca3c02839c311195541be2b98cbea09300640588f02a07b016c07480cca06732dc056805300c6033c665814b05ae0b4c65d8cc304c2065436a800119c9409617c8feb82ca058a7d4c19504ae1b527c6c07b04ba3eea056c0ad1f163e327caccc7199e146c8a54f8b82723302056c13701590b861fd860309a612f2056cbc51f2a33240568cc305ba0b847c58cc507e2300c13c8cce9f2b0f8c7c8c3e11b7e33127c6c3df178a052c16d82cf05a6330c0568cc907c60f9c6628ccf1357146c89c40ad996e332c05680ed01d632fc5f7814b06ce0b5c17782f3197608044d789ab08b626a2056c12b00ba0af46658bc50a322fbc0a582d705b60b3c65d80ad198a3e2e1c68efa815b028c05683df07820fa41f88cc7199e0214066827304da32f465f81bb04023e260f68f8b00dd3dfe1c48efa9ecf330416b8cba9ecb15a466741c584a2094c12a8259197a32ec0e28cce9e730ef46fd4f35826e332a798c12d19653b961d680b91e05300e1f78c0319993ad606d806a81c30384208447d84e610041e9803108fa087c4fa82188e730ea465d81bd01c21ce47da870d07e2016475a84ff2342464465e82752326)) (q (ReplayFast.packedGroup 6 0x2c6628105197601cc659819901e2099c1358cbd19860bec15f876f060e19da028c00b198a041465d850700e632cc0788021004e000c0f68051019e35848dd810b019a332465f82bf07f20fd46618cc1199a331c1b9906d0ed501460058cc507e2041465d80731966066403c805504c23f7c7c38509197e37fc1d78051011e2fba284c0731966041465d81ff19820afc661800b198a0fc40cc826100f201547ef870d03da141c001878883ff002c2848cc483db002c66283f1020a32ec28380731966066403c826101e20af430a810b801633140398cb301e200840138003019e35840668cc907f20fd46668c39198d041601681ed020a46ec1d18cbe820b05340f6810b005a0414222410b80163314039802d07e2333c13b81ff055a109408541ed805a07b413a8e8303ed07b67dc8cc30a3a07b40058cc5199e14261f8844580e632cc03c819901e2098430a41ed8016331466783f100e632cc0cc807900aa098407882bd041a32fc8dd87610c7632f432b90e0801701cc659838500e632cc0f685391976330415f8cc30a4a2fbc284844509fe0af402a8261005e006c010802700062f14313800b197e1d741b98cc906c20d646b085f30b8a42fc28a851b0b42333c0848cb500f21902005c2612376142422284ff0a4a2fbc1008c8d197a01cc65981ed057e330c15e8645001601e41b28e16801746ec322828b0016486c34f462784d609c465f8cbd2376080464645398a461112292c02f00363b92284c02f07be0eb2279c073196600840138003213603b4661903f057e32ea222c02f076107b60f68403199a01cc65983df03420fdc6648d6101e209841fe8cc700fa18520f6c02f075901ae035800503d90e160c98cb685fb19ec462420d84d200b48c94105857a07ea080c65d0d8e1a3432c867903760afc10681ed0502419a039c02f00e6333c0808f9105fa01cc667826d197e09dc65d810504f2330c8dd8261198204d45f78d8f00de189c65b41058402496a080c073199e04140818bc50a2501ce1c282fd020232d403c8105020609845e28073197e09a422284f30a123c5466245099976015c1f8863b0a07358490044f3888a0bf40398cbf04d232ec02b8101196a0e1403c826117ea18ec28c8bef01ae32da222c101196a0bf40398cbf04d6330c1338cbd05f60e1407883078cae055a039c073197600b40818105178a330416b81fb0a421efa039c2fd016e006c18382011bfe2fbc0398cc4875f367c65c4307805e0c1c1f383f119923bec662430780ae46ec1c282fd020232d403c8105020609840178fdf0d423e1c1838cc3184e32da183c0cb04e232f40dd8051060e33121c2c1011b610c1e5e283ae85fb0414081802f178a0e1417e830687a3331c27f914a85fb0f4466782fd004e00840018385019a033c3438cbb020232d4130850707e213ca1e8c3d1070a1a2c6618105020600bc5e2901909fe1494662844505fa009c0108003070a033406786871976040465a826107d213ce6d68d9b0e990f4617e80270042000c1c280cd019e1a2c66186871976015c0808cb500f20984078802f005a180c666819d07a6331c1f5918b015e3f7c34e865b1f0e30c417c821f197a410c15e835906ca0a441458cbe85fb0e140828103005e2f1417e8307875e331217ec0270042000c1c280cd019e1a2c66186871976015c0808cb500f2098407882fd199e37fc1f88cbf196e064466080af2156196c8f842fd804e0e140108003019a1a2c661810502062f1428982fd197a158408181050a2600bc01685ff0b42087c10c84f3060e0a5c2a384f9049d0bf60178101020604141c280270042000c0668bc50d0e32ec2898f39019e1a2c6618057196a01e413080f104120f443018ccd033a02bc321865b0e161b9417e844587a6331a1e8c0030f160b4c66042fd833a2f1c1c38c3107a20bf429c90190be6111425643858d16330c3438cbb00ae040465a8079020609840788027178e02e41ef8fb91a9232f433f8385198a1d146678fd1080e10046648ccd198e06743f08387015e3eec32d8fb518623cd425182fd0a06142482547459bfe32fc66090ab06e63c7414d43858d0e32ec7dc8d49197a0f7c02b8101196a01e4130840307fa10146668cc7199e067432186e5070a309233fc101020a19fc662840307fa123a33fd02f19921a1c65d8fb91a9232f40dd83df00ae040465a807904c203c45e3867f199e101c2008ccd198e06743f080af1f761d1432d8fb50a06142461884a305fa412a33fc1bb07be040465a826100a2141c33f8c8d0dc2067479a8ccd070e0ffc663502f9f72352465e83df01721a2c66186871976040465a8261004e0fdc7e883f9198a333c6668507033a32327dccd611992487c65b4d498d16330c6a48cc105a632a26a4cd4907fe00b415c821e9e6b0f7c1d3874b077a3cd45f74d49820232d403c826107be1a1c65d8057015e196c6a48ccf1f763ed4078802d198e087c17c8c31199a100c6628507070e366c1d34d4981e200b42038ccd1a9230c279ccf39199a0fbc7c8d1b319893ce68d98cc522020fa46634da38042009c00180cf1ac203341fd8cc897eb0fc41f690c08d17040465a819b065a1a1c65d8103005a368c65e81bb05f61a2c106822121aa32e2345c0f117ea1a2a6d1c21f238a0862343cedf0d0d352617c821e8d0f) (q (ReplayFast.packedGroup 6 0x332c1e18cb7098e0f9c6b085191966064c59084dd024633141ea838302a6331c1ff800e81431004136903c813f064c21f815280d7331465d8cb904aa01646b083df0172002c00183a9199e10042038cc7199a01f41c387e1213e3f7c36a8fbb1f0e188c7da83a521660af40358fad17dd023e60e905480e70ed41c48d62802333040398cbf04d2097403d82df01ae0af402f800305ae00446598cc9011e33ec635916d010241743ae873e811f03b4134800307be2ecc81f8051199d01ce12e807b05be035c15e80530006330486180730076023c034407386ce188c03986c305f2436a047c3bb1f2a33146668523211d01ce00580030c4618a4361867120ce06cc7f58cb480ab3304008c2bd05ae0b4465980111985009e659819f1b75008665b8bef0042009c8da402180a2000c010826d20a101460058029003200ac0428cc707d2331428d91b8804f028c055800300be32ec3a98d7b0402005415e8cc300de308431483650ce206dc25f8026804332dc5f78cbf004214a465d40218042000c6bd8cc321ce009e30183df0979008613b8279197635ec661400b801633140288cb500420fbc1f4810b1999008665b8021020a023c666809f00aa01cc659826101e2064c31e402180aa008465d808f199a014465a8073196609840788483198e01f401380a1199e09e4661819f207502860138051196a023c6668483198e01540108cbb001633140398cb304c2141c86b9041198614dc1388cbc804f032c02a808f199a01cc65980f1014235848dd8cc9197e13cc1368267024e333c65e864b0dc6009a02ac0211976023c666800b198a01546b091bb013e332465f80cb09e609b41338ccf197a141c4629219004d01560398cb3070a008465d800b198a07b4661805504d609c413c8cbf197a333c03d81bb0a0e37fc8e5405582ae01cc65980211976042466082bd03da330c0058cc5087e332c0478ccd00aa09840018fbb0c863f24364820d050e07fc65f90bb06e635d466741ff840207fa143c0211976014465a807319660154130802d191a32f4188915b22ba32e48bc822106ca0a1c65f420d83ce0e84037915483db01cc659802119760afc084c0731966098407881570c2900860478ccd004209bc65e8277199e01ec1308269197e46ec0398cb300aa09d4661819f0c861b94013c051196a002c662848315b2331a010c051196a0424017801b0042009c0168bc503ee07e428b899e82af023c6668051196a01f4085c483198d027e01080270006033c6b080cd07f23322047c02d011e32ec04f82752326023c65d809f04ea01cc65981a1001633142238051196a0984078810b1f8e01ec8398cbc821700b4085409f811e32ec0168cc3013e055c8dd8cbf04d2042e08584ff03f1055e661800b198a03c40398cb3013e110c326808f19760684223805504c23f1c7c68cbd04de041204fc08f1976083465f91bb057a01cc65981a1005a07ec87681f6811f055c65f800b198a07b4667850705c201cc65981a1088e014465a82610006023c03d809f1da632f486b82bd198633041b9831106b10b860058cc500e632cc078826704d632f466182bf05fa110a047c157197e140c04741ed82ae32fc0398cb30342002c662844704c203c41368da30c7a04160288cb5005a01ec0828cbc82af01cc65981a100163314223826101e246ec65b81ed199e18f4016807b197a055c42341eda37601cc65981a10016331422382610027141c6ff801282af014465a800b198a01cc65980f105f20c4466182bf08863e0486d410582c2087a047c073196609840d0800b198a111c078863c80271b7c00983aa80a3002c66280731966098403c81ed197e46ec0288ccd07de4732028c051199e002c662808f07c604062b38cc8811f014466781011986180c0f68cbf011e000c8dd80731966066403c805504c203c431d8657020a0af48f88362820b01e40828cbb00e632cc0cc81ed197e46ec0ab84ff0016331413080f11f8e33047d1843f0402332c0ffc14117dd04060f68cbf020a32ec0398cb3057e04020f6c051199e041465d80731966066403c800b198a09840788021004e000c1368da303da03340768cc907c633048e68615199a0af415f90bb198507b60288ccf00e632cc0cc80790016331402a826107be100420383fb0c86331c6668cc90dc207fa0abc051199e01cc659819900f2002c662805504c232fc8dd81ed0c861b840ab8401080e0fec6638ccd199207fe1c384470fc20e920abc00b198a01cc659800300a2333c65f808f02ae041465d82bf198607fc6668447004e008406691bb0332098403c805503da190c38791830be612b20ffc027004241f406641ed80e632cc0828cbb02ae0afc6618cbf011e0144667800b198a0084013800307be0fbc066907d1999055e65f808f020a32ec0058cc500e632cc0808cc302ae300c5f78753196d055e65f8101198646ec0288ccf00e632cc0cc80790016331413080f10042009c0018fc7088e10fc6668ccb1e160b846fb80ee8203023c8dd8105197611140058cc500e632cc010802700060f7c1f180cd199203ac5f78d7b196d023e0288ccf020a32ec0398cb303320984078827904e6330c65e82fb0202055a028c105197601cc659819900163314130850707e201440478cbf23760ebc0ff8bef057e189c661408f80a2) (ReplayFast.packedGroup 6 0x3c5c31482c88027002c001812d1ece009c0098cc500220034015806b01dd00ae0138cbf04aa00345f78201002633140058003025a02b400880cf1b36183a013c013198a002c001812d015a009c65d802b0a0e3d92015c011019e00348688bee804f002c0018edf0259004e7c5800b000604b405682bd0022033c05c800d17de2f140098cc901da32dc0a58cbf05ae0b4c16d82cf1976330c89c820104aa065427f8e108027002c001812d002202e40068bc50026333c0a582db059e26aa009c027002632fa013c00d17de332c1e4800b000604b400880cf017202cc0588bc5196e052c26382db059e40cc89c838d0c4607cc019803500d1004e0068409002209ec07740118026331401380110806427c6664011802633140068bef01e2004465d8201004e00ac659819f1986000c030916f197a09548dd80510c4618ac7cd86a10cea0a2427f822119723ddc1da402b805633240098cc501e2004465d8255001a2fbc100800b000604b415e80510c463e6c0f884ff00e501460158cc9001a2fbc0788011197608040284027805633240138013198a03c40088cbb04aa00345f78201237600ec1e284e90f3e01f41e8405180760f1475a402b8ace004c662808f0056331c6678013198a0fdc001806100a224148b78cbd0a6e004465d802701e209540068bef04021a3c33a40518056331c03e805100263314047c4ff1081014601380f1002232ec12a800d17de08048dd8053231900ae0098108804f004c6628027199e0fb46df4027811e33340788011197609548dd800d17de080401580271986004c662806100a23c2a047c0f1002232ec12a91bb001a2fbc100802b004e330c0098cc500c2000c1f283f307d633246678cc704f23eaa015c00b0006023a009c00b000600ac0558013011f02b4096402b802232ec0158cc900d600345f780f1040209548dd83bb0c1d01ae283806a802700ac664801300d7159c667401380d613fc0068bef01e2004465d8cb30056332412a82012376000c42883f100260f0400a8c8d088e332c65e8ccd09a60fe425e916f0d6901ae0788011197609540068bef040246ec029806b199e141c1f88305231901ae080802b873a03c40088cbb04aa00345f782012376000c6e3806b077e0f8c667802b197a020c13980cd00ba32cc1c2877d011d00ae0088cbb001a2fbc078820104aa0f8c8dd83bf0c1e13fc6e38ccf073a01ac0158cc304f204141c28cb3216e020465a819d199a042e3019018820b004465d807b07c600345f783bf01e2095410091bb011f014c047402b802232ec0dd807b07c600345f783bf01e2095410091bb00a600ac047c6d5244500ae0068bef077e03c40088cbb04aa08048dd8f89033e0492008c0f1237600345f780530056094413b826f04ea333c65e8cc300f6023c66483e7020a331465c8739002213fc2aa85530bea14dc6668cc71b6e18e2082c08f1992148c08241099e1a3312047c08f20623312047c08f002300445dc8cb8802300345f7802b04de32f413a8cc3002232da047c02b04ee333c1378cbd00f609d4661825101e20e0c27f83f1237600345f7805319820eec3ad83a719963ed409c8fbb033e32ca015c05f01e246ec0068bef00a6000c0478cc91f56331c03e802b198a0fa41c385671972330466791911f3e2fc416b825909fe330c659819f1f763ed41dd83a68057023c664805f00060fdc066802b0a464112047c0f1001a2fbc5e2808f198a0f8c90184ff0a3a148428b8ccf04b232e466087391f3e2fc416b855519860b3465985f50b42067c666861708fe331a078ccbf021203c465d8269011f148c04740f1a0de332465f810900c2000c0a980f107ce0f846678cc704da021406640f1997e3d9465f80f1021632f412d906f199235840068bef00a6055c03d8fbb0cf2231415e8153021201840058003024e331c04280cd04d6048c6614127997e03c40858cbd04b641bc6648d61001a2fbc029812702af054c0858cbd0376330465f810900c203c400180ab120a09ac1b980cd0ad20a6c0428ccf0442331c29b820e82a7042c65e825b001a2fbc660906f1992358465f810901e2014c1ef840307fa10146668cc7199e049c0d181a11965049e29b807b079d042e0068bef198232e48378cc91ac232fc084806100a6000c7d3810b08060ff42028373199a331c6678cb719860f1403e8263032a3c02084c573199204246b14125857a32a46594123857e3cc2084c109000602146628cb902460a545e68290824700345f78569199e332465c856f178a042c65e825f199a048c2f882391eee4402091c00d17de32e40858cbd04be11d4666410b84ce4792084ccc5001a2fbc08485690ae6333c66483d5198e0ffc666825f1d0e32f2084c29501e215a46678573199248240858cbb021232e2085c00d17de0efc1ef826319820dcc65b8cc3032a185c66383ff199a30ac2fa90390de504267c1919e81e348042b48ccf01e232ec2838cc509fe04168a58d6281e313fc3c740a1838e07e204fc0eb1df9003e12c8fba801b48bc0078ccf001a33140928784801b028465f81c50a3232cc9178cc9196e35846fd83e303260ef421f809f001a2bda04fc3bd013d028682480a1199e003e0078cc0814348bc66480030142358a007d0490a3232cc0a08ccb001e10fc21e8cc502463332007d22f1992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f469146b3870601641f88fb68d430454219469f8b421096212842300651a763d28cd507b636ca34dc45508be273a347c04703b103fe07f88a88d1b22a427e46898d1614cc34489408d170bcc2e187ce8d1324fc1cc893c8cfb10542ba46258bbe178c569419b88f2189433e4199833606640c9819f1b79066e34481910336362a344c7bb1af918d60418c0e861f069c18781068c4f18d4313893a8d0f0ae426e46818aea1814075917e8cff101c2ba467d8072035c033467b80f6094c7dd467980f601dc69046778686004233ad119195d042614081088cd720c47ec465d86522554194865d072a258232ec65d06520c846bf89388cbb04342f791308cb7182438a849d2479194617b814685470a8c611464ba02e0d7a1aec5ef07ee0d72322c1f9234209a41224641805e007c08e46338c6619ba31dc5cd05ed18e60568275079d18d6313891c8c6719341e846278c4e252419a891e82df043c7fd816e8c57178c1978fd28c4f0cc4197892c8c2f16741374615820e3cdc0b1460f836233d22f3cdd31b72373c6c0875318691576573854d15d115562f785ed0c9e13f229cc1b1021e3ac2294c937021e2aa2292cd050cc5148e71684868a432a34563451d829a447a28cc5990b26167c91541038206451228bc1f30919145678683ad08061372284c3350bf5046e19a873c822b045408d803287f706441fd450388a6384a0d9c03b036513ce2da89f6895b00b425644f1864e36d21e4c58f079113a61f18d5881a303443da4185852a0612265c43b099511e60b384788893173422444458a8e111226ec49311b1135e03b8774896b016c47c44b38a8e0932256c01b1e250cee0cd833a889316ac4004445864a47ba221c31f211910f624a84d6880b07540ec81bf10d10ff60268f5487f7034c58743d183321f4a1e7c597176901ce03983b90fd901ce03983c718090a9e1538ebe879316542ce8126878309d40fe429389420a4a088c49502210ebe2a3888e87571acc16143a989420bea1d3c59f0b2e42142408bf6870f0c7c92643858aae2f021b9cfe318350d8e17a91f2866f12e485e4307868a0dda17ec3271fb90bee0d8882c85d7449c2f3900485c316d4198900323d63d2216fc5c11ed90b6e2d2914685af125c8ca42cf8b4e214a039c0731db90b365b29068811f0c94047416f821e05ba164c08d1de208aa144c323066d0a1e278821e84f3093c1228321108d09de03d868884e728e41c6426f85ce0ba413a80a0840b1a04102426d8bc60a9433e42678e5222d2130c7490bca1c8435688c709ed097e22c8c1a84bb06b425e420f866217ea0c4c1af0c06101c25e849503120c9c0c685670ad2201a0c4c279035e180c24a818902ba0d7a106c193036906260c487cb186507fe2e284b50aba18120f9c1630352121a0f8c2231c5d07be1c683ac83db46740f68395137107b61cd919c838f0fbc22383aa8147119438287070dae19bc1d280ab014606d20e2d0530c1106ce1e384491f96194a0d1c05305d5068629e91b105fd055e82c901906290146192805082a7012431a4127871a0ec2092ca271465048e2598d788243151c45641098d3613da082c12b055238d2080c329030d03c618f8378815b165c2cf82e6811f0a541bb40738fda0f14650406b844a402c15a40558442021a015c323223600ac47a40518a8e21d2015c87f21b1009e0d784bc804316742ca82e4801f037400740139b0605a46684011864e0dea006c1a70305002e80f801f1c61002606f90b8800b0bdc2ed8144800700140018cbb04aa098c8fc4003800a0044058800d17de000c0048cc304ae445465f8cc900aa00aa002c005001a009c00880ef0016331c01081088017004c659800d07da0fac0054027800a00846628011017202dc00180ed176633241f08ccf198e0e248414021802632cc00683e307e20fbc664800b999e008466640058016001465d80099d063dec65c4005801200440678027197e01441b288f700120044067800d17de019c035800100090146004800b002632cc0288385000901ae0098385196500160138cbf0012004c6598011019e02e40068bef00a61b547dd8fa12052188c33c800500de07bc1d084ff07663312028c01319660044067800d17de01ec03c80a5197a32d43198650804f0024005801319660044067800d17de32dc0c9865119820af41b9802700f601e470e4027802632cc0088cb70326033c0068bef00a6494a004c00b002632cc00880cf001a2fbc0298201197e33040768373199232dc0c99205002632cc65b819300f601e473d80088017004c6598011019e00345f780531986067c0058cbf01da33240288cbb057e009a015cf791971002e005800d17de01ac100802b197206f465d406b8022033c0068bef002632cc661819f00a2485c65d4051801632e40de8011016e07da015c011016e00345f7820103ee32ea005ccc3005632ec0058079196a01f4663807b197a2f148d08cc10a2e172416684850b41002e15e80131966067c00880cf001a2fbc02986d51f7619ac3268051002632cc0cf8011019e00345f780530016000c66480ed196e32fc7ce8367187e32d481281b280a3003402a8bee80570af40098cb31986067c00880cf001a2fbc0299217040232fc0768cc9004f4814004c01101da33240098cb3019e00345f780090242) (ReplayFast.packedGroup 6 0x1a6c457493fa21a262249ec1b122c924ee88082b885b341ac125426984d20b6225bc5c706ae12da49bc54b235124b6212848e923f12442f8491d96f22e348728b5c9133178c44c4905864e3fda056c0ad014123e61b883ff11e923de0a38149008a3bfa47ac41d0926237e28b80fb091923664bf808d1431030e2d380c2918f0514169814a918b007c1e948b9a0ae0b92457c9c108b2270a143c271050d0d361aa80cc86970d2c1a680cc859b107416648ad99ae101c5e040f1867a03c2455cfd922ae400a451c3451fb90b362d382cc913f177c7b9489b8bbe17845d348998bc22b0a44ac41b021e46f2448cc171f5d222e6708b1680db01b458f48878e9e017438b46358c6a252a441d1990439219625d8ca7034e0dc2429c343063e171c66b8bc11156372a428d13514890446088805d107b10742498bfa9067169c92a482d8b8e335c177833709760a4443c48198ea62a7a403c3af010d200620181ee8feb1ad429a443180ba10c47f747ed953e2b7c1978a4a8fc3386c70c47d981de1e3a3e9c7d307aa0f6c69547d39a5a0f6476347d1868a02f43c744b7896e18223e7c77d05d11efe51c81ee8f7712e4305463592aa11544a6406189620182088c1110a722c5a30ec5af1fdd1636072809a8adb449c1408a5082231874088853922ce2cb2088c1110736017459187d9211104462c685a30c3a04442b64007800e18d234fc0070d3d109600384248d43001c35043fd800e0ff208ac00702291ed60038faa8c7f001c31f47a5800e25d23cfc007221502fe00380be8f37001c419428d800e0a323c7c007247d1e2e0038c9c8f13001c8834783800e2d6a2e9c0070ba51df600391808eeb001c8bb46db800e1b6a3b7c00721cd1cfe0038f0a8523001c14840cd800e0332019c0070065108600384208b1b163430ec73f0c391db639787268c3b0e6c30e476b8bd208ba30ec61d167215b4591845521fe04348f4475b896233c22b6c56d0ea70174045474d89621bfc7a7848a8e7f124423792448e73043c162463b8df6328a2b8c8d71a32026a091c007064e1254258879719de048c2f88571082a104c91f88b88c3b2ce459187d91b8916361cd805d16722cb47fa8b22855f001c2e3860906ae0aba091c0070f2e12c42c8858d02460aba2fbd0c7091515b654c853980ba0982267c4e3053e3dd471342fd868a0bf221ac21f108e09c430344318b5e2c8a1b9cf97049501762ef85e100ba2d0a08fc09d009210d2036c4551655017602e85e100da0dcc21885a315ba2c6c2678ca7093a12c459781111aba047c4a944cf8bc201b456e832d099e2cbc02e84310b4604444a9837316360d3c29c8a48899f12c4218849100b5047e2c0810f023d10c61b985e11682225c2f0837316360174218810f021a47a44a944cd963a0e6c59c437386e644cc23685e116820dcc899844f0af90dce249841d143e0dca218c5e11a122d021b9c37307bb124c258919486e704342f08b41165e2c9c22c8d08867312c4302411f885a3d3491e40c185ea4252036c00700da12ec25c805d06862a3c18f8c1080db0174843815f000e01741a1860b151e0c7c87d4061a10a16342cb83430c160c7c6009087092211f4243405d8bc6178454e405b88de136200bc61d099900560038c15223608542124007802e030417a80170182017402d80611116047c24e806d000e00547b78ca70686336c443883d23ea0b120f1c5770b02444a0e9c14d2209067e7608e730a0e3b42062c32706fd03067fe819f018a030400b8015110e306c3a78f6303a60ce46c38c2f021a133c7ed883d067a0adc14f881883a7306c3a78f63002a005c17785f6833f031402e805b11160f7446f847104be336c3a7841b0dee3da421640c587ba16bc0cf801700b6031421882ef021a00549068818833f005c4458459002a067c40c856d23a60cb444f92590ed9067e445845915dd060e2048f2c818710742d040b39bde394c2628e4e80c311bc19c405f8bd20262012c3232451008e0c38c1f0305005e012837305e6005400b80230a5a224481688988047151c00a8ffd112a14d44bb874f1ec60aec7ec883d23b20c840bc8f5d059e001a00bc025002a0dcc1798ffd10ca1fd42bc88910166030c14d8023002e074c02f87d10502388402e8d9500b6314c0308e3f0f060af4296889512ee141c2d681e50e9e391c4af8f630ace067c15d8e43230a03cc0f14373802a0dcc44d8819002a005c011888723ae00942ed80150fa2018402f805d0a6222540f38e2524ae36421b9c63b004b361c08680251ffa017402d837319b6052422790fe86e721940128ffd018a222c6c3801500c2017402d81490232113c3cd888703620dcc6c484471c0d031602e805b08d60522060c0c108c2116c45140c1910e115444140258182017402f83cf24a227bc62580151e0e0314012883d104a11b4445811f110e336c162849d1eba0f4c75942498e72392a060c8650186030439f8361049214c43a6833320011d3600a805f112a44b43e847458b82177239fcf070a6611b48ba88af11051cf67258e230e73141c72a47298b420c4c3e3451984e21462387ce3b0bb63912383c16106550b1e7df82c68de71bcc0b581691aad1bce001816719f11b9629b8ea08dc7011c78180b7232206f481546df80ee01f467346c786420c52361c07b00ee)) (q (ReplayFast.packedGroup 6 0x241616b890517db0c9c7cc49058b9a09bc58982d704de2fb422782ef1f3217bc26f88f72196155224dc49b120909be296826e98a73bac346426f84de0a5413782d718b6314c2248ad121e5008627e871d0041316e2b48bc098a709bc16b8dcb174245ea137c52d04dd26263c98c588cff11ac7e04307897a149c33f426f8b9a0b5c1378989064e0c1c0bc426f85ae262462985a5244e166c2ce859504de432c2aa837e98a70c7c19e8376989f0cf42884bed863e42ba5bbc45b16ed262617782d793120b5a33bc67708c317340bc42d785ae14b42308fd5148d18d60f38cfc88c32fb422a84610c6a29025f6c63521fe043c1ca892095df3a74036463585ae2bbc2e684610c6a16c48664463821e395a16bc52d0afa0b5c2314beb9ec644d25e1c31f10e9118e52385770b5a118a523c5d10e9e3d8c15a85831fdd27de273905e85af125c0a482d705b70c9416d47a78ae61e9a16bc1490a8a169424b8d530f4e0b5c1fc921508d627da231d0eb14d6118c5234815820e20521dfc05d17862fac1df8bec989703240b1848e987f17bc1274c3980ba316261ac577224130ce8d0911c9863026c8c18570985f159c03944e180fe2c842704c278f3e1a7a270cd0d09c12f8e2b48be29003155c6a788011e550d361ab834c8f77409c4344565852215943dd4be38ace03bc3c44af79e462bda5f0cbe3178608045f04c258386431245fc20b233622fc4744c21a33210d22afc3470abd09c62a380b7051e09c41234c1d9ea22d8260dc12d0976123a60bc08d141930567908b5683c7178c2f081e3155130462288a588d371a6c4d84c0f81da105a3ecc7d906f5292663f83c51491302646f83d3220203243738488980b2d3c5b383a11639133655684cc980717b42aa84fd01021e7a57fcaff174930062f185e1159d2fee80a84da83bb3bd40ee860697ef12ec6bc44b7896e1e225fac7250ebd299e2d785ad16f128d624e84dc9453299c5148a3486bb0d741d94bb5978a2ed25f8ceb70732252a5f7d18911d92f161e383b919212bfe562820b142d2afe76c83b907863b52544cbc5188929c65b58b670a9a2dba47dc4e30a1623ec27b43938b2e16541c94a438b3e290a533cabf15fe0cbc5384125824a299a513c01f0062021434f43ab8b6e17e41d58772824b049419a8a2715112f362ef8fbc978f0e5c5294aad872e0e545b04a25955a3d1c198833314492f161dd8e0685170a2c6224bb5992e0eec76b4a8d8bbe2a3240ad1170911036606c881497670eec72c4ba7811a08aa5cecb9d07760f1476a4b99973226da3aed12b0eb92e7664883b719292e6625089be96b7125c78d47dd8fba24a259dce81076e3a12590ce2b18ba080472246e584aa019a29bc84116423bea145c3c51c15036606c82010a6d036674486e51d4d019e06c82010516408c0334a6d9d3e0eec63b4a63912e2e1c5b584531681287e5318a6c8a3f287c87940f981f20de20f7c51f03dd2cbe11690f09643147c1c64a8398ae0edc62d4a6d98d20edc6324a63878a0eec73f4a49876e31ea0dbc0d7036d0a9e15383b707763222521c59d072528ee847917d06dd1d36248874c940b16d47b5492999160eec76047b19c72313a19cc4b70b8e12443ad84b1067217dc20083d30e9a00bc0b145ab8b8e0ce212fc5ad0b562a0a0a4c1490f62232c51d8989125229b453181b108b2097c3ab871522ca29220a4c7b11196490c74d81491fdd26263d888cb149230241ca8a56838b48543a68eb30b2e07123d8c7b10bc23fbc2968a1e8f63232c50285e11fde31644c485af0f620e645274a05940a11ac24b85e11cae043421b4a05919617845218c5893f728141ca89fa963f0e5402e4b1b889e44ca587d07518c122d6273854d116921362a3884c96172d8c22a8b7e95ef43dc3054aa38b32211c16e860691a717bc2f688d292af2a4c22d8aa28a6f321c647853718dd252e4ab895d0742252a4cfc52d0b95147691e851d195d222e4cf888a8dff1bfc2d04ae98e56143a56ec49313e921e65df81fd0d4a47f232fc2010cbd1fde17788788fa30d0c3e840158fee0052053c32517e5029605380a48dff166437f44ad805e12b236fc1111675146603c86de85bb0c3428c410385ba040a0a7c079029d23a62f088e8834703640d14a518bc24562052c0a51da5273e06e8fa88013065c00447a596161e9247cc547059d23d647a83d301921b9c47c46ff8b3e273c37f406d80da116c2308b508eeb178418d845517110d461a983510ee905262f0924314a103e60a480f922892b66086920a959316bc2d88a5e81f3052c07c81488cbf095432f4ac79c160f6c6794a9d8b6216b4539445f88be443a496c15f12590b66192854705b20612516c2b90915216651688588eff1dfc7924a1f8b5a287a546c5e10636117c5ce4a8396d2117c5cc4a518bbe17845414a338bc617845644a1f8b5e16c45304677852a19da291c4910a45091e16c82468a47165429149f791ea44ca4e7c4b1061e18224e1c333137d07160ac84b1038926ae35186af1e4d145e24885168c774904087863b0d55267e22d846116912626522846114a5148e2cd84b10a460ce219dc33b1d2525d68d990910c09257e07290a292a7171c17782e48c43012c026818c86ab0d542ad91a889e71884279494d89323cca4a4ceb3219522be2ef82c88d37) (ReplayFast.packedGroup 6 0x21c8ff42398bde1db45328a7d14960e844cd832505ee392c11c824117723a7c6948e6d04020f6c64290631d7d1efe3df83ac927f012c60f9027185a477a499c0b7016a0d6228dc51b22f924be03691ec8c9314cc088440b8c921b5c22383ef156e102a496c03b00d2230406b8df8871b0e344ba49299322264a482c0b721511a961e086a51e75240e69483bb17f923e61f983f11d8523666b483bb1825232e847917d0c09228e1d88ec0913739b41f78e7490a70cb40474815902a281a12dc95504b627f240ac39513f91fd642083b322fa4892164c9bd04ef0e544e5425b85020b220ddc1bb04b609da379c81b076e1bcc6e186f319d2352a38ec549234207e438e80b7048d1f668d090a10629013e02784fc89db152427681cf09f910862cd892f08411f4625084288edb423c8a583b10716121a2eccb3d072a2d9a29ec76d0a7910a62da84290bb23daa3e7c457081e1b323bbc41d0b4e2d947c745038a061dda3c5c047026e1f3a027c04f0f3d1dbe3b7897e8eeb167c40a476f821e2d8a33ec1bd0cf91d861908f528a3b113c28e475b930e043c5b5471f96ce043c4c14707821e272a37fc4a10b6a454c7d740ad8b86168c05682e28dd717b41bf46cd8bbe3ca22b2c5c70ac912b61cd84ac8aab177c2aa467da2d6467c2ba4565869e2f3a2abc2f70295117e22f8c148aab1d0c6a28f108a5700c46f8406183aa0182294c36502910c2e2bc806100420c2c294852b0b5e3fbc2e885e10eae1c545c7897b08b224f459b452b804201842bc830b0a52155474e8b7112ce2dfc7a5832d16f617847f786b514cd14a65788af91fea1784581430b8a520c2c30e852a861715e401085e30616226a295ce9d0af2008419c8b7e8617171c2bc80210eb614ac18545558d961b3461a87168a57169c20e85230dfd14a60308148895b0e5c58c42ed9cae15dc2c18fe885b3072c55141f581be07d216bc29505b102ee05d892c85270d144a9426990a61baa091c5b50525027613482ec80c30b5c03082fd00420b5c03085cd013a151c14a878d09e200441a483470c7e171429a409d804201840918579010e02720ffc8991fdd048e16b812300c3018416b81ff050f0d1428841ff8b9a0b5c03080210a52173401081ff030a1d8422281f713ce039c84084ad0d6a0a1c79541ff83fe14a62ab853483ff1e3414a854713ce19f4209878f0fe907de1a1851080c315e416b802100c2019c44c815f9fde1c7c2f24067863e228a030c02100c20b5c0338021013b291c2d892331455019e22180670b4e0d0c547831f02be124c2b2837a80cf1dfc2be406185ae14ac01082d700c20d943b485290abe07fc35a8d4f0aae0d243e882910ede19f43c585eb0bda044426f81410fb2027400e801f006a07dc1d68a49143e09540338a828a530084256c5cd0a69126e2b4860a861724d45528d7115610b5e16b8e9d004215e444d84ad17250b5e2bc8e9d05ae0c2c91b8e9d00422d8c1ca86de861700844bf849b061512b67fa8b7e89370c9447c446385de03c2230c87f09790b5e2bc82d700423a7423084630afa113c24d446396c60bbc5ea846316e62e4a231c3271f3215bc4a6446180420b5c74e846111b2118c1778d0288c7403c905446192fe0c2e5b18b0b22190b5e2bc8e9d0042232c53c426f98aa0eec72541599472280208ac32723bd01c62318956804314b408a82d706aa15142e380210b4a12b419b91df1806155400c811702b205ec0668071009d045623080218042113c294402180420b5c08a830b131215145d0826f09f914a67e080208617171c1548945083a030c832826f89d6020208ac0210a8a112427e8ba109d63fbc4818081822a482a010c30b0b4a0b5c010808104be09bc2f185e11551078e2f185e10a52078a185c5a505ae0084040825f0616115413786f78bc61784559430b8b4a0b5c010808104be0c2c2d785cf0e9e1bdc6518c590bc61784294430ba13a0c2a12fc3211ea633c423b89f48103020422485d104be1d3a231c4551ec1103620d924e81031124040430ba21a24ca137cfef0b5e16b44b484631695008601085cd08e22c4c5ed8c588043008419c82d684bf1c5c74e877480430084137825f081909be62c857706150086010826f0b4a151427e891f0922193c184832a881b2a347f7430ba1e62c7c18d4081a1e6317c2f0893f0635008616b8545174213f42ce85950042020445c916122d607e438e80b721a5020601082d70a8a13f42e68b13079211c427585950b3a166c61c892900e6235c8958e310a4e123c24380810bde0c2c09886e718660bb2185c04f230e1e7a010caef0a8a13f42ca859d05ae008445c871d174245ac2ba91a104de166c2758959186211242e784910e9e121c269890480431c1c2a28c310b9a013c086802114c6178472b402185ae151427e8c310e0e013c4fd80210a8a13f42cd84eb1862169448f849118121554185840c93f704cc09f91c8881b34344fd40218a8a13f42ca859d081a008409882ec93f711244fd85e121e51c1e5d0826f0a8a13f42ca859d0b36169448f84910aaa48c43838c26920b343482789fa8f4f032c7a246318c62315a30bc59b0c2d09be16b826f0a572f041a285690a5509be1378b3316ee1e9c4824b7795de09ba24dc2ef0232126c408814a920b09bc482867f16673a7481b8b771665))) (q (q (ReplayFast.packedGroup 6 0x39ac081815501ee366212bc0091be6094c2ce85990b3e139401b8e71019e02dc5ee81ef18c2014c49683db1f92345407280931cce1ca42418e631cde0f8433d4253832a064c73581031b3107be07182528013094c0f78009001f038c6308e6d09ca033c01d80690c463f2401b8e711be6039473383e300b2033c5ee83d51cde120c6e880790322273c007867b1cd639dc16e8e6283df002405c8bdd03de423a004c009006e39c473a84c51be5002600482539a2a055e01b80e187b639c2004c0091cda39d40708e751cde01f46f980e51cce016401b8e7109ca055c0fa8e6282af02dc711823321e9038601b8e7107ca139406784111be6038c63080371ce2139406786ef1f6a00040728e6701c6318401b8e7101722f7412b825904a639ac73b8e6307a6302c71680310702289c11a88470e9617fc27f8156801300240708e6f07120f5c68a80e509ed0f5e73a800901c239bc1c483d718c203a427bce6704b234f473b43d7806e39c41f284e5019e42c427280d081c300dc3fd4009806e39c473a83e507ae345407180e51cce03846308df3006e39c427280cf0003014c37786ed1f920024000806881c3139401b80e11ce10f5e01b8e7107ae3c3473744e5806e39c41e28c6109a3038c255c3db1a2910b61ea8e6e881704dc6cc42dd85ba11fc289907c82d305a42004037806e159c73b440189063742076c40b0266366201bc0eb18c2039c68a8037019e12ac40f8069095639b41f8842d1cea03b4733825901d6318402980e71a2a01dc6f980cf0c46100436a81911ba112ae073846b1a2910b66f9819701ce34540758c6107e603b47338053187a3f24216881f08d73c34231c3d91cdd10b60688c608803039c68a83d9090639ba19dc5bf06de42943034335839e074461342b7866a2c249198acb0802260c15b842d16ce0e445cb81b10e3e05bc0a6846314fa0cec6834463a38e1d84196910312c510b62d382b724662b7456542b7943610044c1846316ce1c7c5aa8335161210044c185df0b02160c5d78ffb056e1aac37d842d089e11ac0d89249172d11ae20081751305118e4f08a1b0802260c19a8b0908c640140d88b9708d612ac9248bae89570cd458484011306286c254c281115d118e50d833516120a0420089830d961a4c5d34401a4662b2c19d85e50d5a2fe48f443918cfe17621c7c21304950cee2f08baa83eb094c0fa4335866a29f47718baa866b118c56585e31e1e118c7ec8aca85f3270c4ca42f180e60442171c5bb0b662a12170c92b021e29620c4c43b03110b1e01c8ce483130ee426586dd0e12119a03fc73f00fe062212dc46d136503c617880f084ab12840844231853e079c1639134841f079c103d135050222ca0f2c7c1041d071e0e3808e83430cd40d0410982122c8c1188b2500ba14cc4258b2883c30a04113410982122a54118866b1649042617c823109ea04445958cdf164a138c593854d136a13dc5288e1f11f61c6c391820909461c9434286d90dc222d42868fa50c5a29040f281e11b96401c56b82810212034410342318a5a2c8c59384e502222cac66e85311651089e113900b1fb1053e12a80130a6605e411889bd05c20aa44aa805d029e27f412d88a112d62b7a170c5330462004c2968b3d137a2d1452591350d521cac45a8b40856715ec49d4231802614b44438230829f053c8e24255802614cc0bc852d246624c454d8a9f12ee1d3c7b182bb021a043c9058a9284873f6455042318ba23f842d68b3e838f144417b403383a2073c019414f89060ae209cc4a105c102762ca859d013a472206ac0d700dd02be2a284fd010b418c782857480271ad42f980850a8a169478680d5006200bc1c8838f09fa02bc29983ff242a120c23a84bb096227d48a182431e361b6c118801306aa171c8c885a1053a04e40a7813b0282482c589849f1dce19720a7c2bd05c604dc0978fc10fc62c4c75e8d6d0676379209ccbe32351004e35a8bb9056604b40a482f70b4208e432e85fd0aea418c69387ed103e2a2415f8012815f151427e8139039e03541c7802f18ce182c30482b90ace211c2b485a9226e02bc3d58fad10d202d468840af8a66144417b814905723c3405782a70fd902be2a284fd0a5a2ee415c853307023c345ce80af04aa071c0a78201167a2a6c5928ea91d5a10ec6a14255937a242c4d089b5029218ec02889b2829f014c0e381e5040207840f38eab1d522484511803b07c6036c0a78746838f014c7348e791cfa399403d825303ea37d206ac0d507a504e67bb921501ab4404200860a815f3c3464880590062151427e852d193202bc633860b0ab60ae42688567108e15a46318c95173a31c463c825500f607d462340af99323c3464880590702151429984fd0a5a05e40578bff204e426467b906b192a2e74119918318e2311c640807b03e902be6488c9907de151427e852d00ee0f6c64a85730ace31e46408c9b01aa02bc4829191188e318c0cb85070ffa1acc3708bb5038e30a409c8c82815f0f6c64a857318f203542b38c9b190201dc6488c9907de0164299852d097e14145e28bb5072a311c0cb80af09521c2c1d08447095630a462f8133111244a2282c6210a0a3a7459f4505977614147f74621967a2d142a68b408483016403e83e91f75086e043821a83af090424c91ff0646450c31081d68483) (ReplayFast.packedGroup 6 0x3cc43883d90c7a059468a84471cda380c77d409982f6186202cc03900be003c6af8041000239bc01183eb032e01f404c80a31a2a02ac02c8c6100a63eec7e48069103e0fdc1d9853108e102ae06b8b0e814700042314099801e482a02cc0011cde41d406740399ce602ac382800f1abe000473780230146374403e83eb032e017c01c8c610856130c0048bdd00b2034423283b90131034624e800117ba10ec8af8e6d07ee3bec1d9838b09de2522055c0011cde01f401183eb032e017c01c8c6100122f7436b84cb013339b41ec908101323452051c0f502ce41c4037c78708f10126024802280bf15cc2b3806e80470004737802307d239b41f6851b1ced016600781468073014c1e380d71efa02aa011c023001e052c01c90631c4500e60118e73001e357c73884c700720b1c630403981c241d468a4023804639d201bc0d301ae2c3c68a40238012008c1fc8417000239bc26987fa804700dc000cf0d000234546f980e1004600e2000c05918c220443d58001001e120c24a810080b3016473880011be6003c6af88c10c46195424184791ba100066f980591ce2037c73a8197098a017c0da81650f5631841e2800080bf017c3378fc9118231847da8e75009213a204cc7ab0bd2204202cc0391e1a016201cc09901a2345401c80430012025a01cc0a31cea0f2c630803901ae37ca051c0a3003e4402051c0d11a2a002404b809982ca37cc0078d5f1ce602646e880f520e2191c076409981fa028c7388e73098203546f9819701be06d433986f5013230aa06ac0d11a2a0f2c0518e7101aa05943d540d598c2036c01c40a381a2345400483f50146059407d40a3890639d41fa8e731be60f4c261800f1abe0e041c48e6d08560ee421d80a281a337cc0688e75080237cc0078d5f02da03b432380f681a3003c6af8e7301a6065c0b684c301c206d43378fb50996035201cce6f18c239cc0078d5f00720f1c03486230dae132c02f4099877a017e7868e6c80b337cc011ce6d07ea00245ee802300be318422084171cea016468a8043013217a43d5405f87ea003c6af800901ae017c314867101a205940b68d1501f7231404b40d187ea002420b84bf09a606d40cb8e7480bf035c0078d5f0072018c40f80688047003c6af8dd101ea059c0c8805f0046318406b800f1abe37440c8816707ea002481081b4804737441fa800f0012110420b8e7509aa034468a80430046025a07bc00f1abe059c07a90711ce503b60078d5f01ea064432c815481ab3dfc7364059897e37cc03b83ef00b2003c6af8009032e034c0b68f93036a094433787b50c9a06946cc844723ed03460078d5f097e03d40ce816b1be60fec02fc66d0cae0552024c43b088e102c7394037885a39c2007c00f02d2017c73683f7075a017c7368049001e00dc1c587b30c8102ae01d865280bf017c0248fc080bf003c00490a31a2a118c004800f214634541ce80491ce600dc25f80ab1b3210fc02f889b1be6100431983fa8157012473983b9025e318406886230dae132c73a848302ed017e00780491ce60ee401b84bf087e425c36e8f170e120f442338dd1061603ec454404980be34542318f0d0091017e004800f2145012602f80491ce1017e01b8df309a639d409e8c6101ae39b41dd803b00d203b4311404981aa003e5ee8037001e3454004804900bd01be73b82591ccd003e00780d31be5003e01b806f1b3200fc0b284bf07b639c46f98193188615cc0078e6680df01bc0558d99024203dc0bbcdd1006e12fc1e380d10c5219c41fd8df2824302ac6cc81651be60f64737812f18c206cc07ec4831ce902ae055843f024102ae01b816501fa1b74055812188d639b207ec165006e12fc338820d1be502ae1c183b9007e12fc5ee84a7074a128c73880ab07e239bc73b8df3041a310c337864d0ad60f447338dd1044611f4731406f826639ca000cc2b032e037c37786f100023f2433880d100de06dc68a827f1c463ecc73340d58012035201bc121001203f409e80370c8204cc6cc81771df639b440f8109088e45fc73a4177824205a600490a3095639c2090c169030239c4255800902fe05dc090418182d200240d6818902fe04860c0812120ed06b60bb81899a2a00241ec912b120a1ed4737416981fa00dc2384157853e26ac3bd40fd9ce600dc58980091e0e055c07e8e711aaa0f5473783ff231212f20abce750b9a39cc0048df3098606242988e6d07620ecc2ee801f0192170c78188ec81fb3c1c29381ad11ed03de0978c60806f00dc73880090232035685184aa806f00dc73780090232428c067c3d91a2900de00491a2801f08841118e6303ae388a004c1571a2a038c63080e51cce003c73a8df3006e39c427280cf1cc6002411991af21fa0352067c05300f607d2004c1571a2a038c630805301ca399c0078e751be6065c01b8e71098a0f94004859d0b32167c06780b717ba072c10b8729061a3744735807906ce1f12007c00909ca00dc7388df304a607bc630892d0076188c32a82dd1ba2003c1ed885b01ee3452007c1691a2a37cc16e8dd102ce357c00480fd001e00dc12b8e7107aa39bc1c4851519d90b7601b8e71090610b20b4c0371be639c40b4842c84af00dc73884d104ae37440b280091be6094c27280371ce23184496803b07b6188c42d8d150caa03de0728e6706ce)) (q (ReplayFast.packedGroup 6 0x9ae0f3800104cb0f045df837c84b7096c0ddc4910375096e087825b0212099422e80f912c909960d087451eae099407c890e84cb079c0008bb91ca103e67ab80f884b7068420d85df072a14cc26780f081f30c9c7f280f9019f0dfc07480ce834304340d082578bba165c21941a18a663d5c0d0825594a60e5c51f41a19e0e3d5c1ca839b0341094e087892684870954121825300be3a745c4902d16fd0956036824284a7094c22785af0c3a160c6878fe884a7090c129845504aa1872129c25304ae40b44454257969a10ac176425580da0c6a129c05f0487090c22f85e102bd090e58d810d05d909067ed816c847f1e24066860704d615d2111c4c51b55085e8d782a7036d084e1ca8922841b151c0ea420b88ae1b320fac29f1f8a1dea0f7c4e31e21079686e83d2838b16540e241e187fe0ae20efc5a716b504062d681008107020c27041d78b8a20020e4c5df09e507162c78616837711bc41284df09b22fbc77f88f7003631020dbc1b7037611b491d81c4837726cc0dd839b01e107160eb81c502122e640db81df132a170c4db81c91352242c02e860f089e3d6a0efc1091216075c4db81c5137e07244d48b9905f5075e485805d03ae2d544d941d7838a07244d481b7104a0be44ca846f137e125c0eb877b0d46136477791b683af06dc2378d0e8393042448581d71366043c0e4844f00ba42220ebc1c9036e109c12d41c9836e0b7c4dd853301e2138c02e8f10838b04440ddc533036f26f40dac05d02bd06ce5988b45153e255456f81b103c9068652680f10a66292c02e8d0081e301747878851034203c456d41a183661b7c0d08b17112606d459680e1021106d60d98a450dbe017438b874f1fc2209459c41b38dbe0ccc0d989f900ba28544dc41a18dbe06d456d81b7148a0ccc2db81bb129e10c459c81c503422cb20e2c49708d222420ddc753153248dc40341b788621a2c59c41b580ba1794356885101e31d4c54c86df00ba03c46808b38836706cc56d843106c62ce20d9c1b3036a14a459c41b58ea62a642a381b50512253a0dac75315320c842d181b3148a151c0da891f165906d60d086de83671d4c54c82a906421b7c0d98b350b662cdc2a684e7036a0cb418a820911d106d636f805d1ee506ce2988431167106b63518fd8834b47cc0ea41a184aa0bea0cecc5114dd06566a1816c8327079c04783c1000106461ab86da831316e46ce418186420a3c1c74177821e01a20b6c181157a05dc0b68abb0b5a173c3a78f63056a160c0c08abd02ee31620b6c52d02d90606299816c82ef05b40bb8533157905de54b845b155d05b654b83971571054655a8af502a22e2a0b5cc1712d901b6248806c80e315643c484bb0f3501b625884d90962353c237853500bf16942a2891f00e214cc02f88c909621e5c2918339082610542b380af0e9a182c8af8309034e1e3c71e903480bf14cc036852d072201c40b5867f00be30148818b5480bf14cc296806d072204040b683950202440c5b78b4f00be2daa0b6c53300da440c2968391168218842738bf50a1505ae080898712aa262c4b68f6b0e4e1cbc1ca861b12c20f2c51a842880e301c40b4c53302f101c62a285a5123e0c9c89b923909222324258879708260abc0e2406d8b4a151448f806d064e05240b588c90f2e16ac20a84b680db16942a2891f02d219fc2968071064a052419c84490bc23a7403690f280e301c40a4833902d714b40b485e117d101c6296867f0b9a16942a284911aa605ac258844902da01c43e1892e82d712442a285a51aa6008486a8f7702d6145c2cb867f0a5a13645fd844f089205b662f85cf0e9e3d8c8068395048505ae24891011c62136a0b4c16907ba05a420e852d08921ecc42a844f021a2bea0b4c8970af9059e3c1834b029105561ca81088207182408185a0828f41d43e94033948600ca097ca9f168227f4090c4e71b99044e273853d0a15042e2d98fe6820316cc2dc8b8a81fb13ac27e40fba1aa489a07bc2b713a60e844de40f596222e7c0d8898a81db057424a89f50d8a164c19b84c917e60d42004c32704961f2c10a800881c316d4250841b08a2177c83c90890d9a1d945e68faf032a037c38183e704ca353422540db8a063e1206bc31f04260cfc18c40d5836220bc2ea832d0cb61d5a069c1e7000103460878970819f3c0c00d8045228a051a055cc8f04023a9a04cd21d191d01a604c806916a5028e23b8cf081330e5c58a40698a6601a2037c8d50542072467588ab066215342a886a703220a140dd406996ae17845ac8fef0b5e2d1a01cc4e70a9a00e202fcbf51ed5016629886a480a7449c39186ad056a160c130404993ae2bf45cd8a1103c22af201cc20b054a068201bc5ad05c5008e4ce8e04801f101c08540098622479a000cdf3000239bc3fd803900be0004737800f1abe0104011819707b234540048e6d006e09047da8fc9072a01a4251804918c100260048bdd1df6007c6169081012e307c5c14039801e357c02080391ba203d40b3806f022500e601c80011cde2f7402c83d91a2a014c06b80dd18c2399c021823f03be08f404c405380b200e40518d99026e00e426a805f001e357c02080011cde008c1f58197093a01f463080531f763f240348487103e108c77d40a380b212fc02f800f1abe01040008e6f00460fac0cb807d0012) (q (ReplayFast.packedGroup 6 0x368489740a580f220ec440886d102e1d0436087790a1221aa005c0790016127409280a501f220ec40b87411ffe046a07cc2df0016127409280a502aa039418480f882ab01e403d81550fdd086e184883a814b0b7c052800b0b86168c23f8882824b0b7c0528ae301ca002c1ff8881101e218c10d8125065a0974658412580f201ec09283028437218c407888100f220e41978301024b1ae436583690fd10296072815b00f201ec0528c6d10750296072800b090601e403d80a5024a0d6c40983331bad049603c807b0681029624e807900f6442419885b30b6e16d46eb835b035e0d7c13a8dd51b9e0b4c0528d80801703940ad807b024a002c07283091076086c1ad881306663a5a10dc2f31d29002e00581df8a620c12005c0e500160b440ad807900f612842d98849192621aa0adc07900f631b4431400b824a002c07284ff22960c6403b807b0cf2141c689815b1ff2347a0adc2f9046d049600580e505be168c03b8ae31dea3fc410d80c702b6121444185c30b8204b48a58305043a077c09282371a2e141c69742378bea2204431832f107104966998d3b19b2111c092421d892a08dc0bd907680170b7c005821b043a032c603400b80f201ec6ee807b00f2039416f8077001621b4472816d10064544897400b80f201ec26b82df0016376c2628db885a301e403e807b10da23940b688db225e46c429f40e585be168c2df831521ba0c6c19c8ca724960774072815907a503961ab8075019a0af403c807b09ae375407180e505a60b442f3433986360c5416f85bf0b4601e403d8339067e0d061798dd4867f056488043398b7e077218dc5bf05be077418a83190906329c92581a705f20d6218ac2df0b7e01e403e807b062a07746ec431585be0c5418cc5a302f605f405485f0862b16fc03e807700f6077469142f980ee01ec1798d1c85c71ccc89d41df9a3634fc2838d38801311bc00480a91e3d002619192370612210c41f884908a600242978399109d05563f585b7221103e641d881310c644443e64009864620fc424807900ee0c141ae83a11a6e05ec6f54007800e002406bc46f007100260038155015223f400390e30e6a03e4405800903be22f203fc07700f608a2004c0090f7a01e403b90ee801323f417180d7000e126419382f911de438c39b86c121f221741a0833f03d6151c14a85930012174c0498cef00fe15d217cc05f000d0b8e40588fd000e03e40aac05f11dd03e603b807b17c9035e288830910ba004413d807700f6202c03580a7853a1322003c007014e00e406b846d111a0e5403440d781ae168c07c80a90a7604540aa83950f39055624a84930f4503e618f80a910ea03e446182f50dfe229207cc07900ee043c83d86630df243940aa40d780fa01ec184885718fa14cc42740bf8a5e0c12053c0f90f7a125447e80a710ba43e435e873321c6475447740a781f21ef424a8327000e01e403e808702ba035c0538501145a164c5e9887f07fe02fa07cc007120e177c03c80770bca0f3433482f8818301e403b83cc800f01e403b82e30182001c42e90f90d7e199c07c87bd20f60be60b98ad9117903e6003885d21f21af439980f905db23bc87188fc81f30c9c2d282ec800f0c7c1a183a7119a03e43de815d0d8a446c5fb83190c0e0e1c00340f980f201dc0548875117a043c809907a81830be418a80c1061216fc7b7807900ee210c087907b1e7a03e218ac30901821e52184cda121f10be62d1832705db02a48ef40f985ea425441f884301f22122171c8e105c61eb401c844f1ee201e403b8069021e41ec63a866285c70b7c03c807b010e31b40b642df892a450216ec95514962b7c5a282fb16610b1e80d824e80470d6c01142af8fce034c41b42a585ee1f4a145ca89188a354470080410cbd0a2654183c517650a161458a89120a1d7213fc9af122a06c44eb426b9d3e3adc1b38e0684cb281c555812116d504be09782b684b7177c4b742578b4616fc1c6420d9cb60edc72e41bb89f6083201cc2f50071064e12780470809023e14280d2807314cc04787451e0e3d5c0dd803901e2095c12d819304c9096e4ef89d104b62752132c53303aa14cc01c81bb011e1d147838f5704fe03c452f8a7914d20e8425084571cb6423c72f40399eae3c1c01c839704ca15545a14265a4261c8c39086ad0ef644ec526425b8fa2276a12bca5f14f229a43e88a7483433b7477085071d0903e62298c4c811f14cc01c87451e0e3d5c047822103aa03e453f829f17ae3d0a07cc5df0aaa25bc539408f83761d147838f57011e298453f8a7314d627b453d92130e363bbc42985fa811f06ec01c874501f21dec354872124262e5407c80390ef61aa439092130e8a3c1c5d680f90072483c3b8877b0d561bec35487212426068487287450bf60cb40478fc1140506863a28b8081f306ec01c87451f82349448e40cf970a29fc5b48b3f0836114c7764039819e00e43a28f07034203e40bb41a1819e06843a280390bbe14cc1308b5c834300e43a2810f01f20e544a84177930a043c5b4414b82ee25ca067c10d04ad00e6086825704b606843a28f071eae00e413589cc807300e41bc8039021a3d5c067814a8073068412d8f570e8a099400081e7063e0c944d1898d00722722142c3c1177e0dda12dc10f04b60684783827f01f2245a13fc7451eae) (ReplayFast.packedGroup 6 0x27540f38a688027299406989d2801301c4303400780f2001c0048015002624047f0874f0cc223ac02f88db21d205a43db4015800e00543988751001500560038013002a0c142f0852d1a0223ca00ac07d00f601d2009c00700120d940a4807d00f600543a786b90e5e004c1828055069e009403ac4e70a8101560098305002a1d3c39786b9000e00241b2814900aa009449b807480ab01540098305002a1d3c397800700120d940a485c700be46a42a582431d3201d43db80d511b501d603e807b017d01560098305002a1d3c39786b9000e00241b2814900fa01ec475805509ce0d3c49b8542802700543a786b9000e00241b281490d6a0d3c29680548013001c009807700f201fc00380131fc201dc004807511e501de0098077000d01fe41585b100fd01d61c2807480ff174400340778a5a01d64bb8304802700243a780130d2601dc03d807500a201fc114880480ff1cbc349807700f6438c114880880eb1ae4330807500f315e40034075800e01d403c807d00ee01ec02a88b120f61ebc24a815d0152354c5e4843d0b262f4c5e883ff0992076c0b3823309e1015687c884e8027015403f8013052a478c060800700421514072906b204e045e29691be81cb16942a28d5301f2039428c40f988ea0ae2072c545052a0c7c1258007004216942e68075062605844cf8334818319dc00340138026001c8e882b3018200847918b2f23c103062a2807d00ee01ec691852d1861004e8e885a50a8a354c1a18443000e008467b80130d8611dc57b407f800e0084035c33d1b960c7c59790a680ab16943a7866100f201dc035854500fe0c9408a887500a901fe3f7869300fd02fe273854280d71d3c35c90f880ab210c83d8794804b43e442b4015800e002e12185d48013001c004886d00be15e44374009800e00243a7800b08b221aa005c5d5000d00268278876800f002400380250016015403c80770182001e3328697000e0054004807f0fe5002602a8015001201ac40190e90cc61be400580bf0fd61a2c3fc8d770ffd02fe00a800900aa01ac40190e9227e198a035c009002a002c02f8805104a1fac29888450609002602a807700f6002403580bf03621f6c072914f0cc903963e4805500f201dc072907b0fa90396005846f092e136424e914d00da043415187e8817f015403c807702e2198c14c806b001244d43e4406b8502002402a807900ee01ec11286950d320a6433390e920f601ac15d8829246a2072052c6970d9e4012004c015014a07540058055002a002403e80770d160bcc2988bd71c9a340c8a5861904de2d5444240a58a66002a035c29f00ee01ec140806a804b0024003807900ee1e6483d8866802b0c24003807900ee015405f801510760c84052886720f6043c292401580aa0094054800b002a02fc18485a300f201f487481b10cc619a433382990e321b443bd844d06d604341968ca7093a48f42279133108621cc23b84751b810096005801500da02fc02a807900ee0094355866720f601a4060c8b702e50096036877b089a22dc0344015817e015400a800b000e2204060802511c90306874866305321dec226810d0dd2230a05fc015017e0c244318321000e220402a802511ca43a4052866311861be408790e511a10096184801510c60c8400580a9004902fe184800b0b4601b405f816d04be20a205fc00b0612168c05480bf092621cc3458812817f01541848007017e20ec42190e9021e198c37c90e5109102fe02a80a90016168c003832110e6028c40b881d21d2043c33186f921ca208a051c0a31ea50296054887480ab0024005853100fa01ec1828d350f6d00962489076802b001c03c807b002a009442b80f910ed0096052801500fa01ec87c802518fa213a012c015014a43e4003883b00aa177c02f802502d90296005807d00f61af43998d8d03bd0156005800900fa01ec3db80550d7a1ccc8718d8d017e1eba02ac009000e01e403d8795225e1e6200ac0150642177c005800900aa1edc89e8491004a236a02ac3210bbe0154005800900f201dc89e849109261eb41e6806880ab00242ef800b00fa00943d484a10fbe077a012d11921d1005619085df0012001c03c80770f32151c43a83cd10cd002e00487bd000e21ec00588e121d219a447e85e10bc9002e03689070bbe00243de807b00162284405400b801622f42d3849100f201ec4fa8c6d10b9002e03689070bbe002406087bc8013002400580150d221cb402f82ec802b002402a880b000e21ec03b88a70fc9002e004800b106a0c2442e8025065a3a6448380a5101647a40868117002a12743c840a580120884184808710b9002e004800b1016015600481650cba01f403d88fd18fa448c477400b800e002443d805510ba0cbc75787e48013001c00482df010e086c052800b01ca046c179807900fa01ec6f18e911fe23ae4198815a823702942e1800b01ca0b7c03e807b0fde046c19682f31d222b8c70482e506ce072c9088ea0823701e403e811b05e6378a08dc07d00f6046c8048ff11d1a0a043e6411b80fa0bcc75c40a58016039403c807d00ee0d6c052811b10c6204c1998de71a6205ec0be807d00f6450c4278c7d10ad046e072800b014a0d6c03c807d00ee046c41c832f0602379c69886bd02f605f4399914311e6438c480411b81ca029403c807b01f3))))) (q (q (q (ReplayFast.packedGroup 6 0x84299800f054a0bdc49d83d30002093419b8022809f152402f84ed01f2040c2b9827b244e14b43228169061614cc0078145009e0cb40948116809f16542ce804e8207040c1224129a44e13ac2ca859d02d20c2c299852d00be15cc094893b07a61e9c027c04f05c904a61e4830b0c42166c3e9809d02760504219839514e10276039813f08e2234c43a404f8b2a16742cd85a5117202748e7813102520f24039889d009d05160b4830b0a6614b408082b6822f440c08b8b1101ea36ba08bcfe70bf22c3482787708207093c1908575120a087a07cc56904f1008e15b83210472008c0f3827e812f091c423801d012e0b1a057d0750889003e89b85490b4a0c942f88103052a003c43482d704ea045a007d1f305de02bc2a480f90a5a003c2cd84fc81f302bc3c681d1039e1094296800f820614447eb8549052a003c2478dc9203102be08183250b4a017c4f3912b052a152418380510a6611c429691370be214441388265189e03e418885cb091e166c85680af04520512081c219020614cc0e3410386860d1c2d281eb226e040c1328275852a1eec0c241038b4a44dc02883470f1a07ac296829500be15242ba85330bfe003c2388265030a21a40e881cf09f241d4212822902060512132d1e71f2e2e8212ec3af002508fe1798bd704c108de5c08237205a2de211bc533031108661438028831308cc15b4177a26a455c80240cf82ee033a0bed04f16d505ce56a8ae50a6605cc0a48aea82e72b54572817d005205cc0be8aeb15aa2b94005874f1ec6072c7ec8a8682fb2bb40bf8069031205f45738aed0aba16cc5e6418989422b820bfc05f15ca05fc575817d15ce449c39186ad226a2094518417f95ca05f47458ae682fb14b457285790a622baa0b9c5331bf905867a18589234904be17b817c810b0adc0ce81e718222992041c1e70b720a7c89a86a90d461cac357839e805314cc0b9835500be171c00985450b4a2c4c2968219031208fc01482370172020c27c91911eee16841498161025e15a4302847f0109058605c8e31010904be2e3852d0a8a08fc0bf88cb025e15d2041c05f06aa004c589852d031208fc014882d0b8e08640c4805f06aa004c589852d047e00a42a2823701720582014c029202207e41499221010508fe8248545043208dc05c85c7105a09720c4c5c70b4a167c2ce8189015e1f5c0d085590ad202c43fb81608313171c2ce82190a8a08fc11b80b903120a4412ed215010906262e3805f0a5a232c12e81b70b4a167c0098b1302fe0d540508ea5059646a4097c189025d09762e38c2f0fba0b2c303423fa022489a11bc3550b8e033431f88ad241108661ab81ab8976319a0d0cfad244d05fe2e385a504d20acc4a2834f23521564042417380be004c23840858a5a004c2a2805f0a66232c2388b13010a105c11f84bb0c120d5c0d5814905ee36a415b8ecf02e50216009805f0a6611c429688cb0a8a169405b816109f246440428189059206840978607126608640bf91de825f152c617812e82ff300458984711196231c086825d02fe106411b8d3707b23b6a11bcb13234a301210cc0130a8a08a446341a18026017c2998b1308e2232c2a28087045206841a785568343181c3048569185e12745f08adf1662183c4aa41898026017c2998b130af902167bb8b13102202140239063054a152c3be88b9069e068400587550e5631642bf8a330dee062402e41a1856e04bc1ca826482c302d405b801300be14cc58984710a5a232c5d0802103f2086415b82c902c2204481e8d0d102905865898471164239442b9856905ee0efc30381a1095e0b4c0248145021a103c58e90890211004e00987770a8a14b412f87f50b0a08dc5d0808191c60202009c5450b8a097c3fa85c7029216fc2cb805f0b0a124c24684dd22be1274300887905ee0adc0098001033a058407b83a103ce292a0b0cbe71b4a1d9c525816118e5097e2a288330b4a124c20e920b1aa6237c2bd88f484bb01347c74237883e41820afc79302bd08ce0af85770b063f0a114c5a518a5001e0038d4c81c3001c0704225800e3e4a0d1c0070345087600387808437001c8a44215800e1832102c0070c8507c62038603004d077e2838e9e83b737841dd8c36835335cc0fc416780be2dd42a38321044247744b68167171601442ef85e50da62bd40d48c1914c906a61548af50bbe0c84467913b0bca1d7c399836d1dde08545c38421203a1d6415b417b8bc20c843a487430ebe1ccc14c8eef03520aa40e58b8b203a05ea0e5c3210146450a0d4d13514c905f600982b682f714b415b4167941a15242d28167156a3c244fa8b870bc221d40518b4f1a8229920b3ca0d02f62bd4028816682f7178c02f8b7512c60cb41978a6502e314b415b91a90a962e1c0b88b7d1bda2944335829d04121b1c55a417180be05c20b9c4ff0782004a0b8cb750212103c5c385e10a8e059c447805112da2bd48b18c4882cf04241ca8b4e82c329bc53284571495056e8d58c9e82ab13b48f3412588da00e208dc3a11c7d039601c85db06f903560d381a9194d034e2ed82a6818341d40c940bf8ace0dba054c41722fe383a03fc147054d01f62ed800080f70a8445f407983ce2fac102407783e238ea03ac2c70d1d01c62e3880d06f6126c02ac4b909760a42012c5c70b2e457c60d4015971a) (ReplayFast.packedGroup 6 0x103c7d88ebf093a02fa044c53316910216119839b16d60e5c32440818a8e0ca45b6863e80e30ca4076402580da002601285c70012052201bca81170e1d6c78c4025804a16fc2e282b70b8e29644e581e70b522dac27391350d5230145744025810a16fc2e282b70102171c2d48025002e00dc1648071156a28345c38231044e47ec090827d0506153c5ef4071853e300420d8071159e27dc89a40718836079c03889fd143a0e84273826d0e4e143a038c41b03ce0a7c7ec8207112a1aa435186830d5e493c1018f3f09ce09ec196898700222c3201bca65145e2a042738037035900960428017010e021400b859501f602142a285950d1a16fc00b847105660094044834300e102262df85c70ca102162df8081010a2d8404485bf0b8e29dc14f8b7d112a1b144be40898b7e48cc5624085810a16fc2e28845056d02162df85c707362962040c5bf162501de2cf8107147245a2038c31f00e1018603b8d0280ab0dcc1274021a0ea3c1443440098012020402a806100a200842fe82cd061500861218009178215e45648021113243ca030c081093a0084004806d010a0a1c2bc8ac90efe06542e787570a221c54301861e80ab020425d84b90042002417e806101121da402a408982b60a32030c0810486002417e85791592173c3a78f63092a0c9c25c849d004201b4008837f01121e3c0308acd0126043409d8241030603ba042c00900c102060048cd70af2353c54e8009004215e40ff4021801207dc03040098b4a008408a8081063e0d0c4108d5300e2182423b838700110206121806f03c6003c29680290a3d008627d802080df124c16d825e807f017c2a2836505ee00fc0bc825d136244dc3fa847101ee3b0201fc1b71336017c4eb8915007e279413b804f802e004a01fc10305f500de2dc840c806705043c54017801e017c2a4852d0a66005c01980370642072c5dc82f70292000489b8875009e11c416480851c1900de119913700be003c2998c01246605b454f8a9112722ad42078457189100ce299800f002e14b402f822102d200fc0198bb905ee052400082b700ae013c07c8037150a28f4517806f133500ce01f800f0a6614b40408033079602ec15b8ad11e1e3f645678ad305c6186a05dcad117d102060af82b710be242447f922d10f900ce0408169002e00fc296859f055a02ec0194081807e05a4299800f002e13e40e781d10a5a017c2a485a5084a1a7c05d8393010211c408081130ae6409c482912b0a4e087c43485f682273fb47d6807282032b44084861d036502ee1d8908f076600bc625403f802e13e40e781d10a5a017c2a485a5064200fc61d82a90d3e04a405d82d50f4a1b1c1c9822d1082146c2ba40bb80be005c190803f055230ec0e881cf025215242968425017605a429981012256044a094c1e108c20ae2089c1010a4e21d42478ca5231d04067f6906b0fa502ee8318f05232e3eb201fc52d002e073c0b483210e3a14cc007805f05ee0524000804f007e418c83a8fad054a382c3dc914b029e0edc703403f8a66005c00781490a5a073c0b483210e3a0bdc000805f009e067488181d10a9208840808181007e0d840d782b901750406110823b1c02311401d8100807f14cc0a4852d056e0bdc00082af00be013c0ce8cf3188a00fc0808e010ae60a140a782a48203197c10083c5078e245462489ae81f3079c14f89af219e2692027c12904fd008e8d481910ae9005e89b80230a5a14cc01082b700be169402780170b8e0d548d481cb1196152c2b48c0102e216e407c89d7166205b45cd83a10542139c08990470412106412280a120ea18c207cc52d0a66008415b8023009e005c0b885b903963004633849d2352152c00780f915be255454f8b4103620a84273904f19ea3bdc39384390a1503e629980210046013c00b8171081e013c01180172352159c2e3852d119614cc01082b70742115c76e8ebf02820a2200bc5330042003c02f801713162e7c5888b451716115c49e8711209e2ec200bc05f0a66008429682b7002e2dd45988b9b209e1c9c502401780be003c29980210a5a0adc0988145013a040420781b1002e0dac07c8b12828b14cc010852d02a2051431081c882a30084299800f15ea0cc455a817b170d0516299802108ae12841ca8f410e2213b4913817d09d60202098c02112aa25b43e88986822f115c091410195fa2c443b18af5081e048a07cc6d10e2a003c07c893d02ce37a40a840f98da21c5422b9164813b2b7c5988955168a04240d88fcc809f152402780fd09da0202027c0230a5a14cc01082b7001e017c2a48ba105922c4c23890a1009e171c1a788cb244e05542cd84eb013a41d407c84b3048a067c30285ef0cba0a5c09d91011e06127c00d81f2813b2c842b485730c0a01cc8808adf166225540d887e0809f0cb402f80210a6614b41648b1308e22e8485085330a5a008415b81010046003c02f8549244e013c1e490751642394413d8573022e02743104129856e06740f38a3d036224aa081c4a113a5008e29684ed03f6489c2758533001e0bdc01190750442017c01091370252040c00082b70a9215d411e895f10ea04c40f38a4b05c238ca098c1b7122a1c1c7194129a0ea00042b9904502a646bc13f828a820715a43c28216804744dc2a4805f09da03e40818573244e13ac2ca852d03f6)) (q (ReplayFast.packedGroup 6 0x1f4c0a081ac83e3034c6174097847616fc0b8806d03ba10d41088363067607c48ae89330a8e108c0f2848b0bde12542b48096849746bc0308397131d075e150829f03ad08ee0c9806d0496151443c824b002e00ac036819300260e54012818902ea085c0f388cb047611c45898e80849700440c98189106244d47ec81d6829b0044816814c848f24142524193805614b42988051872e0042007c051001e03e2057c325001e151c03a80ae81c7038c0c9420b841600aa037c017009d00de0378011006e08b41304233846622ea008c2330021071e11981c6836b08cc0da4131846604c205fc233017d04be119812e807f08cc01f424384661c1a0b5c23302d50126119804881eb08cc07a424184660b8211ec233134d08ee1198c04847308cc312423184663612116c233220508a61198a64844f08cc55a421f84662a4210dc23315f908661198914842f08cc52c420d8466275a104c23313c9081e1198a06840b08cc5104203846629ba0ffc233162107ce1198ad283d708cc5c541e984662e7a0f1c233150907861198b6e83af08cc51741d384662aaa0e8c233128d073e1198938839b08cc4c541cb8466274a0e1c233135d0606119896c82eb08cc4e5416784662582076c491020d01be119805f173600ac119803717621f3c5c3404f8466044c0084037846605340278b0d00de08cc0ba80ed02ce2e6c01b8b6a82eb08cc0a6804f04322c320b3c05f029b08cc008804f161a02140b38acf1fb21aa435187210d6e449c15b83850b8a353c35a8a81065a0c040a68493083a123407d910082cf08cc0278b0d06861ad415b8511108a059c540404f846603b44c3806d173606c40278175069e1ad415b80a3143a00a400882eb13c5028e19080a3020d05d61198175030105f6119805f073600420bac23301da261c540817d16d6113435586670362070c0ba8a1c838708cc0be8085002e00420bec233150201b45cd823301da261c24991350d561074333871524163f04086851c809f08cc0be804f00be2e6a027c233159e03b40278b6b0eb60b145c3404f809e05f6119817d030301b45cd417d82fa08cc076898703622b3c3158a8082fb08cc0768987002202140d88c0102fa0cb44b1417d84663004633849d22c633d2076c23301da2b3c7ec86ad18021792019c6e3006505ee1db8e4a80eb41d4782807482d3259c0878b4882bf0d340d580cc813b0ca40b4407d8b7e0e8422b88cb00f9019e2998b8c8023133433f8b7d00222e440e48ba88023070c0088b0500da2e44033897d174a413c388809d0bc244cc08cc10d11cd0276227893d0055020622b8bcb03d1019e03381c312f9019e5b0810f00222c140368b911ff639041ed837516f900460088067158a2bfc04e808112f90276008809c81030a8450b82b50d521a5c46e40678022285c1b285f30686019c35a811914ee0adc8f1897d0b1a2efc04689dd03aa18d2008c29523c62e941438a7702be2b141508b7d0bc200ac0408011030a0824655843502e20b640e68419092205ec5c882b708ae139c2de8f5f0d76127484982fe8103124c01240118022157c29a4011850e0a542a3832511e23e5c1258011066e01b4028818102fa11c43d582f080230a540408349002107263e7802a827704ec0ec40ed80da0c8c07680868387070c0e39233010e2b120e3c1650369061e207802a82332ea4582809d80da2e940438ac5022a17ac04e8327142e04640c3814d23f502760438aff158a0c9c5d28a17013a00940ee81d523f638bc0e98e36838748dc5b081b7872a00aa0dac65d02d3151c0b441b3920a07e20d7c395178d06b610683c307723962039c0730055067e59d83c3077239fa0cec5eb187d002e579800b205a2bc2005c53315ea002c3a7904f15e5056612e817881f703ec0ac419581f614da0c8c0fb04e5060e07d8562830303ec49f417d81f61efa050c0fb0141045607d811482f703ec0eb417181f630820b7c0fb1849049e07d812682d303ec8ef416781f609a20afc0fb03d5057607d83fc82b703ec30a415781f61f1a0aac0fb0969054e07d8eea82a303ec85a414f81f6354a0a4c0fb20fd051607d8f1a827703ec0e1413185422b4a094c2a70055048614f83330d4d044e1cb802a8223079c0ab4109873200aa083c0fb13e9040e364870d040a086c02b82c082030f0c01540fb8b4e16942d180f9805608cc55640f7877600aa078c25314a502fe4b7899a81770f14015409d8efe3072047cbb51dfe2afa03dc13d20ea1f8a02ec4ff011d00ae015853901e100ae29981b50056017403d8819010e13342d3876a80f7017424a802b13fa05e48a1852d00260c8c15b8b41004a2a7c273807a80bb255402e8b55107a2c72015c819002e044407b8b4515be02740ae8495145a127402e87170ee2308c52582a90055027600b80f7022203c4190854707362c741678687093a00ac15482dc805703e4190849d017e2cc404e802b062e13240a6895515be06c402e816f0cea183c6f48b1c813b005c088402b865a02ec015809c81f3003c07bc051099902fe2a38321059e017c26640bb821211cc2a385910be227d419483250365024e036805980d204446698b490126294c4e2823316c2009402c853116ba232c0f383a100fb01f4740409380d208cc5b0853105e600944658b5d0c922d241d08be719a6) (q (ReplayFast.packedGroup 6 0x2c02010c39916d229540348bb7022d004e110800d0a66001429885731dfe418c83a80af003a006c01a8045033a19140839141004210dc012835b01d6008c8bf912b120a004a012c02b144a0e64290402383da12fc83a80631c9204d426c87a10332338c0118d17188637d2011c02b00aa06bc03c84ac80433bfc00d846f0bb611b404f8001004601ec3d08163018e0082011c35b0056189c5f88054804303ac89580138f6a17da006c5c30a6215cc77f800d20c641d400e82f3033a091432285dd020e04dc8f38cb0801b011429981d50b86001429885670ae6027c41282f30bba113c09b800d018e0944293870f1c96356c6cb8def1ca60fbc07984470439003617985c30bba04dc4128043003200740ea81f919620ba41e784a50552055c030800d0c222fb46a38774801b011402181a7001a01ec9198918800b0014011802100e2004a011c025000a0b7c01180250a6601b4014868b00b100a6012853303aa08fc0124023804a001416f8025005614cc011839903aa064c015923315820bcc51d9125156100960128021007e00a40a6405183de004201fc1c7000900960028165036a008e0c58004802700140368087004100160c9806d000a008c028803f0056044c00985330d4a01f40ea8b0115f2250451b89f3081e02340f38e2911ae33f2009c02b004600840288005032601b40c4853505ee004c012873b03fa04bc46584711626491a03ec113005600fc0028023032601b429986a500fe01f4509806712f206c40bb407f924e29a44f581b1011a0a04052822a80fb079c1078a0f00fa282a01fc03f00a201fc2998113135901fe02881c2807f008c0c9807f007e0014011807f00a20bdc0ea8bd7017d01fe03f8023000a064c0368533005628ec0408397133102060158845131e24444ea81b1011a103c04289d10742020422b88d71db9021623681ec80ff064c0c485330226276203bc9d90732271a028c023004200141a1844300a2478c2b4856f02a211dc3054051804642540104023800a064c01480510ad2008c1a280e50a69008e0118051030600140148193065614d467882a9069e001401483550b8e064c03b85db0aca0c7424080a080a3064c002802923520d3c0118bc1065600ac028814903aa00ac2e382f31c9e232c0bd40238bde17ac002802906aa171c0c9806d0056232c03f81d50a6a176c68581dd004646a45e08605066e11cc2b880a1010a02c40478573048e092a047c57501d2034a042c06d0536434a011c5690ace00142e385ef00fe064c01485350bb6342c0ee88cb005601b4069813700460d5c301808508f6056a042c1d50c3201ec03080b3123501fe0c98005005201de2e38f5b0a69008e1aa81930bb602b2004c02b05e600040ed8099151229b446c8201033500162a3806d000a171c0048d6f0041001601180210e7601dc0838321002e151c03f833703ee021430386090ace15a425d8477019a471407180ef05620244096811d000a050a042c0230042041c19b873b00ee0c8400b854703260d4c03780cd0db6038c0158a3b030a0cdc03b83530db61cec06681070642005c2a381930ace039c3028bd9049e11cc186852b02dd01fe0118ee900410156493891103ce25e2011c017032614d41798f070326232c015806d066e008c00c80b1082e3c0c069402385e63c1c0c988cb0056023c01180e70f56034a011c08f016a01fc19b80a3010a1a2c00b805505e6064c465802b06aa0af401180eb0ace29b448180971c6209bc8c88f97177a22a40008e8f01b2058c46c87e3008218da04bc0310a5610d41224023811e02d403f801705e63c1c01580a306aa151c0c980d3004604dc05686030bee0f4c018852b04f101561798f070326232c00b85ef109a00ac05183550a8e01fc04780c101a6039c02a40858146005c0368037012e1a2c042409b9c0e176c70a4097806e2b0c5c7897b0d162d7c39c8b7a811f171c19b835502bd01fe14b85c7066e0d340d586da80ef005c190884c80eb06441da4021847601d40c98a3b004214cc03b8f3b0ace07540d6802a80ef08ec03a8039004214cc0ea8193147600ac0368933015206b203ac23b0b7e008419b808f01363cec05e8075052245ca03ac021047614cc0ea81930d4a176c04d8f3b0b7e00ac04b806d018601dc49980c50dd615c434091af00e901de0368193047601dc2ed8a3b005602a403f40c388da08ea04dc23b032601dc51d802b0ace176c0a380d2811f08ec03b802100da02d406a84bb2256122c24a85db01361f4a03bc5bf01f6079203ac061131a0e644c74021804201b42a38097047616fc19b80a9181e24140738869028a159c19d402180ee08ec2df819301fe01d40104077847616fc2998193075e1074249886502b6193c2448077018501d60c891b2804308ec299802b01fe151c04b85bf02e246ac2958bbd037e07940f88fad00ea00840aa808f016a0ca424090c681ff151c11d89e70aea0a3c19d408f847614cc5de852b235600ac0c986a50a8e16fc7d68075015e011c0aa80b5065224cc07f90ad0de61a743e98141011e067c15f8212837f00ac11d8547213241d40c2c1f10ae905c611d802b012e05c483a80d300e505c60c2823b048a0a3c2b4833a812f08ec2df819302e2077416c84350a8e095c0df80971e76329c239847f20ee08d42b3802b03e2) (ReplayFast.packedGroup 6 0x32c400740a580264822051c013234d028600987b8813f27bc007409b80263d6204ac2f3001d024e2eb800e8123170c007408f80262c0a046c0131285022e00989ac8113004c0b9408580262502040c01306b501fe0098b0080ef004c51b40738bb6003a036c01313e501ae00989f0809b004c5834047801e06f40268bb90352170c0a94041804a256a01ec025121900ee01289228017004c0054027891212341ff8026806f00dc01e8ebe806f004c786806b0002393c01b80cb01720f7c2018fad1d96322401d804103463a8c7f987d28083065c705403d9c9e00dc05c8fad01ee322201bc00f0a6601ac00080571c9e00dc29581d5075a088475f8129070604dc09e9075008e369c6b58d2d1c1607640798041007a06e403b406b801e393c29881bb0cf900fe002803e806f003c2988ec9006e0164644403780d600dc1d880b9104d01ae75f80451d910176249841d008610ba02dc00f089e026c07b87b0808711b4007403f8022044c4ef402988de003a012c05d005200fc012801300d205cc1d4800f0a660952012c005001e00a4012403f801e00a4036803f004b296c2998531004a21145b4403f807e004c007817322e2124424e805a807f003c01485330072294a014c00f0052209403440298026003c02e803f02e606c42e182f30a621774035923d0e221c4c38c8f630e021b4c1b5832d00860aa417381370051010e01f8fd9056a2a9c021920680d7003c2998005094200940298b6880bb0174044800e80bf003c29989c480bb00e40028b508073177c1304013801e0bd400785330226003c0d2819300be00e40338013027a393c6ad802b00ba392c84780b280cf315403580bb1082393a02ec06700ba01c6068806880df004c007401b8036007c0b19045103603dc2c5406b9c9603dc62a4063876a04a202fc32706fe15bc08a405d824a003a028cecd00563b12016c1fd03f6031c016812c809f210405d8eba806f003c29883b28053311400780bb01ee382c0ca809a804324444d689d5133202544ef40118a66003e037800f0022002c027800503fe017c0e4821a8023013c02f801109261074010811f000a003c014820503d607a407a81cd007e061c0468bcb189100a6008920b0bbe0462010c021009d005e64580f71d81003e027852d001e001400b818906ca004402f803700ba3ddc7e783b1005233dc0358071027e04f4000812900a215cc2b380ab00c61b940ef4071800a005c02e9011006e151402690d50f3e3ddc1d8807100e60684782919680f315842ba4071800a005c02f8011006e00a42a28bc32256149c373837080d708240e5820d047a082a02ec011002e00dc24980110a8a053c01080fd11e901465fe8c85008605aa01bd20b0021005e0028189045a0142008c081006e01fc00b801105de075c00282390fe100de0088017006e0bbc002805d00e201ac048821680e302a404f406ba1ca114437e90890d5a437a02ec081000a07a412d8202806f004400b800500f20bbc12d8240802f0044007803703aa022c0028017002200dc045831f00e201ac047805d0a5a062201bc08b0022003c5eb80050e861c5c3a488e705321dc4399808500f244d415a831f04820a7467f80370b92024a045c08100220014193807f246607cc0b686ff044d021691980848103017c07c40718022001410485df00e2019c473407182ea072c20d8011000a08242ef820d0d36469437f832700e101262ef841b0b6a184a00bc2390bca1ab40504011800a00440ff85df002e0204045821e802f004400281ff0bbe08c4473401181460204008923303a50046024839b002e0042024c0a3014a012408480108093020402f8048814b001425f807f04721c5c3b887f1246604c405782268147001405180ad014a02c447385df0b0602a40e68451112902c600280790bbe1c5c3b88b5503020734057cf8501c102b60be80a28153177c0f540a5800a07a42ef823316260582051c06f02ea00140f0820702e612a40b340a19fb2021415d409f9a0e08a204bc02b01763212049d01d0311024612d81e0811f090400281e30bbe239a03cc07903c1021e07b8eb6810b073c08781d2810301bc117407f80de021a03ecc1301ee35a203cc10f039901de10a862e80e3090c10c406780be035c91a80f880cb259c49a897112fe04e44a0402b876e00aa031c065005501661e3802a808b0ee40154043874200aa01fc457005500d634481d0805314cc0ac402581262d8a011c0050c95008600281788033043c77c401388120034298809f0ace15cc77f9063003a006400f8021002610743504013881200340098531013e159c2b990631dfe0074010802b0a66018c01181ed005200943878039006a00fc1408399160100fe1cc8a12806b05cc1408a02804b00ac2998453004900a601c83a10236396c2298173050201e44f44023801a14c40158533004601dc299802907362742014c533132e21144e240238a66003400985310ace15cc204809f20c63bfc00e8021004600e40db817f005200962568b5c804700e477f801d03f600ac0118025046e002c014845d16e229742b68a0880532d244ff856d149d009601589c107322742011d063013e08dc72d8e610a0e38aa010c1fb0056176c09b846d08de008439e823680431cf42998005004229cc0338b5d1746045c06d832d06fa)))) (q (q (ReplayFast.packedGroup 5 0x7c025812b089e005400d876f00e205a401a806506ce048a016c00f002e113c4308015065a00b200fc00f0122007c09d402d8ede01c409181688013005c007809109ea14ac8d583b1006604a40168009003f416c430802f03aa041c190847b0381002600b84f50a5600b42cf800f012246ac01983b10252004c09985730ace075400e804b003e041c19087d923d211ec3f18009205a260200fc04b002e13d4007852b012246ac01983b10252004c099812b0ae6159c01d8015003640b4489801f130100ee00e81b3025100b600784f50a56005c04891ab0066010c1d881290ae604ec0258021002604cc0958015003600d4016802f814602f420b402d84d604244a5402181220aa40b740158096075419491c28027003c00b852b012246ac0198bbd0286003c0e2809102ba011c1e7400f8326005400b802d026e04cc0148043005e0044007807d002647a424a80b103aa00848d7400f801e005400b915f026604dc00291e9010202d46418ddf1ace066c702400f802e00a40218011007a02b4007402f87620ecc01780c9025900c6015826a802b064c00a803b00b2004401881ed000a201c04080b5009e0112018c03b002200c404e81d48063016401d8015006246bc2b98017012604a4020809d01490106847914b181a01d2018c1fd03f6032c482803100c5008600285690041005600b8059007604f40378037000a010400a80b901420ecc04391e90165005600b804300b2004402080691e0600740fd800107360052020c06f030e00da001c3db000500ee00b80430075008604080208077004402c81930156003c01d800501320094020884512b9026600b844f016e3c640848098816f02341cd8b7e811b002c08882368077005c227803b073602340028a78811b0e6c046809914be01dc00cc1b10031003e01e80050736003a055c19300b204340558013007a02b608781091221004e0008005002600ec08480f08027079c11b814b019e12848b88012815707f40fd80b7003a32b204cca691de62dc2046c967124e3c644b8404f809e320a043c02b1d6d01660148016808b021c64140218002392412480ac803f000405580990a0e476a00bc01f002e01bc0808036803f005c0c98045006e210401040178326007c00b85670a3600dc0158ec0803f15cc01b804501d23c0c00f802b1145005e02c8045006e210400b405980de15d40dd8e50808b040405d8c8a8043011402c8c8480270224087808c801f004c010400d801a003a004c009001d01960098064817b004c3d340b5802624a2059c013145102c68a0800e806b004c01a40238026008a057c0130a4102b600988588153) (ReplayFast.packedGroup 4 0x440028a19009a083c53c401380a616cc000801d0022000c009889e803b004400e825b000216cc029800313d623541408a2b02160cb400f80a70569007e2ef8f0e8037004400d401d8022014c12d801b800601da00bc05d00a6017a00ac00103ce0ccc79783ab0ee6161c133401381160ccc4cc400f801e3592006c25b0019003e1998001053e44d48b886a3024224941f986af032e096406e81031bda154a006c001007200260c98a72800300442a6825b0006000453a8fc10736295a003c3330b660b0c5f586b0800301cc0004003812a000600280170052064c000800900cd00060048017001e024409b81c500020aa4082809f024e0ba431c91611b2603ac01b802b1c9500060078017026e41d40048091000202a4173916123420aac1d983a30c8a018400680370062061c03540018026028c00b80bd082e00dc83a800f026e3c0c00e90a10002015c1d9809b027a0af401180c7031e069c03d8003158e037c03c856900a223e41318225000e088a009c01720ea003c09b80a31e06007404890a105d20f3c09e85eb0bda063418780268013004400480170086003c04881d50a5646ac1d880330252025c009813300fa007c00e801505520c843ec802d00410056004800f002e14ac04891ab0066010c1d88129012e004c099807d00b6)) (q (ReplayFast.packedGroup 3 0x9408780130016014c00880050002000c53c85bb03ce07d4057801501da2e4a00ac05d004a0014008810f1e322dfa000c5df0e2e00042d980110016014c3b88f2f0bf2000c5458a5f00ba3cbc0088025003203b453440138016014c00b803f0022004c00189988027004404580011e5e1dc47b1844d013a2442005c05d00a6004c005803d007e00442ef8b551221002e0298011000a002c50c806d002a000c4f5400b80a6004c00880050006002c010801d14f100861408011000a44d449286a912fe1a5c5d3400b8006014c0088005009a01dc00585df0002020c00fc4e7011d007625489268027000c009803f00a6) (q (ReplayFast.packedGroup 2 0x2952009c05d16b9002e02e8b6880130004004400780ba001c0848088800f00040c9807e8003002c04e801100ba001c00980010112014c042810f089a1a8c02e829f011213fc002804d011a007c02440078002014c00d40018022000c000805309fe005402a8927053e001c002897e802b0274005400180ba) (ReplayFast.packedGroup 1 0x110326001c0008009002600140058003001e0052004c005000200241cd8ba28013000c003800d07363594004401580ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31255 : (runProg 6 (evenMask 217) (s31255,get4 s31255 0) p31255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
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
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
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
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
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
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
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
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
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
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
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
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h34 h38 h46 h54 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u98 := (R u34 Z1712 34)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4226,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z5271,Z976,Z976⟩,⟨(R u71 Z2019 71),Z6724,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3256,(R (R Z7434 u28 28) u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4467,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R Z5504 u117 117),Z1193,Z1193⟩,⟨(R u109 Z2334 109),Z6838,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3509,Z7614,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z424 65),(R Z4719 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),Z5638,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2625,(R Z6948 u18 18),Z2625,Z2625⟩,Z3719⟩,⟨⟨Z696,(R Z5047 u117 117),Z696,Z696⟩,⟨Z1659,(R (R Z5807 u107 107) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2943 57),Z7176,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4334 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5312,Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z6750 u18 18),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,(R Z7490 u18 18),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z304 7),(R Z4511 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5531 u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2407,Z6865,Z2407,Z2407⟩,⟨Z3550,(R Z7691 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z514 u12 12),(R Z4954 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5673 u100 100) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2648 116),Z6975,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3780⟩,⟨⟨(R u7 Z723 7),(R (R Z5103 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨(R (R u121 Z2964 121) u125 125),Z7231,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4082⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4382,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1119,(R (R Z5445 u100 100) u107 107),Z1119,Z1119⟩,⟨Z2200,(R Z6781 u80 80),Z2200,Z2200⟩,⟨Z3388,(R Z7516 u18 18),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),Z4586,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),Z5572,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2459,(R Z6891 u28 28),Z2459,Z2459⟩,⟨Z3596,(R Z7750 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z592 76),Z4985,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1582,(R (R Z5703 u100 100) u117 117),Z1582,Z1582⟩,⟨(R Z2744 u54 54),Z7046,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3830⟩,⟨⟨(R u65 Z845 65),(R (R Z5148 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z6014,Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R Z7301 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4118⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4418,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5476 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z6808 u28 28),Z2256,Z2256⟩,⟨Z3452,(R Z7563 u18 18),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,(R Z5608 u107 107),Z1386,Z1386⟩,⟨Z2507,(R Z6922 u28 28),Z2507,Z2507⟩,⟨Z3651,Z7845,Z3651,Z3651⟩⟩,⟨⟨(R u109 Z644 109),Z5019,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1604,Z5777,Z1604,Z1604⟩,⟨(R Z2877 u117 117),Z7100,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3874⟩,⟨⟨Z921,(R Z5185 u84 84),Z921,Z921⟩,⟨(R u7 Z1981 7),Z6435,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4239 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5278 u107 107),Z1023,Z1023⟩,⟨Z2030,Z6732,Z2030,Z2030⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7447 u28 28) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4480 u100 100) u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1205 u56 56),(R Z5512 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6843 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3519,(R Z7633 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),Z4732,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z5645,Z1476,Z1476⟩,⟨Z2633,(R Z6953 u18 18),Z2633,Z2633⟩,Z3729⟩,⟨⟨(R Z702 u80 80),(R Z5053 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5813 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),(R (R Z7192 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4343,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5424,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2140,Z6755,Z2140,Z2140⟩,⟨Z3355,(R Z7496 u18 18),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z310 7),Z4562,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1274 121),(R Z5547 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2423 u45 45),Z6874,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3568,Z7698,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z522 76),(R Z4962 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1546 126),(R (R Z5678 u100 100) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,(R Z6994 u28 28),Z2658,Z2658⟩,Z3787⟩,⟨⟨(R u71 Z746 71),(R (R Z5115 u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,Z5862,Z1790,Z1790⟩,⟨Z3018,(R Z7253 u28 28),Z3018,Z3018⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4387 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R (R Z5450 u100 100) u117 117),Z1125,Z1125⟩,⟨Z2210,(R Z6786 u80 80),Z2210,Z2210⟩,⟨Z3422,(R (R Z7522 u18 18) u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R Z4603 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R Z5577 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6896,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4990,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1589,(R Z5755 u107 107),Z1589,Z1589⟩,⟨(R u126 Z2816 126),Z7061,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3840⟩,⟨⟨(R u65 Z853 65),(R (R Z5153 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z6038,Z1836,Z1836⟩,⟨(R u121 Z3059 121),(R Z7308 u18 18),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4434 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1161 71),Z5488,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,Z6813,Z2280,Z2280⟩,⟨Z3458,Z7579,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z366 71),Z4675,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R Z5613 u117 117),Z1391,Z1391⟩,⟨(R u121 Z2535 121),Z6927,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨Z654,(R Z5024 u107 107),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5782,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7130 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3878⟩,⟨⟨Z932,Z5212,Z932,Z932⟩,⟨(R u7 Z1990 7),Z6634,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z7378,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4314,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1050,Z5296,Z1050,Z1050⟩,⟨(R Z2055 u56 56),Z6737,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3319,(R Z7457 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z285,(R Z4490 u100 100),Z285,Z285⟩,⟨(R u120 Z1217 120),Z5519,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6849,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3527,(R Z7646 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u26 Z460 26),(R Z4915 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1487,Z5652,Z1487,Z1487⟩,⟨Z2639,(R Z6958 u18 18),Z2639,Z2639⟩,Z3759⟩,⟨⟨(R u7 Z707 7),(R Z5088 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),(R Z7202 u18 18),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4356 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,Z5433,Z1107,Z1107⟩,⟨Z2185,Z6761,Z2185,Z2185⟩,⟨Z3373,(R Z7503 u18 18),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z318 71),Z4567,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),(R Z5553 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2430 109),Z6882,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3574,Z7714,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z575 76),(R Z4967 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1557,(R Z5691 u100 100),Z1557,Z1557⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7003,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3805⟩,⟨⟨Z774,(R Z5126 u84 84),Z774,Z774⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5871 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4102⟩⟩,⟨⟨⟨Z88,Z4402,Z88,Z88⟩,⟨Z1129,Z5466,Z1129,Z1129⟩,⟨Z2243,(R Z6794 u18 18),Z2243,Z2243⟩,⟨Z3428,(R (R Z7527 u18 18) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z4619 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z5583 u117 117),Z1372,Z1372⟩,⟨Z2482,(R Z6907 u28 28),Z2482,Z2482⟩,⟨Z3618,(R Z7765 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z605,(R Z4997 u100 100),Z605,Z605⟩,⟨Z1594,(R Z5760 u107 107),Z1594,Z1594⟩,⟨Z2842,(R (R Z7072 u28 28) u80 80),Z2842,Z2842⟩,Z3860⟩,⟨⟨Z909,(R (R Z5159 u84 84) u107 107),Z909,Z909⟩,⟨(R Z1897 u45 45),Z6246,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4450,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1169 71),Z5493,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6820,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3472,(R Z7592 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨Z1427,(R Z5619 u107 107),Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z6934 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3692⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5036,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1633,(R Z5796 u107 107),Z1633,Z1633⟩,⟨(R u120 Z2920 120),Z7153,(R u120 Z2920 120),(R u120 Z2920 120)⟩,Z3882⟩,⟨⟨Z942,Z5240,Z942,Z942⟩,⟨(R u7 Z1996 7),Z6714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7405 u18 18) u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),Z5302,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,Z6744,Z2083,Z2083⟩,⟨Z3328,(R Z7475 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4498 u100 100) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1228 120),(R Z5526 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2390 126),Z6853,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3533,Z7668,Z3533,Z3533⟩⟩,⟨⟨(R u76 Z479 76),Z4923,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1497 u125 125),(R Z5667 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u116 Z2644 116),Z6964,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3764⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u34 Z1726 34),Z5846,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4367,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,Z5438,Z1113,Z1113⟩,⟨Z2191,Z6772,Z2191,Z2191⟩,⟨Z3382,(R Z7509 u18 18),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z322 71),(R Z4576 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5566,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R u109 Z2441 109),(R Z6887 u18 18),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3591,(R Z7735 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z582 76),Z4977,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1577,(R Z5696 u100 100),Z1577,Z1577⟩,⟨Z2738,Z7019,Z2738,Z2738⟩,Z3821⟩,⟨⟨Z811,(R (R Z5132 u84 84) u100 100),Z811,Z811⟩,⟨(R u34 Z1820 34),(R Z5990 u28 28),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u57 Z3032 57),(R Z7295 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5471,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,(R Z6800 u18 18),Z2248,Z2248⟩,⟨Z3445,(R Z7547 u18 18),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),Z4655,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R Z5591 u100 100),Z1376,Z1376⟩,⟨(R (R Z2503 u80 80) u128 128),Z6916,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3644,Z7787,Z3644,Z3644⟩⟩,⟨⟨(R u109 Z629 109),Z5014,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1600,Z5772,Z1600,Z1600⟩,⟨(R u120 Z2859 120),(R Z7078 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3864⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5178 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z6374 u18 18),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u116 Z3106 116),Z7337,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5498,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,Z7600,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5632,Z1447,Z1447⟩,⟨(R u116 Z2590 116),(R Z6941 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3710⟩,⟨⟨Z684,Z5042,Z684,Z684⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5802 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2939 57),Z7158,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3886⟩,⟨⟨(R Z966 u84 84),(R Z5252 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),Z6719,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3233 u64 64),(R Z7418 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4227,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5272,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6726,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3257,(R Z7437 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4474 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1194,(R Z5505 u117 117),Z1194,Z1194⟩,⟨(R u109 Z2336 109),(R Z6839 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3512,Z7615,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z427 65),(R Z4720 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R Z5639 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2629,(R (R Z6949 u18 18) u28 28),Z2629,Z2629⟩,Z3722⟩,⟨⟨(R Z699 u80 80),Z5049,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z5809 u107 107),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u57 Z2944 57),(R Z7178 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4335 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R Z5419 u100 100),Z1079,Z1079⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6751,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3351,(R (R Z7491 u18 18) u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z306 7),(R Z4554 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5542 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2408,Z6866,Z2408,Z2408⟩,⟨Z3563,(R Z7692 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z515 u12 12),Z4956,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1536 126),(R (R Z5674 u100 100) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2649 116),Z6976,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3783⟩,⟨⟨(R u7 Z725 7),(R Z5105 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,Z5856,Z1779,Z1779⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4383,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,(R Z5447 u100 100),Z1121,Z1121⟩,⟨Z2204,(R Z6782 u80 80),Z2204,Z2204⟩,⟨Z3390,(R Z7517 u18 18),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z328 71),Z4587,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5573 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2461,Z6892,Z2461,Z2461⟩,⟨Z3606,(R Z7751 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4986,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1583,(R (R Z5704 u100 100) u117 117),Z1583,Z1583⟩,⟨Z2745,Z7056,Z2745,Z2745⟩,Z3833⟩,⟨⟨(R u65 Z847 65),(R Z5150 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u34 Z1829 34),Z6015,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u121 Z3048 121),(R Z7302 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4120⟩⟩,⟨⟨⟨Z141,Z4419,Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R Z5477 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z6809,Z2259,Z2259⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨(R u57 Z2509 57),Z6923,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨Z646,Z5020,Z646,Z646⟩,⟨Z1605,Z5778,Z1605,Z1605⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7104,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3875⟩,⟨⟨Z922,(R (R Z5188 u84 84) u117 117),Z922,Z922⟩,⟨(R u7 Z1984 7),Z6519,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4247,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R Z5279 u107 107),Z1032,Z1032⟩,⟨(R u38 Z2031 38),(R Z6733 u80 80),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7448 u28 28) u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4486 u100 100),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1207 u56 56),Z5514,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6844 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3522,Z7636,Z3522,Z3522⟩⟩,⟨⟨Z436,(R (R Z4909 u84 84) u100 100),Z436,Z436⟩,⟨Z1481,Z5646,Z1481,Z1481⟩,⟨(R Z2634 u52 52),(R Z6954 u18 18),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3754⟩,⟨⟨Z703,Z5056,Z703,Z703⟩,⟨(R u65 Z1700 65),(R Z5816 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7193 u80 80),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4347,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5425,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u34 Z2151 34),Z6757,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3357,(R Z7497 u18 18),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z315 7),Z4563,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5549,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2425 u45 45),Z6875,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3569,Z7700,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z525 76),Z4964,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1547 u90 90),(R (R Z5679 u100 100) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2665,(R Z6995 u28 28),Z2665,Z2665⟩,Z3789⟩,⟨⟨(R u71 Z748 71),(R (R Z5118 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R Z5864 u117 117),Z1791,Z1791⟩,⟨(R u57 Z3019 57),(R Z7254 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4388 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,(R Z5452 u100 100),Z1126,Z1126⟩,⟨Z2212,(R Z6787 u80 80),Z2212,Z2212⟩,⟨Z3424,(R (R Z7524 u18 18) u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨(R (R Z2477 u46 46) u64 64),Z6897,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3615,(R Z7760 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4992 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1590,(R Z5756 u107 107),Z1590,Z1590⟩,⟨Z2825,Z7063,Z2825,Z2825⟩,Z3854⟩,⟨⟨(R u65 Z854 65),(R Z5155 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6043 u80 80),Z1871,Z1871⟩,⟨(R Z3069 u107 107),(R Z7309 u18 18),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4435 u107 107),Z164,Z164⟩,⟨(R u71 Z1163 71),Z5489,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2281 76),Z6815,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3469,(R Z7588 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z367 71),(R Z4679 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,Z5615,Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z6928,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨Z657,(R (R Z5025 u107 107) u117 117),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5784 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2914 120),(R Z7132 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3879⟩,⟨⟨Z935,Z5216,Z935,Z935⟩,⟨(R u7 Z1992 7),Z6639,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),Z7379,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4315,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1051,Z5298,Z1051,Z1051⟩,⟨(R u120 Z2064 120),(R Z6738 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3321,(R Z7469 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z287,(R Z4491 u100 100),Z287,Z287⟩,⟨Z1222,(R Z5522 u100 100),Z1222,Z1222⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6850,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3528,(R Z7648 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4917 u84 84) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1490,(R (R Z5663 u100 100) u107 107),Z1490,Z1490⟩,⟨(R u116 Z2640 116),Z6959,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3760⟩,⟨⟨(R u7 Z710 7),(R Z5089 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1706 u98 98),Z5842,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2953 121),(R Z7203 u18 18),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5434 u107 107),Z1108,Z1108⟩,⟨(R Z2186 u98 98),(R Z6764 u80 80),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3375,(R Z7506 u18 18),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R (R Z5555 u107 107) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u109 Z2431 109),Z6884,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3575,Z7723,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z576 76),(R Z4970 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1560,(R Z5692 u100 100),Z1560,Z1560⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7008,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3806⟩,⟨⟨(R Z779 u12 12),(R (R Z5128 u84 84) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5958,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3029 57),Z7278,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4403,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5467,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,(R Z6795 u18 18),Z2244,Z2244⟩,⟨Z3430,(R (R Z7528 u18 18) u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z336 7),Z4650,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z5586,Z1373,Z1373⟩,⟨Z2485,Z6910,Z2485,Z2485⟩,⟨Z3619,(R Z7767 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z620,(R (R Z4998 u100 100) u117 117),Z620,Z620⟩,⟨Z1595,Z5768,Z1595,Z1595⟩,⟨(R Z2848 u56 56),(R Z7073 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5163 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6270,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7332,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4451,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u109 Z2322 109),Z6822,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3475,(R Z7593 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),(R (R Z5621 u107 107) u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2556 u117 117),(R (R Z6936 u28 28) u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3694⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5037,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,(R (R Z5798 u107 107) u117 117),Z1637,Z1637⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7154,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3883⟩,⟨⟨Z943,Z5241,Z943,Z943⟩,⟨(R u7 Z1997 7),Z6715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3211,(R (R Z7413 u28 28) u80 80),Z3211,Z3211⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),Z5305,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2086 57),Z6745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,(R Z7479 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z297 u102 102),(R Z4506 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1229 u84 84),(R Z5527 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),Z6855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3534,Z7673,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z481 76),Z4930,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1498 u125 125),(R (R Z5668 u100 100) u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u116 Z2645 116),Z6968,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3775⟩,⟨⟨(R u7 Z719 7),(R Z5100 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5848 u117 117),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4371,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1114,(R Z5439 u117 117),Z1114,Z1114⟩,⟨Z2194,Z6774,Z2194,Z2194⟩,⟨Z3384,(R (R Z7512 u18 18) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z324 71),Z4582,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5567,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2443 109),Z6888,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3593,(R Z7736 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u76 Z586 76),Z4978,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1579,(R Z5697 u100 100),Z1579,Z1579⟩,⟨(R Z2740 u54 54),Z7021,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R (R Z5133 u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u34 Z1822 34),Z5995,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u57 Z3033 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4414,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5472,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R Z6801 u18 18),Z2250,Z2250⟩,⟨Z3446,(R Z7548 u18 18),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),(R Z4659 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,(R Z5592 u100 100),Z1377,Z1377⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6918 u18 18),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3645,Z7819,Z3645,Z3645⟩⟩,⟨⟨(R u109 Z632 109),Z5015,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1601,Z5773,Z1601,Z1601⟩,⟨(R u120 Z2860 120),(R (R Z7085 u18 18) u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3866⟩,⟨⟨(R Z915 u90 90),(R (R Z5179 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z6387 u18 18),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u116 Z3117 116),Z7338,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5499 u117 117),Z1182,Z1182⟩,⟨(R u109 Z2328 109),Z6832,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3503,Z7601,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5634 u117 117),Z1461,Z1461⟩,⟨(R u116 Z2599 116),(R Z6942 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3713⟩,⟨⟨Z686,(R Z5043 u117 117),Z686,Z686⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5803 u107 107) u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2940 57),Z7163,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3898⟩,⟨⟨(R Z967 u84 84),(R (R Z5254 u100 100) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),Z6720,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3234 u64 64),(R Z7420 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4231,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5273 u117 117),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z6727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7444 u28 28) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4475 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,Z5508,Z1199,Z1199⟩,⟨(R u109 Z2339 109),(R Z6841 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3515,Z7623,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z428 65),Z4730,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),Z5641,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2630,(R Z6950 u18 18),Z2630,Z2630⟩,Z3725⟩,⟨⟨(R Z700 u80 80),Z5050,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z5810 u107 107),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u57 Z2945 57),Z7179,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4336 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5421,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6753,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3352,(R Z7494 u18 18),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z308 7),(R Z4555 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5545,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2409,Z6870,Z2409,Z2409⟩,⟨Z3564,(R Z7693 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z518 u12 12),Z4959,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1541 126),(R (R Z5675 u100 100) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,Z6985,Z2651,Z2651⟩,Z3784⟩,⟨⟨(R u71 Z742 71),(R Z5113 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R Z5858 u117 117),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1123,(R Z5448 u100 100),Z1123,Z1123⟩,⟨Z2206,(R (R Z6783 u28 28) u80 80),Z2206,Z2206⟩,⟨Z3413,(R Z7518 u18 18),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z329 71),(R Z4594 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z5575,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,⟨Z3609,(R Z7753 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4987 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1586,(R Z5707 u100 100),Z1586,Z1586⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7058 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3835⟩,⟨⟨(R u65 Z849 65),(R Z5151 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u34 Z1831 34),Z6030,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u121 Z3055 121),(R Z7303 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z157,(R Z4422 u100 100),Z157,Z157⟩,⟨(R u7 Z1149 7),(R Z5479 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2264 u12 12),Z6811,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3455,Z7569,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z363 71),Z4671,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5611,Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6925,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨Z652,(R Z5022 u107 107),Z652,Z652⟩,⟨Z1606,(R Z5779 u117 117),Z1606,Z1606⟩,⟨(R u120 Z2908 120),Z7121,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3876⟩,⟨⟨Z924,(R Z5192 u84 84),Z924,Z924⟩,⟨(R u7 Z1986 7),(R Z6542 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7358 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z5283 u107 107),Z1044,Z1044⟩,⟨Z2035,(R Z6734 u18 18),Z2035,Z2035⟩,⟨Z3317,(R (R Z7449 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u38 Z267 38),(R Z4487 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1210,Z5515,Z1210,Z1210⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6845 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3524,Z7637,Z3524,Z3524⟩⟩,⟨⟨Z440,(R Z4911 u84 84),Z440,Z440⟩,⟨Z1484,(R Z5648 u117 117),Z1484,Z1484⟩,⟨(R Z2635 u52 52),(R Z6955 u18 18),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩,⟨⟨(R Z704 u80 80),(R Z5063 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1701 65),Z5838,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R Z7195 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5426,Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z6759,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,(R Z7501 u18 18),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z316 7),Z4564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z5550,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2427 u45 45),Z6877,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3570,Z7702,Z3570,Z3570⟩⟩,⟨⟨(R Z545 u107 107),Z4965,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,(R Z5687 u100 100),Z1553,Z1553⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3801⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5865 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3020 57),Z7273,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4396,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z5453 u100 100),Z1127,Z1127⟩,⟨Z2213,(R Z6788 u80 80),Z2213,Z2213⟩,⟨Z3425,(R (R Z7525 u18 18) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R Z4615 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,Z5580,Z1369,Z1369⟩,⟨(R (R Z2480 u46 46) u64 64),Z6898,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3616,(R Z7762 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z599,(R (R Z4993 u100 100) u107 107),Z599,Z599⟩,⟨Z1591,(R (R Z5757 u107 107) u117 117),Z1591,Z1591⟩,⟨Z2836,Z7064,Z2836,Z2836⟩,Z3858⟩,⟨⟨(R u65 Z856 65),(R Z5156 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1874 38),Z6074,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3071,(R (R Z7310 u18 18) u28 28),Z3071,Z3071⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4443,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1165 71),(R Z5490 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2284 76),Z6818,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3470,(R Z7590 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z370 71),Z4686,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,Z5616,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z6931,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z663,(R Z5027 u107 107),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5785 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7133 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3880⟩,⟨⟨Z938,Z5217,Z938,Z938⟩,⟨(R u7 Z1993 7),Z6675,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R (R Z7399 u18 18) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4316,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1054,(R Z5299 u117 117),Z1054,Z1054⟩,⟨(R u120 Z2076 120),Z6741,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3324,(R Z7470 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z294,(R Z4494 u100 100),Z294,Z294⟩,⟨(R u120 Z1223 120),(R (R Z5523 u100 100) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6851,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3530,(R Z7649 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z470 76),(R Z4919 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1495 u125 125),(R Z5665 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u116 Z2642 116),(R Z6961 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R (R Z5090 u84 84) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5843 u117 117),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u121 Z2955 121),(R Z7204 u18 18),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4067⟩⟩,⟨⟨⟨Z35,Z4363,Z35,Z35⟩,⟨Z1110,Z5436,Z1110,Z1110⟩,⟨(R Z2187 u98 98),Z6767,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3376,(R Z7507 u18 18),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z320 71),Z4571,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z5557 u107 107),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2435,Z6885,Z2435,Z2435⟩,⟨Z3579,Z7727,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z580 76),Z4973,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1566,(R Z5693 u100 100),Z1566,Z1566⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7017,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3808⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1817 u107 107),Z5962,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3030 57),Z7283,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4404,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5468,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R (R Z6796 u18 18) u28 28),Z2245,Z2245⟩,⟨Z3441,(R (R Z7530 u18 18) u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z337 7),Z4651,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R Z5588 u100 100),Z1374,Z1374⟩,⟨Z2491,Z6911,Z2491,Z2491⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩,⟨⟨(R Z621 u45 45),(R Z5000 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1597,Z5769,Z1597,Z1597⟩,⟨(R Z2850 u56 56),(R Z7075 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5172 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R Z6362 u18 18) u28 28),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7333 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4454 u117 117),Z194,Z194⟩,⟨(R u71 Z1172 71),(R Z5495 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u109 Z2323 109),Z6824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R Z7594 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z392 1),(R Z4695 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z5623 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2560,(R Z6937 u80 80),Z2560,Z2560⟩,Z3696⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5040,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1643,(R Z5800 u107 107),Z1643,Z1643⟩,⟨(R (R u120 Z2928 120) u128 128),Z7155,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z3884⟩,⟨⟨Z958,(R Z5243 u117 117),Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z6716 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,(R Z7414 u80 80),Z3231,Z3231⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),(R Z5308 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6747,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3337,(R Z7483 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z298 u102 102),(R Z4508 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1235,(R (R Z5528 u100 100) u117 117),Z1235,Z1235⟩,⟨Z2401,Z6863,Z2401,Z2401⟩,⟨Z3545,Z7675,Z3545,Z3545⟩⟩,⟨⟨(R Z491 u90 90),Z4952,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1499 u125 125),(R Z5670 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u116 Z2646 116),(R Z6972 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3776⟩,⟨⟨(R u7 Z720 7),(R Z5101 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5849 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2962 121),Z7222,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1116,Z5441,Z1116,Z1116⟩,⟨Z2196,(R (R Z6779 u18 18) u80 80),Z2196,Z2196⟩,⟨Z3385,(R Z7513 u18 18),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z325 71),Z4583,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5570,Z1341,Z1341⟩,⟨(R Z2452 u107 107),Z6889,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3594,(R Z7737 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z587 76),(R Z4979 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1580,(R Z5700 u100 100),Z1580,Z1580⟩,⟨(R Z2741 u54 54),Z7031,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3824⟩,⟨⟨(R u65 Z840 65),(R (R Z5136 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨(R u57 Z3034 57),(R Z7298 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4415,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5474 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2253,(R Z6802 u18 18),Z2253,Z2253⟩,⟨Z3447,(R Z7557 u18 18),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z342 7),(R Z4660 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R (R Z5594 u100 100) u117 117),Z1379,Z1379⟩,⟨(R (R Z2505 u80 80) u128 128),Z6919,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3647,Z7823,Z3647,Z3647⟩⟩,⟨⟨(R u109 Z635 109),Z5016,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1602,Z5774,Z1602,Z1602⟩,⟨Z2868,(R Z7089 u18 18),Z2868,Z2868⟩,Z3868⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5181 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z6410 u28 28),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R Z3120 u128 128),Z7340,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,Z5501,Z1183,Z1183⟩,⟨(R u109 Z2330 109),Z6833,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3505,Z7602,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z421 65),(R Z4715 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z5636,Z1464,Z1464⟩,⟨(R Z2611 u98 98),(R Z6946 u18 18),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3715⟩,⟨⟨Z687,Z5045,Z687,Z687⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5805 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2941 57),(R Z7173 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5256 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6721 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3254,(R Z7427 u80 80),Z3254,Z3254⟩,(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4235,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5275,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z6731,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7446 u28 28) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4478 u100 100) u107 107),Z247,Z247⟩,⟨Z1203,Z5511,Z1203,Z1203⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6842 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3517,Z7627,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z430 65),Z4731,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1475,Z5642,Z1475,Z1475⟩,⟨Z2632,(R Z6952 u18 18),Z2632,Z2632⟩,Z3727⟩,⟨⟨(R Z701 u80 80),(R Z5052 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5812 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),(R Z7189 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4342,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z5422 u107 107),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨Z3353,(R Z7495 u18 18),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z309 7),(R Z4556 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1250 57),Z5546,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2411,Z6873,Z2411,Z2411⟩,⟨Z3566,(R Z7696 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨(R u126 Z1542 126),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,(R Z6992 u28 28),Z2656,Z2656⟩,Z3786⟩,⟨⟨(R u71 Z745 71),(R Z5114 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5859 u117 117),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4386 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z5449 u100 100),Z1124,Z1124⟩,⟨Z2207,(R Z6784 u80 80),Z2207,Z2207⟩,⟨Z3415,(R Z7521 u18 18),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z330 71),(R Z4602 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),Z5576,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,⟨Z3611,(R Z7754 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4989,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1588,(R Z5754 u107 107),Z1588,Z1588⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7059,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3837⟩,⟨⟨(R u65 Z851 65),(R Z5152 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u34 Z1833 34),Z6031,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u121 Z3057 121),(R Z7307 u18 18),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4431,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1158 71),(R Z5480 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2267 u12 12),Z6812,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z364 71),Z4674,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,Z5612,Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3674⟩,⟨⟨Z653,(R Z5023 u107 107),Z653,Z653⟩,⟨Z1614,Z5781,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7128 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3877⟩,⟨⟨Z926,(R Z5210 u100 100),Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z6543 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3204 126),Z7364,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4251,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5292,Z1046,Z1046⟩,⟨(R u38 Z2041 38),Z6735,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3318,(R Z7454 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z268,(R Z4488 u100 100),Z268,Z268⟩,⟨(R u120 Z1212 120),Z5516,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6847 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3525,(R Z7645 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4912 u84 84) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1485,(R Z5649 u117 117),Z1485,Z1485⟩,⟨(R Z2637 u52 52),(R Z6956 u18 18),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3757⟩,⟨⟨Z705,(R Z5067 u84 84),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5839 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),(R Z7199 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5429,Z1105,Z1105⟩,⟨(R Z2183 u98 98),Z6760,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3372,(R (R Z7502 u18 18) u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),Z4566,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),(R Z5552 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2429 109),Z6878,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3572,Z7713,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z574 76),Z4966,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,(R (R Z5689 u100 100) u117 117),Z1554,Z1554⟩,⟨(R u116 Z2694 116),Z7002,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3803⟩,⟨⟨(R u71 Z751 71),(R Z5125 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),Z5868,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3021 57),Z7274,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4099⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4399,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1128,(R Z5464 u107 107),Z1128,Z1128⟩,⟨Z2242,(R Z6789 u80 80),Z2242,Z2242⟩,⟨Z3427,(R (R Z7526 u18 18) u28 28),Z3427,Z3427⟩⟩,⟨⟨Z334,(R Z4616 u107 107),Z334,Z334⟩,⟨Z1370,(R Z5582 u117 117),Z1370,Z1370⟩,⟨Z2481,Z6900,Z2481,Z2481⟩,⟨Z3617,(R Z7763 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z602,(R Z4996 u100 100),Z602,Z602⟩,⟨Z1592,(R Z5759 u107 107),Z1592,Z1592⟩,⟨Z2837,(R Z7070 u80 80),Z2837,Z2837⟩,Z3859⟩,⟨⟨Z897,(R (R Z5158 u84 84) u107 107),Z897,Z897⟩,⟨(R u38 Z1877 38),Z6142,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7320,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4447,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1167 71),Z5492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2287 76),(R Z6819 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3471,(R Z7591 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z386 u80 80),Z4687,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u76 Z1426 76),(R Z5618 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2547 121),(R (R Z6932 u18 18) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3691⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5028 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5788,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7138,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3881⟩,⟨⟨Z940,Z5220,Z940,Z940⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R (R (R Z7401 u18 18) u28 28) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,Z5301,Z1070,Z1070⟩,⟨(R (R Z2078 u100 100) u102 102),Z6743,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3326,(R Z7471 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z295 u102 102),(R Z4495 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1224 120),(R Z5525 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2386 126),Z6852,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,Z7657,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z477 76),(R Z4920 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1496 u125 125),(R Z5666 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u116 Z2643 116),Z6962,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R Z5092 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5845,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u121 Z2956 121),(R (R Z7205 u18 18) u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,Z5437,Z1112,Z1112⟩,⟨(R Z2188 u98 98),(R Z6769 u28 28),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3378,(R Z7508 u18 18),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z321 71),(R Z4575 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5558 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2437,(R Z6886 u80 80),Z2437,Z2437⟩,⟨Z3589,(R Z7734 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z581 76),(R Z4975 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1574,(R (R Z5694 u100 100) u117 117),Z1574,Z1574⟩,⟨Z2735,Z7018,Z2735,Z2735⟩,Z3809⟩,⟨⟨(R Z783 u12 12),(R (R Z5131 u84 84) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u34 Z1819 34),Z5963,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u57 Z3031 57),Z7287,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5469 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,(R Z6799 u18 18),Z2247,Z2247⟩,⟨Z3443,(R Z7533 u18 18),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),Z4654,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,(R (R Z5589 u100 100) u107 107),Z1375,Z1375⟩,⟨(R Z2501 u128 128),Z6912,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3642,Z7778,Z3642,Z3642⟩⟩,⟨⟨(R Z625 u45 45),(R Z5012 u107 107),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1598,(R Z5770 u117 117),Z1598,Z1598⟩,⟨(R u120 Z2856 120),(R Z7077 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3863⟩,⟨⟨(R Z913 u84 84),(R Z5176 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1928 38),(R (R Z6363 u18 18) u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 Z3105 116),Z7334,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5497,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2325 109),(R Z6829 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R Z7596 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z398 1),Z4702,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5624 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R Z6939 u80 80),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,Z3708⟩,⟨⟨Z683,Z5041,Z683,Z683⟩,⟨(R Z1654 u128 128),(R Z5801 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2938 57),Z7157,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3885⟩,⟨⟨(R Z964 u84 84),(R (R Z5249 u100 100) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),(R Z6717 u18 18),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3232 u64 64),(R Z7416 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),(R Z5309 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),(R Z6749 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7489 u18 18),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z302 7),(R Z4510 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5530 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2406,Z6864,Z2406,Z2406⟩,⟨Z3547,(R Z7690 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z509,Z4953,Z509,Z509⟩,⟨(R u126 Z1530 126),(R Z5671 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2647 116),Z6973,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3778⟩,⟨⟨(R u7 Z722 7),(R Z5102 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z5852,Z1770,Z1770⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4375 u100 100),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1118,(R Z5444 u100 100),Z1118,Z1118⟩,⟨Z2198,(R Z6780 u80 80),Z2198,Z2198⟩,⟨Z3386,(R Z7515 u18 18),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5571,Z1358,Z1358⟩,⟨Z2454,Z6890,Z2454,Z2454⟩,⟨Z3595,(R Z7749 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u76 Z588 76),Z4981,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1581,(R Z5701 u100 100),Z1581,Z1581⟩,⟨(R Z2743 u54 54),Z7035,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3825⟩,⟨⟨(R u65 Z843 65),(R (R Z5137 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6010,Z1825,Z1825⟩,⟨(R u121 Z3045 121),(R Z7300 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4416,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5475 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,Z6807,Z2254,Z2254⟩,⟨Z3451,(R Z7561 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z343 7),Z4666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z5596 u100 100),Z1384,Z1384⟩,⟨(R (R Z2506 u80 80) u128 128),Z6920,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3649,Z7827,Z3649,Z3649⟩⟩,⟨⟨(R u109 Z641 109),(R Z5017 u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1603,(R Z5775 u117 117),Z1603,Z1603⟩,⟨Z2869,(R Z7097 u28 28),Z2869,Z2869⟩,Z3873⟩,⟨⟨Z919,(R Z5182 u84 84),Z919,Z919⟩,⟨Z1977,(R Z6411 u28 28),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4466,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1187,Z5502,Z1187,Z1187⟩,⟨(R u109 Z2332 109),Z6834,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3506,Z7613,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),Z5637,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,(R Z6947 u18 18),Z2613,Z2613⟩,Z3716⟩,⟨⟨Z695,Z5046,Z695,Z695⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5806 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2942 57),(R Z7174 u18 18),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3918⟩,⟨⟨Z969,(R Z5268 u107 107),Z969,Z969⟩,⟨(R u71 Z2018 71),Z6722,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3255,(R Z7428 u80 80),Z3255,Z3255⟩,(R Z4219 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31255 ok31255)
