import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s40035 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 855785095276511268) (lf 90117)) (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 116555346788436) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958125) (lf 138003608961118) (lf 1958125) (lf 1958125))) (node (node (lf 1400971) (lf 13422911560) (lf 972878686393663536) (lf 1400971)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 138004682154094) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 7453178234893030866952) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 126450683002891) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 864791191127326774) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1103473178103300116) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 8191020978444014092300) (lf 3227925) (lf 3227925))) (node (node (lf 837755303000948874) (lf 12482723880) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96111964126363120197550110) (lf 9371981919621785370682) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1103486373316771876) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 7453223278585886048278) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138823) (lf 85770966990876) (lf 8191327236412815376420) (lf 1138823)) (node (lf 56628003282983) (lf 9371846803936382615596) (lf 56628003282983) (lf 56628003282983)) (node (lf 1468229558850879554) (lf 123152416637014) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 2023669) (lf 1103512763743715396) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 837769595577647158) (lf 909834889216999492) (lf 253969)) (node (lf 3288719403) (lf 14227947604) (lf 3288719403) (lf 3288719403)) (node (lf 14027448521) (lf 134702523547656) (lf 14027448521) (lf 14027448521)) (node (lf 69826975096895) (lf 7674593206973476683784) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1144014369366655030) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 1130534358286712852) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 7453250294686092181516) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 1116992771199516712) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551866527) (lf 105560230543424) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369543845) (lf 101166210785318) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 999900282413105174) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 1105960) (lf 7453340380972290916390) (lf 1409392645)) (node (lf 1333091880732508196) (lf 1144008871808679980) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912455598217) (lf 125351439925338) (lf 114912455598217) (lf 114912455598217)) (node (lf 991349) (lf 1130534362850115672) (lf 991349) (lf 991349))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 7674728344649111994430) (lf 1302663)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623812) (lf 1103463281961631756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195139) (lf 936849886690279432) (lf 3195139) (lf 3195139))) (node (node (lf 1777815) (lf 100066027552796) (lf 1777815) (lf 1777815)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1130514567211335702) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211569) (lf 8191264172823892541452) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 1035937872303685672) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 8486457146985404858440) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023753) (lf 134702523826218) (lf 15504023753) (lf 15504023753)) (node (lf 3408231) (lf 828755800259641370) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 900814492802809900) (lf 882806693443436586) (lf 1368199)) (node (lf 6862972516324592599178) (lf 116560715481146) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624688778) (lf 9371981942711529554020) (lf 13624688778) (lf 13624688778)) (node (lf 7986667575) (lf 7453151213295266594824) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 109960223342664) (lf 8191327260602071187536) (lf 11879456909)) (node (lf 12953460909) (lf 7379535399074901999670) (lf 12953460909) (lf 12953460909)) (node (lf 5973401623) (lf 1103489670241091596) (lf 5973401623) (lf 5973401623)) (node (lf 3227913) (lf 7969930263337716285448) (lf 3227913) (lf 3227913))) (node (node (lf 50029859676187) (lf 85769021243420) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559227) (lf 8412670162993851039802) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315920) (lf 1130511268944838682) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 909828289731313684) (lf 3408193) (lf 3408193))) (node (node (lf 1843393) (lf 126450683035688) (lf 1843393) (lf 1843393)) (node (lf 15235326147) (lf 8412724213885960978504) (lf 15235326147) (lf 15235326147)) (node (lf 1941677) (lf 1130517867491098672) (lf 1941677) (lf 1941677)) (node (lf 3424627) (lf 8781559990880253329434) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 972878685588357156) (lf 155659)) (node (lf 55528088969251) (lf 125355869110316) (lf 55528088969251) (lf 55528088969251)) (node (lf 1026937276696404100) (lf 8486511196778003169364) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941713) (lf 909831586185822270) (lf 1941713) (lf 1941713))) (node (node (lf 3020038157) (lf 15033491552) (lf 7453367408067613327408) (lf 3020038157)) (node (lf 130304007577765) (lf 13422510152) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 1130484879457419272) (lf 14027448523) (lf 14027448523)) (node (lf 2056413) (lf 6272631650169745866760) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 136348770959446) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 8412616117599299239990) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691900403601495457864) (lf 1130500273425743892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))) (node (node (lf 156132597465100) (lf 704552) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691405495) (lf 900825484362317888) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 1103492970386636836) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 7453232285785140805654) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 837755301658050588) (lf 828759099599880230) (lf 1204363)) (node (lf 10847144912193109426215) (lf 1026915279752052780) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 5436416069) (lf 1117018059967332438) (lf 5436416069) (lf 5436416069)) (node (lf 2007219) (lf 1130522267282505802) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 100064886964278) (lf 1071964475802632260) (lf 385035)) (node (lf 3154468903) (lf 15033172054) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 1130511267736879112) (lf 15101206673) (lf 15101206673)) (node (lf 1720444884563509310) (lf 828755799051681800) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1252047979033059346) (lf 1117019160485757030) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 135802505322647) (lf 1116992771199811638) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1130493676490096662) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424553) (lf 7969786150348663422988) (lf 3424553) (lf 3424553))) (node (node (lf 4228112411) (lf 102260621656104) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751548590) (lf 1008911876761583680) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 61029808365607) (lf 1103489671985922086) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408225) (lf 8191210135125922136086) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 109960491499560) (lf 7674755353052736733222) (lf 9463472261)) (node (lf 32438747504683) (lf 109963377180726) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564335817) (lf 1144040757645852762) (lf 14564335817) (lf 14564335817)) (node (lf 2007269) (lf 6051162634893771505672) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 105562176667712) (lf 7969903271426765963326) (lf 1695903)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 1103466580496564236) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 7231979435594699227144) (lf 3285391) (lf 3285391))) (node (node (lf 1220745) (lf 10469720092) (lf 1220745) (lf 1220745)) (node (lf 32439015923739) (lf 8486367067296275890234) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451359) (lf 1103503964563554326) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408183) (lf 7453160227091591118868) (lf 3408183) (lf 3408183))) (node (node (lf 12953313437) (lf 116554004594728) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 109957203279944) (lf 12953559225) (lf 12953559225)) (node (lf 1876169) (lf 1130511270018580522) (lf 1876169) (lf 1876169)) (node (lf 3391851) (lf 855785094605422618) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1188989885118226436) (lf 1008900883859898412) (lf 7453340383171314171946) (lf 1188989885118226436)) (node (lf 837765199679471754) (lf 126456320278586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5033730061) (lf 1144040757645885542) (lf 5033730061) (lf 5033730061)) (node (lf 17114783975) (lf 8781316786604770230280) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940553) (lf 1144024265575612488) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8412553067204515938358) (lf 1466419) (lf 1466419)) (node (lf 6376054807) (lf 1103496267310956556) (lf 6376054807) (lf 6376054807)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765))) (node (node (lf 50029859659795) (lf 1116978477548781596) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953559197) (lf 102260621885498) (lf 12953559197) (lf 12953559197)) (node (lf 193520556769360) (lf 1103500666297057306) (lf 193520556769360) (lf 193520556769360)) (node (lf 3547567) (lf 8191237155624174780436) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1026943867054456872) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 69826438291535) (lf 1130525564072607792) (lf 69826438291535) (lf 69826438291535)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 7453340379872779288612) (lf 548883)) (node (lf 94569074278532) (lf 139649520484396) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839118409) (lf 9150611997831264501844) (lf 5839118409) (lf 5839118409)) (node (lf 130857723101360) (lf 1130522266477199422) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293082253) (lf 15435874315) (lf 7969930285327948841008) (lf 95118293082253)) (node (lf 130303739076749) (lf 13422641224) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1130488177992351752) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 7453223270889304653832) (lf 2007229) (lf 2007229))) (node (node (lf 46731190509573) (lf 126452897726554) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503480342) (lf 9371846809433940754486) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272277) (lf 1130507970007253012) (lf 15101272277) (lf 15101272277)) (node (lf 3195163) (lf 7231862344203410636812) (lf 3195163) (lf 3195163))) (node (node (lf 14832345243) (lf 868392) (lf 14832345243) (lf 14832345243)) (node (lf 106115691372719) (lf 9371846814931498893376) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603345245797105732) (lf 1103500666968145956) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3490133) (lf 828755799991205910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 85770967367708) (lf 855785095410728998) (lf 1597587)) (node (lf 1035923583015338118) (lf 94565114265644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416009) (lf 136347495776342) (lf 5436416009) (lf 5436416009)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1116992772475125814) (lf 1071967774337515594) (lf 1187979)) (node (lf 7449468967) (lf 16643981398) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1130517864806744072) (lf 6107603027) (lf 6107603027)) (node (lf 140203773386943) (lf 828759097586614280) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12282159251) (lf 139647305891946) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1026920777712959542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 1103478675795738646) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 936849886958714892) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1144016568389681192) (lf 6375858207) (lf 6375858207)) (node (lf 9371806279240076607646) (lf 9371981922920320254016) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719)) (node (lf 3539297) (lf 8191237156723686408214) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 126450682626059) (lf 7969930279830390702118) (lf 10000375941)) (node (lf 58827831861283) (lf 123157516910646) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663051) (lf 8486529217773582450784) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 109960223178824) (lf 7969930296323065118788) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 139653278580836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3416479) (lf 8191210127429340741640) (lf 3416479) (lf 3416479))) (node (node (lf 14564139157) (lf 136349911810076) (lf 14564139157) (lf 14564139157)) (node (lf 105016045559963) (lf 7822320309438543102010) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010940110) (lf 1103472078994309146) (lf 139653010940110) (lf 139653010940110)) (node (lf 3522875) (lf 7674584206371291693076) (lf 3522875) (lf 3522875))) (node (node (lf 15101075615) (lf 1144030862041055272) (lf 15101075615) (lf 15101075615)) (node (lf 1597507) (lf 109958277021768) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 1130522265135022122) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211631) (lf 999900282681540634) (lf 3211631) (lf 3211631)))) (node (node (node (lf 900799099506311300) (lf 1116987274916986924) (lf 7674755355251759988778) (lf 900799099506311300)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 182524299477004) (lf 137999045009434) (lf 182524299477004) (lf 182524299477004)) (node (lf 2039929) (lf 828744803935240200) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9371783759039157452854) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1130525561656688652) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 900814488306286632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1144016568389910586) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321425) (lf 1103473179177041956) (lf 15101321425) (lf 15101321425)) (node (lf 3260743) (lf 8781559987581718446100) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 1117019159478976552) (lf 3422904355) (lf 3422904355)) (node (lf 55531042054213) (lf 1035937872572366920) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538181550126) (lf 134703329247300) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 8191102056431446442020) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 9060024331) (lf 8191264186018032074788) (lf 1138821)) (node (lf 125355869642884) (lf 837764094731173932) (lf 125355869642884) (lf 125355869642884)) (node (lf 6912860227) (lf 7114276950) (lf 6912860227) (lf 6912860227)) (node (lf 974899) (lf 1103496271069052996) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 16644104312) (lf 936853188446388286) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 14227816532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 1130494775062216712) (lf 5436465225) (lf 5436465225)) (node (lf 1126034063100707004) (lf 8781388844198808289288) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14295408787) (lf 139647037456474) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 1008906378532274230) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 1103496267847827476) (lf 15101272265) (lf 15101272265)) (node (lf 3375389) (lf 828753600296828940) (lf 3375389) (lf 3375389))) (node (node (lf 12684861589) (lf 864791188308672552) (lf 12684861589) (lf 12684861589)) (node (lf 140200686117023) (lf 1008911876090413120) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789637) (lf 1130534359360454692) (lf 15369789637) (lf 15369789637)) (node (lf 3359067) (lf 882806692101259286) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 972878685722574886) (lf 872488965)) (node (lf 26940786663461) (lf 8486529189186280128556) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 123152416637018) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 1130525566220091472) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 102263910252602) (lf 999917876880851032) (lf 1695889)) (node (lf 12819243183) (lf 15435874394) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 1148555359906676926) (lf 7969786148149640167432) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416376981) (lf 837755296490520604) (lf 12416376981) (lf 12416376981)) (node (lf 136902151184567) (lf 9371981917422762115126) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1130507970141470742) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 7674728317161321299980) (lf 3326251) (lf 3326251))) (node (node (lf 1826975) (lf 954873077803057192) (lf 1826975) (lf 1826975)) (node (lf 21475369022) (lf 954873077937373256) (lf 21475369022) (lf 21475369022)) (node (lf 16040911015) (lf 1130525563401519142) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 828752501724708890) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 136348770959400) (lf 828759099868315690) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 136351656640566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 9371981940512506298464) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800663) (lf 6124985639985762959368) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 1008916277022687304) (lf 8781623064364780814404) (lf 5435957257)) (node (lf 11215908654132547092496) (lf 16643981418) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002017000365523092) (lf 1130500272888872972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 7674755336560062316552) (lf 3547567) (lf 3547567))) (node (node (lf 14564139145) (lf 9150485866255372320796) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150620029082) (lf 8486403096093294919738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621381278) (lf 1130500273828397082) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277119) (lf 7969741118750436147220) (lf 3277119) (lf 3277119))) (node (node (lf 12953297041) (lf 7114244136) (lf 12953297041) (lf 12953297041)) (node (lf 5570650179) (lf 1026930672914874440) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545429098538) (lf 1130507971886301232) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342703) (lf 7674728324857902694426) (lf 3342703) (lf 3342703)))) (node (node (node (lf 352267) (lf 12214951990) (lf 855785096081817648) (lf 352267)) (node (lf 1351106279510409228) (lf 123158187999296) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 138001460928574) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144792) (lf 7674521149379438624776) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3422740499) (lf 9328869462) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 864791190053584950) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1130485979774369812) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 7231790286609372577804) (lf 3293455) (lf 3293455))) (node (node (lf 102815008776339) (lf 94565113888808) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 1144016568389943354) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764496) (lf 1103478676735262756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162443) (lf 7453178242589612261398) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 1144050653250650152) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 9372062992111659581512) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911023) (lf 134704134553680) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 882806693040783396) (lf 155653)) (node (lf 12013887651) (lf 11543429164) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 1117009263874195540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958097) (lf 134706147819630) (lf 1958097) (lf 1958097))) (node (node (lf 1663115) (lf 14228185172) (lf 999900284157935664) (lf 1663115)) (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (node (lf 778319) (lf 1103458883646619656) (lf 778319) (lf 778319)) (node (lf 2056379) (lf 7674539163777948139528) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 126453166162006) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 9150449851752004452406) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1130494775867523092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162391) (lf 8781316788803793485836) (lf 3162391) (lf 3162391))) (node (node (lf 837756402512576650) (lf 12885426216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251527134608856825886) (lf 1116994970223198266) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913024067) (lf 1130507971080994852) (lf 6913024067) (lf 6913024067)) (node (lf 3178833) (lf 7969732112650693017622) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204359) (lf 774704907143184412) (lf 8781623046772594769956) (lf 1204359)) (node (lf 56628540153895) (lf 954857684774584364) (lf 56628540153895) (lf 56628540153895)) (node (lf 1468229559387799624) (lf 1117015860944044118) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 2056437) (lf 1130534361507938372) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 864791188308672523) (lf 936856486981271620) (lf 385041)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (node (lf 15101206735) (lf 138001058430984) (lf 15101206735) (lf 15101206735)) (node (lf 69826438225983) (lf 7969741112153366380552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832446984211) (lf 1144037459715145824) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841239) (lf 1008906378532306998) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1103466581167652886) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 7969759128750899150860) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 1144014369366392872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551833775) (lf 1144019866924826688) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074083391570215076) (lf 134702523793446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277151) (lf 1071957876451164182) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 100059182333963) (lf 7453367402570055188518) (lf 2483134469)) (node (lf 1333091880732508168) (lf 9372062976718496792620) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14564270277) (lf 1117018059967332442) (lf 14564270277) (lf 14564270277)) (node (lf 958565) (lf 1103512765488545886) (lf 958565) (lf 958565))) (node (node (lf 1433735) (lf 1144016569262653498) (lf 7969876249829001691198) (lf 1433735)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623764) (lf 1130484879725854732) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227907) (lf 972878683709308936) (lf 3227907) (lf 3227907))) (node (node (lf 12416376969) (lf 105563585773596) (lf 12416376969) (lf 12416376969)) (node (lf 34638576115755) (lf 864793388808405050) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909938767) (lf 1103496267982045206) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 8781559983183671934988) (lf 3244337) (lf 3244337))) (node (node (lf 14966579351) (lf 109958276907048) (lf 14966579351) (lf 14966579351)) (node (lf 12953575609) (lf 954873079279550536) (lf 12953575609) (lf 12953575609)) (node (lf 2040039) (lf 138001058709546) (lf 2040039) (lf 2040039)) (node (lf 3424615) (lf 7453250302382673575962) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 909828291207708714) (lf 1122313)) (node (lf 783720904639398026) (lf 12482953274) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 1117018059967381604) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114800375) (lf 7674512142180183867400) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 109960491778120) (lf 8781623070961850581072) (lf 14026940557)) (node (lf 11879686289) (lf 7822257256844736544822) (lf 11879686289) (lf 11879686289)) (node (lf 6376054867) (lf 1130511268005314572) (lf 6376054867) (lf 6376054867)) (node (lf 3260681) (lf 8191291192222633558024) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 9371954881531346681884) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107373) (lf 8486457139288823463994) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818520) (lf 1130514567479771162) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440961) (lf 936849887495585812) (lf 3440961) (lf 3440961))) (node (node (lf 15101075601) (lf 7114276904) (lf 15101075601) (lf 15101075601)) (node (lf 14161633475) (lf 8486511190180933402696) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 1103500667773452336) (lf 15906676909) (lf 15906676909)) (node (lf 3473779) (lf 7969930273233320935450) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 999900283352629284) (lf 286731)) (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302198339) (lf 9150593983432754987092) (lf 5302198339) (lf 5302198339)) (node (lf 1941681) (lf 1130514569895690302) (lf 1941681) (lf 1941681))) (node (node (lf 3020005381) (lf 15301927012) (lf 7969876242132420296752) (lf 3020005381)) (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 1103464381204840456) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 6493992579054663139336) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 139647037456470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 8486403093894271664182) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900407449987498056) (lf 134702523645972) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293463) (lf 828747003226963980) (lf 3293463) (lf 3293463))) (node (node (lf 10537361557) (lf 15033172008) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405487) (lf 8265042170506912530496) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 1130514568150859812) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 7674593214670058078230) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 837755301926486044) (lf 7231916401692590342182) (lf 1335435)) (node (lf 10847144912193109418018) (lf 1116987273641639980) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973286981) (lf 1144039658134208598) (lf 5973286981) (lf 5973286981)) (node (lf 2056439) (lf 1103503968053215306) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 100064886997046) (lf 936859785516154954) (lf 385055)) (node (lf 4228243499) (lf 15301640278) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 1103492968507588616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884026638398) (lf 7231889363602151653384) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1252047979033116695) (lf 1144040758250029158) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 7010591510958326464662) (lf 1144014369366687798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 1103473178237517846) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457321) (lf 855785093665898508) (lf 3457321) (lf 3457321))) (node (node (lf 6375596059) (lf 1035930175722176552) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751548574) (lf 8486529200181396406336) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6913024039) (lf 1103492970520854566) (lf 6913024039) (lf 6913024039)) (node (lf 3440993) (lf 7453367393773962166294) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 9060401192) (lf 7969903258232626429990) (lf 10000343173)) (node (lf 32438613270563) (lf 116560447045686) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399305) (lf 136347495776346) (lf 14027399305) (lf 14027399305)) (node (lf 2007253) (lf 6272523563778688778248) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 1116998269764829248) (lf 8781560010671462629438) (lf 1695919)) (node (lf 35737416605737) (lf 126459138850916) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 1130488178260787212) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 7453340364479616499720) (lf 3293443) (lf 3293443))) (node (node (lf 1515669) (lf 125354795368476) (lf 1515669) (lf 1515669)) (node (lf 1414164371814629418) (lf 864793390150582330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 1130525562327777302) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522871) (lf 7969669061156398088212) (lf 3522871) (lf 3522871))) (node (node (lf 15100797085) (lf 1026937269984591912) (lf 15100797085) (lf 15100797085)) (node (lf 12953559217) (lf 1008916274136924232) (lf 12953559217) (lf 12953559217)) (node (lf 2040009) (lf 1130514568553513002) (lf 2040009) (lf 2040009)) (node (lf 3441003) (lf 882806692369694746) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205152083120300036) (lf 1035922481624170540) (lf 7453367404769078444074) (lf 9740205152083120300036)) (node (lf 1417261) (lf 12483117114) (lf 1417261) (lf 1417261)) (node (lf 5436383245) (lf 9372063008604333998182) (lf 5436383245) (lf 5436383245)) (node (lf 17114783927) (lf 6051207670890045292552) (lf 17114783927) (lf 17114783927))) (node (node (lf 1450129) (lf 116557292945492) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 8486340043499488362550) (lf 3959873587) (lf 3959873587)) (node (lf 7986667543) (lf 1130517865075179532) (lf 7986667543) (lf 7986667543)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1144000075715657756) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1008908577555529786) (lf 12684992669) (lf 12684992669)) (node (lf 15101321437) (lf 1130522264061280282) (lf 15101321437) (lf 15101321437)) (node (lf 3162439) (lf 7674755343157132083220) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 1035951066443415592) (lf 2885984291) (lf 2885984291)) (node (lf 5704818755) (lf 8486529204579442917448) (lf 5704818755) (lf 5704818755)) (node (lf 69826438291503) (lf 1130534360165761072) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375481) (lf 7231871364596804927524) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 7453367401470543560740) (lf 548899)) (node (lf 125355869642914) (lf 7084369473998944649260) (lf 125355869642914) (lf 125355869642914)) (node (lf 6912860233) (lf 9372062998708729348180) (lf 6912860233) (lf 6912860233)) (node (lf 958515) (lf 1130525565012131902) (lf 958515) (lf 958515))) (node (node (lf 95118293049477) (lf 1106026) (lf 8191327243009885143088) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 136352864600136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 7674584199774221926408) (lf 1941725) (lf 1941725))) (node (node (lf 1243008891726479364) (lf 9329000538) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091763) (lf 954863182332723254) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026697) (lf 1103489670777962516) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244315) (lf 7453223273088327909388) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 16643981352) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 954868681233039424) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603345245797105700) (lf 1103503965503078436) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359063) (lf 7453250300183650320406) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 85771235803164) (lf 882806693175001126) (lf 1597603)) (node (lf 1035927981061849222) (lf 1116987273641672748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286921) (lf 1144050653250650198) (lf 5973286921) (lf 5973286921)) (node (lf 2056419) (lf 1103500669920936016) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 1144014369970962486) (lf 972891881070067792) (lf 1187975)) (node (lf 7449600047) (lf 17046683734) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1103500665089097736) (lf 5704933443) (lf 5704933443)) (node (lf 1148555360443678942) (lf 7231916385199915925512) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 819742003734659206) (lf 1144050653854679160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 9371972910223507357750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 1130500273559961622) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 972878683977744396) (lf 3244331) (lf 3244331))) (node (node (lf 1302683) (lf 900825483422728232) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 1116998268758081600) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1103500667102363686) (lf 7986798631) (lf 7986798631)) (node (lf 3375461) (lf 7674755344256643710998) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 9060565032) (lf 8191291208715307974694) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 125356540198966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107521091) (lf 1026943867457142880) (lf 6107521091) (lf 6107521091)) (node (lf 8121147479) (lf 7674476113383164837896) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 109960223211592) (lf 8191291225207982391364) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 15435907174) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406084) (lf 1103475376589717516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 7674728314962298044424) (lf 3449251) (lf 3449251))) (node (node (lf 1515657) (lf 139648446742556) (lf 1515657) (lf 1515657)) (node (lf 105015911276715) (lf 900822185827434554) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 1130493676758532122) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162431) (lf 828753600833699860) (lf 3162431) (lf 3162431))) (node (node (lf 1286289) (lf 123151745466408) (lf 1286289) (lf 1286289)) (node (lf 565315) (lf 1117002666804428872) (lf 565315) (lf 565315)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 1071957876719599642) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138699) (lf 1144008872412823596) (lf 7969903260431649685546) (lf 1138699)) (node (lf 26941055082509) (lf 116561118134336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 137999716098084) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 7010438362724686807048) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 1035944471588290644) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1103512759985618956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 6493920523659648335884) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 94563771711528) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956091) (lf 1008908577555562554) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305049) (lf 1130494776941264932) (lf 15101305049) (lf 15101305049)) (node (lf 3293511) (lf 7969930269934786052116) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 1144040757645852712) (lf 6644129827) (lf 6644129827)) (node (lf 6778691653) (lf 9371981927318366765128) (lf 6778691653) (lf 6778691653)) (node (lf 110621361574202983892762670) (lf 134703731900490) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473785) (lf 828755800930730020) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 8781559996377811468324) (lf 1204357)) (node (lf 1368103) (lf 837764095804915756) (lf 1368103) (lf 1368103)) (node (lf 6912925763) (lf 136347495645270) (lf 6912925763) (lf 6912925763)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 16643981323) (lf 972881985465417790) (lf 774704907479523466)) (node (lf 8707709974640019669132) (lf 123159530176596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1130496974085505032) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 14295474325) (lf 139647305891930) (lf 14295474325) (lf 14295474325)) (node (lf 135802505339063) (lf 1026920777310191670) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 1130517865612050452) (lf 16711950553) (lf 16711950553)) (node (lf 3522845) (lf 7453232280287582666764) (lf 3522845) (lf 3522845))) (node (node (lf 12684861581) (lf 900819985864507432) (lf 12684861581) (lf 12684861581)) (node (lf 105015911309471) (lf 105560230510656) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789605) (lf 1130496976098770982) (lf 15369789605) (lf 15369789605)) (node (lf 3391835) (lf 909828289865531414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 1144000076588236828) (lf 999900283486847014) (lf 1409359877)) (node (lf 22542605918217) (lf 9150620983040286703660) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039078920) (lf 1117015860944044122) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1859763) (lf 1130534362313244752) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 1071975470918910040) (lf 1302667)) (node (lf 16040468655) (lf 868442) (lf 16040468655) (lf 16040468655)) (node (lf 116562394103954) (lf 1103512759717183496) (lf 116562394103954) (lf 116562394103954)) (node (lf 9408965512754617893054) (lf 855785093397463048) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563860629) (lf 1116978477548240924) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 1144014369366818870) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 1103489670912180246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457325) (lf 7969876222341210996748) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 109956934729768) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 954873078205808712) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577781927) (lf 1103512761730449446) (lf 16577781927) (lf 16577781927)) (node (lf 3506533) (lf 7453223280784909303834) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 139647037456424) (lf 7453277332776530870314) (lf 13221798021)) (node (lf 96218878664867) (lf 139650191573046) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 1026930675263766600) (lf 8781650085962545086532) (lf 5436219409)) (node (lf 106114751783085) (lf 17046683754) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834291348) (lf 134702523580428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 7969903241739952013320) (lf 3383707) (lf 3383707))) (node (node (lf 972878684649324680) (lf 1035913683047989276) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227824150619963546) (lf 900822187169611834) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943691934) (lf 134702523695130) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309887) (lf 7453250299084138692628) (lf 3309887) (lf 3309887))) (node (node (lf 15101075613) (lf 136347495612456) (lf 15101075613) (lf 15101075613)) (node (lf 6644392003) (lf 109958277054536) (lf 6644392003) (lf 6644392003)) (node (lf 1630361895557480490) (lf 1103492971191943216) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3482023) (lf 7674755346455666966554) (lf 3482023) (lf 3482023)))) (node (node (node (lf 614411) (lf 12483387450) (lf 882806693846089776) (lf 614411)) (node (lf 97318390292645) (lf 125357211287616) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 138002266234954) (lf 7449747535) (lf 7449747535)) (node (lf 16712130745) (lf 7969669054559328321544) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422773267) (lf 123154362794070) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680295) (lf 8265006136212335362102) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882121) (lf 1103466581033435156) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 1116987273641295912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148511) (lf 1026922976736215098) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859683) (lf 1130500274499485732) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 6125057705276382412822) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 100067101294636) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 1008922871206690900) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114718415) (lf 138002669437008) (lf 17114718415) (lf 17114718415)) (node (lf 3219847) (lf 7231916400593078714404) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 909828290805055524) (lf 286725)) (node (lf 15235113123) (lf 11543461932) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1117009263874228308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958065) (lf 138004682702958) (lf 1958065) (lf 1958065))) (node (node (lf 1155085) (lf 1106006) (lf 7231979457584931782704) (lf 1155085)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 909391) (lf 1130480481410842632) (lf 909391) (lf 909391)) (node (lf 3113076) (lf 7969687068957837836296) (lf 3113076) (lf 3113076))) (node (node (lf 14161207443) (lf 9329000534) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 9371810780636921724982) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691792317210438565960) (lf 1103475377126588436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211543) (lf 6272568601973985820684) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 13422362664) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 1144016568390074426) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 1103489671851704356) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 6494001593950499291158) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 10470121500) (lf 828755801064947750) (lf 1335431)) (node (lf 10846928735012546469922) (lf 8486457131592242069548) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1468229559387799618) (lf 1144037459110920278) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 2007267) (lf 1103496271471706186) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 900819990092513334) (lf 972885284000301124) (lf 647185)) (node (lf 4228259887) (lf 139652204838996) (lf 4228259887) (lf 4228259887)) (node (lf 15101206729) (lf 1130507969201946632) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563640414) (lf 8191102041038283653128) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1252030385236402194) (lf 1144037459983581280) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015642742935) (lf 1035927976699183158) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 1130488178931875862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 828759097855049740) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 864793387331960872) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 8412724209487914467392) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7453340372176197894166) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 102263909990440) (lf 7969876236634862157862) (lf 2483200005)) (node (lf 1333091880732491784) (lf 102266795671606) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119310502109321) (lf 1144039658134208602) (lf 119310502109321) (lf 119310502109321)) (node (lf 958549) (lf 1130534363252768862) (lf 958549) (lf 958549))) (node (node (lf 1695879) (lf 900825487650652224) (lf 8781532989073698357310) (lf 1695879)) (node (lf 16040452263) (lf 15033253984) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 1103464381473275916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3252619) (lf 999900281473581064) (lf 3252619) (lf 3252619))) (node (node (lf 14563860617) (lf 109961632350236) (lf 14563860617) (lf 14563860617)) (node (lf 34638576115739) (lf 864793389076840506) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451415) (lf 1130517865746268182) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 7969930265536739541004) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 1117002666804314152) (lf 14966841503) (lf 14966841503)) (node (lf 12953575601) (lf 9150539933640156676168) (lf 12953575601) (lf 12953575601)) (node (lf 1892553) (lf 1130507971483648042) (lf 1892553) (lf 1892553)) (node (lf 3457383) (lf 7969759136447480545306) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926016521) (lf 94567328825388) (lf 999900283755282474) (lf 40134926016521)) (node (lf 837765199746654346) (lf 123157785346106) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436432453) (lf 1144039658134257764) (lf 5436432453) (lf 5436432453)) (node (lf 16712130791) (lf 7969660047360073564168) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 1117002667811340360) (lf 8781650092559614853200) (lf 1187977)) (node (lf 12953460881) (lf 837769592020877366) (lf 12953460881) (lf 12953460881)) (node (lf 5839151127) (lf 1103492968776024076) (lf 5839151127) (lf 5839151127)) (node (lf 3293449) (lf 8191327221019652587528) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 8486529180390187106332) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 954865382698156090) (lf 12685107357) (lf 12685107357)) (node (lf 193520556818512) (lf 1103496268250480666) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506497) (lf 7453340371076686266388) (lf 3506497) (lf 3506497))) (node (node (lf 1008911880251736208) (lf 136347495645224) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235375299) (lf 1008916274808094792) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 1130522265537675312) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 8781623041275036631066) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 1071957877390688292) (lf 548875)) (node (lf 125905692565667) (lf 11543593004) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839069251) (lf 9371954912317672259668) (lf 5839069251) (lf 5839069251)) (node (lf 15906513073) (lf 1130517868430622782) (lf 15906513073) (lf 15906513073))) (node (node (lf 3020136461) (lf 15301640203) (lf 7674755358550294872112) (lf 3020136461)) (node (lf 130304007577741) (lf 125357748158536) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1130485978969063432) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 828752500516749320) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 139646433148939) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578646) (lf 900819988146356278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 138001058529300) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 10537361549) (lf 15301640232) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405471) (lf 8486403099391829803072) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 1103496268921569316) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 7969741119849947774998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 900805696709787676) (lf 7453277330577507614758) (lf 1597579)) (node (lf 127005338427555) (lf 1144008871808516140) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899512329) (lf 1117019159478976598) (lf 4899512329) (lf 4899512329)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1008906381149601846) (lf 972888582535184458) (lf 647199)) (node (lf 7449468971) (lf 15435874390) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 7453250292487068925960) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256777044239291965458) (lf 1144040757645852683) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653869361651925158) (lf 8412724203990356328502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 1130494776001740822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522857) (lf 882806691430170636) (lf 3522857) (lf 3522857))) (node (node (lf 4228112407) (lf 102261695397928) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751483038) (lf 9371972915721065496640) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7986864231) (lf 1130514568285077542) (lf 7986864231) (lf 7986864231)) (node (lf 3490145) (lf 7674728322658879438870) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 123154362794024) (lf 8191264187117543702566) (lf 11074084997)) (node (lf 58827831877675) (lf 12214517814) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 139646433312858) (lf 14564270217) (lf 14564270217)) (node (lf 2023543) (lf 6493884492663606050824) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 1144019867529101376) (lf 7969930293024530235454) (lf 7600842271574581133446)) (node (lf 26941055115281) (lf 15301689444) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510599237829) (lf 1103472078054785036) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163))) (node (node (lf 1777813) (lf 126454307012636) (lf 1777813) (lf 1777813)) (node (lf 1414164371814629402) (lf 9150449853951027707962) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862863) (lf 1103512760656707606) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359035) (lf 7453178241490100633620) (lf 3359035) (lf 3359035))) (node (node (lf 1581215) (lf 1035944469373550632) (lf 1581215) (lf 1581215)) (node (lf 12953526449) (lf 1026930672914841672) (lf 12953526449) (lf 12953526449)) (node (lf 136354878750920) (lf 1130517867088445482) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457387) (lf 909828290133966874) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188989886728839172) (lf 94567328989228) (lf 7674728333653995716650) (lf 1188989886728839172)) (node (lf 26941055131685) (lf 136351925076026) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524299526212) (lf 1144050653250650218) (lf 182524299526212) (lf 182524299526212)) (node (lf 16577781943) (lf 6124994647185017716744) (lf 16577781943) (lf 16577781943))) (node (node (lf 1712273) (lf 116557561413716) (lf 1712273) (lf 1712273)) (node (lf 3691405347) (lf 837769593363054646) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1103500665357533196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707987) (lf 11543085096) (lf 50031738707987) (lf 50031738707987)) (node (lf 864795044787617948) (lf 102261695627322) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179345) (lf 1130525562596212762) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211591) (lf 7969903248337021779988) (lf 3211591) (lf 3211591))) (node (node (lf 3422855203) (lf 1035953265466703912) (lf 3422855203) (lf 3422855203)) (node (lf 5704851525) (lf 1026930673317609544) (lf 5704851525) (lf 5704851525)) (node (lf 13503516619794991923246) (lf 134702926594110) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 7453232293481722200100) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506559) (lf 7969876235535350530084) (lf 9518817198302440800260)) (node (lf 1026915284114751620) (lf 819749695953223724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912925769) (lf 125351037190230) (lf 6912925769) (lf 6912925769)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 868363) (lf 882809992917844030) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065200842) (lf 1130493675550572552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1941693) (lf 7969732104954111623176) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 136348502523994) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 1103492969312894996) (lf 14564368585) (lf 14564368585)) (node (lf 3277083) (lf 7969732107153134878732) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 17046683688) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117047) (lf 9371900858127027437632) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134604253569890156580) (lf 1130525563267301412) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178841) (lf 7453277321781414592534) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 85771235835932) (lf 909828290939273254) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 1144008871808548908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 1026943867054456922) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056403) (lf 1130522267685158992) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 900822189384204346) (lf 999913478834339920) (lf 1302673)) (node (lf 11879702699) (lf 15033172058) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 1148555360443678910) (lf 7453277314084833198088) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237141) (lf 774704900767809564) (lf 1237141) (lf 1237141)) (node (lf 9076653868811560468630) (lf 1035927976967716918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135106716) (lf 134702523662358) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260715) (lf 7231979437793722482700) (lf 3260715) (lf 3260715))) (node (node (lf 1302679) (lf 1116998268757737512) (lf 1302679) (lf 1302679)) (node (lf 175926223028272) (lf 1144019866924957760) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 1130522264866586662) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391845) (lf 7969930271034297679894) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 9329000488) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 126456051843126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7181393995) (lf 9150612004428334268512) (lf 7181393995) (lf 7181393995)) (node (lf 8121147447) (lf 7969624018563054534664) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 109960491647048) (lf 8781587035567761784900) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 136354877866086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 1130496974353940492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 7969876220142187741192) (lf 3482023) (lf 3482023))) (node (node (lf 1777801) (lf 7084369465202851627036) (lf 1777801) (lf 1777801)) (node (lf 105015911211163) (lf 900822186095870010) (lf 105015911211163) (lf 105015911211163)) (node (lf 139653010940062) (lf 1130494776270176282) (lf 139653010940062) (lf 139653010940062)) (node (lf 3211583) (lf 7453232284685629177876) (lf 3211583) (lf 3211583))) (node (node (lf 1581213) (lf 125351037157416) (lf 1581213) (lf 1581213)) (node (lf 5033730115) (lf 1144024264971305032) (lf 5033730115) (lf 5033730115)) (node (lf 58830516477995) (lf 1130534359763107882) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7453340374375221149722) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 1144008872681259052) (lf 8191264189316566958122) (lf 106507)) (node (lf 1351106279510458404) (lf 12885606464) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 137999850315814) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 7231799291609604079624) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 7822284278442500816950) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1130534357749841932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 828743704692031500) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 94564040146984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1035930175722438714) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305041) (lf 1103475378200330276) (lf 15101305041) (lf 15101305041)) (node (lf 3342663) (lf 8191327227616722354196) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 136347495776296) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 1117002666804592712) (lf 117111478853827) (lf 117111478853827)) (node (lf 17114718439) (lf 138002266783818) (lf 17114718439) (lf 17114718439)) (node (lf 3506553) (lf 7453250307880231714852) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 109960223064075) (lf 7969930278730879074340) (lf 1335429)) (node (lf 56627600613411) (lf 864785693569187884) (lf 56627600613411) (lf 56627600613411)) (node (lf 6912925775) (lf 139646433181782) (lf 6912925775) (lf 6912925775)) (node (lf 811059) (lf 1103503967650562116) (lf 811059) (lf 811059))) (node (node (lf 774704907278172292) (lf 16644137080) (lf 999903583229689918) (lf 774704907278172292)) (node (lf 8707709976289488437388) (lf 125358553464916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 1103478674856214536) (lf 5436416017) (lf 5436416017)) (node (lf 69826975227999) (lf 7231871349203642138632) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14295408773) (lf 1026943869403299936) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 1035927976699150390) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1103500665894404116) (lf 16711885001) (lf 16711885001)) (node (lf 3162407) (lf 828755799320117260) (lf 3162407) (lf 3162407))) (node (node (lf 14832345229) (lf 100061329932328) (lf 14832345229) (lf 14832345229)) (node (lf 140200551866551) (lf 1144019866924793920) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 1103478676869480486) (lf 15906676933) (lf 15906676933)) (node (lf 3440987) (lf 936849887629803542) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 94560953106443) (lf 1071957877524906022) (lf 2483101701)) (node (lf 26940786663433) (lf 9371981911925203976236) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 1144037459110920282) (lf 119311039013061) (lf 119311039013061)) (node (lf 1728691) (lf 1103503968992739416) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1035930178205564986) (lf 1071978769453793374) (lf 1433739)) (node (lf 11745452199) (lf 16643981402) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 882806691161735176) (lf 3162371) (lf 3162371))) (node (node (lf 1237129) (lf 94568469331996) (lf 1237129) (lf 1237129)) (node (lf 16711688377) (lf 9372062982216054931510) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1130511268676403222) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 7674755338759085572108) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 109957203165224) (lf 12819095707) (lf 12819095707)) (node (lf 21475369008) (lf 8265096218100487585864) (lf 21475369008) (lf 21475369008)) (node (lf 1108016365720846502) (lf 1130534359494672422) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 828753601236353050) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 7969786166841337839658) (lf 1122439)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263322349706) (lf 1144037459111002208) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986798679) (lf 7010429355525432049672) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 1026930675532202056) (lf 7969930299621600002122) (lf 9731940489)) (node (lf 11879702701) (lf 139654620758136) (lf 11879702701) (lf 11879702701)) (node (lf 6376071255) (lf 138001058463756) (lf 6376071255) (lf 6376071255)) (node (lf 3178761) (lf 8191264170624869285896) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1116978477548617756) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 9150485882748046737466) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7453277320681902964756) (lf 3350935) (lf 3350935))) (node (node (lf 1581201) (lf 139646433148968) (lf 1581201) (lf 1581201)) (node (lf 13624713411) (lf 1117002666804461640) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 1130514568956166192) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359091) (lf 7969903251635556663322) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 12886007872) (lf 909828291610361904) (lf 1155211)) (node (lf 103915728511147) (lf 126456722931776) (lf 103915728511147) (lf 103915728511147)) (node (lf 647243) (lf 138002668888144) (lf 647243) (lf 647243)) (node (lf 16711884985) (lf 8191029983444245594120) (lf 16711884985) (lf 16711884985))) (node (node (lf 5570256915) (lf 123154631229526) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680279) (lf 8412580088802280210486) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 1130488178797658132) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 7674512144379207122956) (lf 3178773) (lf 3178773))) (node (node (lf 711654513434574986) (lf 1144008871808172072) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705591) (lf 9371972912422530613306) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 134702523777060) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 6493992586751244533782) (lf 3342667) (lf 3342667))) (node (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 1026937269984608340) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 134704671424600) (lf 17114718383) (lf 17114718383)) (node (lf 3375485) (lf 7453277329477995986980) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 936849888569327652) (lf 548869)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8412724220483030745172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040730801) (lf 1130511271360757822) (lf 16040730801) (lf 16040730801))) (node (node (lf 24740957921293) (lf 1106010) (lf 7453340386469849055280) (lf 24740957921293)) (node (lf 97318390243469) (lf 13422477384) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1103463281693196296) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 6125057697579801018376) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 136348502523990) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 900819987072614454) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449987498068) (lf 1130496974890811412) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227927) (lf 7453160222693544607756) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 14227767336) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 9372062984415078187066) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1130511269615927332) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 828753600967917590) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 819740903416971292) (lf 7453250308979743342630) (lf 1597575)) (node (lf 10847144907794660253730) (lf 9150539918246993887276) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1646665) (lf 1035953265466703958) (lf 1646665) (lf 1646665)) (node (lf 2007251) (lf 1130517869235929162) (lf 2007251) (lf 2007251))) (node (node (lf 253963) (lf 100064618528822) (lf 999906881764573252) (lf 253963)) (node (lf 7449485359) (lf 737366) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 1103489669972656136) (lf 14027399313) (lf 14027399313)) (node (lf 1720444884563640382) (lf 6494019600652427411464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1252047977422446610) (lf 1035953267681312868) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 135802505322663) (lf 100062672404534) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 1103472078725873686) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 7453277316283856453644) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 900822184887795752) (lf 2080595991) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 8486511185782886891584) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7449927779) (lf 1130507971215212582) (lf 7449927779) (lf 7449927779)) (node (lf 3375457) (lf 7969849206241004863510) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 109960223064104) (lf 8191237165519779430438) (lf 4630683653)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 126450951569498) (lf 13490495625) (lf 13490495625)) (node (lf 2040053) (lf 5460866824533992112136) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 900825487919087680) (lf 7674755366246876266558) (lf 1433759)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 1071957875511640072) (lf 3260675) (lf 3260675))) (node (node (lf 14564139159) (lf 10469687324) (lf 14564139159) (lf 14564139159)) (node (lf 34638576050203) (lf 8412580091001303466042) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 1103500666028621846) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 8191327223218675843084) (lf 3359031) (lf 3359031))) (node (node (lf 1302685) (lf 1144024264971190312) (lf 1302685) (lf 1302685)) (node (lf 106115557171377) (lf 9371900862525073948744) (lf 106115557171377) (lf 106115557171377)) (node (lf 2040037) (lf 1103489672254357546) (lf 2040037) (lf 2040037)) (node (lf 3359083) (lf 7453277323980437848090) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1188972292932182020) (lf 94567328858156) (lf 1071957877793341482) (lf 1188972292932182020)) (node (lf 837764100167843978) (lf 125356808634426) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436432397) (lf 9372063007504822370404) (lf 5436432397) (lf 5436432397)) (node (lf 16712130743) (lf 8191020976244990836744) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 1117002668079775816) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 837769592289312822) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986733143) (lf 1130514566540247052) (lf 7986733143) (lf 7986733143)) (node (lf 3326217) (lf 8781623031379431981064) (lf 3326217) (lf 3326217))) (node (node (lf 32437673615379) (lf 9371972895929856196636) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953559213) (lf 9371900854828492554298) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1130517866014703642) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 7674728321559367811092) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 139646433181736) (lf 1335331) (lf 1335331)) (node (lf 1017928978064244931) (lf 9150593976835685220424) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826438324327) (lf 1103503966308384816) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539315) (lf 6272640672762163413028) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 7231979450987862016036) (lf 286739)) (node (lf 125905692565637) (lf 136350985551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 6912811075) (lf 8486529211176512684116) (lf 6912811075) (lf 6912811075)) (node (lf 1712305) (lf 1103500668712976446) (lf 1712305) (lf 1712305))) (node (node (lf 80999653353768227677749252) (lf 15436144742) (lf 7969903263730184568880) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 126457259802696) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1103466580228128776) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 7231862342004387381256) (lf 2007261) (lf 2007261))) (node (node (lf 46731190509587) (lf 123154631229530) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 9150485880549023481910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 1103486372243030036) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162395) (lf 828752500785184780) (lf 3162395) (lf 3162395))) (node (node (lf 12684861595) (lf 15435874344) (lf 12684861595) (lf 12684861595)) (node (lf 140200686117051) (lf 9150485886046581620800) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 8191102048734865047574) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 7969786164642314584102) (lf 1335443)) (node (lf 819750800901554310) (lf 1035922479141044268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973352521) (lf 1144040757645852758) (lf 5973352521) (lf 5973352521)) (node (lf 2023635) (lf 1103512764146368586) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105864873607178) (lf 1035927978913873974) (lf 999910180299456586) (lf 9961593105864873607178)) (node (lf 4228243495) (lf 868438) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1103496267042521096) (lf 5839167571) (lf 5839167571)) (node (lf 140204310257855) (lf 7969759126551875895304) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671546515) (lf 136348770959466) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 1130496975025029142) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 909828289194442764) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1116994970222805032) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588483047582) (lf 1035933474525855808) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 65428391780391) (lf 1103496269055787046) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 7969876227838769135638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 126452897726504) (lf 8781559997477323096102) (lf 13221568645)) (node (lf 58827831894059) (lf 12214550582) (lf 58827831894059) (lf 58827831894059)) (node (lf 972891882211803272) (lf 1144050653250650202) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8523817079) (lf 7231754255613330292744) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 954873081225707592) (lf 8191327250706466537534) (lf 1187857)) (node (lf 35737416572945) (lf 136354743648356) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 7969849198544423469064) (lf 3350935) (lf 3350935))) (node (node (lf 12416360585) (lf 10469851164) (lf 12416360585) (lf 12416360585)) (node (lf 105016045559979) (lf 9371810782835944980538) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862815) (lf 1130534358420930582) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 7453223277486374420500) (lf 3391803) (lf 3391803))) (node (node (lf 1843359) (lf 1117009263874179112) (lf 1843359) (lf 1843359)) (node (lf 869299194305118384) (lf 1035937872303800392) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801099) (lf 1103500667370799146) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162479) (lf 936849887898239002) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1188989886728896521) (lf 1116987274648551468) (lf 7969876238833885413418) (lf 1188989886728896521)) (node (lf 26941055131661) (lf 139650460008506) (lf 26941055131661) (lf 26941055131661)) (node (lf 182523896823820) (lf 137998105485324) (lf 182523896823820) (lf 182523896823820)) (node (lf 1144050661371723958) (lf 6493929528659879837704) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14027202705) (lf 1008922873824018516) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1103503963892465676) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 6124985642184786214924) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 837764092583575592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1116994970223034426) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1130534358689366042) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 8191264177221939052564) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1117018059967332392) (lf 2886000675) (lf 2886000675)) (node (lf 6778593349) (lf 9150611991234194735176) (lf 6778593349) (lf 6778593349)) (node (lf 13503584176538449985582) (lf 138001461477438) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424633) (lf 7969741127546529169444) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 7674755351953225105444) (lf 1106053)) (node (lf 125355399856260) (lf 7379535393577343860780) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839118403) (lf 126450683035734) (lf 5839118403) (lf 5839118403)) (node (lf 974931) (lf 1103492972534120516) (lf 974931) (lf 974931))) (node (node (lf 702640716170477700) (lf 1138794) (lf 909831590682116158) (lf 702640716170477700)) (node (lf 8707655931444491223180) (lf 14227783764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 8191093033839028895752) (lf 1810621) (lf 1810621))) (node (node (lf 10537312403) (lf 136348770959450) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 9371900852629469298742) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 1130514567077117972) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 6272640659568023879692) (lf 3293467) (lf 3293467))) (node (node (lf 10537312397) (lf 837769590141796392) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117039) (lf 105559156768832) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603345245796859940) (lf 1103512761596231716) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3277145) (lf 7969786155846221561878) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 85771235967004) (lf 936849888703545382) (lf 1089541)) (node (lf 8486322024707295297670) (lf 9150593961442522431532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1035951066443415642) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056371) (lf 1103503968455868496) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 102263641817146) (lf 1071971072872398928) (lf 1433745)) (node (lf 11879702695) (lf 15301640282) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 1148555360443547838) (lf 7674638242969750470664) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10134659209) (lf 10469310492) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 9150620988537844842550) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 138001058545686) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 1564831) (lf 1144019866924613672) (lf 1564831) (lf 1564831)) (node (lf 175926223028272) (lf 9372062987713613070400) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 1103503965637296166) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 8191327228716233981974) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 8781623047872106397734) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 12214681654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 9371972933313251541088) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 8191327254005001420868) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 139653412798566) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9002984002601856041108) (lf 792710508083281932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 8191237149027105013768) (lf 3514795) (lf 3514795))) (node (node (lf 1777849) (lf 8486403079600620503068) (lf 1777849) (lf 1777849)) (node (lf 9224227824150620029098) (lf 8412616119798322495546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1144037465621381278) (lf 1130496975293464602) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244351) (lf 7674593213570546450452) (lf 3244351) (lf 3244351))) (node (node (lf 1843357) (lf 126450683002920) (lf 1843357) (lf 1843357)) (node (lf 614467) (lf 1008916274136957000) (lf 614467) (lf 614467)) (node (lf 1630363545429098570) (lf 138001058758704) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 7969849208440028119066) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 12214919222) (lf 8781559999676346351658) (lf 221195)) (node (lf 1351104630041640972) (lf 12885639232) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 663631) (lf 138000118751274) (lf 663631) (lf 663631)) (node (lf 1693419988264583256) (lf 7453160220494521352200) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 9060434006) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 864791189785149494) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1103464382010146836) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 7010429357724455305228) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 1035922479140667432) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956063) (lf 102261695660090) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272273) (lf 1130496975964553252) (lf 15101272273) (lf 15101272273)) (node (lf 3457353) (lf 828747003898052630) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 139646433312808) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 1144024264971468872) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911055) (lf 114361558278224) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 7969759141945038684196) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 9060401163) (lf 8191291207615796346916) (lf 1597573)) (node (lf 30239724216359) (lf 9150485875051465343020) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757857346) (lf 1026943867054456918) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 13651122103079349665842) (lf 1130525565414785092) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 139275) (lf 17046757502) (lf 1071961177267748926) (lf 139275)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1130500272620437512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826975227967) (lf 7453232278088559411208) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 954848892909928580) (lf 1035951068658057312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 1116992771199778870) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554312) (lf 1130525562193559572) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211559) (lf 7010528436916257636364) (lf 3211559) (lf 3211559))) (node (node (lf 103914386137229) (lf 1035927976698888232) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200551866543) (lf 1035933474257322048) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676901) (lf 1130500274633703462) (lf 15906676901) (lf 15906676901)) (node (lf 3473755) (lf 972878684648833046) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 7231979452087373643814) (lf 4630585349)) (node (lf 26940786647049) (lf 1116987273641803820) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 1035953265466703962) (lf 14027399365) (lf 14027399365)) (node (lf 9224480056518695862450) (lf 1103512765085892696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 102263910383674) (lf 7453367415764194721854) (lf 1695883)) (node (lf 12819226795) (lf 17046683738) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 666609718516678668) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 909828288926007304) (lf 3187075) (lf 3187075))) (node (node (lf 1515671) (lf 774704903854850076) (lf 1515671) (lf 1515671)) (node (lf 136352328261814) (lf 7379562422871689527354) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 1103492969447112726) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178801) (lf 7969903243938975268876) (lf 3178801) (lf 3178801))) (node (node (lf 14966579355) (lf 1026930672914726952) (lf 14966579355) (lf 14966579355)) (node (lf 12953575613) (lf 8412670170690432434248) (lf 12953575613) (lf 12953575613)) (node (lf 1892581) (lf 1130500274902138922) (lf 1892581) (lf 1892581)) (node (lf 3359079) (lf 7453232287984164061210) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 837764098019508268) (lf 855785095679164458) (lf 1237127)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (node (lf 13826089098) (lf 9372063005305799114848) (lf 13826089098) (lf 13826089098)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 1035937874518523976) (lf 8191327257303536304202) (lf 1187981)) (node (lf 12953460911) (lf 7084387493895012302902) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 1130507969470382092) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 8781559980984648679432) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 1026906483659063324) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 9371846811632964010042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 1130507970409906202) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375425) (lf 7969786154746709934100) (lf 3375425) (lf 3375425))) (node (node (lf 1843345) (lf 125351037190184) (lf 1843345) (lf 1843345)) (node (lf 14161584323) (lf 1144024264971337800) (lf 14161584323) (lf 14161584323)) (node (lf 1941733) (lf 1103496269726875696) (lf 1941733) (lf 1941733)) (node (lf 3391859) (lf 8191264180520473935898) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1269899) (lf 13422878792) (lf 936849889374634032) (lf 1269899)) (node (lf 97318390292621) (lf 12885770304) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 138003608412254) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 828747002958528520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 126452897726550) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 8486367065097252634678) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1103472078591655956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 7969660049559096819724) (lf 3195157) (lf 3195157))) (node (node (lf 837756402579759242) (lf 12214255656) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 69823216705583) (lf 1035930175990972474) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 138001058660388) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 828752501456273430) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276696404162) (lf 1035944469373567060) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1144045712428351662) (lf 134705074077790) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3391869) (lf 7969786163542802956324) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p40035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f60d38124a3f346fc8f88219050e37ac8fb8cbd01ae0a046ea82a104d61a0c34086370c561b7439f806723f20b4401d83b31a420eb40a582c3066147ee0c691d8a37f1a0c34091bf075147e609a8067007634828fbc1531c0917062e08216a3eb0b448a38224a3e71fe438e51f1843247be8ee91eaa3db1fec38851eb8d161a1c3418299053a020415f91e6a3d30a748f3c1f704d14796247855aa3c71fe43b551e18e22477e3fd86f2a3bb06dc34186810572476e1e283ac8433086470251d98d06475e03f817e8dab18dc315805f00c20cc436a42198432473a8eac0b505cd474e35f91d18dba019a8e7c6830d0206dc1e183aca39b07bc8e651c5837a466210cc6830d0246cc8cf8dd504320ae46f5826d1b3209bc67a82c31b7a07bc14f80c705f20c646a78053042200bc8cc8d6f034e03dc8e291cd029e32f28e6c23d024a472e11291c98e121f5439151c59ade03dc0d38d2102a632f401d823d01ae46ee092806723731c0c37fc7f90db90eae3fd86fe843346ec70283c11bd606dc10c83ab0d061a041098d99047236f48dc8317076146ee0db86830d020eb48dcc21907560b0c15c8dbd1bd608e41098d98a36320343ee519f8d0644c604091b892e703c407b919e907b020c89842518d9a1c9210cc68112fa25d410c81c512e6391210cc21912f21a0c4b7883f237637541278251075628242bf883d12ea1a044be91b10c6e18ac1b791bf07520eb417c82c3057236f41988deb044a1c8436286f5238a02bc06b91c782a632f28e2c48308ae1aac2eb91c3901e470640087c8a37f0f0c70251bd8e4a02bc36686f8a35b1a0c8d651bb8d0646e615f8264a36f444472251b1a36235bc0d38d4f043346d470242138426007410c51b58d061a0418c91b387860ea28d8c1a5014e0284341807f02fe060c0c58185031a03c46908cf50082023c37691af8d8a1c04089443b83de08921d5c43b0daa0eaa8d6c103030546ae16891a9815e1cfc8d3c7f90de1464606d82d10e7e28f635f86f108ee02ba51dc05101291b5634186810182030c1d843ab875610ec4398c810d020dbc51d82c3057236f46f586d512f643ec4be46d5847a32f436a85c900e128ee21d86830d0206dc1d84a218da636624b9c54512e521ce34186810eef02d405b83b08db7018416186d383ea08ba1d5c3ab087710ec8c8867d1c0910ee2e4843b0d02290c51f919106de287c0aa8cbd12f616fc51d85810cae1b6c3e186d310221a9a36dd1a70b6910ee8c884ef0d020dbc8d2843b0ca628b236ac6870c66188c026804f0b4510ee1b7919109de469434085c914422904439868721ce1fac3f986db0daa1efc3bb85bf12fa28f42c085b5234e32f421d84970852184471180e7009e01c221dccbd0d0e18cc3118e3b087603a41f48071009a168a8d3c431047a38ec3078deaa34b193c35390f9a1f2439a8c8c5c72321468e00f8033042146468c885c91c82287c219842f085632f471d8e232343013c889519fa33235ba8cec65723371a9c8cac80b0db61ff63fe8684a32346448ca51998d06465e03f8182a32b0dbc6a78e4119021a0487d84e1145943ee32790faa3270c5c7025191863238121d5c6830d020ea419e8e0487530eac06383a8a31f1a0c34082c70bfe463606483ac8e9717d435a46d98db21d2a8c5c1ff040218fa8c4c2231f19461e33185170c8e0cf433f5185a2ce43ca36bc6d70fe9460e32890e6a2ff193c35446d18c8219de8bf87ff0da21fb433b47ab8f56460636987ef21cd45fe3208684a2fb03b40f2517b892e18428bcc66722ef191c19d867ea2d31a142b291690ffd45d63338647067219fa3b2c765077145ce0fb8053042945c632d86a8a2df1b6c3af83b8a2db1d7c3a3c80d0e8d45ae2b0878b22d320043d451678fde1b4c3d585628fc31f8430f478d8fe21e328b2c6810cc61ad23c4c78922c720343cc51618f3220343f5515f81d60b9a8aec5290c3e1e743f887e08f2720343c951598d060d641ad82f504c50b968ac863e85bf0b9416f80cca2b7180434c5159805e00c42c6515786d21a628aac2bd04c5454e2b087ef0fe21eaa8a8c64509e612bc260514f803600c42004f3b9e7609cc845514d86b2451404081f7057e098a8a5c38f06b1452616991478e3a1fe439f435d8d060d8c1ae51458d060d728a1c0b50172154a3a9c7f90ea54506340913f86ce1a6289ec007000611dc21784e1083e049c89dc77122731f543845137817e031401a51358c86165c0fdc6850f6e1fc440141f983f207ec31f5133810632e4898c48f08c544be24980cca25b122c895c1b90aa544a629d8564a24f1a048888554a24b02cc06081e4a24701742258070a243191c331867ea23f031c0f2511d8d021a0c5c2511b80ba039c038511980ba111c03851178ed61fe43c151158aea1a622aaccad0a4632e222ec08307ba11722a8c55501921542889c05d01d2110403851118372443e2b8910d8916155a22ec48908b9442e34283b70ffe20043b0510988aa149c883c6850f32441640687fca2070b0413251018c8219d42c990ff8fda1ed640087b48e771a1439d87db100943f622a852ca1f719d435390f98fd643de406880aa1eb04240be50f38c82195433b50f1896e12e401a50ef85d60dc41a550ed83fa0af411b50eb8a7212d429350e984460902873c6410ce5) (ReplayFast.packedGroup 6 0xf5436a919f064a16e42ff823108e61234249802f238a487491386810d060eb41d98dc31bf60a8406d922ca4671234066523185420a8c6cd52199ba648c4905c1af241547e61eb8014a36b1a0434181c106320ec2899c0dd24c10f5616483d5226649128d9c5b90bfd0f561ea9133858e473a518c681247a17fa1eac15307a917a6244861087ab17a405381a50546467c3408683236628c44bc8a1b148208f494e816b0a92326c64881ef23320954017801b006203c40808733042a44cc64487e90b4232b43618ca907aa011c00a51b38bd2029c0508219233e46d48e780bd019646cc90c8c9b047a48ca8d9c21b0c6618ac2e991b3047a47e28d9c1a5191a32b40d38463192200c48cc45e984320a8c8cf91b5253246cc957823d02a6052c6468c9b191201e40f780f3024a1c243ea87350bd2095494792868d931b242f452b1824a03dc0798cfc8bd31bdc39180af0bd208aa957c219043618cc31591f98b7a47e28d9c6810d060be48d952ad84aa4a7e05791df0e611cbe3fc872ea5331a045085281a5324a0466a46c58d0e45ea35fc2a7015e1bd436287210de21afc39f929ea36f020415f868304ca09a413581e7236d4a7e3418681253e10ea955c5b104514aa605791f7a3ee10ea953c7e90e414a960928d2ea547035c0698c84a50f035c94385d319594a7611c823d19294a66139826f1aed4a363f486e0a4ff08f493f5245a36a170492292990d0e1a04696929d25194916341807300ee01e46aa8d9b037a4912946c5c11a5a4a3410c8485054e1a0c34080af0dea1b1438383c307520be409252a18ba636b294fc2f907520ecc16b529d835e48a46dc529b815e485c096529981ae4a5e0a98c98a51b03c407b928ca52b1a04274855b1b714a4e06d80aea52320343a6528f81ae034c90d922319094a368e28d54a51703241d852898106117a943d19f019e035c0698c9b19aa0124942c07d013148ce8cf81bd2332040468391d9030a0a9c8fd8cd50082023c91986eaa5071cc4919d23305a54a061368ccea4ff00ec033527d8d061a0431b862b036e473c19883b0a4f716c46d652798ff61baa8d4d1a905a549de17c843aa20b16c46aa47dd8c3e1a1488287dca4eb1bc439780af02d609628cad1950d5149ce320919522fd46c62c9861f23621eca938c053012949be09e8c9aa4db01e40f7924d24d70954934c71f24cf1fec39851f7a3ee1c82932c6f10ff21ba2931c0550131498603e80490129492e01c86cd00d6089c36e80130d7e1dac21052238912492a367c775015e1b3c37d46cd8e3a1c9435f86cd0dba1dcc911525f8d8a497637a80aea4b702bc37886f50d7e1b1436e876f2447488c035525987a602bc21086f524af1fa43b75253838246b43418681075a0ec41d982f905ae1cfc35f86f10e3a02bc1149252a4ab0a04132525382d63552928c1e704d1493e8da8e00a49b07bc113524b80fa117a924c3d709d21092923c6810ab549168cc82bf248700bc13452418d06089421d81e71b7e48fe15f8268a403174c1eb852308b546b603f91ac99bb01e413780d3244117062e091eb233e480466e8dc2a46f1a0423d84871b9a44446e9523181e203dc8e28d5699bb48c410c85c1240247ac16186830d0206dc1d683b1064a48dc66e523b80ce000c0925239809a448a91bcd3700c248dc0d380d304de0ecc1568079247248ec066923d88e648b291dc68701da184291cc08310da174c6fa52379aba48d60ea91d8a4671fec3a05231a402375a903c08309120332900c2c3239d17061618061240207d490381b70b8148be90b80aea24f449c057522b8fd21c1a90bc70723ef1fa437a51278d921bda2e0c2c301be48040fa805300fa47dc03082190d061a041d683b1019a0ecc19291fb242e09ac90e8231245635746eb82a708e607d403085c11a6e449c06b922ca24f11cc64d922f0912122c8938cad1972174c2748c18a45f0a9c90d922d815e1be416a87458d9a1d12915cd37034e3572914d1110c21489e9128d6d035e3492912c1a70356352a911c007084117062e08070a4430a9c8d5521f8ba6350290ec07700f2355a90dc0db01ae32c290bc1f52423014c1085201858601f48fb806104321a2c34386830d020a540db83ad07620ecc18b832501be03348fd9201242e370c69b8dd71aba0ab40d3807708e601f48d580d72422328a90ccd57034e34ba90bcdd7242e35fa51dc07d032e28ea90bc26d1b85480e3fc8702a4031a04161868307620c5c90180492401485602492138b8a01c2908c0490131483e033920d815e469e8d386dca41713a4096520985860184903c317045d48163ea8714a4071a2c34382c300fa47dc14a86830d020eb406f81d5012948066bf91ff9bae08fc6514d879b0e10b464a49ab8d061a0412689b10bce26aa8fcc68112f225f42f38976a3ef1a0c0fe8268a3e3169421251bf8d061a041e08317075125ce17c83b323e9086610c91dd1bd51b263648709024908664b982190d161a1c1648295057e473c70251b785461a0c34080af23561bd41d986c507521c8417c822492e706dc4b9519380fa025a37fc6ff0e3946463409191235638ec24191b692e747c410c82871bd647dc65e91bf12e608f48c98dbc92e747c48fd8d6f237e0be410c82871bd60a046ea82a123f21afc381871d087636f41928d4f12e6)) (q (ReplayFast.packedGroup 6 0x69406480bb0d062d3c6cd826904ca00cc13584631b5a148c57c82e11b3e035c152922c95f31a043418af917460df45a24b4f837236e4063812124fa369c0d98d550d021a0c1a3934d169e2d142a28b42a69b031c090927d1b4e0aac0dc8db9090607249a68d9f269f0f346d2534d8366355403b81a5016a02ec06b922d04d609bc1368cd124e235ca9a5c23b007a019a9a4c34707014d1e06480c70d02170c2ff5345a51a1d0a9a1c0b5017600dc01c809719bd4ad606380bb0d06079c0f792b4a6830a8c8dd533f8b4a17fa99ecdd525e2366299dc0c90176117a99cc2ab0542376299bc2b31ba9361e06480bb00c6362c23183d107ba13a46c3841ea66b4bd43698d76a3e3032406380c10176382c231803307a213a48f882368da7031c06086d294430be406380c1144134f606480c7018202ec231803307a20f7411b8d3d0b4a4cce2168420a6631694118532f8d4617c2996c0c9018e1a048d951bba4761e943928225001e00148dd523b8dca1c2c91d532b8d021a0c595837315cd4ca60578385264f1bdc992c7d50eb14c8e9788dc5019202ec3028e150ba64c8622f8e0aa63f02bc37887f90e7e0b5a98ec3b3263709ac1735319a602331a98bcdd9060234ca98ac6810d060ae494c531381ee069c03c8347060205bc9299311a4561c4a987cb0116954c361e9847723bf005405791df0d814c2e37c825326131e9439b4d7b8d0635ec6df91e78102479a3adc75b07020e141a386a30c0a35ba3adc75b0f4a1be424180aea60f4c1c6b752f183ee4bc2983c3471ba94c160fb8298a6070ad46cd47758eba1dd2980c07d0d0609fc13252ff8eb64bf63d28716a4cb499405752fb80a60a040fb8210a5f31bcc05751e1868e02bc8f0816ea5ef36fc1a38dd8a5eb020496e52f3a5be0ef2978c683010209ec13352cb83ea4822961c0d1011e01a494686eca4a703dc09251ef868e094a8e2c4b50a7214a23a7c6810d061d3a50ec061259d1d3e0de82b907591cae03c82528e531cac8ff417f99fa28744be91c513221d3c961817f235a01fc34586370c561a1c34181b3233247ec01191ef065e0cd410d92dd05320b241e682b70462170c120872d0e521da43f887f70ec647fc5d987ef170547fe32092ca943b05fc67e807f036646648fd802f25d91cae39587f282ff33f48d6874f24a64a3c03f899112fa18dc3158683036605fc8fd8d7f03aa074c97883351b06287494091ff1af54bc68ee83171af608f46b9525399fa25f49298211238b46b431b862b005e07d48e28334a5df0b2c1de525380fe1a0c00d81b3030547fe15b82e68e9f1a043a78ada8fdf0dcc1db474f93221d3c32092cb0fde1fc43b1823f040e33f48d6807f12fa018c0d991ff233247ec01792ed251e4bbc1de8a7f24a60f346df52ef99fa01fc10381b323f6466401792ed14191d3e4c8823f19fa46b44be80630e9e47fa976c68b0d0e1a0c14e829b258b0ad4134474f92fa1a043418adb15b229ac962833914fe0ef41b987610ece20043b4874f102e0d3430c86a8a3ff18dc315832f23ba47fa96ec68325b94bae400874ea5631f5439a4cfda56233f40a58d5ca5d31cdc972c7a50ddd4b6e070828705cd4ac64be82f9132204346ae813f02a6055c6928c911ad600ec96d8d5f035a4ac438187f90dba4b946ac92e900d24b9e06c92e6a5d310e4973c60f1acd4b9606b843300d14b6e18b91dd25b54b8e03e80e1050e49c2970d1dd1ab14b7e9608762a5bb07f415e8268a5b7355411e8d58a5b310b46b052d78aba154296ac737002a1e9436552d39a961a8c6a752d1856e08ba8d3c675223b1a143f688010ffd1cae3ed872b04812db63ed872a948302bc8d3806892fb295c520897d0d020df456d4a41a5a225f45808a410d022db46b681e10aa12db63418b7716da4472968c683117e4b440d9817ea5a325f458081d514811b5e36b8790a59f0adc36952cd847e354a4bec68312fa29aa5b6c54516d925f64be8a56a597193c33a52c9836e47748e291fb005e006c8f58210a48b49146cf52c7901e1e6e400879a92fb4b0c962917112fa203a962cabb0a8a2aba4bec8010e9e25f2961c68115b545be91587328e9b45bc3a652c18fe21fba95fc6f9015d4af66af91ad1a714aee69b92b9a35a35723c5c8010f154ad61348dc496030ecc3418b01256a4472520c683257128763408683143629041b98a1ca4d707bc935843aa5732c045a552b78d0610ec11292511aad2ed61e08d5c96031a04580837106fa2ed2580c68116760dcc58052b586ea2bb2959c6590a7a1aa2957ce0b09023852947c07f0d064a3a94cc1bd07614a3e1338265005e031c8cc5253848e0f348fd928119b209c46bd51ad837646b291ec07f0d0600e401d8cdf1a2204040c9818092fb0bac1be834c92eb037c51d496f901a202c8bf43d587aa25b249acd570ba6358a1eac2c9126a17041ea8da5047208f46bf8ca301ca0b2434392390c2124d61ea86370c561a0434182c7036e0ec491e8331126a369411e813d194515562aa8c90926b467c0db862b0c6e1a04163868307620f5491e8331235a487491883ad07661b544be896f12ea20fc94785ff019a169406781d903c6494c49a85570a8e05946b6528f88e612442468493250e46ac06d8e391c4e148c6b3528782d615246b6523d8d060b1c34081b70762) (q (ReplayFast.packedGroup 6 0x1a746b79307036a06e46a78e4501ee120c05786f30dea1fec3f487110ede05d42918e3108c60f441ee84e9083e10b4711469d83660bfc2e092f523220f6c90e81a5019202ec34e8c790ba6174424280af0dea1fa43b78afb1a7a4cac6b181b508c634941e883dd09d24b6420f4afb890a1a8c2f381b9019202ec716846307a20f7457d4d3d8d020d1c3418b7903660bfc97a921d034a02bc37a86f70fd21f543b78759070e0be48f881b51a7a0c1425a8b709a7b0bfc69e8d40860b0c1417e87dca3e3032405d845f18f531e690e81a50d021a0c6ab9237036a06e40578d2f1ba61bd407b86a30fd21c1c274812d06e22dc234ed21d034a33f458082f90d3a48dc0da81b91a5e374c07b92e68d3b06941a3869d0e621fec3798485015d1a763418257059626b21edd2f5243a069434083d98372357c63c8e151b8a384c0da84831a7202bc07b86f30ff61c443bd91f10ba6148c22d83d9189a05d41ed869d26330d243ee51f1834a120c05786f50fd21dbc8f882f925cf13a494d52e5890a11f471852b79c26070c69c522d8de202ba8e9d2231c1546f699682fea3234ce41528dc485ff06d417f5147a43a355c6bbc1ef12a933768e986f0969f18146ac4b238862127a582cb0505620acc6d34b059b7a0abc70a4afba666387a451c5231bb91d6e3408dc51b961a8c2918c48876b1a0434186a3068e2de41c38b850a4614842e88dad18f60c0e18182fb85f61f7217fc1b905fe06cc0d280c701761a0c6928d2d1a9601dc1da8483114634bc13481f71a5208ec3ad8d4f056216c44aa80d701a24c64699475b85fe06cc69281b91a9602ec0648683018e228c69782691a5a07dc694823b09060ed403b81a50d0217fc2d2899712aa0abc3ad4955a37a089a451c2ff0372352c2418d2d076a06cc6928077034a032406386810552228c6a785ff0b4a255411387250f4a1be4057899781ae036469986071a89255611e86051a65228e17f81b91a9606cc69280c70d024cec6a085230ba63134351875ba4fa34e21dac0c701761a0c0f381ef04d234ba17fc6370c5604845a782ff076a0dbc18083350eb6228c4aa8afb01a206e4180899701ee0c0415780c9018e02ec340868319ba0d1c0e88229044a16940f381e90bfe09a46bd8d771baa335435192e303922c120e8c1a50e4a1c843d287e90e161d5c09683850a7a151457c81d116452bee0d28301055e1d6c8dd49978d0638046f483cd15f24b9456f4955969e0bfc1da8301024218dc315836f066a1d6c45182af01ae255457d81b91c8a01dc1578683228e374c1a38996a28f069406480c701761a0c1348265006609ac23191ab090238b257dc2af06021d6c06b8955114601dc0d981a5018e02ec66e8afb0d46121c9944d7fa64e02ba57dc68323224c1c135826492ab032406386810bfe1694365822891470abc0d981a5018e02ec99592b70e3a1c843fc87e90e7e1d5c1c286a31ade18146ac80d705ad1d6e18082af0366069411e823b12aa4cac6ae8d591aa60f3497892e711461d6c6ab4955847608f418081b912aa4d5470083cd1bd12556063868119ba0d1c6bd8d7f079a2be458281650a7625540e58afa9aff370c9788d7e99bb1a0c9a68ae6876b2d3c09081b3018e06e49ac935d1abe01dc66e823d047637bc6ec83cd076933760d9935d1abe2d3c95a8121018e06e49ac82ff26b637bc66e922d1c2a181498b80d7228d48b60d98d5f00ee4ad409081a5018e0ac4243922d262e16c411387250f4a1be43b980af268603447058cdf0a464c045d085d31b8948b615880d7263d33760d98d5f00ee4ad40d280b5018e02ec34181c9079a4c5c06b82a3228e385424391ab04d609946e28cdd04da337c9388d82a28f0a8c06480c70d0217fc2d282270d97451c16b42ff824206cc063922d03720bfc93e8d5e85ff01dc91683b3169e0484063935905fe08f411d927d076b069405a80c7256a37646c182e725e24b6c302932304d6371466f8e150552034424392ac85ff031c090922d26b22d3c06480bb0d064d749ad82ff05460aa41589361262d0bfe9ad830705fe4ad407b86cb044e1c943d287732686382c23f852307694d0e06480bb08c60f44274848308491b2e06480c70d0216942ff85b11c290ed663c8077034a1be43658717015e05c406b818526860ed400a876107b20f6c3efc8010fbe187a9add2b5034a4d8c9ad8224a6c7032406380bb0d060a8c15482b11bb24d866e28e1504d24c040198cdf0c0e118c706935f88ce382a9aec121018e49f29adc7250f4a1c2c9295359a4fa384a916c3b3169e04840d986370c560dbc1808335245a4cac0dc935526b14b9603b82af018e02ec341834702ca374c13482652602079c1358cf1044a034401c808f25ca1c929acc6810d06268c9abc373132d4d5603b82af034a02d4063823d047637a46ca82e725e24b6c302826b0c1e374c6788e451c7207bc1a380d108f64a7c12953538aba127a9a8c7e90e0e494a995c1b91ad948b6180932b0d064d441b9922ca6a313a43408b20a69b1a043418af1245b15145724b4f824206cc06480c7017618dc31586810d06355493e81b9066a369c6dc8b4f1746148c6d68463006613a41348d9b068e2b941ba8b7097471a04341932b06e20dd45bc4b4f837236e424180c7024249f46d386370c560cd40d98d5500ee) (ReplayFast.packedGroup 6 0x1bd43f4876f0de61fec39887110de21fe436e805f017e02e421892b704a647e40b79329800601a295bc1e7002607bc21093311b5947e60c2826b01360234673416d83564ada010c16b02da4ca401080c3058e47e470940218042384c8e78e0080431a0c1a391f91ba600940108268a6cb009c0665329a4024ca29b1c26d07a94ca699485231c160b1c8e78df4a6c346d470052a99c7201dc23a93611ba60aa495453619c7211d403b91b71bd24c049adc46719e147e603b82ff0d161a1c34183471ba6020496e82c104ca4d0c1348db91c5a079c0fb82af1b2a00f48fc8e39091a4d6a8fcc0d908ea02bc37987fb0d8247e29aece0b058e46d46fa535b819a181c9acc0e305394d0e3418081058209a4019849108c54ca61a3816b0c064ade241852300ee480457dc6831b96389c04092dd0582036457d52018106124422f4afb84d210c46d681f7055e362c451c0af047600f41c1c6f5251a01aa17fc1b30706035c06880d905fe35646658d672446181c99443d98aee12aa17fc1b9036e06d41c180d901a20bfc97a86810d06228c57d92b724020d1c5bb8b6916f24ccc2e986a325a60f646a553339c8a13a46a752019c2634e470a8e0d19be13a4911920118314ade3408dc51a5e374c6ea84e90d46307257dc8a3037206d40db838301b2034406b82ff25ea265c57d91d3068e0f649698523256e37a21ecd2d507b24cb667892231c710f66340868307b14b5667a92231c754b4e7188e2d0d464cb295bc2ff25ea0e0c06880d90372265c0db91d3068e06d457d80f71146028c0d9921d018e0f5c2918e4519e2174c95b8d9525c6072496d51d39c26383466f852323a52bee8de8cc7244635124cbcdd319aa373429192231b95228e0dc81b5036e0e0c06c80d705fe4bd4341899725a6228c96a860725ee2bec6f452d58d06383471c834715f713a45b448a38706035c0dc80d115f6181c66c8de92446228a57dc383019206e406c80bb1c72148c57d52d39b7e181c6e652cd850e484295bc03d03d64b5412c5221800e01a237dc6fb015d1a761a386810d06174c2918525170a096463f869f0d3946f66a585231a8134f691b92b6870706cc17f92f5243a06948de8d3d070635bc6ab9359055a02ba900c5d31c150e0e9008383237a0bfc97a81b71442371470a92211a7213a470585d30a46306295bcdc5055a3852900c3831a7a46f40d982ff25ea48740d2812103824adc6e28e15055a02bc37987fb0ef648849008e0aa44306cc17f92f5243a34f40d28383237a38546e282ad015e032406380c10176338e231922107ba381a1c1cd3d237a0e0c0d982ff25ea48740d280c106de48dc05786f30dea1bdc3fd87e90faa1c44398876f0f464d0c9ac81b50372361c67192cd02de4d7400780f501ee094c67c826b26b625d46948271198d4b360dc81b505fe4bd40d980c901764c1c1a392cd1b9a34bc6e98dcb086213a423183d1083d361e90e86810d06361c5bc817501ee4b4a6c3d307068e34bc6e986a309d2152a671c18503660bfc97a921d1a7a06948de9237015e4d640dc81b50dee1f543ac86f50fd21dbc37987fb0e621c441c180c102ca4d74671936126c64ccc9b2826b04a6361c0f58d28a6cb02d405d809aa6671a04341933319ea0f646635363a5ea48dc97192cf266633d417c86a3070d4d863408683010a061c9998d2107b233e2671c1a505fe06cc97a921d1a7a46f491b80af26b206e49b08ce29b0f06cc17f92f5243a094c12b81eb1b3236542e98d86a6c300e49a19361086610c40a68e34a6c306cc17f92f5243a34f40d291bd246e29029aec6810d06375469783d91ba54d6e31b862b259e052c19753599a7a46f417f81b30192031c06080bb2652118c91083dd1ac14d56218806899c7338c06480b50176117c04b8ce70a4633c2671c2ff25ea46f491b8d3d070606cc90e81a5016a031c060805900a2335498e8ce2a69b16fc10b53438c1e0e0a99dc5a5266f08d417382f907660e0298ec0af0dee1f543ac86f50fd21dbc37987fb0e6210b41e984210b4a08c411a81e705f2094c98e8380a66b007411853339a96347c67880f7030e05ba996c6810d062de45b88523265713a46a0532985fe4bd40d9932782fe4c8e49a8d6ea5b3339c67a852325af174c22d52cd834a06d40dc8d2f1ba613a435185230a9548de1559336a4431bd43f4876f07a200cc2169331084147c617c822e9a7b46f424284830372391257dc45f1c4d28860dc81b71c251b4e96b849e87b746fc700438385fe0e0c1ed8dd9265a170234ec1f303e21f7222cc2ab068e0044009817508b209621edc1b30706356417f92f51b7e0d1c9968deb0d021a0c0da81b91a6637a41ecc4e90d462dc21c1c2ff265a06cc17f92f5243a069434085c123220f641ed82ff25ea17048c88a21090a06e417f85c125ea46441ed8a21036648740d280af0de21bdc3fc87d50e7e1d641c186a32656374c1a3838105f21b4c34e8d94870706cc17f92f5243a17048c881a5015e1bdc3ea875907b60e1417c83830de21fe436e8a2115f64cd463cc03d047e019a57dc1b305fe4bd490e81a5068e05fc12686d3259a4882510c1b305fe4bd490e81a51baa4c1c0dc8e45090602bc37886f70ff21f5439f87590702288434ec23f04da0b421edc2ff25ea17048c881b3243a069406480bb07b6)))) (q (q (ReplayFast.packedGroup 6 0x88c4d85383810615149b5c41f0a430f4423043058042148418292f51b8a497e8ee85c0860b00842908e1502da020c24181ab00ee497c18280cb053e0afc15a84631b4e37641ee85b101ae08f49b58e06860b497c182816ca7030f046d2430581061a0c182537f8b6236c270ac2191c29497e290816d0042120c0d580771baa366c6e282b12702265c92f937ea70305b49bec08326f94dfe38382ff0d021a0c1d882f9243234bc8da8dc28a4305b4041852126fb032c22f537b81ae03649bcccd9244637829bbc53916e14dd63438610a6e336f46f58e23047a00fc216806a8a4305b4010899726421482181c6830d022d7c2e28302a6434bd42418077035648dc05786f90f4a1f5c6ea86a30be246f62d2830380c2020c1818230932f020c17f8683019e035c06880d9132e09a401280cd091237849808cea8a4300840b680830d06148418286a30042120c03b81ab06de2c1405786f90f4a1f5c6cd88c38b6217c2290c0830d063754182c269060700cc230416d8a46008424181ab00ee38c40b693211b960c1470582c305720c0c9b843058a464c846e5816d053e00847188c7b0a42120c0d580770d021a0c1a386a3170a174446182b71bba035c05786f70faa1d641c38df5060a04fc8de48c38042148c71886a32642372c1a38dad26ea0c0446191bca6eb0dbc31b862b0d021a0c5789373866a4d6609f832ca64300842418077035605b414f8523056a377406b80bd25ba38c415f8e0b0d4649ec969c0af0df21e943eb85f08607035c9ac416d8042148c718816d1b960ab41818483035601dc96980af01ae183c6ee52d38042148c718816d1b960ab40d582ff0d021a0c37a87e90e0e1c848fc8e0b07620eb417c8cdd264236b28fcc34725a6230e09f8df4876b38c4319862b0d021a0c8fc416d8042148c7188483035601dc0b680d701a237749808ce6860700842918e31090606ac03b8e2701b20c0c14f80af0dee1f543ac88c31b960ed470582c305724dc66d68ddd26c308f435f43b58d0e0ed415b8610876b148c1da8e30a3f316f493d8b8091871a1c15a86108607148c71380d9004238c42908483035601dc17f86810d0647e40b68dcb055a02bc37986f50dee1fec3f487d50e621c1c3908759060601844618e0b07620be499048c39c621a043438683068e1a8c46180cd01d61842181c2ad05fe1a043418dad0606382c1d883ad05f23372181cdad03de0ab463d81ab00ee0d1c3518259070e1744181416d8d0602040b651f98042125266ec43b047a37d41e08ddc876b06ac15683b482db4b741348dad03ee0ac46c580af047600f466e4021a40200820b0d28d0e650086301816d1c5a149463f802100ee38e406c847502c20a7c15d82c5058e0b046f48db91c26374c11e81ef035202bc37986f50ff61fa4398872104b210ec2ea830282c305b47168e3908ea036417f86810d0647e40b08dd326c202ac0d492251c260ec41d691dd05f20c941d98de91b724db611e86caa6c31a042ff85a502da38b417f868308b2384c1d8936d255311d41eb926288b31a042ff85a508ea036403b82ab015e1bcc37a87fb0fd21c44398876f08b2498e218842082c305b471c80d9004201dc17f868b0d0e1a0c04092dd04ca09a46dc826b004a07dc0668d9505c608ec6f4829d054646a40488161127147e60b68e2d1c7202fc05c83d70862498c70992a91ba647e49b092248d971b2c21d51f98d060bfc34083ad02da38b406c802100ee47e41508de926df0f0470051f988ea47e29b6c2f91c5a11d406c80770ede1dc43f487d50dea1c2405782a91b724c86192925323794aa617f86810d060ec417c8e3901b201dc96e82691b72079c0fb8d95047600f403586dd0ff21af400a81692551498e0b68431017202fc23a80d9004201dc0d488a31ba60aac8fcc0af0de61fec398845508ca119c12b8e1f19e24736135926291471a0c96e82691b7207dc15788a31b2905b6301816c99b3035c0688cd882db473416380cb017a148c99091cd058a0aec14f80cb017a148429181ab004201dc0b6845f23f10e0e1c180aea6d710b492d536983de4d7611e8954a3f331ec7138ddd1b5a036423c81ef047a02bc4aa86f30dea1fec3f487310e420964112858106054736301936b25121a049b585ff23f24da429181ab1c164d748de80f723ba0bfc340868307620be46ee85b9054247346d6536ba3f24da429181ab00ee0bfc340868308e61244705935d1c4e0ec48de80d905f203dc274929b05424d629b4c523035601dc9b4928905fe1a043418e0b1c4e372c1d680d908f2020496e82651b5a0b846ee823d236d4da603b8683017e11cc2488e0b1c4e372c06c92dd04d236b40fb8d8b047646dc9acd1dd1bb947e630191f8a6631a0c0408269004a4d628fcd20102da0aac99885230356008403b8681237a389c07b80d908f202bc37886f30dea1fe43fd87e90f061c44398876f02de4da47138479017e031405c8431256e47e412953318a46008417f868b0d0e1a0c02f9331091a181c9ac92891b96377407680cd00fa339c14c826f10bd4d6634586870d0602041328269019a07dc9ac5331804205b415592010a4606ac03b86811c4e036423c80af0de21bd43fc87e90f061dbc99893698bfe16949b3c47901b210c424f853908454cc603b85231c4e03640d58479015e) (q (ReplayFast.packedGroup 6 0x58c1558077035202bc37887f90f06008417f868126de0adc99e8e310926180c2ab8e270aba2c8a99ec06102c60aac03b81a9015e1bd43f4876f0de61fec398834700420bfc3408683267a4aa42d2845508ce4cd445f82570ab609ac05c8493013233d29b7d3670c0a38c29b3c163055601dc0d480af0de61fec398834700420bfc340845504b2156c0f784931b794cf617f86810ab646f624584931c75058e01091bd02c54cb6041848f08bd46f634082ff23c9058e01085af25ca46f415981a9004201dc05786f10ff21e0c0b1925fa5ea1a0492f924785fe491a92fc48b1b9a10c43694163a37a0acc0d48021221e058c1598077035202bc37a87e90e421bc43fc86dd24be36b493d8ddd047a4c061139287800a019a92fc077015e0bfc34083051b3e493c92ac0cb0ab5493e04086f10ff21b74341826903ee31e46b94305810202bc37a87e90ede0bfc34086830b624aa42ad80cb091609a46f081e726b9058e0408683056a4bc434e826504d209ac0f38077015e1bcc3fd86c10de21fe43748305007a333c6d6816319a1333e2d8823b12a90c1637987fb0d821bc43fc86e900ee362c1828ccea21f0acc03b81a9015e1bd43f4876f1b96366c17f86810b624aa48878dcca37b00842d792e51baa020496e8dbd06de2c140d48077015e1bc43fc86dd1c3e37ac11e82ff0d0246f421984311c8238ec8e9c48b0ada155a8dec08105fe1a04341806b007200f42ad8cf51b32032c92a4e1f8de21fe436e8dd501024b746de934b2679365618091ba98ff11f423b86031c4d265e15282af1b3d16be34082ff05f5114e3018afa87b71a0417dc4930ab505b607b830125350086010816d05f6114c4cb85211c260f6c927922487b739141ed82ad090a01dc0f785af0b62387c4aa4521932e01dc0d483470a41265e06880d92659148604185210d8a4e4471c45219b2a391424282ad015e1bc43fc86dd0dea1fa43b7899700c21bdc3ea87590de61fec39882ff056e4e1471c852124c61694118823503ce0be412c85e7070d14860418520932f39142428db90b6248842104453804205b472282fb090a020c03b8dd325ba36e415885b1132e114c70981a918fd265e0b68dd305f6035c4cb82b51bd131fe04192dd1b72365463f925b1c3f08f46f44d95885a10c470f845d1c7131fe04182ff056a228c9c284311c710bee0b682fb01ae37a406c860f1c71230e6dc8e450c6618ac34186f98b7a1afe2d88b7e8d3b0ad498042fb804205b47228e2d09020bec70984531ba6174c34e83db9b720f6c2e0469d804205b472284531ba601dc0ae86810d0616bc6f4823d13ee1afc94389ac8b5f0bfc340868305724dbc1d6445385fe1a04341808125ba0afc8cf8db904d20ec41d6826b0562079c0fb82f90766365411d82250e3a1fe439f82d123ba37a217dc02102da3914240807703520acc05786f30ff61cc417d92f50d3a374a17dc02102da3914240807703520acc05786f30ff61cc46dc82fb1ba6174c1a381ef04b10bee0b68db900423914240807703520acc057852508a637a411e82fa8b53173c3ee42fb81020acc05786f50fd21c8463f8683235209ac13381e712aa08942d785a905f5114e04086f30ff61b0437887f90dd205b403b8683056a4c04132826919e209ac0f383058072058e047845302c600520b6c02102da0c1446186f9237a034406c925f23a546f6182802102da230c37c8e15055a020c24181ab00ee02bc37886f50ff21fa43c1876f237a17048bd93911c1946f6010848300ee06ac182816d11861be470a82ad015e1bd43f4876f0de21fe43c182ff056e4e148de917b810645ea96ac08326ed46f670691bf1bf545ee218849f0a724daa37cc1ab00ee0d1c8de82b726f6020c8de80cb08c600cc15b82ab090602bc8bd86f70df21a8c3ea87a50eb21f5c1c385f105f201842d28232a37b4d9c06880d925aa1a8c8de86810d062e044d880650b8a2d7a9b3c2ab26ce4e2c9ba53778a42498a8bdc68722f6020c9c88e3aa6cf120c05786f90f4a1f5c37b87d50eb201849b386a3070e0be49bb85f0a6cf0bfc9c28483015e1bdc3ea87590dea1fa43b780611c764e0c1c382f926ce4dde2d28234a6cf02bc37a87e90ede1bc43fc878326cd230e0b6937d02da4ddc46180d701a203648e991dd26f1230e182802126ee3854156816d0106120c0d58077015e1bd43f4872111864e3c9bf93918912117a9c7c48300ee06ac70a82ad015e1bd43f4876f0de21fe43c1938f0b624d9a9c7cda7248b49146d248c38042120c03b81ab060a4ddc70a82ad015e1bd43f487210ede05b417f938526fe4e0c03b81ab055a02bc461938d85fe1a0434193819b4e4e041d648c38df21e943eb82ad11854e1e17c83b0a70b020c9c3537f855a0bfc34086831b6238340f785b107620be41155377804218ac0b686330b7a0c140d580770d021a0c1a382ab270a1a8c5c0938b26ee03649bf5377890602bc37887f90f064dda9c5c48925114dde041845f0d461a04341862b0c6616f45c08483091216c46d886810d0610c49bb849ea70b4e1406880d925a94e166de82ab0c5618cc2de8083090602bc37886f50dee1fe43f487d50dba1dbc3ac938526e24e261ee8460a70b020c24182ff270a4e0c71d9387891203bc9b2d36508c54e0e2189382a70b1a043418b81070e) (ReplayFast.packedGroup 6 0x49443028b05122202ba6c5c0ef1b15244601082ff0c6618ac34086830b7a4adc2d8891116ea31241a386a31c82374a95bc6f30ff61c440d4802100ee1a043418e451902387c1a38b7902ea2dd435080fd01f616ac3ee525188a6181458281a900ee02bc37b87d50f460084319862b0d0216f49288db91b6236f46dac6a30a96312426e84151b6a11245ef5251835201dc05786f50fd21c8406580bf00421a0434192b70b622dd4624834706fa1a8c6e9925104554ade0d48077015e1bcc3fd871100421a043418e45190238ec70f848923f20d1c5bb8b7902ea17543508b7f81fa03ec3ee445396fe114c239924688a7114c6d38b7f05fe1a042ad802100ee124c2478e151c1616c41eb92a91bf61db492ac7fb0ef5114e23b8b7f05fe1a04229855a9b17020415a80cc9a0710c4681445383522dfc01080770926123c58280af0de61fec3bd8d8b1b5a36f41eb84529b1710c4249848f00ee06a405786f30ff61c4437887f90dba008492a8077035202bc37a87e90ede387c88785b125e2496c954823b1b1549561a391bfa65205d2720c2b51c81445e05786f10ff21b74035800512a93906341808104ca38d617180cc9c53119c66f4dfba5ae3714233869d19bd34a602d84028a971a8c2a54b7f804201dc319862b0d0211dc2188b7f0c0a2c142de8d291c26369c70a81ab0b6202bc62486f10dea1fe43f487830ede127c29e8d029a532dfc3028b05086211dc010807702ba0bfc31b862b035202bc37986f50dee1fec3f487d50e221dbc3d18d0301d634a40418463004e00c406682b51b0e4d640994d298dea1fa43b786f30ff61dec31586330b7a11dc01080771a52498c6fd927b0b62114e96b845299a3366c34e8cd09bf7008421886831c8a38c470f84dd068e39042328b550886388a694c68107ae106c7168e310d463122681c41f08460f441eb86c524f638c25bfc43108ee008403b86330c561a045bf8e131b4e06ac3028e15160a16f42d880af18921bc437a87f90fd21e0c3b7849f0a7a108a5c2ccdf0d3a37125bfc43108ee125c03b81a90c0a2c1424a80af0de21bd43fc87e90dba1dbc5bf8b85026a01a4003803b24c634842d88d0298e700c42304b8580ee06a405786f70faa1e8c37987fb0e22032c05f802102ba1a0c6c3933311464bc413484e91a52079c6678d2c96ff1bd43f4876f017e10c423b936a8b5b1bcc37a87fb0fd21c443b78163083d114e6cd869d08ce33420b1c1a9004201dc00883d702ea0d1c22940218042058c2d680d701b2202c8ee8c6e96f71a048884b65815e485c09345ad80421a0417f85ad0ab5202e34091111c191b5619283b08da71a0488891dd1c191b1604184628ce71b5406645b3a22e127a2d6c0210926122c343861105fe1a04065868302c6008424585ad1c1a0eb41e08dfa8b5b0084249848b0d0e18440b18021091e1b142d68e0b237e37d22d6c6d30d8a058c01084931c2a16cc156843108e6032c062853700ee1a0434183d70ba62e145ad8b6516fe16b42e485cb16f608c45c1864303ce45fc12c927510161ccc3fc880d0fd21e0c3f5876f093e19cc27c841e96cb1a0c21885c516b51b4e239807702c600842498e150b660ab40b580af0de21fe43c184310d021b4a362c163004216cc24780cb05fe1a0434186c516ca382c1d683c11be92d9601084930c5618cc2de81631c2a032c17f86810d06174c5bf85b127011b160b18021092638542d982ad091e11cc065807705fe1a04341816b015e1bd43f4876f0e424e340f785b1255208ac9c38e0a8b670084249848b0d0e18440b18021091e032c05f82ff0b66119c362869d23ba3712362c16323ba337a2d9c6810d06372c705826505c20eb20b1c02102c6034406c8c7300fa035c6378b65068e033c17f86c518ea117c2d94c7580c20adc06646c58042123c3624c738d02444467545b38d0218148888e271c76174c2d94c6f8d0244446f04b658d024444591cceb0d3a37324d6cdd50d3a33d2362c16301b2034406b80a500421a2431186810d0618d424591bd1c4e378467583d70d3a37341a385d303e21fec3b686c5083e2d6c2a885cb0ade2e0c71a84e109ea35145b2813509a91b163418065135907c6388873103e116ce319862b0d061be46d8416380421a0417f91e500420bfc340816308e6156a1dac681164505b60d4807702d9058e01082ff0d02058c2ad41f3886610c4714856d1c4d058e0b182ab00ee06a405786f30ff61c4439885b303e20ed403085e50dea1fa43b783470042032c2458e2708624adc129826b0d8a10c405c80cb00c201dc0d480af0dee1f543ac86f50fd21dbc37887f90dba488499d926283e30d1c15581a900ee1a0434185250ba6096445f8257170a003c0f581f303e209ac34f816f030a02343ee8c6f18e61f26029809c876b16cc2f28163055601dc0d480af0dea1fa439086f30ff61cc41a386330c561a0c2de87c91b5a0ed493d81ef12aa08ac11e83751bba37d41e68b488f93179431586330b7a0d1c15580770d0614942e9825916fe07bc0f981f10b5a31d43ee45b380421a042d987c91c62124c591c2c523651f2601082ff0d02495499e45b39646058c1558077035202bc37a87e90e421bcc3fd8731068e008429b86810d064d9c6d68ddd03de08f412c924d0b02175c2d987c91002203c35289b09647))) (q (ReplayFast.packedGroup 6 0x1fa43b78707256e228c700845b2655228e6f484e91a651b2e6e98dcb1a5e0f5c90c84e90e1a1dd420f45ad8922124c09d80b90196031405f843101f6008403b85ad267202bc37886f302c61fe43fd85a50f061c4499a849f0d9638b47098467068e33c40b9876b830a025a365c6f50fd21dbc21880210d02157c5cf8e111c160f5c232841f0d96381a2d6c491092604ec97a843101f6008403b86811b8a374c6df8dcb054a02bc37885ad0ff213743c18dd108ca127c6e486cb8a7a110c5ef413b892e03ec343813b0c21114e6ec80fd1bd504ee06580fb05fe1a043418493027602ac0d592511b7237a41d683b1047a0ecc17c82d90d96374a16cc0cb017e1a0c134826503ce09ac8fa413b8926032c07d807705fe1a04341845307620be409d8db91bd208f415180af23ee28ea09dc0fb0276091c16c92310552367a16cc13b05fe1a04065868308a60ec417c83ad0766124421880fb00ee02bc37a87e90ede1c8416c845b19ba36b222dc077015e1bd43f4876f0de61fec3bd86f10ff21e0c218802107ae4aa422d85a51462093424f855d16e50b660658ddd07ae107c6eb84e9236a34ca09dc68301960bfc3408453075a0ecc24880bf086203ec03b88a304d209940f381f704d628ec09d82a31ae600f411f806b0dc21fa43a182d88277032c07d80771b3e37746bd83d7007a08ec03586dd0ff21dac35e841f002a13a426e80f51a66379409d8d089477032c05f868305fe1a041d683b3114609941358491015e1bd43f4876f0e4228ec51891ab0b4a08f49548dac94770bfc34080cb0d060ec417c80bf1b3e35ec11d9240914736fc6cd82a3047a4c7a229c493019602fc21880fb004201dc34184531b7237a4709823d1146374c350c3471351114e24880cb017e10c407d80770d061a84229826903ee1b4c6d38dd91b060a8c11e803d07051b4e2f28431092e03ec01080770d02265c57d80af07ae1bc437981630b5a1fe43fd84e709ba1e0c3bd845b0b02127c2ec853d0f8e2f7c40685cb0fd6439c62746a1892202e405f843101f601dc99c80af0de21fe43c1849f173e369c7058dd908ce119411e91a919be47347034453817203ec03b8dbf1b8a366c152823d015e1bc43fc86dd0e7e01ac1698039007609ac66a8a3b1a0d03ee17f845301f611dc23982b708fa0dfc9c2860725c90dfe9448e2681f70dfc07d81a923ba1b4c92840fd8d021a0c1a386a316f103ee8ee837f08a60adc97a802100ee0bfc07d86051a7a02bc37987fb0ef603f4671807708a64bd415b837f01f6181469e80af00c2008417f86810d0630741a38b7911721a8c06680ef1c7503ee1bf845325ea01dc07d85d51a7a02bc3508e0d0916384a350c6f30ff61dec1bf85d508a64bd4010807724be117c245848f237a4c0c71345d58926123471c40fb86fe114c15b92f5004201dc17f8b7f1a7a02bc37987fb0ef603ec07ecdc51c1a38549c293031c1503ee03b80af0de61fec388853701720dfc22982b700c200843408683183a0d1c5bb8b79263a05d435186a11c4603f407d8c811c7611748fc85d50fb9307637b87d50f460dfc22982b725ea008417f86810d06387c6e68c770d46152c9c28b79189a139c2718dcb068a16a25bfc0770d021a0c248848d1c4e383463e8b7f1b990dfe17f8681183a0dfc8ee84598ab649421bfd1dd183a114c97a802100ee0dfc22c8d3d015e1bcc3fd877b19c6371470a93032512382a671c6f30ff61dec22992f505fe1a04290c55b08bf008403b8e451ba614849818e2c88b3114c15b92f5248e384c01086831ba611641a3845f1c590dfe60e8453056e4bd4030802100ee0dfc69e80af0de61fec3bd93071b8a38549818e0b0106338a983cc1d08a60adc97a80610042057417f86810d0603ac06688b912361a8c983437f983a114c15b806105fe0dfc07580cd00fa020c9af8cde86ff114c15b8c1d0d0217fc2d28061004201dc17f868301d6033404188b91236058c1bf80ae88bf22e422f4c1da3ba3072981c3d725ad4ade20f801107ae04b46a04b738d021a0c5bc8b730a7a2da26fdc4e9024d307622982ff183a06a40d392b71a71307622992f50c0a34f40108077015e307437987fb0ef64c0c7098e15091e382c1eb8dfaa607114c97a86051a7a01dc05786f70faa1d6437a87e90ede1bcc3fd87310e22307405c82b700c2008492f834702ea0044007926304a616941359336a4bf4bd46e986f10ff21e0c92f4c1d88621814229802100ee0bfc05786f50fd21dbc9818e15183a4ade95b8dee983b1a0469c84e91832108c2f38c1ca60701dc24b8537092a02e405f8453056e018401086810d064c0c1a38b79263a1a8c9c48e22a607114c15b9320a56f018418e92d1005e04ca5bfc34705562ddc5bc80af0baa1a8437987fb0e222dfc0ba5251835206ac7094b9f80421a0434185ad068e14f45bc41638dea1fa43b786f30ff61c44954926302c6382a229d1dd08a52446154843a88a7114c488860f1c19244617f8681122211cc2ad8b9ea21f11cc94492e4973f181424184851c8924464888453248e0084319862b0d021a0c05f80cb0916124c24791bd1b62389c2de85b1188e2dd462485d306e6443c5cf8e4185c20992488c45300420bfc340868324a218144888db91b6236f435180ef16f2246448d80cd068e4c0a488c1a900ee) (q (ReplayFast.packedGroup 6 0x2ce2271cdd50b62366a1a1c6811baa366c69786a306022ce2181c43101b211cc065802102fe31c46b782b311724bd490e8d57126a1744247813b1ada02bc35186f10dea1bdc3fc87e90faa1e0c3b787a322f60c0c2a5834309ce138c3ee48b9804235bc159843101b211cc0bf8d550b6222e449a848f116d22e601092f10d3a354c665823b249522de0108d6f1aaa16c431586330b7a0acc06c849708e61a0409d84951ada1a8c49680af0dea1fa43b792d48ef70abc6cd46d380fe060c01180eb01991b3e01082ff01a2036467591fb1acd05ce01084930276124423980bf05fe1a0c0b98d631c5a36b48d681831a8203c418092e68ce7478c36e437f80420bfc3418d5f1b8a01fc1bf445380420bfc3418d631b960dfe921818282e7008422a817e827706b40d88d4b235a35b207dc07b0d9e4aa2010c2ff004203ec06780d701b204ec0b98cd91bc201f436982c7091a473c3394173a3ba04ee07d80d901ae008409d837f02e631bc2298de88bab369c70a86330c5616f42d88c4688b304fc19a437f804203ec06b80d9027605cc66c8c6f1b7e01f496e845882e7008407d80d701a2036409d860f0d0637847068e3b16460d1c07e8b771c72174c713848f06fd04ee09d848d0c0e03ec06b82ff01b205cc6ec83470ba91b568f6876c8bab03ec06b80d918de00843418dd7027e228c5b4413b81f6036406880d7019e008417f86831bc238346758b2305760d1c03e88b7019a124c2ea89a901f60084344868300ca2d545b985190af103ee07d910f0c0604ea2d7c55b1c2516b61378a18827703ec09d847d0906389c9968e3888b72e8c57c424fa68631fa0b9cde11b7e0b0499840fb81f60084127817308b608642e085ad0c6618ac34089e713c6179c2de89e085b308f416c445b82e6093c09d82ff0d021a0c16383b108b60a842d7860305f201dc6d88325076a35142ea80f7034e4b9a2d7c24f08b60a8417f868102e61486341845f858e0ec417c83ad07664db222dc173058e093c09d860305fe1a0434183b105f20eb41d98dcd01024b748cf82691b6209ac0f3823d054647d20b9ca3b145e04ec2d78077049e03ec22d92f5232202bc37987fb0ef600840b98e0d1c2a4c0c9c58e0a82e728ec517813b0b5e01dc12780fb08b64bd48c880af0de61fec3bd87310e22008417f86810d060d1c45c817502e6004400780f5030a094c135826f04da4dd422f86d501fa148236acd2119ea366402b86d488bf1a0c010834711721a045bc80770172122c244845f25b21a8c04a8d2100ae366251dc45b25ea370c22d92f5027637346e28a2f0b5e01dc12780fb232202bc37b87d50f461bcc3fd8711004205743409111027e361a517c13b0b5e01dc12780fb08b64bd48c880af0de61fec39887110d020b1451d8afb145e383257dc13b004201dc3418347117205d40b9800f01ea0614129826b04de09b43018d1b19d6363c1da80570172025251dc2c525ea1a046e68a2f891a46ca365d2a11b79116e09d85af00ee116c58280af0dea1fa439086f30ff61cc438886f10ff21b7412780fb26ea1b2c51783471b4e385411e85b1249928be31586330b7a03ec01080770d021a0c5bb8b79117205d40b98b75001e03d40c285e704a634849b8826b04de016467a86d581c60252365c45b160a04ec2d7824f00ee1a0c3658da71b8a385411e80810b6225540f3826704d646a2365c02101f604ec22d93750c5618cc2de85af00ee2c1405786f70faa1e8c12786810d9636f46cd86d5248e36d46dc46d58196493a365c0210276116c31586330b7a16bc03b8b05015e1bd43f487210de21fe439f824f0d0608f4365808123520b5c1358ba304ce0be40f382248d971a043418dd5255616c45ba837d189116be0d4880b24a1116e22d8603049e04ec01086831b6216bc706445b8c06093c09d86831b62373470682af01020b0413482650352079c135845a849f04ec07d80211bc2093c36586d38b82367c6f5868b0c6618ac34386830b6216f46238b7513c208ec36982470ba609346ee8a2f24460a62369cdbf057e35ea127c0fb1bb206a403b86cb1bd60acc05786f30ff61dec09d8de100420bfc34086d325ea36fc12784530866117c8e98de48da7378422c848b248d1b2e07d813b0c06378209dc47702751a861a3830115cd16be11e86a08b5b08f4922445b80ee02bc37a87e90e42008411e91ab044a0be45d1413b892e03ec343813b0c21116631586330b7a1a046ec8d9f1bd637a40b1c6a30b62312209dc13b0862008434085e502c60dbc16385ff0b8a16fc2e18bdf17b22f7432190fa82c704ec1da82ff0d02116421880fb00ee058c99c80af0de21bcc3fc87fb0dba1c44127845b068e369c11e806e88b7008403b91be849f01dc07d9339015e1bcc3fd87110de21fe436e824700424bdc8df416381f6093c0b189970546369a0b1c24f027610c403b8681015e116c9a182c1267e058a22dc077015e1bd43f487210de61fec38886f10ff21cfc36e80211b36371411e806b000600140ba822506e20b5a127c0fb1bb236fc9a185af0da637a209dc49701f61a1c308813b01960bfc34086830926093c92886d52449093e248849302764bd4065843101f6008417f86810d0616b41d683b107660be418b83250d96116c15088a31832093c5b4445b886203ec03b80af0dea) (ReplayFast.packedGroup 6 0x1bc43fc86dd004205fc341807f05fe060c080848b1646152c23385d30ba10dfe49a868300fe0bfc0c180f1235a4b94010817f06fe01ec05786f50fd21c1c36586d30ba64ccc09346d39bf6374a365c6cb1a9d0dfe6e58d411c5a01e42748b64868737746df85d31bd50c160b9830300422c14182834302762be42738b2286870c0c0b98b05060a1a0c03f82ff030603c401791ad14621a041bf855b02e62c14181830500fe46b4518868305fe060c01780f106fe4b9448080af0dea1fa43838a2f02e60c0c5828305235a2404341807f05fe060c07886370c560cd451892e506861b4c947826b1145240631586330b7a01ec7188d411c5a49ec2748900914708f48d446d39bba4c5c69988a300f64a6a1a1c30500fe46b4518868305fe060c01780f106fe4b944f08343125a377403c81ef24f64d721bfc683019609a451d43058c5618cc2de92e500421a043438d6f126a358c6aa8305245204ea182c5b100f600846ac823d01ae1a041828d6d0d4627ca0b9c173076a05cc1bf91ad15f20c0c51886370c56265c19a86d3058227846ee8dad1a8208f46ca4af980420bfc340855b027528c617f91fb19b127861eb847d00f6265c341807f05fe060c07891ad015e1bc437986f50ff21fec3f486dd0d821c1c390873f13c228be6969295024d2786341807f05fe060c08080f1235a07bc00a803b1a1233e411e830108751cfe341807f05fe060c0808dbf1a0e49fc6cd46d38d0601fc17f8183004600bc8d686810bfe033413485a5019e180c2ad8997004204ec3698ddd1b5a3504716823d09d20c044ce46d380f611f407d8dcd1b624da46f0437f82e600846b183b5060600846ac82ff0d02156c0108d55047a0dfc1608d5703de11f403d82a501ae05fc3408683027602bc37886f50ff21fa439f872105a60b5c112824d06ea11545bc437f804205fc34085ff0b8a180c6b3843108aa26f20b9c3030d06032c05f82ff06fe060c01780c502e61b3e2dc82308d934ce48c88dbe8a971b3c6838dcd00764d520b9c683019602fc17f830306fe060c0178269020203c48d68021092604ec24686cf08e6265c3648079015e1bc43fc86dd0a9605cc6ee8dad24fe345a2a5c6cf1b62346c93f8de082e70f5c2398303132e0084249813b091a1b3c34180cb017e0bfc1bf8183005e09a48d680f102021b2403c80af0dea1fa43b786370c560cd48ec817f086227840b9841f0b4a2e8c22d8467114628c412691fb03b62dcc678437f8042124c09d848d0d9e11cc6ac8d631ace35b4152807b08620f5c05786f10dea1fe43f487830ede127c20f855f09d235ac69281471ab90c0e010817f05fe1a0c30283031abe4af470a807f030648f4018837f00f20ab42e98e0b08c611cc244848f0d9e38347098431035e29021bfc30306fe0ad46e243038c0a0bfc181854b25ea0adc3699289126924b6010813b0d0601fc17f818301e246b46ea8e45145e01e424187090faa1bdc5bf80ae8a970c0c17f86810ab618ac30286330b7a2c14181802105fe1a0409d854b0106118c01883d107ba46646b08d6f1ada441421684850d461084496876f0fd21bd405780d10d9e488c665454b8c56181431985bd160a0c0c010817f05fe18dc34092e50a962be48d686d3066a0ad41a18079173e174c93d8e2d1a821a8c57d4b9f8d0601fc17f818301e246b4010813b1a9e4ccc6de830125362dfe06885d095f318ac31985bd00420bfc3408d671ade35546b6893501de1a8c2d88081056a24ac066454b8c0a4b94010813b160a0c0c0bf82ff0c6e18ac34180d915f201fc8d681830da60cd407882b50686152c03c80af0dea1fa43b787071a0628bc274921e95f3036497280211ade35546b185b101f51b4e34186d2926b008499343038c0a00841818b2302762be497a92370196031430292f5126a46b434180bf05fe060c01780f1164611cc96882f916d24e143678e391a8a37342748b7580f24a6a5b4c60f092924d6010817f05fe359c6b7938512692be61818af91647032c05f802102fe0bfc341848b237a123c6b38e270306174c01782691b992be631586050c6616f418180cb00420bfc3408af9270a38ec6b38db11c7216c48d686a31a8a2bee2748c2e95f3008409d8605160a032c05f817f05fe18dc315868315f246b40c18335005e03c41348a3b01a20d0c2e885d323f6339a1a1c62b0c6616f46e984e306852be623980cb017e00840bf86831ade35546b1893500f64bc434e82691aa6332c0f380d1199d28ee239802102fe1b2403c80af0dea1fa43838a2f0ba636b43d18d40945f353c3d18dbc8d9311cc06580bf08a6366c697807b060202bc90b92a48607032c06280bf0c0a00840bf82ff0d060c0c8d68183005e0404134923709ce08c42d286c9091e22e44f0c43101b211cc06580bf01f6114c68b807900762902364c6050d920c0a273c683019602fc17f8183005e09a407891ad004205fc31b862b066a1b2424784e7117306b46a78d410d97174c69744e7a46e0364239802102fe139c2718079015e1bd43f487070d9616c46a787a386020492273c62b0c6616f406c8473019602fc34080fb1c6236b42298d4103de01e427346c98d0602fc17f81830062125c23084948ba347ec67a454b804204ec31586330b7a48dc3408e451ba636e46a580790b6207bc273c3010d92))))) (q (q (q (ReplayFast.packedGroup 6 0x3540b686bf896a44222e8c69d0c5618cc2de824708a61a842e885a9860216a2350c2470a4216c42e8ccd108ce36c2290cb2508aa2cd2229ce3b08ce26b20b1c68305fe020415a8269004a1a74302816301ce2da40664163804232b4229869f02c5118e315868305fe020415a8269005e009434e86370ba21a7c23185208d3f03bc2f4c48b01991746302868305fe020415a826909c6058e31586330b7a00843408c99197a15540b18cb88b8313a406a929a8b5f4d6c71c45a99a8a119c66345218042139e2298cac89c700bc01286370c56118e0a1832d0265114e0108cb108ce32121eac7a50e1604b217fc02105fe0d1665281531bdd0bfe31586050c6616f41a283430c6e0bfc19a8683068e0f546d68d411c6249ec1808aea87ab0d1430283430c6e18ac17f8335068e1a0c22983d515cd114e31586330b7a1a0c2298dbd0ba62c046d283cd1695114e34183011a9e1b2c35f43d58d06114a182c3470c6e18ac19a83d50a460c1472243458c0a0d0c31b862b05fe0cd46e28dcb1b3634bc180834488bf1a8c59543459baa31dc319862b0d021a0c2de84e315d62c9459c8b35068a149434f85a887ab116c0f083d488a7115457643d58d062b9c5b98db90602352a1bfc6370c560cd401086831932323465285550d410bfe17f8605068604f41814343a64633f2182c5d311850c0e01086330c561a0c64c8ca5195a32f41a385d30df10bfe010926e85b33754319862b0b7a138c3ad421984320aac1548da684331dec6e2417f88aa116a0b9c5231c0100860b991dd02fe0084273817282ff05cc01082ff25ea05fc36491fb23d608641ea92c92501086601081730d92170417f817f00fe0b0c03091d90d061a041d683b103b203342498325060a34cc0d78de882ff05cc01082ff0d021a0c16183b1064a4bd41829227076a24d2010c17305fe1a0c1a18083004246b40c1803108c6032c93e40218686020c1818305014202ac0b9802105fe1a043418d551ab205fc6ab82bf075a0ec413483b305f200cc16c846282ff0c0c0108d591aaa08f41a18305015a0284055817302fe18cc315837f043216f488289ab12ee49348f586cd244610c46b3437f860a0284055817305fe1a04290434382e60bfc341837f00fe060c017923f0d060dfc03f82ff0306006c017830302e600840bf85d1068647ec8f583d504224a021bfc303060a0284055817300420bfc34086831aaa356411e837f0102467c15f826904d60eb41d881e712e50dfe0108305014202ac0b982ff0d021a0c49a845f1aad0c160b9837f08a60c1436484e7a4021702229c45302e50c161bf808305fe1a0c18281830062118c06584e6860b0dfc1818173004218cc3158d551ab208f41518305043216f424285b1228e21448db437f82e60dfc229c5af23ba28c21bfc17306fe0bfc340868305860eb497a8453246a05cc0108d5705424b82229c17306fe0bfc340868305860eb403085e900fe47640c180f103b2033423986d3015e01e403d84528da705cc17f86810d060b0c1d882f90dea1fa4383812502e60bfc340868305860ec418b802125751b268ee81728bd305cc1bf82ff0d021a0c16183b1062e00846ae437f82e618dc315837f0b5e46b4518874f262a0f0419845af81ae05cc01092e086ff05cc1bf829f0b5e46b493e45af8d0605cc17f8681053e0eb40108d5505462ed46ac437f8b5e05cc1bf848504310dfe1bf85d182e646b4163927c8b5f0dfc0b984e7057e16bc03c807b1b9516be010817f060605cc1bf84e7057e0b1c1a18219015e1bc43fc86dd0e7e174c9b08dac89cf46b493e817286ff0c0c0108d591ac635541bf847f08ea35b45bd8d6686ff08f40108d6300f605cc17f86810d0602bc8db86f5126a355c3f482c70e4249dc1d8430382e6008417f86370c561a0434182b9075a0ec41e092b9066105ce01082ff0d0605cc6af807f030600c418184611c150c0e0108173257a357c341807f05fe060c0788023005e0c0c518817f00f60dfc6d392f51b8a1b242e98e15058a11f427381af1c260ed624983b489cf02bc37a87e90e0e47c4092437f804205cc95e8d5f05fe0dfc0d78e13101647ec714437f860605cc6ec80211abe1a0c03f82ff030604046888a3124fe1b743fc86f1054601ec34080af08e611fc2d741738606008417f868102e60dfc97a86c92402139c04182ff0d0617a42e88c730305174601082ff0d023564692921d1ade035c24280af0dea1fa43b785d10d8a0f441ee8d61085a107c274855b1ad917a601091ad1ab248746b780d7090a02bc37887f90dba174436283dd1ac200fc21680688ba31a1c2f4437f82e6008417f868106fe139e8f2813a86ff0c0c0b98997060a020c17f86370c561a04341837f235a060c19a803108c6139c244848f1a8a36c471d8e3906021a8c2748b2086ff265c18280211ade35646aa9105090a035c11e837f0d8a0f746b0842d222e1b342a5c00b044d0dfe0108489091e22dc6b3430580420bfc24893430d8a00c41ee91991ac235646aa921d007e10b406b823d00d61b743fc86f1015e11dc3018d6683e709ac169417382e60c0c010817f060a4bd449a91ad146222e449a868300fe0bfc0c18101246e4b94340837f0a96372c68b8079007602bc37887f90dba01a421881f31646155a2a5c2ff0d02156c91b807b015e) (q (ReplayFast.packedGroup 6 0x38c46a08e2719ce01e40d6812508f60354917413b8d0601fc0c180f1004605744be91ad0576181c0668473092604ec0bf8dcb1a82389c6738e2d00f217020f8c1f11a6d0c0e0108ca285ff0f340a9845b0042115465641f1860236920b1c5cb067d03f61a180fd1bde0c0c07ec45f02c618dc31580fd03e2054c09e832f070a0bfc7024385858a018431b862b065e16e411a41f181fa07c42d740fd88be0d1c0f8816325ea008434586870d06327c07e8385076a26a45a282cb14320a5424ec1f509390ed601083b50aa90e160b1849d003a0e1207ec0210d021a1c65e922901f90e1697a838501be01f40108c9f00c21a2c3438683058a12740fa8c95052a09b404a8a19039244bc2aa449d858a118e03086ce870b008464f8cad0d161a1c3418299190a09bc2e88a1a83e3058c97a86370c56181469e845f03e204f40a9832f1c0a0e1417fc2ff1be90e160b1860525ea34f422f81f10d16138c343838505360124075807d03aa025a1c2c0eb056e018431b862b05ce16b41e6801d08c64b420f8c34703524bd490e80210d021a0c6568cbd01fa174c8888b7703e21fec37987d1070a008465880d5190a1a0c65e85d3117e120407582b700c21a2431186350bda1694118801d00661274232809716b632a40cb85c90886135420344e382a6138a2d6c3cd01d60adc03086370c5604f41979213046916a60da80cc8a4300cc20344e380c218dc31592cf08c704f4197445f82c6008497a8c9b02a6370a22cc1f5042d115e098810a88a702d405c855a870b4b94057437fa53e09620b1c16306873574010815319210c16040910282c7058c27143038042054c6524253858217fa0b9c05d009a01c20b1c17302c61a1c340922904a50bfe341834708c50b6629287dc84a7094c010852084a7094c0b1802105b21b4c65c42d98c6e18ac291834308b2116a07ec0211936155407e8cb884a7058c010868b079e094c0a98cac84a7058c34583cf02e60084129929705fe0b641d9830302a600842aa8cb90d461a044f392fb25390c0e24082d9132e06a403b8153004232e495186a3015e1bdc3ea8759070a0be409f845e85b300840a98c9e84a7058c34583cf0042094c34e8c9884a705cc17f817302c61a0c16c8303068e174c12986f116ed0bfe01091c6849f020434586870d0647a413241d1891618420b9c02103a205cc29041d18d0e1a2c0b182ff01020b04341826504d207dc14e80df03ce00944cb86370c561a0406481b50bfe0cd42d28305242a06e40da80211932155465c929d191a2e8c11380f7060207420b9c6870d16058c17f808105821a0c132826903ee0a7406f8025132e06a403b824f019a123424985a906fe054c0b9834286ff1a0c160808104d207dc132826b0042326490d929d23510c16012801d0042484c64f42ff835218dc315868105fe031c06485ff0b4a0c146d68dcb036a06e419a8d4108a638b2182c68105fe032406385ff016a03040da81b9060a115c90a837e88af02d40608021242a326a182c1630d42115c1bf86cb06090bfe01082ff0a4332b40a98df485ff058c17f86c90b5a1484378c6812222148c369c1531c0116be3458153079d16b6340911102c600841bf8555027e0d0a22bc34702c6265c0d480770d161a1c34182990b5a16bc13780d31432286c29184571b7202bc0f7930a8b5b008434185550b5a3212365c681222216a60108c9f0b5237a2364c68122221a866e98523068600840a98c9a87b71bdc05742ff82c60bfc1ed81531b491a762d48db887b7058c17f83db04a5175623a92928ba3115450c4253932e06a418285d1068e07bc2d48e3908ea039403b8de901b602bc37987fb0e221cc4129826b24c225d40c28d1f01ea05ba2e8c5a91ba50c1634586870d060a6418283470b5e119c6f08e3904de148c50c45af99e216a6291852182a60d0e34586370c560cb41e7845a85ff265c0d48077004232646588c9b193e036c23a834703de02bc37987fb0e221cc4129826b04de09b46428c9500fa014c4ba80df1912025407a818502dd058e34181630176031c17f8d630a420d0c34e8269199600740108c9108d2119c6b091131acd14861648b4e89c700841a244638ba64c3a22fc0210d0232646468cbd0aaa32e4180845e88a70c0407b82af0d021a0c1a381ef15ce2bc4115854507ab0f5439243059b9a119c66a42ff80ee058c30292e505fe382c6d38e15256a0f5c2d881b51a7203dc18285d31b8a2e149788d830086005436087fb0eda492451043058c0a175429181b91c250bfe307862b02c6181431985bd018e02ec31b86810d060bfc6d68e3124f606d419a8d4106022bac59c834706e6372c7208afe85ff058c0dc86370c560bfc19a86050c6616f418282d90d3a114c2d786a10a4616a49a7845a85ff06d40b142d985b2374a0b1c1630c0a35bc6aa8d631abe18dc319862b0b7a16c417f83351a4a0c0429042ff82c6008464881431ab9058e17f824702c62e149788d830086369c30292af1c2a382c03b8b050d06020415a826903ce0f5c2d884631a7203dc0d380150d821fec379876d015e492406a880b1c25118e0108ca505fe020434182b509c609a20b1c605160a1a0c17f8081056a09a4012869d0c6e18cc31592e50b7a118c19a81630a6e1a7c2e88c7b1b5a3504718927b1c4e339c1808b25166a) (ReplayFast.packedGroup 6 0x168a26dc64b09b5135e32584d689a7192c26944d98c961362038c05d00e119fe323867e86bf1a0c1af435b8d060d6a1abc68306ad1df603f90f482fb01fc0be417b80fe05ea0c0c07f030105fe228817e8ef7013488d476f81d248e23b5c06121d91d6e0108cbc8eb3008465c4757804232d23aac02119611d3e0108cac8e7f008465447378042327a398c02119351c960108c988e43008464a471d8042323238cc02119091c5e0108c908de7008465240af815e1bcc38ac13f212d1c462c383e68dc31ccc3f486e10e0d1c3e73081871ca11c2603c8f1b1eaa09bc07a818704ae138c0b746f3815e1bcc09f907c8de702bc37986f7827e418a379c079054a1bcc05786f703de04fc09a87090fd21ccc12c83471f991c263708ebf1ec21c1e06b927e8e070d9c14a46f981be01f43b585c08def02bc37ac13f20691bce09e80ae8dd701e41a382590e6e1e9437785c10006023a2e0c07903520d1c2e0816e8d3b050c81a40af815e1a74369c153212d1a7634e8fc7205a416c7ca8077068e0abc0f786f28d3b1b4c34e86ea8d431a840f78079054a0d1c379c2590e661bc63f487070b5d1bae15290271f7e3e2478d807903520d1c07b826f04ae1cdc3d2871702de061c0a48f548da710ec34ec69d0d9f054c831469d8d3a1a860a98fcc8d3b07bc03c82a5068e096439987e90e0e16bc2eac1531f3516be0d4830124a510ee21d8fbe88b715c4896443ba04e012406e807d0ed63e2407b81a9068e01e40b787130fd21c1c929815305fd02be22d80af2082421c7ea90691d963e9484b843b01ae07bc03b823d054617542d7409780fa037c04b45d58baa065c7b2409980fa09ac04c45d581ee035c0f78077047a0a8c01d927f0dba1fe435e871d24ea005420c82268b5f16bc03e826b04da1f24808443b81ee069c06b81ef00ee0a8c21d82550e661fa4370927f0ba3052c7b2443b81be035c03b807d04d609b44ba90111eca014c93f80950dba06143fc870f02e102be22d843b205a409c74f8fbf1f1201e41a381a901ee17440ba816f030a035c03c82a5010a037c34e87330e621fa43fd86e10e0e1bcc2ea80af209a11cc09384b52256149c2b785710f32412c824880d08721c64034803b0311175606b82a50ba91a7603c807d04b2095c0f5826b24e23fb22eac7330e621fa43fd87070de61a7409345d1868e01e415287150faa1cd412c825703ce07ac13592111fd9150e0d480d7068e01e415292530e061c2438387f90faa1fa436e85430e6a1d5c12b82cb2691150e03c923b0f4a1cdc943825888bf15142a18d7f070d10ee157843b05fe0c047bc8f951cee3e4c03b834703de096439987e90dc2035c0a5845e8b5b01dc0c2819702de03d47a4445fa4fe3d2221dc2af08763a047e38f7901ae08f40d691ba88770abc03b81a908be0d1c0f782590e661cc439b87e90ff61e9438387210de61d5438b843b26920e1c27385ad24a63e522d6c69b035201dc157823d059e1b3a273c1a900ee05d427380f71f29117e0d482af0ba2416a22dc5d508b60bfc22f902d204e3a7c7df8f1b054a01e41a380d7007209bc12b87370f4a1bbc047818702963d5222fc30108be3de222dc5d50b5a175422d807703521a8481690271f123c6c152834704de095c9a887328d4306a403b82af0d423ad482d8f951e4e0d1c0f780f701a200e412c87330e621fa43fd86c30e421bcc00a822b083202ba350c2af035201dc350834703de096439987310fd21fec39086f30eaa10ec9a48387047a0b3c34d86cf9cee02bc2a384730d973b74364c1b90ab51a8615781a90ba33e4c756823d0ba11a762a180ae8a8f0abc2a3854502d9175682090871faa41a47658f37054601dc0f7823d01ae09bc2d7d28304a9116e2d7845b0b5b3efc7408fc71e1a3f0c157823d00ea09bc935445b8b5e01dc0d485ad035201dc157845b20b63e541a381ef01ee05d42e0c4e304b1116e15781a908b60ecc2e085d48c5715bc311c1b90ab117560d480771d5a39dc1a3934901ee4bfc0ba445b855e06a422d85d50b8308f406b91bb0b8117567568e51068e09bc56f8a1306c60d6a22dc2af0352139c2e080f708b63ab42e8c0d72375116e15781a900ee0d1c22d45c1855e01dc7c98f07068e10ec137926904ad139e15781a900ee08f41658ead1cee0d1c07b84e68b5f16bc7df83011ef116be03b81a908be16b681690271f123c6c152834701ee09bc273c17504ae138e958871488bf01dc15783011f2a39dc7c98f07047a035c1a381ef04de4a0c12c445b887605d497e8724876b1a5c1e743858e421fa43ab4345a0fa08f475f4343964e0bfe81a83011f35060e3ae877c82ff477407e413b8ff21c3a07ec1831bea03f409d818302ba18dc31591ad065e25f434583cf02fe37ba0c1c13b01fa00840a98cad194a01ec0d991d9031606148fd91ad00421a0464f8c8d2546321464482a5035a01040c1808f0dd61fec37985d5015e32c423f91111971060e010826b04de4a3c64d413b82760adc03080fd00fe008434181b323f603ac0c1802f003608c4307921309cd0866018840683e301fc0df869e827703f403f86830366060c017813b0d064b1209dc0fd235a18dc3158335004208641a2868300fe06cc0c180f10036008c8ec80eb23f605744be91ad05fe0c0c03881d503e204ec225817f1b96))) (q (ReplayFast.packedGroup 6 0xb1c57880f50076044a578cf491ee2069c3d7847b090e3dac22d8f6e901b035c383806f08663db2370c69d200a1a7406f81ef00f2052c40686e11e9e061413580f50e0e00ec04a86dd0d7a01541e99012901b1b841368f4f01ea1c1c01d880c8dc3035c0f782a1135609543708f4e8fb30b1c359441d883a034c3ec8af11ca12c161e9842095e3034c0a98f2e8fb3107406788a315e21f64029809911462bc406d8ed9014207bc15082550e6648ac75f8b019012398407a813f02ae39dc76d812709be116c76e47d983de3a4413687d9160220247304b0185423a4413682550e6648ac050807901ea011475f86c3027e39dc20d812695e3033c0248af1032e464a578c049019e026457888a295f737d46f9869895f301248c94af183de0a8412a87332456028409e815502a63d847cd90ad01ea230e2708126883b228c46181ef054201e45788e5104de1f6412a8733261248ac3778297026a39dc0d380f7024e107495f42979ca21c3c14b8e6095e3054c0f78f2f04de10ea517c041030e023a14bc041011d0a4e14b86950525230e4518a2f11852b9e02980df051e28860cd80949187037c510826b04da3a44029809503360674655874f01be230a56fc6b1058e0eba517ca2f04d628ee0248a3181be4a12517c8a3144307bc21dc2a10875286e8b185269433014c509c0e32325279e1a083b3074d278604786ed251a019a4d6c0e3250926ae0f5803d135309540b080668087010c0f58997811e4ba412a48a391463c6c13780d3059e3a7c01c9035027e052c0ab8f891eaa412c0d380f7030e023c3f886ed0e0248ac4bec11509e6049a4b9c2f906321f747c449358d0a1d9c1dc492d833624060ce869887c30f841ef863e9173019c8dc87dc9147037c6d68dab059e3a7c451823f1fda22e40cd819d11871a6445bc053116d22e60298096916f0a4494248a3859e3a7c06b869d114620247aa48a39fda014c06f88a3030a464a451c03b01ea2146033880d8dbe0eac089469d81ae0a8413681eb08774a0c12a42cf82a640d2057c0fd015e10ec34e82cf1f8e416c793908703de1bdc7ae82ab068e0be412c8733254e0894391c14902960d1237bc1870e11139e40187ad0ac10b3e07e80af08760b3c7e1869d1e421bdc27346f981da12aa375d20d0e0d1b2e0a58f5a89cf41a41958f9302a63ab411e82f90352054c75680d326810b3e21d82a30d3a03f405782f903de139c1678f0d04de095439992a7044a08f4350cfcd02a63a02167c1ef05461be43998735254e4c94112823d059e04f476542cf847a07bc40582cb059e04f472883450dd6151e0a5870e89cf10ec0f782a30d3a03f405782f90656139c7ea8f0d1ef209bc35082551d021ccc11e92a71221139e0f782a30df21ccc39a9267254e48149928225047a139c3698eca89cf08f403c82a3068e06a44058387059e1a6c97c847302a639dc27385470d951be612c8255068e09bc79b469d887603f4057869d0e463ad417c905b03de421c1558fc7068e096439992a7044a08ec7fe805310123d7407a86f88e471a7421d80fd015e1c8c7e18ead01ae08f415186f720d206a417c91bb1f2520260288807832e025a391c43b0d3a03f405781ef05460be406f88071d9608f4488871f24ce0954135826d0e464042403c1ef05460be44038239047a3a447408053012e065c37c80f51cc1201e06f81ef0546244438f926704b209541a3826b04da3eec391c05325091c2607a85c08deb244439191390fb91a7607e80af02a604f4195c32b0c620cca21dcfbf2082409c8168347055606a421d87090a87052c81a443ba082409c81680fd015e0be421d8e9f1f7e150c37a8f888877410434e843a900b121c997445f8362117a375c2ab0dd503ee23e80fa8b830aac2e0480180f247ba3ffc07b25ad1fee03d930282db0abc0b647f988fe49223f8c07525851fa6341914c8fc3017490947db88ee498a3ecc2a924d9155601085548faf1a0c8a545958c8616520b7c07702dd095603c825482e301dc0b8417580ee05d2047c075011d131632284c489871914261425980f2096233ac6410ce919e6320867889831914260425780f2095a2cbc6430b2d164632185908b27190c2c947d58fe21f823e1c7f10f851ede3f887b68f9f20043ff46c38fd21b0a380c7e90e011ebe3fc922c8d7b1fe435e47798ff21f3a3b4c7f90ef11d9e3b487668ea31da43a8473d8ed21cf2396c7690e591c6e3b4871a8f5b1ebc3d647a18f5e1e823c8c7af0f211e063d787808f9b1f6c3e647c58fb61f123bfc7db0efd1ee63ed87b88f8f20343e347bf901a1efa3aec75d0fb11e1e3ae87868f4b1e943eb47978faa1e5a360c7fb0d811a1640486849007201c34247ff8ffe1a123f3c8050d091f9640186848c3f1f9c30f47e38fca187a363c7e30c3d005636380148d871b0c00a46c18d82005235ec6bd0029202e1a381a905560e023eec0f723f91f4603092d08e971a043a547c9810245523ccc05b2231027603e809c845f018411744618106118211bc061046d08ce030823284630184118423580c208d2134c08104d10986040826084c70204131426581020992133c08104cd1aee34086ba8d731a0435c46b58d021ad21acc68306b11ace34086b28d6f1a0435b44d58c961352099c05f0265025603e8094813701f404d45a38c92) (q (ReplayFast.packedGroup 6 0xa2c19582ff06b62bb216dc2db079a3cbc8998ebe859f01e479b8f4304af0d1c0d4847b06fd026676c91331e79010e04b9027070e025c81382cf01323c6c12b80428a87183434c4387855a181482742579f7e3a7c1c380d1036e0f1407582b900720b9c135808f0dda1ba4915872f04ae0d041d3897320690e1e0c385431ea9066606584aa80870b3c74f902720820aac04c8f1b01a21d4c0218fed00723efc59a86dd00d21ba4047826b11723d542189049084e06a403b8dad1b56025c0758387033220a4065847305ce0f6c992880a905303ac255860d22290e1e04b80eb1f7e409c04c8f1b059e3a7c01c90410ea60aac06880431fda2cd437486dd00d2023c13588b91eaa06a41a38077070e0b9c1e5880b06b64c94414882b07b6073423980cc91732cd437e80f50dee04540f383ed0422016c82147539f7e41040d49027068e0aac1678e9f01323c6c068803900ee36b46d58097030a061c7aa80eb0ea601a421388b91fda0e1c57882e704d60a24142825724ce4be42398499209244542554af1812e0f3481a438781d641040d483470556031c15d904f15e2202c0f2814b029a04d482582ff08720e1c82486a30ae24132578d04103520aac03b932515e20f6a45cc0d103d6096493392f9093222e23a9c0eb030e3d5482081a9068e0aac06880770dba1cbc3a987af04ae09ac578880b05cd2c962b881e490170ecc1e6880b026a0bfa578c4730576413c23d8487209241342b8912a81332bc404b80e11b5a409c7df8dab0132065c0cd819d1eaa2c9482082b9078a0b9c1468698964b03d459285c095e3061404cc2cf1d3e025c9718fed206a409c0f580e100fa3efc03b83cd0c1e412406c8af120820ae409f82e71f1218141358157034e03dc827904b055a02645a5c01723252bc69718fed03d60aac1a382590e664a349718fed007a01a4307904908722bc25a2cb350dba019c00180050b812cd61a382ab02761cbc580800f04b12cae0289192964f0384375c0530dd52c960f381eb259a3fb2580c347035205ba578c15720952b9e1d7897d85de451245cc60f20911c061b585e105350e361c680cc8d3f0ae40e2869e8dd70a1c942409984aa1ccc933922b25f2049c23984df01320332148c3d3083d02660e2904c812f025c04c907c815f03fc0994099812e418c04b80991f99025e057809705221bac816404384e2010a375d05b1f8e3c9c0a98eb50dd6052c7ae46eb855207bc0c3899704d603d401c80d1078601dc6ed8ddd027e055c7ca908f034e1c04375880724ba42341a0847301da22e4255860903ae0db488a46eb88721baa380d28d0e0248ac4be8068932f00e4068899690a3061c07a803901a2214251ec7e70efe11ba21dc1391df51076074912285230a4404b841d1f863c340f7826f01a6054c740823d08751076148809701323c840a98ead047a034c20e88a3827e3e4a20ec03900ce1b7c1d580f70d96061c08942919f7e228c813409782a61d3c148902d1d6a3f1c03b905b1bb6037c09f88091f2a3d740d3803b083a025c11d8ffd00a62b9c3ec91929173112421f908f211213841e98015824e44e400a409780ee069c20e80f7055207bc04b806d0dba480c8f986bd024e106c92640979bb6025c406c19b0fb306743cc4097812e055c02a908f086e42223ccc6090d311076154908d01b21074375c069147a1b7220ec43121190a460a980af083a409c756829110123d6a0cfc19f0d310a46148907100763f0c06b823d00ee0a8c0db83c3027e3e4c0d388b90e0e0be436e87af0dd641dc243845b20e91bae16383af0d62120c83a429181ae3f0c03b82a308ee04fc7c981a70dd50a3e148828f0d311c8e07181a12325107606f841c8d3b00cc201441d8e46054c20e823d01323a0220ec72302a61074740869d029604fc0ab8fbb1e9a3de4406805300761c1c079826b0dbe02541d58af08e47228c7df43458ea2187a166c4bf02290a5e3ec83a68133228c057841d013208f411c81ef0e460a8414b8f2f1ec209bc06981870082265a14bc2a1068a095498486ef052e036c06982cd1ca21dbc789429782a60a5a1a2c26f02a63942166c1531db1026604c80df047207bc1508079068a40140a4813d0ede1e647b08f9b2156428407a81a701b6011c9864099847a07bc166814b01310b3615080a1059a036c12a87332456054c5808ed881330f0c06f81b700fa08f411c81ef054201e40a9813f1d22398473b805301ea069c8c9818503ae02644038341074e0be43ee87052272499c1ed825508e609ac0668b23804a084204cc0df00a60a8403c80cb058e3b7c04c81a724ce4be4243912b1db926a603380391e5d230e0f791f30e5e089412c82f90dc30d041d3441d8dc2107406b88a303de0a84461814b1e5e09bc01c89a891871b8420e88a3164604fc0ab880d04de3bec7838f3f01ea1c1c0d386dd2406230a406c1ef05420954399928d10192c8e0f782a11e5e3d84137870702c20952403c16f09c6096238fc05323251b8620e88a3015e1b8402988070e3e1b8402980df03de0a847b080f50e0e00ec36e86df0e5e0eac12a826b012a2bc60c281128e3f1b8402980df03de0a841e1814b027e055c578871f24ce026604c825495e3037c0db80d703de0a8403c822505f2203436e86df0e5e0eac12a825904d60d0404a83a7030a) (ReplayFast.packedGroup 6 0x4d2c37f822484af0abc0d48d95114505863079070826f02643678eac8133010c04b81ef0552026409b82b904ae0a247e683c11e1a00e407582e70c1e09ac205825502c201a2144c25705720a2411d8fbb1f9a0f0496d428984ae3f3415c82a907824b6c7dd934b05121b740d288c285130ae4154807926961b743d788c3059e07147ef42578572008415481ef04ae06940d581a7087608ec20b830d1be640148578f2f01d60f14173826b050a0a244cb8699030a15ac0f2430d8782095c0d3843b0476105c15c80eb05ce09ac09f81ef05523c1c1868997030e3d2220bc5ad082d10ee2e0843b04ae069415c82a9078a160a2e0c43b04ae170420b460d964e405a2e0c1a505720aa49a586dd078a230a21dc257034e069415c82a90782230c36e934b00ce00e401d85ad08763c1a2d6c3c105724b6c209c13f1f01095e15481ef04ae104c11d85ad01d60ae403c85c1257e4c2412a826b0ba30f1417345c18c1e1814855847b216116b607583c10572008403c82e704d609543999267251a4be423985ad0072265c0348499030e109c0a58f4f1a2a3dac14288288b5b183c3028f3d08f63d0a209c25708260ae415483c5036e160e46186dd1351104e0f782a908260954135825906820ae41e085c105ce02d446183a70dba0be403386f500723c1a20cc05f0382033212bc2b905520f140db84190dba230c11d825688330f1415c934b04ad105e593900484af038415481ef00f24b6c173826b0c1e181412a90170c1a406a09bc1371faa095c0d68f79027e3f3212bc099026e025c021841704ad102e2188fda84af3f547e68f0d00720aa403c814b04ae01a436e87af0c1e18147ed847b1fc1095e7e68f0d00723d3412b82a903de01e418080f3024a1c1489c86c108160f6a20bcfd501c2105c20c85830dba4d2c0338fbb00764b8c0cb8f4c8b070aa40f791f30e5e24441bd82588967183c7ed43c7878e1a6220bcfcd01c2105c20cc23b0dd63eea20bcfd50552365412bc13f1ef104de04b80eb026e06a438a825687d710e40b3c06902bf1b9c3c3849e826f0264021813704760aa40f7809702be059c84b8f3707d61742207c60b0d310fae01c807901ea181430790cb218e11ec95f925d0f4a4a3436185ed081e01a20b3c043055207bc1a382590e6648ac2d78097013204dc11d815f02ce04d4186c14b1f35059e0b3813f0dd23cba0b3cf070dee3d220afc6ed055207bc03c834704b21ccc39a92672456481497c85af02be017c239807d004206d406682bb02ce06140ce819b160203d40cb8d151ee211ec3cc8f6a82cf4b8c09f900482bf0d1c7c085ad25c504de04c8043055207bc03c8097082e048420c81a9026e3cdc01c80670dba1b7c39783ab04b209540af816704e204d435e90111eca0f4408a84bd07d642fc02d85a1080d04de0d48e09055207bc03c813712ea3d9407a803b00ce1b7436f91f30e5e1af41d58911249a09642c1865f0692057c08a84b30c3e1b641864419812e010c04c8417055207bc03c8419082609641a38f370072019c36e91f30f5e493437781351ec9104e15480790825106604b804301321d4c1548137055207bc03c89751eca03d401d80670dba47cc3d786bd083249323a9c2a903de01e41a3825908271ccc933928d254e4be4037841324991bbe07a84190d791ba637b8f60882f0aa40f784171f4a0d1c5a28259030a1ccc946934b00ce3e0401c86e88ddb1bac80844178552095c8dd8301212e03dc20b90110dd63cdc42885d0882f0aa40f78079007a4d2c36e92030f5e1af420b81268dd34b8c783413784d60a1c4d590108133010c04b8099026e1a82167c48708f23f843038fda826f03ac09b82cf0da739dc09f8ebe8c1b499c23d92f8859f3afc16785478a8e117a167c3c1034e0ae415481ef00f2117c0c2860d059e4be2306c1b700fa0ae42398b4b019904de09b8153078a0ae415481ef02920b9c135825526121bbc5178f608bab061c0a48f608b83070415c83c106320e9a09bc13d026d16a61d683af06ca25f209bc137030a175422fc1b7078a0ae415481ef034e03dc4038341074e0be422f87dc826f06dc15c81531f360aa40f781a7026e3cba22fc705059f0b9c933826b04a904de02e807900fa44cc066826b08e64ab204cc09701d61a84021809903de0dfc09b8ecb0dee4c4c167438785760b9a09bc6d303de1bdc989813686ff021415481ef030e0d0c765870f068e0964399922b0b5e04d473b43438da60aa40f7834704b21ccc91585af026f04f40a48f488133026402181ef026e3b2c2e0931301ea0b3e73b81351cc104de04c804303de0b3c79b85c1262603d478381371df50b3e04c804302a60b3c0cb82ffa12e07bc2e080f51ec1026604c818500860aa40f78079059e3b2c7288347035201f412c873324ce48ac97c85af08e639dc16dc05f0b510b3e02182a903de0b3c79b834704b21ccc91585af027a3c1a167c2a903de44cc13582550e6648ac09e8153212e16bc7cd42578352069c7d24099830a010c04b82bb018e0aa40f7807905b6079404c857104ae3b2c76f8edd068e06a4243837e84af025c15d80c703ca15c41548079027a054c1958af91e6e3d0c7a08f07068e0bfc1a1848708be05b204cc097057601e404c82cf15f23b2c12b8ede8133025c8638ed91e7a02641a3813d02a6)))) (q (q (ReplayFast.packedGroup 6 0xac03f8867045e20fc66e8d1b10ba33f405e80bb0106020403f81651f823f347bb8fbd04460c044358fc9076217d47e985d310d9337643382eb0c8201fc299882302ca3ddc7de86850602337268dc82306d2346a412c33d113a209443d885d1a4b1954690c641234d33e603e8019010200ac10b829a90f70d9c03e808105c233e2412c82510f5347e03e807f0a66346e08d81a29a2f1204969482599fa07541e180bd005608bc41288791a2e01f4040808d1e2e3c141808f1e9a2f093444b4d118afe164a684c4550a4d341e22a85da9a070064015821099fb02ec01481328933126414d4cf98bc20a6267ac7e70f7216421dac13f076933c63e685d899d7246c1be88aa99cf006401582168ddb1bb42ec4ce38a76442266fd2eb0e9133763a8834c99b31fd48794cd58a7614a24b9c9730981334615e81fd0461272e15b8cb89373272c1f789b8999f179c8ce4ccb849a1ff4948834a998f080c102863e997b01e415092be997307d41184cb5935a0dac8c94cb183d21af2656c0eb079a0b9a655c48107ae16c42124ca98b62108a652c0f716c9328e03d847f0f5d327e0de835502f5326e32b86a6993303ac64ac1b70199324607581b90199323685284352165322615a826284c30ad413d81f704c125be4b787ea990b43fc33a4c818afe165263fc46708ca3be263ec64118f744748794619a58e14a2188c0ed01be3bf2184c3090c320c4263bc1a701ee05ba639c2b9074d31c63d68802859b011c16645ef8ba617ba637c081057e0332624c0f301ee3baa60ec5e12509306636086de976b069c0b79311024d2e8e02d85a1042d2e7e02d8034970b162c5bfc66d0c7d2dee15081eb04da09525bcc1bb020604ca5bbc1bd06aa0afc1d34b738bb22da61b7824706ad2d6e30a86a4851b0a345a7c0e125092d2e1c482ef06ad2d161119030966b15f42c947bf8f7e1eca592c57d23612bee3d6881495e314bc34c4aed8f6e1f2a517c5df0d3126ae323840986d6178434c43ff87fe007c20449a980b610224bec6330d3125d602a83dd080125ce3c8880291874b0432087e491730fb43c684c091471f9c429c7cd0bb521463ce92c10ce920ae277857890531e2c29e880b8f521582403c53b0a551e8e3c887f521cd1d4e32790e68e6b0afc1d6471585ba38d2387c3630d311c262fe80cc8dff4b7c1dc46f78a2215e237ac4ef0de3046c26a46ef89ea19da376c7cd0fcd1bae17086108dd3190c3fe46d380f601e435046cfa38a1b2e8c0879c8d4315fc2ed461f896214b22a5c77324ae09442a5925c8c1b01ec24087ae8bd301f406f80cc8bab006c10845d18b6a1f1436345c180aa464a2d7c057042d16b60768b248b071084339806a8a8f06e407685e8896713a43fc913b02591266324821688bf00fc21684210ce601a221dc42d0866422a20bc5b11e85102e03f854d019a008c0be43cb81ce0d0e0279118865306b43d14323809a113403842ff8dba01aa12bc0552509058634d855a826f08ec488409985161a6204bc5330d31023e03c82ab23c1010e04b808f0086026475680d902c1028e18091cb0b5d026602186ce80db06748c94043811e025c04c80d90966023c04c80d101b2025c021860f1e79010e404808f013203640218097026e01b411d860f0c1901b606c80a10146033c12b8f6121560ae40db80a3078a230c36e803b00da109c07a86fd004207bc05080cf05fe061422f8807022a3e6c1a08df3097a0e9c216832906460f2c85042ff836e0f1406781e50aea026c146828b15f5095e1e282b9036e230c37e86dd00fa04fc96d8257007601b417f840b030a0d0a205c2b9036e109c01d80f5078a00840f7845f100e045469f8341097a10b41d38fab06360c4c1e5c05506ff0f842004343857206dc1e281e50946214c06642ff82ae10cc86e42579e9e00f4036843302ae3db209bc08f0132010c09b809682730f2c34c41378146036430781ef218e0d1c12c8733245616bc7d9813f21550266350808f019e010c04b8099026e095c0a48ebf0272151c73b4257826e095c0a58ebe84af033c0cb8af8826f033c09b82570e1e117c369425782a604f40678f2f0baa117c7cd41378142028c06781371cc23afc655874f036e0f1407a82b903de04fc73b845f030a07940ab8edb05ce09ac146828b04aa1a64399856b24563b7426f8126826f033c0a98af9030a117c09e8f9a813302640868043011e028c1a182571d7d0266021808f0146026417f804303de023c051809902a63b2c3848e60813306141bf8257013204f475f409983de026409b4257827e054c09bc1ef1d9639dc1a385af22de096204ccf2f226609ac12a8733212e1bc47cd408f8086025c04c813704ae023c831430d8bf61aca167c2b901d61742047c6cb11460c3411d8ff507820ae496d8f210c1e41c47e1818708d641ac2d080f5059e01dc0d387dd043e023c1358212861b1b2c7e1803b00ce1b7490180f5027e3e4c0d3812702ae138483942578132418c04c8fc320d206a402182af026e01dc04b825704763fd45938f2108160c342d781391f250c3601c91390dc60f6c186806888173fd45938f211f863d6c07a8187059e16bc451408f80721fc4047849924c90c3624c8160859f00e4382913924f20eac371808f022a01a413583ed042616848354257a0d2095c7e1428983d2) (q (ReplayFast.packedGroup 6 0x24c6493833300c2017400b80251dca41542188d4f04762d2c810492799ba45e42e58927066610bc4984d458b8e10126a0c4e11ef5117e1e9845e924f172c199842f018a0304030805f11a213842a98f8e8667350419d833319ba249c06280b30b9612ac030805f00ba3a846a28f8a99bb21346a784f71095249e66e85c31ab213dc4934cdd8b86172c66e486990ee088c44743338666172c4344cfd847208ec75c486980c2017400b80250b8e085c67e8ea320a23fbc3078603007a21a48179057047e035c1538d6100cd33f600b80250b8e085c2e1805d19fa357411d8d571dc1357602e8e95203a08f46ae4d6380ba16c47734d61a68a0b4a6afc0c100be3ed418085b1219a2b7c8714d5780c201747518017004a183c6ab4d5d802e009430785c7042e3ffa6acc8ad0446247a6abceb904722d2c74a484f8b86213a6aac60f212524c645285c31261354e27088849a9f172c4234d4b9096229c11185c311fd3506199805d11e63b1419988f31a81351621984e111a1350602f90b91f4210cc2708d3f8b962342493c8ff114e088c42548f3818a030433f86630ab10f561ea822a866719f419980c5018201842ac903b066623cc06080c50ab219f485a86030b6242f2479c67d06660314060851d0a2e156401380170b86171c46f88f3124e10141f890a69a7b0dd48b883b7102f1d9c40b4d39882a212a69bc6991a6714cc2004d2f84f60b9a696c5530d6d346e030805f073a0bbc19a4d1780c2017474d9029047e3fa2675c23d04763fe266ec8a51263088c46f43338cc613bc28e85170cfa24c466e86630b86171c67e8ccb004e005c202805d0666237c479892707e23af411d90028667009c00b8405044633ac2d8806100be017412584150d620ccc4534cfd9096213e4238415109d33ae030805f11a2233c46b88df11b6197432284af044615f4452833105d21f7c4054cdd80c201740138017206e3a6c30785c7205210148198ccb085a3fa411f88469997005c01282169697171c10b49318d66180c85a492580c2017c1ca832a9237031405984aa89331a4424c491385462552366c6cd044d243e8b683b8920b09a413182ef11f30d8c1ac48f187a610ac20f48ed8562089a46ec53309a523661ee86c4917b19ac35a41758a4605d245dc1a701ee04b2455c2a9045522a6082813291430374038487984aa1ce43ae85ec90eb1f9c3e685d690db1f343cf486b86c22d2a434c88b04162102433c061046200ac06648658fda1ed42c8485f85d605948ae485d8c024592422c68306c21a6241dc5f50cd21aca41bc3f1106b15fc2c848338cd60e5435b482f87de1642412c1b718dd208e2eb91c30d491f862be859108da1d2e3c087ba88e31f9c3bf847088ff14ec293421980360862208c20b059609e21d8c3750771092e854842d1d8d087e74d842d206501ce28b867e80872094021885f114233f405e80b100fa0064015822f108a092c10f8223117a1f842df88bb042a082c7468f0f01a23dfc03f8fb90106401445e88a1017a02ec039830120020ec40d3869b0bea345c806424b90be020c03e8019010200ac8128f19206a09bc13890291fd2183c10a85a1206e119481940878f2613b2021c82510f2010c043824b0a3619fc43680bf017a02ec332866310d617fc1d888750bce0df484f424b904a076c05e80bb0102092c41b824d0a3619fc33183b110760df482f424b904a02fc05d807f0496059428d867f0cc6156c7e88411049a24142a289308823020403f8fc084972094208824b049a244a208c36f19d6198c33f856f0d6d092e05e80bb0102417c1d886630ea1021e02181db010e20944388839011a092c126892e849701f40408f1c8087021c41280830102010c438891708fe24ba045c6690e9502261398f1c808707540218089104a20cc05f80bb00fe23e42a9808a8087022441281d5049623e4208808300fe0204021852300fa3c2c432808d1065092e47c8865010201fc126883302ca3f02124c2230ba102260ea8879104a02fc05e80bb00fe154c0448663076209247e8909d06fa33ac0b2883a84930924487853d1235092629c854512490226412867f0a2e209405f80bb0aa601fc044882f11e20924476408b82ca3f42044ccfd104a092c2e5867f09de12bc044808a882302f4206c02b045d092e05f80bb0aa601fc434882310ce09260b285391fa1022e46c864507da25ca044c0bf016201f4039802d00320204015807f09561004044882d011a171c46e821510920fcc1058f1081130fb424d8fd91f5a41b479c81a701ee0924125840d0822022c04491de904f31c42b147518a3619fa043c82510ba07540438751104d1bbe32986ee8ea322ac0b2807d00fe0234785408799fa209442e808703aa20d43a881e1121d1d4632080bd005601fc0b282eb1eee1a143a8834d060208bc7de4835906a2094041808108fe20da431c7e30acb1e44260447f849a1154831408783aa021c41a86410ffa458c41b883308aa43aa23ac3f30981021e32080870ffa458c4558165238a22a2043ccfd104a021c42e437b8aa61ae2043c6550c82020c03e8073010201fc40187cf0f5a1fb487384f9120a0bac1268ccb1f823e4478e906306f60de40438ca508ea11fc2b2485d90ba337443186551a3607844344d1b8c8213fc33b4cdd90ba209467e80bd00fa) (ReplayFast.packedGroup 6 0x24746528df91e62358c305869905162882125c43100c2092c1a88ca5206e4d2c467900686a313ac125842d00c20d44819870712350d46275803b0496019c30788cf124d092e36e92030dbe10c4275805f04960f6448e8f9d01e60d442b78d9921690d46275843100be3e74079891d084e213c1d5803b0182009c01180170802100c6b084bd099a1674798811506a206148928d8f1f9d0f6621380c501660f6402e84eb021a017c0ad4d99835e37ea125c42d00c240cc21890a30dca1d1436e91f30186017401286030c1e092c83d85b1054e08f4169924d04d6098c8304d8f908a05ea6b0c0b3004e005c8c98401030a363a036c84f0166005c0368d609b2b182c04c4d8f897a0452591c0171645361e03c81ef0d81360e34d83ae86a301040c38114831f0304011818f06a205ea6bfc027002e14bc2004d7b89ee13ec09189208e3b14dc06280c100be017401380230e3a1b148cc84e90aaa23da48dc60f20f5026606180b3078e026417344eb9236055c2754d73831a464a6b6c36502f9246e6b6842709d615dc48d4d6d89d635b40a68f629adb01742758431029a396a6b1c027002e13342004931886610ac75e49298ca6439a47fc3ed0daf1b5c26044eb89d624740a5892889d7017c47f8d6d086613ac0a58f4a89d713ac274893111fe35b42198d730296358c7af4d7380c2052c7ac4d6f81ae08f415187af16ca1b7400180669adb23fc49884eb00c2017c2198f9f207242046b5c4e91ac708f442548ff89d6109c02e8d631d8613742158ebd00c2017474d8027002e180c20188ff1d8d359e213891a9ac7052c275842700be017472b8e6509d210ac72f805d00c2396401380170c06100c73488ff8b7e23fa6a5c8fb0a06241c19d8d4a926324c43078929925210cc2188f729253017449449318c1e052c48e48ff8b6223fa48ec9310866213621890b28b5f13a447d44eb909a10cc218891d0b5e13ac0a590b289d7247427585af109a10cc2b8814b217135564278e1a9a2f0aa49264cdd84760a22665cd5521c121362d7891d109a052c498c05d1d86244e2178ec0909b247427585711099236e11c8912909f009c00b864b0c921012426c05d02963b122d7c4eb123a017442685af0ada054476245af923a13ac426884f02a21444214805d1d7a109c2d7474fa6c61cc20bfc17f0e9d213e48e884d00ba3372426c42d09d62474213884d0ada054428885af0862428a426c4270a2216bc0a890a68b5f009c00b840089d7213c2758d6b123d13ae2758123123a109c46d884f123a13ac2d7806100ba24c474d8ebd08523b0430785bf1d62213411c8ccb1d1924c62758151123916be2138027002e16bc26785bf08091d9611d90068b5f10b42188061109a054465290330c1e24c2275c84f123a13ac21884330b5e359a275c84f0246248406280c100be01746b18ee51cf6345c6b5891f11f61564275876521ce01843f687b50af617d42de4d6b882a23ea68bc427018a02cc02e8ed50852345a6b3c42d0862018486890450c1e359c21d45af80c200942d78d591099358e4278123124213ec47d4d61996a1e6248ec91d109e109c6b0891b1ac5359e11e884c9ac710b42188f671ac6233c7a84d6380c23d5c11d884c9ac3109c48e842d086610c46b085710ade3dca6b0cf751ed2009c00b8511080124a6732842f1cc5247602e8e6700be395c72d884f02ae399421784e11cc615c447d457b87d215ec2cc85911239213e21380c5016601742ae849b1252213c2558e629a8b1dc492b913924ba0024093484f8aba213a68bc4ab1dc1213e21380c5016624a4255849b0246017468b884f1dc1345e02e849b19bb054476049299a8a24a40a88cdc9253126c2198d17125135762be85909a9f0abc6ca4929886610b46a2849b024601840128d611252353c6b18d5d0b5f16842d74d63a1a2180c86c4d6180c200942df85af1abb215c6accd59047608fc828860f205d35667f7901d047a183c7ff4d4f8866109c06280b300c216c425590509a8b126c213842d0866246c7b38d4f1a8a332c7a84d4580c23d5c11d81231a89353e0308f57024616847a8823b1a8b215c68bd1530cf1337624d8427018a02cc66e84ab1ec533760a6849b084e03140598cdd0246213a66ec4ab2165329621690a2926308f483d492799d6345a46dc4cf0a3d233e2d08cca915f1924517484f8a0613dc4834333804e005c19944c7898e147a40fc0c5004e1b1240ec1a719491f8e030805d1d463b9c6b182b125a51d96030805d1d46017c73d866b0d5a19a43578d63115e3b3a199c59d08050bb640f8b6482470ccc427867d0246145c213805d004e005c21884291261048e42787651a8a172c46886610a2e233c257864509de235c33e8d4f103a0ccc030805f00ba009c00b88470b86171c66e88db080a088c2be8e9b1f0e40cc20d80d902461f8c01f82ed183201a23b2c5cb00be213c33e806106560dbc49384ef118a235c6a787649aaf004c00285829a9f1eb42b14927867a213c28b89269a8b14744524cdd8a3a237a493c927109e1474199843110fd249e427851d10fe01740138017124e24c66a28ebc924f10a419948af860222ba479c5e30d3121a602e84311dc9213e4938333126223cc19d88691096172c4274b4b895e1302434cb4b0862018402e8ea30b8621a25a5c5cb10fd))) (q (ReplayFast.packedGroup 6 0x18426cac025018609a26c7caed0bb525be4b790e68bbb16042f385dc9b0707dc2d14d7f8ca62aca6bdc7910fea460a37fc6ff21e535ae10785a29acf19043228aa29ac71f3c3f691fe90ff008443f4d6189fa13fc5fa4d5f8a7a2aba6acca9d1542355e3218d329aab07f415e82689aa7198c35b4d4b8202047a69cc1b303c934ce2bf88a29a37193c33b4ccba23a19e265ac4ff09e22ac2656c753195343cc52d4c99867e37f2638c4fd09fe2a4a635c4f90ced023e0d4808e89331a3424c47e187de1f82259c1af0965028e15780a281f7036407d485781d6215a0bac1ab02e930760718c1c976b12146544af98572326256fc0f71769200615588008fff12043ff47fb88fa1fea3f8c0390fe1288632090fa8b5f016c2d74569837e15a24f0c37522e1249e0e28ade923f038c65a45ad837216b23ebc3610fad1d6634181810062475c06486c5037a03f238ec0c100ba0314340871d0ab61d62357c1bf0d5d159e2db856691430124450477d837e1df2391c0510e4524762c085da923716c436648fb89260b0406648ef8b02228a476c11b09b123ae286857891b707d411748cf85de0cb2456c6cb21d51ba644688950da71b4c3e386e891570e5445e486f84162cd2434c2b704692196017801b042d215e1e681e4909f07d4119484b81ae1b32418c63d06612086071809a8d9b355c3664557892607143588556903707bc45547e380ae047a3e4c3f319011ec629784d48eaf1974329865918d51c1e8a2827b0fd115ee01c857a8d5f04248cb40dd81ba2be22d7c27b0b4207dc10a43518c9e0d422cec1fd0f9115ee06889e08ad3123c2ab44098a6210220e0c1c1075d159e31686250c6618e48c584eb856e08c204ac0550129103e03b80f7034e477a08ac6510229102e20588ef09f223aa205c4ff09ea23ea08ac57d10ca19d2022c5b111d9008608a802109d6011402f8061081e10cc7c6842d1f5e233c7c181e908623ed43078f97054608f4383840b0db9103e02f805d00c239ec736842f085639e473a860f1cde103c2b88e7d09ba233c73582391095103e6a584dd1af5102e8f98d39044d0f662148ee2879312c426040998fda12c404c4351a1f21a92199c1e911b50ca66388568860f15b42a942ed8422168a144c2f916ed092e2f883c11b050086010811582ae011204cc78b0981009e25d863e804313ac0798045084e018408a8433085a10c46aa8027049641448688d7f03c2075c010909101ae1c1c11e82a30dba480c8f988cf203a0a240f482f9044e36646af90e08043008406180c100c2008c30580990d3232b47a28363050a05ec6ac8fe3030e2082125c24b004e15c408a842d0866018482290d70c1e35ac21d424b89d6009c2b88427022a10cc2168d55004203cc22e824b05da10c4275803b0866018482a8f4721be332c03a83d70e0e1b7465888cf2041009e01382ed89d22212013c2ed060e109c08a8433085a35542758431004203cc02280610246159c3d887670666359c82890d106a2232c013840f21221c1c36e920306520ee21a8c06120a20f34848823d10ad009e06080b3004e005c69981e48667030405983c9119607941b5886f25de215a183c9210b5e048a176c427018a02cc2558115086210cc06280c105da13a42a990e085db0454218843311f619e43fa87ad0ad104566a9804509d6109c02e82ed1dc210a423b8ed506660d446bf83d9060e102c0d681151d9d102e079805d024a449c382807500020eac6b08e54860f0174659875701aa036c72a8d951d7104560228115063601740608023034e0c1c7428d1b232d0c1e02e82ed1dc2031406081af0ab621a208ac3d9084e01741768ee108523b541a88d7f008a13ac0798477060e030c06080b310360e9c1d781d7022a1a6c2bc840b1d722b7c74281a70af50f66213805d05da3b842148ed506a235fc02284eb01e611dc18380611d46030c06080b305f20c0476783a7075e1a6c2bc8adf07b2102c7428077022a069c2bd8eb8822b109c02e82ed1dc210a476a83511afe011427580f308ee0c1c06180b30c160b9c1b181148af7036c3f143d983ae0d46176805d1dc2126c444433380c2017475182a305623ae43028ee6860f018402e8ea3079a0f0c75c8ecf0546036c18081ad224e0cdc40d42ed89d6109c06280b309560304059805d0046005c2b88ee509d2075c418817d1d0a061c8c98e54822b0174659806d8eae1a62022c05d00da109c275805f1ce203cc1ec891d1d8211dc2148ebd060e06bc27482ed1d620ccc38283ab19420c0c01380170802100c25e84cd0b3a168409c8e8d008a04540c2851122490bb602e805f1ce2018474d82a301b60bb2183c06d00ba0f6476084291d7a247427780611d36017c762856f0936048c4908307115a0cac1b7927312461ac43578ec7066216c431d85bd123d0c1e091892100ba3b1402f8e7100c23a6c18083071d7649cc87389230fda1ac435787b51d8e16c448f857b0b790cce036805d07b23b042148ebd123a13bc275805f1ce203cc0308e9b06523aec6cc8ec50ade126c091892124e6248c35886af1d8e16c448f85bd0c7615ec19887b9115a1fcc18390e684970ccc06280b3002e12ac65a8d7f0d3101b612580d701a210c4216805d0606109c1a8907f20f601b479243518c1e092c068843100ba0c0c21380b3002e) (q (ReplayFast.packedGroup 6 0x75c4a5893c82df355c365824906c61144944846101960324244849100621bac4a485310af213bc0b78acf157a12c451a416f82de20aa4a4cae7048e363a0b7c4b106821d4c3f6878b0f36130c26085270c3e03d4023854902de46bc389482b956e25242bf8531105639426abd289091212446cd86eb059219143e78761077a39e45d64cad8c8a32b440182470f422b9c30f815d0b520d6a622ce79188917762c084b10c8a1e6c8e087df0c3e355c2ee4e4182ba091c8a246a58bce195c35248158bce0fb424d90d48d97205436584512512118424883dd0b7e17247208abd158e3c44549853b07da436a720ce5b09fe21443a98ab91e2e1fb240ac8150d9536d662f83ed09fa258e2588972902b2afc56e8ac9096213fc2df85c915ae2a5436bc3ed0dae460a365c6cb102a258a429c545183d20566da83610c8a11447a18acf157a2b1c429857f096236b429d82470f3a1e84435881514b245c432d836f1c821f525b4c4b10afe193c3228dad0a761e743cf87a10faa1f3440a82e90d422da48bf4f438c9e1144773857f1e862144503898b1e8b082c8804f43956a13fc7284ee7956e21445604db595a22afc56e8ac9096213fc51ac3f31dce1e3c26049638d9609242288963146a12c43228f431b6a3b645034f4399c62b0251acab71db228124b1d289019611840198263019219140418451146a1ff48b18f430c3e258c0ae83650b5245627a1cc671db2290a51acc451db228d278dcf1b14213cde6cd92889caf0dbc720c2e906ad1b2e7a1836308a21b2c5678abd158e12c465a8f368d970d8c3658ac1156a12c472c8f368d9713fc72b84ff0c9e1b2c55b49639c82258a7a1c36308a22b4455f8add159212c427f8f3787e613043c787b90efe1f343e4846f0d42081c04282470535092679b82491e7f0bb42304f3d9d3e4a2279bc18506c64a2423080cb01921224248803107ca0f743758ae70492168c73bc27b1b35092612484510c8a2aec56684b107e61f943fe87e70f1a458c3bf84c50c3e061c2374d57848e3cda667c15d06b532b66ab88ef18c10926124818501064a2423080cb01921224248803102fa32b41b086eb22b20bb46674cad830a19149448e9f08c200c494480c9019611441b18ae7048e39dc47785c70b7e2b52124c24919593cde0ae82e9228909261b081852512118406580c909121244019803107ca1bac131817d05da21ac8a2822f05d218c42de8e79049132b673c8cac95cf05f45734f279d0a2ae46d68ac2995b19142308cad05da3c9a656c18525120324230803102fa0d8c23083dd07ca4a2406480cb0c8a11443f292c11e6e16fc2d185c91e7a0ebc1ad8cad048e14044778a8e9e7b0d8c17787071b353cde3228f27956e2b4425891090a8a2aaa573cae706b53b7676e8a0e9e3f091c35047d1803a1f4278ec53d0d493c6e76c8ad09cbf43cc72f4f17a3823a12789c4f50a022f2a4b9c64512e53c4656e85e715a93c362f38ac29e17198c35948758bca21d2783c65f1e0b190c8d34eb585da3ad23a5c46f0e961652773c7b910693b7e32886749dbb28247168a0a813b014c04e4d638c82358a76dc641154a2a742bf8def0fca179c3db8a9f105e1714542494b92963b661f9864510061f9469987810f6e11bc13887c89d971f9c3e68e849d6b3a7c3624ead89ea13fc60f42ed8066007c1764e9f819602e438d4e858b02179c2eb4ccf86de19146678e8187e639ea667cad1159e333c2e18aca9cf715fc67a4e7987e615fc3228cf49cef34cc71185c3159d06260c486848e370b9c6cd41898e360622176c3e507ba0bb273ac5a30b921002734c0211149399e49a8a729ccb0dd449a4e638afe39861f985909cbf460c52a4e5b8c8a2b1c564864f0cee396627a8aa89c8313fc7204e578afe39461f98e458b2243fc3a94e418c8a332a71dc5e71bdd38e61ee91370d89366e2448d9a8fc3126c3f04e3587120cdc1e74e318c621f5a706c4890d8935666ac8e0d0c8a388c6ab8ad31c5b0fcc08a4e29873a389e33586b69c472b344778aca9ba7374c62a432989360ca25a5c3f31695363e4a583f31b1d2e1634182ef1709387e29e88269c270f8c3624e11a19a10a48614e0d959e355c56c4ae782fa2b9a705c15d0a55382654c8a7314962a6c5518aa50a760dd49394e078c921c3a46bc02111ad38162bf8dfb83f6164a6fac2c70c2137be2bf88749bd7180c359470f8d061c3a6f4c6590a8a46526f2cafb0ac12e8606483ae97371fb43cd8b9a8f571eac2b14b9b974243ac5cd4de18f961edc41a4ddd8c82190c5674c218a0613ec6104ddb804223a2472c02111c9231601088c491c300844704dd98c8222626ebc65318d537563cd880a9ba713c46144dd18cb60dd43534dcd838e03326e5c3e91069214e5678add10a62b1a6e4c7910f751b2e3658dac9b8b13d42808bd09b8713fc2808be4837706ec081817c8dff1bfc52b4dbf89ea2aba429c8531b5936f63f686789b73186c4514db5a20e36b26d8c4f90a062ee26d6c4b108fd2146258847f0c9e21426cfc66306191e26258861f0f1213026c7c57f1b1e1642646cd9f06190926322898d156e2b445658a530962160432b85e704912ebe6468ec297272ea45c98bb317422ebc6b0861f22c2460a3d3d1630f4d369e00f82169b3f188434c48538afe214c3cf4d9b8922) (ReplayFast.packedGroup 6 0x2adc56090eb15552596186864d1a4125863288653185d228e57382471145257e1b7835a927f14bc49f471b95ce1a5438d494f94221904702820b1329252e87f90e6927f122437b493d8a2a2fe247fc51509a922e602d805709b10eee2ef82ec82df05bc1dd8aa090a30b2c885482b8bce3a148e18c9a87774a241dd8d9f0b8605bc2288a99154a2a7c54b854504391f86323868305de199c31f43bb87761bac3f042218442098a3cdca99154a2a6c3cd8a9e8dd7177c94484610912124437582ec8fc30eec3f0816f08a23b6c55148158bc21baa3cdc53b04391d8e64288348d4312d460145dd8ca2469a1ddc16f154617741dd86a110a22a72350c16f1c52292c41d8f07153d0eee2ee816f07762a742ef893d08e90eee2bf816f154a17749c58aa31ace2a64228928908c2032c06483e31c762a7c35083bb0a8a2a5a350cb850d1e17142bc8a8509de0fbc72245dd82de2a8c54c84511536177441d8a9f1dbe1fb43cd90eb152d17760b78a9915362a9429d85dd08a216fc10e8a9e8bbb05bc54d8a99154a14ec551864f1ace114454e91951a663824401836f048e0bbc3d08e0b06bd0eee5528a7314960ebc1ba833f2139087674291c30d4905be228816f10761f8410e85dd0c92177c23a83630e1e4a2423080c909220c346cf8d9b00620f941ee86b90c62193416485c90b460dbc13d8707117205741dd8b928bbb05bc40a821d02de1f8441d928909220c3435c86310c4219341b787630bba118401992890196098c06480311e7a1a548a281d702f917760b7883b0fc20874944830d0c62188432684910d720dbc3b184610066032c131845110561a548a2815d0bba23fc62d8c31189613c435048ff8c8a469a415c16f10761f8410e9289061a18c4310864d09221ae41b78e9f0ec74a240648461006211442f0870f1b361d8c41588b88ec70b241dd8bb317522e6c33a43bb876e1d843b1879b258219d462d8c3121d6312a10ec16f0fc2087440a83bb10a319242ef847506c61c3c94484610a6203241868d9b00620f941ee863102fa1c1c2d1456587e220dc2b287ba877708749c5816f2512118406580330062214413183ba91731a5c298817d228922b62578c1a87770c343188e291076191422883bb0d261a542bc914509de057432288030f9e1e843f6861f1cbe2af21ddc4910d720dbc186864d0c6203243418d9b05920eec1b2853119190eee0be91450d0a1f3c34b87670fda15e427783bb21ce2a02428c16f251220ec230830d0c4218c410e8031019211442f0870f0a6205f41ae882b848e356223ac5df1d69087610e816f08ea20566cf928888eb05bc23a87e1871e480435c44758bbe05bc714928908c23ad40648d9b0062007c1f283dd0b92168c099833f0ef6147c13d847502b508760b7883b251212441868d9f0d7218c4310864d071e0872350c3f30f1117762ee8ead1ba5177632288030f9e1e843f6861f21ce310a23ac30d0c621a0c08f8365191a06448a2421d88c2007c019928901961914228821d04c63b7440187a11d3e1a548a2815d0c3e3b6455b421d88a217841b1870f0a6a085c10e857f08ea1f2c3508247053606548a244758f6e398210ecac1159e2adc55584ff115905be0b786950bc24a2423080cb0066098c10e80c903c200c40eb8ae6843b05bc2ef8451043a170c23a816f2512124410e85c30bbe1224228894a84932ad455c87e1151108760b785df08a208742ee8acc843b11440b786950bc2177c124821c8f3b08bc2de424984921e7476c8a0e8f3b3b645038b69140909267738ace843b114478d416f8f3a05bc124821d1e7a076c4a7421d8f3a0874323816f04921c3c298894e8f3b08742e3816f043a1144394c5c308eb172c23a46d78936434a23acacd158a2b4c3f08a90843b087449f824902de087436b872908ea075c4b44475a716193c258894f159a14c42bc84ef21ce1fb43c584748e53075c4b046d783ae25aa10ec16f043a3cfc40a42218b12360a10ec16f04921144135882b251211842448d9b07ca0f742df82c90b92168c3bd86d7040e0a1c13d879d189630e44f18c4717b61ca41f6849b043a0884769906d132e3ce2415c16f102b114440a8c4118ca318c4288c528f3b12c43ce8c5b17ca370c47f91fe8f3b12c46d688511ac21e7445c8bf48daf31346368c6917ee12c46e186d6902b11442eec5dd15762b644288ac48bbb31346368c5d096213fc1f9897282df05bc124808308a2205479f8c351e7a0d840ed928908c2032c06480330062170c131817d22b245141e186310cfe13bc2ee8a35096220aa2eec96712be17744b24c3588a24a2424484910b86252e2e5894a8bbb12c432285810bce195c74285dd0f96203c3ea8e570d4d20560b786470492191422883630e1e4a2423080cb0192122424880310b8e1bac2e188150a622b9c1238d3311de259240ac36308a24a2423080cb01921224248803107ba1bac2e185cb188a39e43228815186a3b2c6284c35896219146714815986a2f6440a8c3e988b32b4622494b8d9625244a587b31cc5252e8b187c71e4d25265608ab7151a2b2c29d849b0bce4392365cac915a22b5c3f08a9482df1b2c0b7893f9e7e24f6324938b06c61c3c298928908c2032c06484911b3600c41f283dd0dd62b9c13d85a2905724fc76c895e82df05bc365824908a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12d433084f307e2218a5cdc4f116950b663fe91630f9e203c32c92b3238a0b641b7815d05d20d625adc4551db11aae29d86450f9e1aac4078b5a8d5714ec3e787fd101e458c3e386ab178e17641b78b9a9ba7046c28b84d4972714ec5c94dcb8afe1762678c2c122c9326e3f3857f19e12ea611185b4956f45942498d5290db21b42eb432983460ca456683290b96068c5468ab70936115455584f717510ca62e583291522190c24d8c9b22d10ca619483ef0f1f190c73d43298b960ca432187e50f6e2a146e58ae688db115423643298b96068c3c7864506522a323c7c6451cf20ca4548478988aa0fcc1e487890f1e05743e68f1f2289370e27e85649b730fcc6b04c53896a314a6d6c68312d2451401780330976331a69ec6431c0914ae8b187c70a55165e1f983c91b92165a367c6530d9d336606484aa9913179429b8f0a9533032c160837a949f190468d4a4b87561db2414c4fd105245423bfc4fd0efd28c61f6849b09fa45ac1e4452b88aa43f4295861b0a6e175c2f28f0a945f00bc01984ba90170e743944807859634f20d1c5c703451fa65258807152d1e9e05c85588f370fb48a8461f9a362afa261c1f71911068e2e481a289830d9460641a3945e300c0d184c30c3e2a4c5518abd15b212c422a84c08c3f28bc0d184c31806359c30f879b0f4731ec527479b9ace1e6c63d8a488f3712c41f684c1079211543c88cd914ad1dfe25883ed093613041e484550f16357c405461f945e068c6018d67223a43cc52544c398062a2c5288ac71536130c55a44c187da126c260846d0efe1e3a194c4fd0651130e1f686550985161622a846d08de157c1388db90a4d130e3d183c8834728bc6018d6705de0d9434181a312d6057471485370986187c55e911d0b09187e8838a3089872a1454c8aa10f4e2a6a0d1ca2f18061e6c6e18d6705de1a0c40187cf0f221e843f681a30b0a2af20d1c3650962187c4b184c302ba0fa40868dad0fd225a42d1801d0d26068a2c2ca8907da460c4b985851571187e5e3861f08aa2b6a6e1ca8b156a36c61f689628f3728bc54c8aa108aa16fc3cd4a31896214a20d1ca310345335625890fc981b25ac0bb839d1c5222f45bfc5fb0aa5161625686490b0a2dfa5e3c4b119a90e166068503178d0e061c283809b5b18ec2c489689b1f0b2c1db4d61895e25ca638c4950199300e6b08c711b62300a6c1c2f506ad35866c18f131ac1360e5fd8c0b09f62ef26b0cbe709e6308a601cc0309ee2f126afcd5f15b5356627c8a869aaf2af427c8aa692bf198c1c78c3f22ca124c2a980bb12bd1e9e22a849b0f4d338e29984ef0dad333e32a8cad8ca629323d3c5610f4e14aa64dcabb0a722aba646cc8d157e14e45594c8d8a7a14ec5534c85956a43f45624c6b8c82332a634c35906b6020417a4c6580fe02041ad42f78d6a124c89542f585ea0bdc01a4c5d9c6230fa62dc11b0a660d940d1896903a600749424c538a724422626c4551751257e0df895e988f0b0435a4c4585de0e7433589e3066931060658552987f0e3c35b4c398ffa458c87e4c3588aa11fa573c53315cd2fde29c882697a313e42818bd4975314e46ea90ea96e716042f38b7319352e6e1238cce945f14cc1b286490d0628ba5cbc5330236145426d4b938a7a2e5a10ec4550439257e06381c522b1201e32a8c6a88ff1ff48b187e70f9a14ec403847f02ba186c30b85db232a091c4af4b8583f20842394c66705de0d943944ae78a2e1b5a4b5c2ef073a0d624a4c2ef073a0d5a49fc7cf0ec20ef2394c3570b3a24fa37bc3dd08c10bb60b786f70492114417689490e522b624a4c249158a252455d49679e0e295a4a4c64108a22522176c2ed049211841dd8ac508a22b34321894915750bb6230928902de0bb44b343e5a1a610b477142ed87ba17841f285a301920c346cd863104f60bb24b3d2890922122440a846107ba17841f285a3006239dc1b185e10192032c3258683012e2b9a4b2c53b232925263fe916321d62aba36bc11b09b51b2e2f0870e87c713e42818bd0849305bc1f182490a5e143c9c5857884930f8c944846107ba170c24484910b96171c6cf845112921b2c12486d712c925264a486ca8daf14ec10e8a8f07de1b5a4b2ca8b1586253e20a8aa8927f0cec467479f86ea4aca1f1c16f07c61bde297938b0ded0f8e1f1816f08a24a2423080c9127e20ec1868631157a2b1c56a8ab10b0214e425a90eb0f3e1f342ed824705da377488442ed8062192c2ef82ed06ba1c3c299817c927f0f8c2288abd158e2b7429d821d15aa16fc6ee86bf1561228e07086108e37151429d8c2287c74a244b2846107ba0f8c0b7871b03c22da494480cb08c200cc2488489102a098c43586eb06c20f9401880c9010611440be915912d60dbc451894f10562b0c55c853b24e5228e568882b15951c6e944816f127e11841ee83e302de1c6c4b38b690afe0d8c230803125120324065864108a2228a4b3c46107ba0f8c0b78b6925121184018871b06c603240658ae708c20f741f29289092212242288b850b7e259a5c2c2470c82114471185e10b4609ec308471b88c20f741f1803100664a24065816f04c61c6c5b4c53311d91c6e06480b901961c6a4f1c59d06ad265e0ae915892d725a431885bd0f3a1674161835a92d345141ac82bf04c5259e32087fd22c6) (ReplayFast.packedGroup 6 0x28c46018a4e88e3357c29d85e7157102665648b8b013211c212dc5df0c92096c3418365012e1cd2355c8d10d56234a39ac5bf04b61a0c2ef864906ca1f6439a49058b6227c239ac97506ca22845fb87350c2105de19f831b120a15440bb8c7097ef25d41b2819d1605096e2df825a94a319b4178863e920329444804b3b86e62b824dbc371049a2cea4d1c9a313620dc44db49a5954a0f2455f4999934a4d5c4cc4a7994f23a346758fe8974f4a1405b80b507592d3e577861084b7015412d8b4f17ed0bc61788ba68f47018406187a296072c0c34c4bf784b626b42ef8bf70c2126b602a89ac97ef096c02a928515df02dc05c85fe94f32bbc53c425b8b42096a5d3c2f300692e6624584aa9727419481d8fa11fa24c4c84e49a586ea0df44d24b4d858a08c2581d18f01f9248e7e99067207a427c9898fa288e32fe42388c1284b71bdc12d4901969a0df4581425b86d6177c12d82951142192439ac17f1201096e02a836b0bbe192412d80cb01921cd4134425b9b2a024402a807d172614cc08d825b09aa144402a809104fe248c2ef8b3084b743c412d8dcc972709fc02a892301220dac2ef8649080200cc13482bf01fa1aec598c4ab0c2111c6322849b08e12bd65af90ef16212bbe11f82391d35248e1b585df1246181414a49238bbe1924160825304d20324248873580661cd407e8d369233248c48c8539121528c65638aa3157a2a4c5778a30870b2cc457a838497172a941f68a94813319e455f809915492d6e761857b1e652d0631e832c95cb0dcc1ba8ae496632fe460984fd18bd2bd628084ff17d12bbe55e8545156129e68148ceb1d6125865c9896094ef2d041be8af494a30dd41b98aee8b2b193c2ca4a4383a601c251fc1d31b991dfe3bf8abe946727144e784f313b5286e337863e940b30143678bdc92df19f4851496197162e9c20a8b988d9f126c36747e994f229c453b8a730a7628c23bfcac9152a1dfc55247a380be03041d6832a8f1319d48ff89608deb194461746ef948e0df452e46cf87da13f486846bb8a621a621c6c38b07191a9e27d8aae8d4337145e184fb1801092699682488cef052422745d78afe175a30fce95047a3fba30ccf3b2029165632c865b163d161640b86a689830e7c2fe86b488ff12c43504329873e311c1ab42d98a6613520d1c2d903462b040d182d9159a11fc194864105b2068c1b284ad182a30d461544ad8c82375a23fc4c10652190416c81a314a631ec27c8aaa8653068c35d82d988fe2b14256863d05b214cc37a84ad08fe0ca417782e914a2195455a857f0c86439c3f687df096a2aa2194c32908fe2b1a16cc2d908fe12b41778a0714a219542ca447f895a18f423f85330dea1614256832915b20bbc3d18a568b0b1b3c25682ef0b0a281450184f91465161623f86cf095a0bbc19486ef0b0a1fa223fc6770d9e12b4177864306521e2468d847e8bb314dc88444ad895a2b142568a070bb2186432785958b2a262a30cc4ad0c8618645548ab5096a316c0ae9107190918662568677159117662568a1a8b2b15fc7a244ad8d9e12b427c8a03155e12b430f85d90b0b15fc3218ce307d2200c3f287810f421edc2c285948bb31b3c25683290f1112b630f86cf0c860d9425688030f4231ec52b8aaf238a346c0ae896b15b5173e327896e895b187c3678a3f0b9e12b43218d1b0c862fdc55944ad8a6615fc321836512d60e744a48c450cd6057430c811b048e051c26a84ad0bb1173e36786431a36173a51fc61f0fd21b3a519ca0313f614e48c247e98c861e8c6298a4c8f47190c63d478989f232d454b4087810e1faa30fc7890d361b3c32183291aae187a3c4c78909822afa3c4c6cf06521bbe6ab87a28d9f1b3c194864315b2314c55846cf86522af2355c4f90d9d173e16c867706ca2a9427f8adb0f122afa23fc6410f9e1fb465442d98dde0ca40d1867718ce3154608864518c60d94621847f0d56173c16c8c288ddf0ca456383290c8619dc1b286ef148628fc519857f08fe0b6451546ef86522b6419486770dde0d943f48643186a2af23f4cb5b189d1bbe1948aa28cef30f43f486770346301c32086ef183d19de61e81a30fd22a741b2867718fa13045984c7d89fe31f233bc4ff0c82333c1ce866b12d625240ae82470dde19dc30a86170bb23052667c64109fe31ec5294c3d8fd2068c35dc329159d176640187fd0f421f1c29486bb0bb11e8e32187a2986f37846e546bb8a6e179435d47e98fd22a6c50d86430dde2aa250dc329158d1fa63f48a1b0982333c4f1c4ff13c5286e3f48329156232d456c84af14691fa61948aa30982190c3f449e38c8619da4afc65b0cc23092405c1d901991f266e487c88e531ef439690e88a57286c3d943298a560ca40d18ac08a570ca42958ac48c330bbc4f188ce8a570ca41b2852b12be2b2455a8aa90c8612d42a291088a5b196425a85450c321aa2295c32906ca14ac40582ef0e520dbc29686430ffa43dc3e38b73186e37a45544c378b8630da296c643187a309425a87fd08aa458c296480b8652190c2958a7915922ad45288aa906ea37a2296c52d1c8234ca295c80b02ba0ca432187fd0a562ad2431cd53156e154a405c80b0a66316c31e8dd290170d9432386631b5a0ba4405857f0652172c4314bc781064d92431c643156a29445548a9b1516)) (q (ReplayFast.packedGroup 6 0x23da42dd18910b52346468853d11d12d6e2999156969f229c29e88b296630184581c4e92075290e030805f146318ec3168330940b16c474d42ff807a32c417f49f185d60dc418549238f6a470459a89219b96081c123829491eb0fa422748e5881623d42788920914b1a0445747518cce0cec3a84805856620123f4c435007e01a23bfc6bb03451d7e32187ce8e9f158457d86a88e6b180c8b2470f80b21002384c0ed24650ca635a82c106520d6c083817c89730b1c25c45f98a221ec22ccc5fb0e1112e60db847183be03321c2c2b91be90c6e2a6830c84c30aec648421187320e5c066416f86e6297a036c5bf00d9026625c919680db02640ea875f06d601b4130831b02de1dfc106820f0a66347c10887a312450c6e299811b02ae136a108c1d504221d7c04c836b02de09843bf820d00da347c1078533124509863af836b00da026429983f90bbe19242d0829d0d320f2c230817e842322946ed416f80da14cc3f4415d8bf209a2036c5bf0ebe0dac04c85df00da0a6414e81f702ba075c130415d8ebe02642ef836b00da0a74107829919a2084413581850c921aec28f8c030e6a15443ec909320aa3d1c2388a431dc901b63af836b013205bc0ae831b03ae1dec3af836b0bbe01b218dc5df0c921c3c3bf415d8a62084439a816f0132183c28f8c030aa205743a7416f8b421d7c1b580990bbe19240b7870f140905be0b785df0ebe02641b585990c6a20aa0bbc9f1176d05be3af816f0bbe02641b5829b04be14c4668914f0422239413581d5030a19242cc83cb0a3e300c1c2831b02ed2886818823b1d7501b6324851f180601b2108c1d7042125d694480fc842302643af836b042225d4502820d0bbe192428f8c0304c20a643bd806c84c309845104a058efe177c14d80810c92166431a92ed0d3125d610887e98ebe177c7034471847a15ea108c75f06d609ac04c85df030a14c410887e90a3e300c7998471041a28843bd8ec30fe216843078bae88e3177c238877e91c3162431a47e9842214c404c87e902de147c6018f33215a11a485248a5804222945a788e082df4cb40b747e98ebe0844298836b0132177c0c2851f18061684238c26b05360a7466883cb070b3b0c8048b5b047640e2108c53118060754298847101321d7c1b589750efe08442ef87e9041a28841648a0484230e141084a21853209a405b80cb05822cc23bfc5df05360a742d182dd0b1209a2238c53108e21dfa4dbc5390ac511c63af836b03aa0cfc29882ef03220d641b78470842308446de4975936e1d7c1b580990bbe25d401985a110552816979875292eb26dc3af836b013225d24dbd14f03aa1d7c324831b136d1bd63ab86f486370cfc177868906d60f8418d819106b126de2008461003a005c107859902ef12ec0bb49758bbe100400e820f10570a6c14e82dd04d105de3af80990bbe0dac14e82e3053609740ea833f05de26dc29886890c9218fc307860502ed1d7e2df875e84eb093413a475f83ae1d7c4158add115b2f44564482b83460754415475f8b7e25d40ea875f0c92177c35d882b9ac62a045368373157a2b5456c845510551aee34183650d751d7e4ba81a303aa293c5408ac714da0dcc456875f21ee4acc55849b780fe02048a246358bbe18d2044d05901123fca390c72120ba3ca41388ffe9363177c30847218e4209b41398f228e433c541378ff684b71cdc07e825b0e41269605880bd05cd25f61b88a5a91af032c46b434b849a0d2a4b0c0b519b123161658244914b376c46288e5004228841ba88a491db031c8ea48d781720b9a133c1f704cd1e2605b80cb1661175601785d48e9f3d1c86b846b21c11b5e60d845518611aae2ff82c7251518d600e80331ce913660798126876f0b8414e4369857e09a212dd1310e9d064e2e9825481330264450819d032508463c58b8b1349064e1b485df0c921a6418186eb078603f20aec71b140a30ea04cc25b0326026429986490bbe1a0c1b286bb1462024c03e821125f60834476863d21e2451401088e502ba1aac46b419383ae026412d819b0422064c31e8b68842314cc2ef864912fa168a0c9c0990a66096c03e8053042208341db819309b212e487880c1232d0ede12d809904220a1c1068053033616fc03e85df0c920edc1d486d70a66046c0ab84d90f4643c21dbc533076e4bec029853300fa18d447289228c6b14cc03e87890fee1d9c31a8ddb124743c447646358a66046c26c90f100c2248a1dbcf37160508460c6864904b6026402985df0b7e066c5d383b715ba0edc029821103ea4bec0c285510c6a055c3ec814117250ede02982110a6600cc5c381f525f62584029821103ea4bec29988a10f121fb43fb92eb0ece2a0c1db86350236055c26c862f14220cb497789b7136118d629984d30c6a1a624b0d1ff0fee1d9c491c1850aa21b5c0ab814112462e4c35183b912c11b5e29986d6970f18145818d9b0d891f6638d8c1b0a7a30ea238ca2124e611c43ec4b4f8bce237a57acec3210208f481c4a318d06177c32483650d76068a4dbc9b71d5241842168af48bff0b1c2ff481d89d220724f8cb8706e22cf2070c0e1169d25d66358adc91a70dcc1dc48ad941e363c4c943b78fee1d9c1db89950596284223fc47f115a301204cc1d701311f667868ac48e6b2a546278db5182502660428c030132) (q (ReplayFast.packedGroup 6 0x383c18b8db2825f191c64c41038252008c01482e305ba0b840818c83019a042e3148627025e06cc0854c838c8e192c25084a31805040e277864910ca008c014868f04d6320c2ae85791922123c2398103027e323c67f8d19007a0faa647c03b021a0fac2708d4287d703641f5410389de018c324886501e200bc0ad8131020608bc6ad8df91afa37cc6d1807701b210e41eb82fe9907191c3258c03084e18a43138c83021604fc6228d0a990734e40c2818d0fe23304622c4f1021904a600d802f05c60b7409480710c0a1714226823102a604f464144f18c8e192c62284f109f22a8a622c6471a123112641ce031bfa34d46d184e10b622ab2094c1290c1e32ba094c64b0c92086468f82e105c60b7465384971a3604c401786210c52181465d847b02521714118833102ae113a094cd1b0262322c17c80f10c92191c2e685a507a610843b8913908d61f740948d991906323c2708cb7031a34e42b78cb29a3f006c01886490c96109c2028429194d346e323833f194105460a88ca09a1313d45634ceb99a2272c14d4ce387fe386224cc033003e126266cc6490c960ffa2f7c2ad0bdd333e5b28d45172b004420f4b678aea1be259dc37516752c5e58b8b6706e22e525cecb7116420dc45ce4ca9891625842ac4c9b81ce3216027807098fb0074019840495f72bec89449e1849a020c03e808100fe02347908f0908aa059445f493f8c8224fa380c07d01021c02286c50d0f610ec61d889e090db1154436852698f70aac8934c718c8637ba633c07d0102234e4698c671c9209b47264c6784de09c47454c5d817a02ec02183a698b700b400c840298ab020403f835b86c20d6a36ac7f90daa05d2469ce4b1d1209cc75343fd8bc60ff46b5458586e616144694c538c923152503c3f3154504460888d3b01b2117a086c10d0c8e192c5038a9685af035c034416781b2035c6ef4115a68a0b5a088cd430c1e34c2087cd8d0c1e35e2086c1e109de0434323864b18a6043c19f8a97156212fc2808c5b150d043e17c8c5309de075c0ef810d0c92191c3258a9715562ac44a384bf0a0204440878a8718b6054c2ae8115194e34ec09491390dc601a406c84a51c31045621f811502ce350c09491390dc601a406885c119d104566578c8b08ee04a43868775022a108a62dc15b088e37c2629c1d70aba191c09f813d18a62ac44a384bf0a0204446f88a87194210fc6fc816788ee03640b34a07996a2aa24c5c98b1582082c5034c55850e084a629c64b152d311e8f18794988b192c54d4c43902a068a339c67310b530f61518226987715f467a4c3581b21fa2617c02d0c92192c00c840687030ffc6534229855e0c041c082289753197c5d44c1f837206cc62e40978c960dac04b496f92de4342609c63f0b7a462c6094c1588663a4a34ec01d0d39304e1618321045d098624982608d0f192449685e304ad096e3458687052a096a598cc79047e2cc2602c1cd072a22f40ee85989297144426d45918d261a5c14c452b896215fc1f9859108aa14aa41bc8370a02252a600c05909a52fde25a8d08976309cc0699148969302041608708968318bc5a04aff97622d241be8afe9237121448d4bd1858209a24f8c65f044627c21d8c81707612ede1058ace975f294c10589fa970b01345c24ba78ba6238a206c40d01992e4e01e8068971708d4118831f231503de07b8126970f03dc0b84b4f83fa118a598d34505a11d663ac871692671384282492b807201a2490c01b12410d36175834c924300c4201491980f20a8413691aa922b07f415e822e921700340098954920f159c4e585a291ff0f7441e47038bc21c0a47bc2c5046923a629784a511d523963e2881291a30d841ad81b30e11164e2bf87b90f9a24842c948cd8c86326a422c5e11089212e151884a919706dc8ed48c9810201f4149883e916706bc26f84d8913f120c478488788ee1384478487781020af4066485b88fa0f5c20f4827877e1a623d5c0e30912464c00f86c48e8f40e4180909a8cf717848a042ff84760bfa205c40b1ac62224205867b0a7a048c44c467b920e008469f440b804223a4205890b111213e449487f50f5a23dc2b1440b8b9624ca187c63d06b1021e043866311ee048a043c087224a0c3c33d862f09de19bc205467b810e4494187862f0cf6241a378c81711a519ee277866f11c90c3e444830f02463764413430f810e0c3c3788889018603043a389070cc6199c1d78b4f12160dd401088d10a3a19ec84d47478e8e0c3c444853912291d1e444853d0cc6199c33288b30042234428e853d1256018402f84e910b51bc644488cb0246198c466853d11910c3e1878889110a14e4443430f861e2222337c5330de10c3e32687aa861314cc08d88fe810f2214444889f010e246429b84f90c9a439c3f987eb0f8a1d1c274866f0cd621dc334888f0c9a0c3c184861d06de1ae42f285b4913f193448c8889110a13e487384f922cd19be33588770cd2223c1118840810f2224442889f0a7a03140608559123213e43388061010e41541a8848500c2017c7c7805d1d4a221443f8b310892110c19b9053208e19bc06c84e58b4a117a043c64d170e223c3368877010e12bc272888300be3edc28a887e970f16c41a840878b9e0c0404389289233222444c88850246198c29e889e91ef222448c853d0a76) (ReplayFast.packedGroup 6 0x3284051c153014605546fe40a38292342c086813d09c234d2009c2e10c8e028c19f82f9022209fc03e80130156188431482e305ba09ac0a58157027e045c2ae81cf03ae04dc0be835d038e0cd463a84730946323c6a386271c1e38cc07980d91b9e01e463d41c78aba188418b88cb038e210418d8af8838f00f411d8db30c1e18146d78dbb08f60faa09bcd0519ee04dc0be8cfa826f07ac17c87dd0e0a1c2c9338251100204da08bc0a30c8e0b8409f815702960cfc17c811104fe004c171826b022e34746828cf709e207ac0e38185031a33ec3ee8adf0e160d1c12881379a1e0c5c09b8d00838f215c69c81a5036e33ec0958d0f0e0a499c40041178146191c170813f02ae0cfc17c811104fe004c01e82e304d631146e78d4700f207ac0798627024a1c1493386c1022e215c69c81b71ad22004707411787a219243258093080e0f4c70d410b886238ca051c64b0156044424c827f00fa004c31482e305ba0b841358dc103d6342c0518185031a075c0e3835d1ab6311407a8dfd0282042c6f6880109c62c02085cd351ab637043108629074e16a417c83310d361f740308c750e161664239830d0f4a380c24785ef1be5028e088807d002600f417182dd05c2028c0a082db036a37f4239810b03c9028e32580ab0222126413f8dc10026018c17182dd05c2056c08b857703ca34e40db8d5b014600748c941179a1634d4031815b03d601e41358df91932045c0f28d39034a06e40db8d5b1bfe37b423c82ab253e200208bc56f09ca1b7408b44e59bfe03cc9018d988933065c09441178c92192c5c987e9084e0ffc6f84111802600f405582e10a92044406c80690dba480c08b8cdb02ae052c6608ced021a13c40eb8647067e0be409f810f198a1f746644117822211ac23381170a9209ac3f880ab0932052c088846708d6344c37b8d14893306140c38157027e043c6b48d2304ab138408641179be21bdc6f941118a9202ac325826b022e126408f801f00b209543078461022112660c287f104a9045e08b860f1a31045e2a480ab04d6183c67487f1030a061c6b2810f836605f2081c42d19c5004e0098497020610d429041038026040c087827b09321394324864b080a036467084650fd2339436e86e70f0e16b48f18cd300f233cc08b847b055a33bc24f87af07a614fc20f45ad89221b12272c0130206043c13d849909ca119c23584611c2d004e081810f04f61264324864b080a040c2a480130b5a33a4303848519e516b62a4801305c2043c081827b093209ac3f8818508c2044430385ad0ffe38bc2438e2a8fff12042348e208223044470c45498c1e10b42904013820609540688103002609563078ce88027040c087827b09320b841358461103e11a470c8dc70c0e38842e982ad007201d403487f10dba061439787690ef21ebc2d682550bde387400985490ffd207e3078e24821f32c40818ccd0072043c06882e100d21b9c3c3826b0fe20614324864b05c6119c2358d891b0a0f74203805908ee33fc24f81870aba34e46a845cf88f2157c1f5410f8c92192c1648427021e10d42e741038c0a040a094c051023d040e65d82870862320c13f8d7505c60b7440f81291b120f5c324864b07fe040c2e085c5031a065c1188d5119fe35c401d80f500d2361c36f412980aa19243258128903f0a1c13f8d751b2e0ab465d843108ee125c641807900fa0b746c2803f08ca362440f8a41091e3242520c6210d66364c5208d8115f2232c1768494948306c45204cbb850e32c6164810e99070a1c16480d9021d173e1ff8d848a43109c66c84311c311396324864b080b016c203412f80b2047a094c3dd080d045e41e846519c904462348e2482071924325801d0a4102ae081814b0155040e055812905c20b8c32488651afa00f4081802300521c542398117029a07946fe810b8aba128c1f58df88207032405580ff0202356c32488651afa04a40118029005e0b7457c80a39a6a1884314832f1bda08bc6d1823b03d2028a055c10b025e0504078864910ca04a4097802300521c546418c990062006c32580ab1b1a33fc693803b0206109c03486dd240636646c9848f080e36242328d84820711cc32486470c9610146c2843502221fa2055c0f10c9204a409782dd004600a438a8c831932040c018801b005e192c2728cb1080a02aa088c6e70f0e4d4c28f40ab88e6192432382c90c0a173408880ab0dba10c45c940ab8c8e19242e6847324061de465d85a50c4a18843ce82f9024a02ac0d781ad0be2173c2188647152532ee2d2845f1c4104462d28110996304a401e847301e200c400d802f0c92192c16e82c9084e01a436e920323e6101c30285c5046232c46a68d2b0b620442658ccb11b5236642328db7091e36aa658c23b03d236640228e211c8611942478e2e89cb04a401e80f1025e0b7401180290e2a320c64c8031003600bc6a18cbb0dba480c2728d991c6e123c2e28e25046201ec1eb8cb11b5d139623986490c8e192c2028e1909ca173265dc1290062006c324864b1726109c202842d1c31326606c81571bf1320e323864b0942128c28f412f820604a4031864910ca03c41708d91007a04bc17c813102b6351c313812522721b8c641806901b2183c7194c83825200c400d86490c96109c202860f1c3610d4719462785f202ac05081ad19ba)))) (q (q (ReplayFast.packedGroup 6 0xadc0178bac947b4a6c49cc2f9046514fe2118c82866706242d883330a7e3bb2389c6f71236391a383c48f1df516762118efd09ca24e4723446388fa0d3e3628efa85eb0c44066412b804600a405d80cf084603342468efc815302a414f802f045e02a417a8f03056604aa17ac0a9053e00bc23142af91f216741af40a9853e008c014802f01763bbc15182a91de63bc4054871504c502a677782a91de20a7c017826905623c0c2488efb07ae124c7808023147a3bf41548ef105463bcc1578ef7015203c4018801b00520d0417a8355069e3bac0ba871308ca3be43838eed03d21b0c01e83cb1c8d28f61588f030176123451e4ca389323ba2647c5d31de122ee15884e90b6222ea63cccb918f1101e0d68423191e326436e928d23c6480c092801108ee1f6c15585a5080d32662119354991f06b40038003007a0494776870d13961dd42d287da96f311ec159925c87b73bdc0d6813f1dd10b5e01f83d3090a10ac2d284210eea1b9c30782d71de505b6218848507b606c40d78ef71dd22de42d2816c96f310c42428b7902db108c0a08eff09ba157c0b64b798b623bbc192886887b710c42118485055a01e41ed87af0df644e436e87751932323c2d88eef139621a477682f9007a01ac5bc8ee909d22e549054c8f80f20ab424284230df61dd43d786dd0862323a64cc4230df61dd43d786dd08621694647d2210fb531262149258969f33441188ef103ce064e156819295d73344777462780f209b48d445b384a2206a211c0d909e102ee05d8626834b10a4148416d8b66108a05dc1a51dfa11dc05d8eef09ca06cc0dc81b71c8e3bac7808ef701b213a40b641a589e206940db8ef6834b189c05d8eef034a08f457541a581763bbc0d28d4f1273035c5754805998e09a20ffc6dd00dd062606b84f0817706d405d412b8c0e3bda05dcee9036e3bdc0dc8f0103663bac06380bb046208bc64c85a505f23c0c3ee870b0f4a201205dc1b71dee06cc775812b0192031c06080bb197e07fc0fe8ef106be0d1c51f8189127104ae27281a5018e391c0958cb919a208d47768b4f1de20be411f89011e0601e41568ef31dd2183c77e847701b206cc6249126825704ac313c1b51dd104ae2dc8f03090a391c313812b03723c02313c0c7045e07d47768ef50c4e170c19f46279c8e3bd411f83cd1de504ae2748f030b4a069417c812b0e1a1dd4647842500ca0034008912705660ab43138ef69933031c2314b4f9dda08fc5a74c8f89d2108a641c60f1df931ee0068ef1084a16946684c7998f23bb2622c91500f23bc25d6c2f9045d25564aa8b9f8f5e00148e84b9381b20e0a5c0c0eb1de5189e3138ef096fb13840ab8efe96f30adc4e5823512023bb25a7c6051de52d1e2d28b471dfa0af477882b71de60b14781829f197a1e942f880cb018e1a6c3518f010ae215625a3c2bd1de201e415b8ef3058a3c0c14f80cb018e036c23d86fb0eba17c434d86a30ab63c02007c1ad06020f5492e929b254e003c11543d58012002c1ea4b39858614847774b33853e0adc15c8eef1dee07bc18088bb8456472445d4971852609b411f897096630a8413682d293cf0f04493472b854209b459889e70e551f4627487d0960306bc774813d05b70b6c7234aff86aa355257ecef525963bb2575c60f1de52ba602e80e701992b7e17c83250fba3ba2520c43108663bf42b68efe903f137440f42ab80f20aac92e4a3d85460aa47798d8b1de1240611d8ef5063a3bba465c3e1173d21e60d688579dea0c7477445ef853e0a8415182a71de23bbc5a78f0289c70a8c06d849309223c0477d807b08ee1bdc271925724ba06bc2f742db8dee3bcc06d823f007a01ac36e91f310ae3bbc15181e907a2089478182f9092612447808efb194606bc0d582db1dd1215e37b8ef301b608fc01e806b0dca1d1436e91e306ba16944008f03092612447808efb10b613a426e8ee9103f050477f48019de608fc06d82a719a20b4c1368ef08fff03941888e470dee08fc01e87408fa304cc77444e390b617bc27084e28e83036403546f7886210bc2718e468bdf04f477443778a423bbc0fa80db0fa6495c3d2848506ba16946688cb91de20b0c65e8ef7035a3ba4119831d1de90d761ae87da85ab174c150807916f609b439c92670eba1d0497c85ef06ee0b5231ac7d100e10bb6156887882870ad4173863d04f60bb46aa8eef1dda18e43178e13019212442478f030b7a3c0418685b1075a3bdc35181c713e62d0419a823b0286391a176c2ed091e384a313c9150c0f0c5c77a45a99aaa0d543ee8eea8ad301e46bb4549847208f47768e470a7f14843b78efc8a430f44278ce4709cb054c77a44e39dfe056477a43d181b60ac411e81c18862246a0d4c47703521f4c92b83d1084106a6247808300c2069415380db08ee17c434d83d10842495c3c2849f0aba15a477581a9034e3bdc77482c3064a03340ee81c087a30f4441e4499827e3bd2203ccd11de10d761eb83d3197e28f216dcb791dd509562d883d3090a10920e8c0cd0b320744186420184023b5421890d0840310a42168ee0838f2bfc5c08371167105de5998bad06e22df209bc13715fa0df45a3413786ea0dcc574411795fe0dd41b98aea822324040bb40ab8066080431a84068027004c05180ab0296055c09f8c871966095464540ab8026) (q (ReplayFast.packedGroup 6 0x3c0a084c2a3084611cc05c800d01761484781849109263bec780807b07ae1bdc08492bf0f5e497412886dd24ae107c3e884dd05f23bfc65e83231c8d04260d78ee909ca207c723810910b5092e16484e305b507f61648f0309263c04211847303ea07f47768ef105422c0431341f188460b0c15e82c51dee3bc478181ad00f22de2096cef505f20c7418b8ee9080e3bda054c4851dfe0a9c0c4843301523bc403c80f11dde152448d40f19dfe10cc965884f1dee0c7477484e1035a333a054c2a7031202a466885491ddd02a6219891b15d5027e16285b910cd01160ab8ef4804701140118ef0808b480c48a82f9064a16a4774402385860dbc1eb87790ed2478c397848100f61fec2e9802303122dec3d78eed19721b6c2d283250be6109477481a70a59008e24085d30ef23bcc01185a50bd9008e2e982c324061cbc00680bb10d208c40f382590682465c56f8eea801f0c5477a400d806200342398462801b008c01480bb001a3c04078800f1e06124c0668311008a03c40068f01013e139437b8e47015204263ba86e700dd02a637b800f1e060034780824b092600c442d834e808b003c78181091dde00347808023005213941308e47047a3bca007c25501e200347808023008a3bac0968ef303e23bf412584991dd20424777809f015216c40078ef70052139464883c50dee391c24788d7176a08ec77d87731dda1e9413d8c8f0bd90956078800d1e02008c0228eeb025a3bcc0f88efd02123bbc04f80a909ca1c4a096c1091dde003478080f1004600a427285471c8e0f4477e40f18496042477784991dd202a407882f51e0616c40078ef705720afc7798ef10a922ce468b8efd0e4e1dd465582551df6117477c40f18196092c0848eef001a3c0424c8ee901e2028421181891dfa3bcc34f82bb056a04b47818ef10e1616c42d942f58496042477784991dd202a407882c705823bdc77881ad06022dd2125c4991dd22df477a41098212092c15b8ef30312126477482c31dee06b45a3424b8212126477480cb001a3c0412584e11dfe15bc895424b82120adc779818909323ba41618ef7035a0af47788079015203c40178a3c8213011477581090062006c0118029005e330c660822f046216dc528412b891e44aa04fc023005202ec0678423019a122c77e400d805e027c777800d05862eb404f8eef001a0b0c24c8ee9035e13a40228eeb015203c4095929b00f208de57f8ef0825700bc11b400d813e3bbc0178ef7025600340c48ef3056e08de25981078b4a08c2006cef7049603c424c8ee90256482c38687752456027c77781af09d201147758107015200bc94d82ab001a3bc421282bd0b4a0bd411b8f03065e19ac351890c849703c424c8ee90256482c38687752456027c77781af09d202a4125929b055631ea125c0451dd604246618cc103123bcc15b8b8b0b4a12ca095c09f1dde32c4779818905f2126477481af005e08cc5a3822e813f0c1c779812b1e0616c419984991dd206bc27480451dd602a405d824b00f2027c1ea8ef1001e0be477b8ef507820d541d3433389323ba407882b505723bc477b83011976482a125c3071de614fc125412b860e3bcc24c8ee9035e13a405480f1057604ac5b282f580620bd2183c30709e105d62d8854902e90c1e0c484991dd206bc27480a9006208f40ba85b11e06092c17ac07b0b5a3bea125c4991dd202a40d784e901e22d920bac54b12161092022c4991dd202a403b83071de606240228f01090620720b0c6031df901160228f0302c23bdc3588029060e3bcc12580230176062417a8453019905861838ef302c23bbc24c8ee9060205d2183c0451e06058477784991dd2069c03b80a901e2008c01480bb057604ac17a80cd01de3bf423b8ef5103a449c78082f90602279c77b42f5808a3c0c24c8ee9034e01dc05484730922124c24686fb1df63c0477e877507ae13a437b841e82eb092c0c48175004600a405d847308ee0bd2125c189008a3c0c0b08eef09323ba401880cb058e3bdc180846302e901160b08eef09323ba40d38077015216c4242804504963bcc0c48333068e391c1808cc51ded092e02280cb02c23bbc2d884991dd202ec15a82b91de23bdc0f78b33060222ec27083471e023bfc21183071df901160b08eef0b62126477480f1004600a405d84eb008a033c21181890966033477e8ef30602122c2448ef71dea3c0477d83c10dc21b52022c48502c23bbc24c8ee9034e01dc05492bf04a2092c7798549066601145cf8e468497126477481611dde0d1c77a83011dee12140d380a900ee4afc3d284eb0b6202ec12544eb890a058477785b109323ba40d38077015203c417c91270967126477480f1004600a405d80cf0846033477e848b09123c042598efa82c300bc0b0859d031213ac779459d82c21674017893902e9167601180290176121423b8f031dfa0b143844161805e05841618607045d05862ce85a51dee16e40b08f03068f12140bac4991dd201dc0d380f10152449a0b0cf03090a126477481a700ee02a40788031005e02ec17c8cb11de60624117891525f24afc0658ef123da1e941a386c51df6174c0ba85f302c23c02662c2b9057e3bcc7788189047a15a234fc4991dd2008c01480bb0d3e03bc77b8c7506023bba65fc3551de132f60358005044932ee8e4881a9963) (ReplayFast.packedGroup 6 0x391c00780071dde3ba40118efd054608f40c480bb123612140ba8433004215a42748eff1de23c042b6848b0ab231bc0454037801e001c77782a309ca391c11e8189006e3c0c2d884851122255201bc1610047003c0038eef05461394723823d031202ec1e88109086211dc78180231de2020416080cd00be3ba40358819006d01ae0d680831ded008e0038eef09ca391c007823d054611dc0c484310d9a16941e88f030212008c77b82c700d6020c774841900fe3bac0d58f010d6217fa041c2c7001a02ec6618cc1034e3bac03f80cd0c02063c34c819102f901ae0038eef00f211dc2728e470862003c151823d031200da011c0071dde01e423b84e51c8e10c400782a3047a062401180378f5e07fa011c1ad1945001e007818909ca391c011829f058a0af41618f031de23bdc03c80831dfa11ec218806b1dda07d41bb80070b4a17c42f686a30ba63c0477d8ba30352312477c400789ca391c007818900460a7c1628f03057a3bc40418efd086201ac77682c9000e11ec03c8ef501e219f44d885cc800f008c1628f03001e020c77e82bd1de201e41618ef7053e02f40c484e51c8e109c0358eed0152109c23d818909ca391c00385a5109e027c0fa806109ca391c0068037007e00d477c83f7042d001e0a180068153003c0b48ef909ca391c0078ef50312008c1628f03057a3bc4161842700d63bb40418efd08f6032c1e9844f0152213c18e831f1dd207c492b841f09d23c0435a862a8153139472385a50fb6051c92b81f11dd1020e01182bd1de20b14781800f031213947238083084e01ac7768ef5089210fc77f8ef905ae02a2035c03d047e01ac37287451661020e04180fb08ba3bea07dc023057a3bc41628f03010612141618ef7001e062407d82d51dd905a62728e47047e3bb407dc1f51745020e2728e471df210b40418023057a3bc400782c901f6213c4b88eec81f713947238ef9085a00fc0418023058a3c0c24282bd1de201e41618ef7053e003c07d823f1dda3bd40ab80a881f706242728e47013f21e41c1408380460b147818485057a3bc403c82c31dee0a7c007818909ca391c2d2822d013e3bec22e8ef9007e0f4c21680830b05027e7818ef100f20b242728e470ba60f5c04189c3085a3be45d18eed052609b44bc40838b4a12140c484e51c8e08fc7768ef517463be421682d708423bfc92b814724ba06b4774402380c2003c0c484e51c8e02ec6618cc1013e3bf49038efb00f6008c23e83d7047e180c7768ef51e0632e496588db063a0c5418f82a70b4a16dc77b8ee90c7e06b492e925708421fe42138433085a3c0477f8ef9148219f42634023813e3bf403080bb00463c042458877019a3bc430180828047027c77e800f09ca391c01184330c063bfc781817b054e0f5c23e807b0312003405d925d24ae03ec3fc8251084903ee153818909ca391c30686dd0b4a31e2011c47d00f6027c77e800f0312139472386031e060a9c011925b0706169401e8cb91dd9008e2728e4703623bdc01181fe813f003c2728e47017611dc04f85a50b723c0c1538143000e08fc7768ef506ee4b2c46d831d0be23bdc77486a3035a3c0407d8efb091e2f1a003c18909ca391c0c18037000e00fc01e87db1df23bb43b985a103ea1d140f982148287139472386dd23c60d7204fc00f0592139472380bb19723bb401e823f03061b943a28801046207f4433400f801e3bca041cf030ba62152007c60f001e139472380bb1dfa020c77d809f1de2020463a8eef0c0a3c0c63f82b1038216bc11d8eec813f05a477e816d013e3bbc0a18ca2813f05b4123816909ca391c77e80831df64aa43b69255001e02ec03082b7081a027c63a886b1e0601fc15685d30ff63bac07d816b117d05b60418efb09ca391c77e8431001e02ec0b68eef056e219c04f8c750b8a2e9c781416d82d2139472392a90eda499c0f782a901f6181477a8f0307b6064c15c931a828711dc2118ef507823bdc1ed830105564a9c40d4083801e02ec0418c751dde3bf42728e470c0a3c0c15881c104763bb40a182e116460b7a0a1c6051e063bf42728e470562070411d8eed02863bc40b68f0108ee108c0b488ff08be3be20a1c2b51a5d003e0b484e51c8e330c660847304b21a4c34b827d05da18143078f031dfa0aec777856719d60b6c2dd85c50b7e0bd477d848f1e0205b47788143001e18fa17ac4e51c8e10c421180bb2552495c3c2849f08ca157477c83ff0a66079215dc26b08e6139472382b1038208ec776827b1de205b40f782ba83831394723842303810bb6170827c85b7245450e829a84fb235c1e68ef484b3330c660827d11ae182c12c427d8c1609ac0b4847309ca391c6618cc10c0a183c7818efd0d3209f41428ef11dda07ac0b682bb85da3c042e9870684b30f1c77a418388621d020bdc1af02823ba20afc4390abe057c3a041698c0a3c0c0b485b11ddd05a664185a519a23bc405d86051e060ab403c82b710ce139472389cb1dda00f411881e708e60034211816d1e02123c3058efb07ae174c12c88d704d633ac5a7836306d61ccc39c926702f61b0c0c192f91dd605a43fd425989ca391c4e58eed007a0adc11881e710d233446618cc110d626444808ee91dea103c5c586af1dd509568c5823084a3215c3e8424b88ee10a458241099dde0424776824b0a42))) (q (ReplayFast.packedGroup 6 0x5d4548851b0a222b645578aa11af61e6a092c18315b205d454886a7024905ee321857d03f620ba07cc175152201942978aa1157614041f683c90f221fd48c18ad3107603e20bac519094a01942bc852f1542172c56c85c50b922b4c7168acc82db192c5784125949e2b6a07cc75315b501960c18ad9155e194c3688065094a03e4548406583062b6403281251b7e2a82092c065031e2aba07cc1830d4e2b62032c18903062b640ba817b02da1fac3c990f70fe62db43f686110592190429b899101f2064c2a78abb15b62abc25a864f22fe13b4242806481f326440c4818315b205d40bd816d0fd61e4c87b87f316da1fb430882c90c8214dc239854d155e2aec56d8653096a45fc2768065835a22540328ad30b4e16c420d87df0486090407c82fd007a07b43608705024901960d682b3112a16942e285bf0bda2a4456687d30eba4a9c37d8065048a090c10483010455064e4c8818315b205d40bd816d0fee1d9c3088893112e0b7c38a8a7f25de28320c4c18315b205d40bd816d0fee1d9c30885371126225c1a88adb0a9e153416f871514fe28344c88d8f06de022c45e8ad314ae0cfc4348223207905ee5578897112606e42f2818315b214dc0c48aa109ea0d440bd8ada831317940c18ad90a6e063c1a88adb0d5a06220c7c897112605d40dc852f0c96060c56c865309f62a442e485c503be0784566899115a629fc33a87ed0fee1ed43b3886f07720ef450682c90d961844535859906e62b6a0c4c893112e153c2fe80088307172c5488aaf0b8610545694175955e06e40ba8adb0bbe2b3432185e10d2a14dc44b8abb0ab612d406581e114fe37a4401836f06e61e8453589970a5105d62a78893112e05d40bdc5fd0d5a00220bac1e102ea0dbc53f85df159a190c49a41758bbe2b34045885d117a2b4c4b38ad882db24a4557400b86ce002a0b5c239176105a62c085e70b690586046873b04f1051e3218645177d050e2bb86f8825b0cbc19882c304a904562be8e6081d703ac35b4109a2da0c2a083c42b205503ee27c892881e30dcc95940ef8b7223da075c3cf04c21ad2042c08504de0222067ca8d017b0fcc54240bb937202ec1f689be81770fcc4dc40ad84e609bc7f340a9852e1ada052c76d0dbe107c0528068814f0dc41be8b90813f04040be408380a2284a03fc101021d01ae035807f0a2e30ca03fc06b00fe145c49e407f80fe01ac29784ef0106145c24d8c4d189d020e28b8c5e80ff01ac28b8c6c80df185c368406b8c8213bc665406795ca2bda022c49111b100de3ec8c5e8047194c553400f9ada0d5a006c62f0c7a0cba005c2e1079d002618d8470800f13bc337400589ea2d2a001c2c719290006000800701d617bc7794001800e000423b8310800300040028eef0006181c00384e51c8e1b6c776823f1701000e00180370dca1d1436e91e309323ba40d38eeb0002001477780231de60024190832700163bb411b8007019e2cc2005c007062202dc05980b1001a330c66081f500d63be4083824a8013001c00180370dba1cbc24c8ee9034e3bac00080051dde008c77980cf016e1394723800d0176002c778800915f9002e64f81d916ed00260f5872a800700040028eef001212647748007019e1394723920f000600f48938eed05f2002a004c07900ee3bc457f8eea800b002400380cf00463bcc00283b3022a002401b400580463bcc004800109323ba400380b709ca391c05d800f000a069c0d78eeb1e020c4401b86dd23e60f4478189270d620be41d68911197d00de0038311019e139472386f700dd00160118ef3001212647748007019e139472387af24ba483c6b786dd254e00140378415044d003e24c8ee9000e033c2728e4700f201dc0538ef11dd60a248dd4009800e1394723823d1701000624c8ee9000e033c2728e471dee06b40008ef301de3bf40078eef060233740048eec801f0004779800f1dee13947238a1d1dda00f400384991dd203bc77e81ad019e245477882ab251a3262000c00f09ca391c000823f047a019c77681f51ddd000600380cf09ca391c24c8ee91dee06b40008d4f1ddd000600784e51c8e000401e8eed001707d400380b7045d000624c8ee91dee06b42728e47000e033c907800f1dee12647748007016e01e4000800b1de200dc77681f700ce011436e91f300fe236c777407f86020892033c007016e1394723823d045e3bba022c007019e13940338e46806f003c24c8ee91dee1394723823f006e3bbc1808842806f3114007cef7006e3bbc007807b1df601e477880070172330c6608cd11dea16dc33683151c2618fa007c4991dd206b400380cf016e139472387af24ba1b7492b8083008a01fc7798ef9001e08fc7768cb90b4a092a041c311000d01fe24c8ee9035a001c06787af0dba02cc058800d198633040228ef31dea0c5418f806b0ffe3bb2035c1f511950116272812d1c8d00de17c84991dd23bdc0d68007019e13947238d4f19ba08f47768ef301de3bf4004c0090f5e449c36e800326a9002600380ef1dfa126477480cf09ca391c03c80091de204942d791391df21b8c3f4402381d6001a007c03f086a1d02003c007015a126401b400789ca391c00780071dde08f415180231dfa01ac0c486cd0866011477f406b8b6201aa01bc0231dfa00dc035c6031e0500de01b85a509ca) (q (ReplayFast.packedGroup 6 0x5c6c14211802e0842278c0170b3113b600b88d089d7005c51f438d802e0e32178c01705e1139600b8c6889c7005c41244c7802e31ba25cc01715f112ce00b871488e3005c2f4440b802e151a16fc01705bd033600b80cc806b005c01a434f802e43c2010c0051806051c1a7802085632dfc35a4021881600160028021151a198c18d84c10562153c00b888108e10ac600b8f0b1aa60e840ef859911aa0ac447144ad8f822ea2002ca93151a051c3f2878d000a2a1a23dc8211146026a1a7c3f30fca25cc3c686170da20d3a20ccbe317362f3a205cbef17c212b45e6406f80de25ca1a7cbe717362f4a0bbc57d02ed0d162be82eb0cbe088c42f8c890ba10c56585831512ad05de175865f068a05da15fc26917a20afc35a42759a2209d43de40218042051c2058bbb177e2f0c1a785d908aa1064785440b8042051c205847b1d022f6a23dc3f3056230ec2e18bf088470cec890440b97b212c4205883b0a6e44245f6440b97b212c45f58bed0b02102c2ec8f0a8817115443a434f896a2ee2010c14700422f645dd8bdd0fca1e340028bc8804300840a3834f08162f0c5e2845510061e842ee8bc1107614dc29386171a41102e205883b0a6e0fcc2958bf50d42258a205c147081510662f28c70881712c41f9840b08aa15fc295883507a214dc3d987b90bca1acc8b187c70c9a33542ed83490d8d102e61d8bf087a3115420c434f8042051c5df8bef09622fb422a8c39221214dc41d8beb0ca2160498c88ee80432d5c5ae8b5516a20fcc010896285630fcc22a852b19121062062c6511a4102ce5e283f317dd021e0f38c1880c339846e48b4a80432d4c27a8b50802f008400b833d002e018404380b30cfd0306158834e802f005c4204025a07216c485d401790fe01842058017010e030200bc061113200842058925010e222421180c521ce1fd43d68021002e00942b185370d6e0f141e8847a818b222427c88848183008406280c1078634b21e4c239192d03ee7508e9304723ada04bc409250901860f0802080bf08ec7c2405d8bc6025a010c05d0792008402f833b113212cc445887f0a2a1464444865113c6220a02ec841110a12e44448025002e008402f84b3042e0cec030805d113203ec27c87f70ece138c263861e89c70ef443e44c780c2017411f82391d4512e6010805f06760f2432e889910fe0174252844f07d212cc445876300c90f261e4888e8967172443f449986d60a521e4c5c510fd017e02f887e83830f247d4416389f20702050c0a100d1017e0b1802190fa0084320806100be1264195836f1269126601084231a4112463298d208043008444c40c38e8e3e7a010c06100be00841008a430fc21e8c89080b38a3a21fa010c87d018603042e580b3075e12442e1802106ea376a010c02100c2237c5a288468923172c73441238cca19fa059d1210cc6191c38e80c10166005c01285c70a36048c29b80a91e16181430081e5042e24b43bf836505391206759842b1d7111ee030805d14f1118e2d8900c88b3129430844538a5e23aa21cc52f0af110d611f8ea2884b0f247d344238ca6195445342bb857e0aea210c53309b5106e0728155190a136a20cc835081f2bb42eb440d819e0fb454e434d991a0d3455a44078d1e15e21fbc0b100e109d639e827487b709b47874385809a0e1403880b7197207d49a643d586c60d5a1e8c5c9042d0f2627484e1219d0e162e48384878f046426b43b78d6a156a1d6c1b703c90e7e0268216870b013422c4377837215e207cc6b701f215e2039c33b0cce01ca029c053042d0d7e2548610801f003c1af435d810223ea1aac4df01ed0d46218884a869f034448d434d95921514554434790a6315a199c53b0a722f52194c38f064b0d841ab4323932a082c50842618d6a098435b42a180f20a8492e43218cae14ec354410982120ee218ac16506290c7e48789f0863b05dc66f89f0862b0dc43a6817686232cec5af430781ca05ca180d009210208e481c42fd80fa0a4a17ac38507590bb61188cd1056e0a4a16dc031003e047a16bc00d0586080216ac37506e62912162c97d14dd0af61b8893482ef0dc41a6412d8c7604b209bc13702ed0aee31886290c6e18f440242b58b2a198459e411d8fb2313a08cc119023a00d2155cc6522b103e607680f882d3195c0b442a98cb23c7212dc68304b5090e0638242834b11dc0d24281850245ca14bc0e70c690a26068892a84fb0b84381427989ba227a120c671048108de2f0823680ff062c03f425981c61702128c39f0651092e2f0882a848b177c73a4243872e2a62120c64f0de908de1b383b6845f2f245ef853d17ad08b6109821703ee1642115c0df0b81089e3208abc844b037c6b940f7834e03da10ac1ad257d082602a83dd08050806317883083ff06c435192d283fb0804219842f08563b4a0f9c2c3046901960328ac503062b6455784f90ca6439c3fa87ad136e2aea0f8c5e1012d07be29e83b083db17d445541c1a2ce24a20d5c53b0e9d06a62be882e832719641b987ef102e1aa20c7c75102650626297850f0ea202be45480af09a905d62be8ba8824b192447940f9891a000a032c893112e019409280f915b2367c6a984b91e1503e60c48065024a05d454881e101f229fc2bc8aaf09f6180c35986b90cd60dbc37f418989de0194092883b15a6) (ReplayFast.packedGroup 6 0x3243a4830d09d5152e33883e28a07075c1f1c7a318d6090431386410b921e341f187fd1a42458c30b86530ca2140c4ad854b182d1e8e1208627083219ac2ee80090f27348432986511205032606483a52256389a3c6c66b073a38a445e83150926154a1f1cc2107c5140e5b5850316a51c9e2e48c6b1a42194c3288bcf0a022ffa120c2411a411b46065918c825b18e4319812c8a4f17240ea86270e4e22ac1ca86a30c0a149a351c3370015149e31386d103c21c9c3c686a30a4d1c9e36881e11ac622b2351c7270d4519c6338806c8da316fc3684791837211c2368c6270da207840e6883306e2154a368c2410da11e361b08e3481d70e5433580ea8f13358c54a4785954e05944a3477fa0123b0c11f90808ee71dcc2818d58822f019c0538415022d1de634b829c8ee72aa427d8a8a8edb4004818823920f11da60ad81b502651d9e221851e8ebb1724036409b81362bbc23d4753944240023a7c60303f91d3603e84350e4223222c8ca190b211d268a1855305ce02fc0e84747891a122c35c4743927602344bd474191ea30da2b1c5631a210bae3e7874913e104261758108861708e4185473b84161b82256c57f124612b239cc3f318751cce3998b1f0cba2cda399c65f0cc230b2397c08d14551cae11181651f7d02ce37a80b28e5324bc41c88c110e2278448b4305860a44c435a472789f6140c47e471d8ca6194461345b58afa16d2102c6a50bce248c407409f837a081404f47158c8630ea04fc9690e26027a0ded145037a027a389c0c704c606f2385cbf508aa2f720dec357037a4512384cfb1085a39f2383c1b5015d0476383842b02391c1e764843321851c0e708842b085e430237fc0cb17410f9e317862d07cd019e5ce806706fa2b945a146f787de2c5237ac3ef07da3042372cb1714ee0dcc1ba8ae28dc3190c6fd411d885a3b3a01bc7d9006e047429c8c328dbf177c2d146db8b42173236ac38d06d11b3e29983fe8d9b4a24996830c8d87177c2c485a28d0f1a1c36146c18d823a6a31ac9310c691b1e2158e9c8d87213476146c1886240da1ecc3d91dad10d621a8cfd1d2a08f47ff4435a05e10d47f746af9d2a10c480e46a787fe19522dbc9eb139a16dc4f946a391c622d4430882d13c22352350c433085e3a82207c40f1d45130e751843120a1103e216904485a3035c15182d10e864a349539300866709ec2614311944e1b3c51b422f862208bc1998be88073103c6884001807600e4000469f8eaa10a439f46558caa329476046878866244a337c45513c918d631a90a48cdb082c13a4655886210a475e463781964a2a31ac42d1d8518ae11f920e82bf00e423c815e8c4f349432087cf0fda32b433a461f8b02179c5d4460d8bc233e2305c63117a20aec35a460781b201a227cc8a107960a7227ac4f5152e13e454d45d190d223dc308458390d208d447b878888a7260c10589fc87371a040f84179894a114a014c02902f10c561cd831489ff1a0c2c14421871e108215ac653056902ae0fa80aa85770d4c15d416b854605aa276cc5509d9057e06c815e84a3031c128408585920212055c01d015508a606f8686835b06b4114416d8bc205b227ac4ff1cb1114e2a78452838f0d9c2f085d104f905e61b18031003613d4272825d02f2033208bc117038d1806328860083ff121c0ff46018ca6195458e45ff8ba20a522f9c8a500d917c606f82988bdf1154126808d1e4117b61b581248bd3194c3288aac865b19ac19b832c8bbb0e8c2fe88bc8bb70fec5cb45d992c245f22e8c71f053116ee29c8c588b6f20a44eb44198cd60e9420c45b386e637a22d7c4551d9516a61d285a8801b003412a43e387c62f922d6c0b50f4d1356325863f0d1213522d4c4a1094e03322d3c29500a60a621decc0109a90e4e0e280cc86e320cc24988aa8007077c00143458726033218ec59d15250c46117853b0a8a2f2a0bbc53b0761029e0bb8af302ee029c59f417786220dc459d8b10800b00142b4918702ed0c5617781c3037e0abc19a41838c8633d20bbc177151a29c432186850ece0ef44c282cb13fd05de2b48177151a29c432183630bc224d43f3836f22ca17943028593030505de2b4800500e629c40bb8a8d062a29243218371130a21444ff43158c862cfc57089a7142e082c165868522161cb41b790e901162d620bbc0050ad22a34039868103e2170c52f894514922a240b28315063a05da18ac31517190c760b28643063a0d1425a8b8882ef190c4d9899b1376270425a81768b3b349452445998c962d6a2b4c5691525160e0f881a28ad312445434567849a372a2b1c7b30f8e372a2acc34f09a903e607c86b28a97059487e454998820e9a2a3c0b7223d14fe29f854708ce11947964547a14211ac797453f9e6242ac23490a288430e5462e82108833153c35b42f785ee1ada1aec9bf13860f444de433187d21082178c66301f23c2a158c2f1066107661c78c5503b20724278837b0d72122c6214147871e0ac461f40cf8d6a18c41944005800a2a12010c20b10de0b2c3944005800a008454681470fca1edc3c680cf0b861062067c0cf1ab9005e00b835c81f3005c07c43c7802e0f1a130c01704c1046600b811881d7005c0754009802e0022296c017240d000e00b800283a3005c0e84529802e202a293c0171809148600b8b4889eb))))) (q (q (q (ReplayFast.packedGroup 6 0x81c21c8abd1546029c25884c500c904be0188001159e2a4c18385a10e9d029e21c8aa300022a4c1f68579157a12c429889511ace019422a8c391006061c3c0846e806304bc0188acf0872000409780310166179455e83d100c900c60008137150e000430284070af21a2409b8005038e170c349843900620dbc163818f014e017c09f8a78814f00141a480bb137e271c4e0857d0f4500c600086050af204dc00281c7087214c434b815f0062029a0c7c5d10cce1ee2053c5c30bca1d4447b80a700bf017c21a40a781760d72018c005036a06ec0c7801b006213940f08751014d057e0008605026e00140e385c3038206d40c7802f00362d342bc853103be04fc8c98a7902bd071e2bc85310d2e1a4c07280dd00e20a740f08153027a1d4400e801b0cfe18c454387130752029c0e0c1c1084904de2bc80010c0a10e41ff85310d2e1a4c0fe80e501ba01c414e81e1039e054c3a8801d0032006c278867f0c621c4c1d4870300ce04dc372856500c904be2e3843911c216fc5a680010af214c434b86930c0a2a4c097822b06860a744c98951141e10d4046842f0866394a097c5790d2614c4000860515263cdc0fe804581ba054c29f4001838e104c2bc8499008a14c411584c304961a5c34984390aba18142e4829d0432172c223812f02fe3a5c80c901f000211f41f541c78af214c424c822b09861a5c34984390c0a092c2e4829d0b9605fc0e344138af2126402285310456130c12586970d26109c2ae84dd0a161e548f187fb10b6104c302829c882717242e5817f0826401224cc1df0af214c4261824b0d2e1a4c2ae85c90b96113c28181530c0a0a740bf900b2006402426e8498898718142bc85310d2e1a4c21c85c90c2a084c20285f103ee085c026844e855314f46f282a8893310ac13c87710f2e142a1c9c48b07250df62f084988693190c3d6431d896a1f6212dc6a1098505fe0bf8992838f2a8c55e8597159d05fe5db8a0e8067007c01986830d021e4418e834901fa05fc1d4887306d2096c30a91a30d161a242e385f3038d0d2600f8031006638e49c5869e863b167400f87910d021a0c01880330eb20c742e182330e4a20741be8b0913362c345888b0b0bce195c3ad8605268e2f4439b91990e6208e438b83490e9200e42928b0686fb007c3c8803304661c945478683103a1a0411189c3138e179c1be8e150d561bca40ecae1134e088c5ac47918d021a0c03880b90eee25d23acc68b0d121a0c2e38bdd0be625643c886330d021d6440580710de316fc57740f18de203c240dc2ef07a920663218a8c8d5f1abc2178c14868703941a147898b8e17243c48a928ceb19d48ff865117e505be0b78a7082bf3aec84e8f2b2132057c84d4817a00e3b0481b90b704762412405c5c90bbe202c2d191a107961842405c76f0ef618420f4c07b08fa49720b5c1e902d608e461e445388a629ea2f6c11b066317b41988c6a84cb068c13247a58f4a2612402cebf1d8a148c73f40c1a0623aec79580c1213d099e0eb81a304cd200658f8b37082a2c3a3ffc69d17451ff62e380048ff7480c8f184e909062e546cc405f80be1fec3fe823909c239b23fec4e11cd51fee11f823d1a811fe60db81b91aa5017e2708f7d00be39ba0e0c4dd03811fde4cc89a28feb3abc216906e8fe710cc2158eb28fdf450c5cc47a38f4646540c189df0a8a27523f5c91510d20a4a389c71302fa25a20ccc0b703310d3e1a784d68fd310bc75b42f383e623dc8b242e585e60b923efc48320751626519858882c325640b08a1e8b1327144e787db13b50586165816087cb16042f443d987ca10c41ec420d8bc6162410685a287fb18e41fe834e8be317c42ff47db87da35823ecc53910d91f4e47688d70ab502ae2ef8907015608c23e8c58110d91f263298aaa856301340a282b08f7308c451782548f5b191454e471d83ea1c723d3c4551e811e9610589fe8c3725cc30d818281d70d9c07547a38cae19644eb400d8cce191c006832a898b1f2426247398c861ce22b2c4af09e615923c9c4710531185e5638cb51545152e335861687e70fcc2a5479182ca2d723c2c78f00c91d263218b248e3b2d344e586108e0307740e346719a7a019230bc39d119d0bf604082fc8c2b00cc6d341ed842607b2305c1bb02b517a62a28456898b0fcc2624411811a1042125c24b0c4e182c1ce8d21011617a2305c0650c82348430b865314c62a9c3c28c388bdb1904782861519e9152e1f78bc08a0703742e0844e8407080c3054351847a0d42159c6810b3100260e78008800f001c60141ff856607fa0e3c2e1038d0cb61ca832c86a311dc1a8441b8292106a0fdc42d1c3507b60f6824b046e189c41983710bba1e420f6c24b0a06152c0f681fb018a263a0fdc1ed03f60314505454b8a9634944bf454b8a06152c0fdc20b03f5152e69289fa8a07092c064850303da1c7469045038192349452945018b02115e25a886c866313bc19843e39966378c11f8d908497358c6bf8d2084530e2435141fb8c8207ec6888064834346840cac14f09b501be28083ed00dd03262df85c90c4e152c340850307c6177c06481f10bda238411485a30c7218ec2c3870106d630341258093032a068422b803484531a040f888e106d63034114824a8a4f450c00b40c98a060f8c313854b0a4e177c3c985dd0cd6) (q (ReplayFast.packedGroup 6 0x3cc02e903508fa01ec1a4843d0aee2e6404b903b035e023e0478b6480ef3e1c00a90371b4636944068258802b01d47a980f300ba40d41eb807b0692119c2328f19206601541158257044a06140ce8fbd034e01dc06c80db1d3640a40aa827f050e40e48128fe909c244f40f5801480ef069c03a8f5301e6017481a80770e0a48ac8f681e902e20a7c291903b037211c4249903d054e0ab4814827f204901de0d3849700ea3d4c079805d206a11f403d84d91b32138481d90390372055474d86c1007601a403b813b0db9047e02e821881ef112481c408f8c1e180c094405d811e03dc81b808f076e023c093805d2066047c74d8c350dba480c6cc903b0ade04aa093c0751ea603cc1db411f82aa023a080cd9909d21c343ba829080bb01740a18f1880bb023c22180550692464c12b83dd1b4a100402e8208811f047c78c810100920d248c9932d207640e426e810100ea3d4c0938fbd01ea0614047903308ba40dc217818a82034cb481d811f1e3240e42288da31b4a3a6c080819701ae40dc8148433038e06740cd8542838f137403a8f5304b2092c81984bf051a09e2093c127265a40ea093c11f1e32063408f8f1908a2049c81b80dd032f3a6c06c8100824f047c78c818d0f55047e0938451023e40ec020c45b0081049e0939033028711740204127a07204f47c384e100ea3d4c6d0842b024e11ac0a1804111e212141014143897e1dc43cb91690a09049e459913b04f1047e74d80d1020340e481a80751ea63a6c01d81010b9e40da080c4891d36236481c80751ea600ec819843700d21b748f1827881ff19cc03440d5895614bc1ff4041a06e0d6c07f903701aa01d47a9804108ce40d41ee883d206e11dc81c842f2076157c1f5849f1d361e0c3fd813d1f0d03fe81b835b01fe0d242228c8481ff40dc74d846b20661b0414486dd08ce40d407f88ff207503fe3fd83b681ef12242248142812f0d245cc8b02811f09e452582cc80eb049c81b808f026a3e1c03a85710fbd01d603a8097207203dc819842b011e157427082910ee21e5c125850a81ef049c81b80972072468474d8433012e049c81b91a11d3601d412c8f1900b240e414486dd0dc6480c3cb8197097a047c07f81011f0e3ef427080f6832f025c81c808f0aba24cc1a54127812e40e42178075011e15740a48e9b024e3c6414486e30f2e092c212850a8317111c5434127869201d45954097824e062c81b80972066133c04b903300ea0d242e0870f06ba3c620c5c577011d049e28c808e812f0afc03acda51b46023c03a8f190692014404b40758292049c8198185011e062c0e581db1f7a0d2c0d380750ae215dc81d903906aa1c148f68b870a46117481a40759d36034403a9037032e11dc09d41979d361b7436082888277069c901813b0f5e1f7463b829f06f20be41a083a7206104a681e82a72051049e0478127207211ac2bb9036824f0d2c270808f02521dc40934129a27203dc0c58fbc824f221c13c90370ae240ea047c129030a049c1408427032e3c64225860f1d3640a404787f0833f13d430b41978252067c0934129824e0a0c09482db1c1904a60e38f190506065c0948127038e3c640cfc051183a1c8c6d18da5033d04a607f8128838f104c0e39032832f40d40938281084e0d247c38449089640e474d84e1032e04e41fa4197882640cc23481971e31104e140843f024d101e24980cc824f40dc09a8f8708ee053481c84e1080e40cc02c8283024e069c7de818b1a95049e0a69039206e0a04213913d00221b740a486071d3500468f19203083e0044093440782920a040a688f4857f0d2415f43f596563c62140c14d20720a0c6018281206644841fa8413206e119481a848f0c450fd681d9039050240cc0a481351d363e1c21b84df150d0a061a48059080e40e41fa903b09ba0a021fac407050640e46018413206e10bc1fa4413a242122c31144078506147c184c5c707fd0a06543843305010a0e2039039050640dc217830907eb109454343098612101c14186768613109c2039039050640dc25e834909960fd42238e9b08263c641848b2a8827104c212c4e10695104e14486e30f2e09bc28290350abe20f481d4407899e40cc14190370692046c15fcb2b057d0a0e1419033271640d41a4811b165611a478c4283887e0a0a146cc470a110a0e1a484cf2072134402c8da31b4a25840cc8b990a5a40ec81a84dd0f32247c78c826f050301c474d426f886604e2133c43309c204e63398288811f09ac1378273204a099c7f4407787663a6c06c80771b4636941418827027240c4814808f054a40945c98a790b420a02141c055069222dc7f48257051a0a0c8148a79123240921dbc1411f0d0d7623383dd20690d6e2359032869303b481b80df1e320d240769037017211ac46c9032869704d47c3434988ce40d215fc46b1e31086623290348407180c81e41c788d240d20e1d1a30baa12ea0ddd2eb0695005e2638017076d063e297894a805300a4066817d04ba0d6a0afcd550bba080c1b88833057e0c1419a81c303ee11c411b4137a17a13a47d1412f8cbe195c59e40a78c8217242df911d0ce900c68289091047a3b82000c5790a62092c00085790a621a5c34984390bca00c410380a7060e04bc2e38605042617c41238a8d0ac60192097c74f0b420ffa053c12f0062) (ReplayFast.packedGroup 6 0x179c032412986de206a062c0c5129e172c54540c5818a2b1a092c5bf1581044e43787bf0c3d04462e8800681ff1cbc4ae40a7957a029c55840c18ace0192055c1750f7e3572053cbf700c9029600185cc811f171c3ae40878bce187c4728dd080fb228429f401180ca179c56e400f877620f2001c0030b920c1c2e385df001e1a5c29885750ae615ac00086110666078400886b30d7218c433581b7067e31cc8a281bd0c1500462df82410b8e003c00185c90b4215d42b9830703fa2a4a007c1e10006003c30185710aee172418385a10b8e0044359866b067e189c31a8a928023003c2df85c9000615dc18385a10b8e1e2431a814b09b6359c00880a515a900460088d631565004627d86790fda1e2c6b1879b1549003e00185c9060e16842df85c70bbe003c308801100762a1c3ab8d21152500462e38003002219242ef800f0c22172418385a10d0217f4147807d010e0cfc20c866b03be00ec44081d0810f000c2d0853e80fb177c79b40118006177c00786110b920c1c2d085c70022077c0e7803b09e22124463886111ce0b2c49f40118bbe003c30880030b920c1c2d085c7040e1d7404e801100771d3c0ab865480231d742e480a70249003e00185c9060e16842df85c70bbe241c5938011115e0a14167800f0af2055c0a0832b0c4e1954549400f800616842e483070c0a2c9c00888af050a0b3c01d800f0d6900ee00185a10b920c1c5938011115e0a143e940118e7e1d542358718801f18c4199828511da0b3c2ea81d7001e0db2001c5c70b7e04440018087002215e421c803b15aa359c052401183c2044400885df0b92184400181cf0b7e05542b98157028214440648ad500fa457c2c482b700ea03fc003407d8b7e0c0c45785df0c22192436582dd05160bd4055832b0c4e030456a4011810e000c08881e1039e077c08980010a3205540ab81410a2216fc2f285df0c9203244708ad50252023c3658b4d05ea01f4008832b04462002047c38711c203242df8b4d14f21622043c003039e0bec06485bf15aa078408885df0b9218442b58003039e0b2429b86490ab6235c3658087011e10542c0812918661b5c2f388228253195c32e8c32811f023c6184087950e021c5fc4003822207840e781df0b7e177c00185370ade04a42e4812b0d6a22f431686270ba20cfc4058ad50d0e001c03a80ff138904ae08885df03be073c0018537025218442a684b901922272094c5bf0bca13c40648ad5125e245c28089088007032409486b70d660c3444e8002825307840648111039e077c2df85df0c5a19ac2d185d1067e0d0c094860509e229e442c4129867e001c2df8ad500ea118c11d8992822307840e781df03ae16fc2ef84a30ae2032456a8129022237ac316866b0b46183c301833f04b20d0c35c84c703e60a4c53c800713ea1d0c33784168253383422e81278b0e168a052cadd014a2af2088c0c90b7e2b5456e8abd00ca16042f385e9156103064348111102e01d43a98431018104964e28a1f12b22e3c04682cb19ae058208fc5750ad6000430841138ae615ac000410595aa276c20a89c4820316dc4e040ff8476118a07bc6a511ca05a207acbaf12fd03761918ad081b705fc6be40d3864e0952052c5af00c902861118006812f016c20185130809023e6368bb303262e0a043cb8f03262d7203ec9f9136a16144d7407781260a6203aca051d8d011e0238075180d011e03b85cb008d01de0238bbd0b8605ec60440758b8e011a034c2470e0101763408367024a07740e684f10d7220542e4848b16cd011e0238c0a80930b842f08367072a0dc4419866b0bba06e40af8792808f34843298bfa808326241058a02807714c412540158ca204ba003c011027a3a6c0038433002a40e2003c0751ea600ec0208185000e017481a83d70272029478c83ab031a3ef407a81128083001c008805d206a01d47a98041206e04f474d86c10076036407f4041800e004402e903500ea3d4c09e8e9b028240e413784331e32216c12c877120661e5c25f824b0a11001e00a903909ba40ec003845b206d001e003805d206a1194819846704563c6200ac1410021001e0088141002a01d481c84dd2076001c00d876903ae01045a080488083006400881b5008201dc78c903700aa047c8194007a072137481d80151d36011c0eb9039086600440da80071152004408280751ea600ec0da805d206a0f5c03d8b4100823c6403e818d00ee3ef481b80f501b2047c03490330dba0f7c35e81e70069001e81c800722421542023c1d7002206d403a80871152011a043c011036a005481c84dd2076075c74d843300ea3d4c01d805d206a0f5c03d813100922d040208f1900fa06347de80f500ee40dc22780d907be01a4043803480ef44341d1840a809301d4023c2d92072137481d85512242067a00ac13d002301d47a98f8701e6017481a847d0692005481b8077206611a478c80111d36087c080903b01a2011c27080f6808f011c14887710eea44e437380a109b1004603a8f5301e6017481a847d009203741128155030a3ef481c81a70856138416680110df901de7c38015206e0d2403b8f19012e3a6c22080d1207606bc04780d3079640a2068c5711731023e04b8e9b02aa40e427080751ea603cc02e903508fa01ec047409780ba40d404b82672071025e06880751ea6))) (q (ReplayFast.packedGroup 6 0xe3c2f1887b05c201741cc807b0c220774278407b90f6027c00186490cf6178c340859900ba031c03d91e7046e0964140409f83aa192411c867a80f70b842c8827c80db0b842f186810dd601b407e824123d500b619f8284804f171c082866b001e1a04324802d00f6166c2ea91a3004d01ee3358137005a000c2ee800f0b92300c2df807b013e177c0af409f8056340c118832d134a020203dc5c900f600641fb407b80f6172445081370cd604641828003001e300c2ef814501d2039c04f859b0e4203241888a92813f177c03d802d0cd6003c34086490c7e070c2d1407b8b9200b4335800f0d021924027837e805b172433586810c9218f431d802d10162e1409385fb016201ea016c0030cd618ec09b85df005a051405c809f0c0a088204fc5c90cd6000c2df81a10b4207444c286490c7a003c60186810bba095457a8313117a027c05041d18cd61d3c31a83130d6906862ef81370c7619ac016815f828a02e403d402d801e00640168d03048905162ee866b019a07441b888d6826f0e940dc8e26824f05cc64286de8233000c3c641058006003c2e4851e81431d3c549409f801e1c9a03dc0b5016e003c2e480030b8e300c28f85bf11c203241188263020a01ec51d8ae90e4228ac51387db143d01ee601851f034210d201dc3f9024d003e2e482830b8e028400785df000616fc23a821b02be01ec09786110e3a179409b803b060e07f201dcd03007628ec0ac82b103d101ee2ef85bf001e11d410d815f0506171c05080030192168c3618ad5013e04bc30881190bca01ea08cc611169a00ec51d814502b228c40f4409f8c722da426984d70d2e027c39481188437171c10d42838142003c001860511ae23b4110c5530d6504de543849100f62b52050c00f08ea19a431685c90cd6198c19f86270c5e000c09b86690cc62b5433585e511ee01ec20a80a0826f172419f862715aa000c40582210b42213c2ea8b690142001c04e81e912c21fbc09985b1026d088656a8221200a42c475f81050b6208fc003886920f9088656a86d7082a1c2a03dca8717ea160403d400f801e171c1fd821b8b7e1b6c06485bf0b8e033e56a8a93082a2ac2007c00f0bf6033c0ee842082bf12dc38840cf80060bdc007862d0c9a198c2e486df1a422a4c18380438c0600ea007c5df0006031c110800f071e033a007c5bf1156177c15985c702be1724007861100861bac69086b915aa2a4c20a82828087000c3f7400f80860e6400786b88087183c455804305be003c3758494801f000c06385df053a1b7c59388ab0b8e16fc159815f0442003c690821a853b18b4359800f0d6a0e6445580430006031c2ef82b3228607441c983c108f614fa141c95d0dae0a0a063c0c701960e5c2fe837a80f3230c116403d80f200f20ffc07903fd085603c8214851f01e41c1428d80f20bfa145c0790df509be1378dfc850f02c464240178a9a005a142c0a115a90a0e0c28c1b0b4a276c1ca8399071e07cc58f91d70e562dba140c20d06d102ae2f380aa817b0fbc05e427f8a2e03da13dc67d0ca909e620a8ab8822722840894271884e180c0688f0a80472afc0118271000a172c55e42718b921ff45ee402380463482042c089010a09c47fc426f821a342a133c203073d098662889e904462cb212dc22314b1028658f80a113b500a6632802884af187c3e087c52382204c5b9408d92a20234507421b80ca254455e8a6d0bde283a03dcbdd17ea0c745f3407980ca1b4c03d807904361fb48e082571122247403242578b7e2232120c71f143216fc0704239800614d210dc21b045b046c33c42258c861a1210fc51b01ed086e44d85c70dd107260e4852882d716c40b5421987220d12104c6af04b608e411d87e9086908162f082e10be1080e982829c83d7216405088b083d30cfc29f41e79172085a0e5c57d0e75071e6858d0d0d3106fe26d804f0ab106f60dc8406831b165415a8c3280a707d40294131845a0a72091c59f031901060208aaa81ef0cf407b4113853a013411640f78246171c07b8aab131245d45269121156604c4501811300c904c61b382e10bc201942f384ac81ef172c09180f7082a261207bc1bd0b96171c091912122ea078409881bf042603dc0e3857d03ce13dc0e58223175e1b820f3c73b13fd072e7f784150f49071e20a8a8c837f14f41b382e10bc2019420a8205151906f62e581232242105454a40f7843601940f0834d01ed06d61b383cf04f60c920d3c40f08661b1a091c1e10246069c2e38aca834f048c09881a7036a13dc2e58a8e836b048c0d3912115ae190c70f8130834f048c55641a1897209820cec6431319046e08d81d70495046e27a819d0236092a0cec24b03420cc40ce41a18bb61dca0cec7c91a41066e335836312d60e744a48e29037e149c35a41978eca3b020c9c2391d1d06362f08212831710ec240411f8ae6047a03bc36b00ed05c642787ea825b18b409641698ca620da0b0c5cb0ff9034607680d082bf1804399403d807a18aa040c0810e99050e22384f8813f18ec04f413b82b20682096c625025904e611e82d0825f180c3f786b2824b2fe45fa8ad507ca2f72075c5a10b8208da062c4cd07fd01be19c80ea808f04bc5458131158e03140378046818b0314561812502622b1c2f6824a826303142e18ac2825f03142e28ac28257) (q (ReplayFast.packedGroup 6 0x8c71f85c503fe033c2d8803f1b660a3c66880d90249039e3108023094a109c03f80390026039c30186b3023238f46f18e3f090e035c15380f31a8e13a40d780fd052103ce18c810481cf008c06784a50231033e21f8e1a80ff01fc0a08dfd1bfe04d426e826e80ff37fc69a80390046191c32580cf01ce13bc601815b084e202466d82890dba480c1aa807f1ab5039e0118039019e191c3258dfd0892147a067c6490c9612941ff8069085a37c201cccb70206322c01c8cb309be04340798c86807332dc0818c8b035e008c01c8427087a329c274848305221dc489c84d902a2321a01cc6470c9615dc28f40238072044400980cf084e039c0b3810b1a8635246a38479088634ec61a86dd0dce478c3c381a5093e14e429e802282170504088813f1bf9039e01c811101cd033e01c8111019e039e64581411965033e034810b028210c46a140619c3210c4653403980261a3430885e5019e081c03080790c8e19246148c310dae00e2030c0130d1a1844067849d0222191c32584e91c6e32dc6f38db7047a0d4403c85ab026e01844e740cf8222004c34686110c921a443238127019e039c2dc8cd1052a03a42748d92819f0484323864b025204dc03c80cf139d04de324864700f227ba094c0130d1a18442f286490bea17142dc8069131a191c3258129139e15944fa41298c4218a43258627066a0dbc8d289d102d227da093c0130d1a184432486470c96049c2fa85c50b7201a407389d513b627244ec89dd07e2193c3b141278c8e049c03c89da824f004c32386490b9a0444346869101ce334414a81250886049c6498d8d1b2635e46ba8d8502ce06bc23c82a124ae0692093c6490081049600983e2822313bc325868f0af2191c0cf4103827e3282079c14b1941039e07380f3192608f46b840f3847e0f22073c013193a35e411d8d9c81b3004c32486910d1a07d406c40db81da138a06cc5a70425004e30280d90c92191c2e686250c4216f406c86490026183c15b80f301ce0a5c17381ed066e036a079c64901e60364034864b195e10a41c040f38c1e03cc06c80690c92192c08140f381b203ae2188068816701e405940d981b2044415c82b701d61884314937281b30f3407980d9194103ce09e844d029234d46fe84e104dd03660ea83c5079a109c34786490c521a44325868d01b235f4629821310ca06d43f18cdb04d606040e387f1030e356a06cc1e1078a0f34213868f0c4218a434886470c961a3408c8dfd0ece11240a681411be237e40e38d35065e0f4c23b80d901e60a3422f80070b4a21a208cc6470c96067a088c01322bd04163238627006d03f63ba828a81b71924323821301b503ae0098647067e19241098d7d01d301e40bf40698ad2170c54785690b8e019408280fd0bce03ac0748a8d00d22332082c065022226143e0810501fa187c52441118ad2171c3af8a8c820b03f432b80eb0ad2171c54688190afa044403286ed020a466c1238128822304ac07e40e981fa04ac07e86570ad2171c40c8065151203a40ea810481d315a42e38a8d01d2191c35d84ff017a0f42082c16f233503f607e8a9481d715a42e380ea81fb1ff42b440e98ad2171c0748a8f0bc203ae4ff8a8d03962612074c5c30ad1038603c8c110b86303c0b0841517f9022607081e101110386331866b0c4e19a456a80e9019202240708ab1159e2af450380650aca115454980eb03ae05fc046874a81d7129456a85e1067e017408840e980060222070c66301c22a8a044c08901c319ac31340c98afa160463140898112198c5518663156219a456a80e101922b3a070c5c9082a2a4a067cad5019315f403040898cc6067a017c38f18aa07740ea81e1183e022431883290fae090c0be80cd005e1d1c064826281130e3c62a8361187e1ad412881bc800b171c2e580050112034407b833d230e055435340898112171c2e58d53078603dc0aa8f0b0c06195400240899aa603dc1df8f0b0c8e1a042e3844307fe13348ad4085811202141ed8f24819313c440a40c7871e13b460f852081732bec19040b182b20ac2036c0790b7e171c2e480ce80bb096c4c9404390f6010c058805d04321a8a02ec5e305c201b4308805d0de102c62f182e100da1844021822900ba023c1b380b9013f17fc5e8807b803a464c101406d80861724114805d011e0b841b380030bc602c4106819900da02e413485fe80db172400186f8808717242e380c700da010c40a80c7041e02c4106805d011e000c1b3887b0bc6192434c807b0016055c0a5809e80f701ec02e808f0bc619241b3869900862054063859b016208342df85c7000621ec15d853507fa286a063c043102a02c4106849700ba023c2e385bf00f6000c2e4804706ce178c32482370b46038c31c86330c761a6439191930a6a092c0cc89610036135c56a826902fa13bc035801506b20dbc0d58b2913ca095c62540b180ba023c2d08259046d010e02185a1046e180c02e808f0b7e178c07080ea8087172405885e305c2017403d82c1011e0d9c43d80030c9208340218159029e228411b824f041e1a6404fc34f0a69010e021809e8163027c02e85bf0c06023c2e48aef01d61954050c307114208da04fc5c900ba16fc2f285c70006011c543822f02c6049203dc05d05c20d9c2f1827d053216fc047871f1432038202ec87b00ba) (ReplayFast.packedGroup 6 0x34c3c0840308da013c2188e908067005c01980110d6900ce00b866b0cd206f405284a511d205e422c854d0ba20cfc0e184b280530004359401180160dbc0368ddd126a061a005c029002a004417080430bc202cc1ff80330016047c08881530e7d00ce01481e305c2178401986110bca010c0088015016600a40ed807906ce17fc1238c3700c900ce01481db06ce21ec17085e1094612a42ff807b0da900a60088029092e005402180b300c201e403288350f761e0423640298022010c00a83ff0142147c09f40158022075400a81e1045201242a8803700860d9c17083b30bc209ac014810302260cdc1028ec5210617342d281391aaa001a014c3371c0100560f0806100220d9c17080430bc200540148611058e155c2e685f50bee01ac08c8103253200cc8f586c5013d01ae2ab8367022601a401b83d9099a0492014c0ed05c2010c00883670bc2075400a806b018e0464089819300ca09241c58683092e0dbc030887b095617fc24685cd04be06340148125023a18bc31c879c824b134449083c30ed104761e383e701a500a62778028818f18dc3bb84aa813f22842aa406b8022010c3f7883b0b9900a60d5806a802b002c00881570296077400a81d500861c0448a85cd005208dc2e0919309ae0074317863902ba16f2014c1f702ba20540cc91e6802b073400581d5002201a41b3887b05c2010c2f08341023200bc380825f022624542e681dd00520ed40ab85a50bee20545cc8037002a1854432812502fa0c3c1e3401585c20ecc11b85c1034e04f408e81ad0e11004603280150bc20b8422c88150942129c04f81d50021027e43d81cd04220dea008c2e106ce178400a8815094e17fc12385c5008601e4466801103790056063804300f217941b385e10b8a06f417089230f8221ec0db81d503ba027c2788389002a01742da40c783ba002c2f082e10b8a031c2f2804300f20d9c0ea85ff048e055c0a98740818f0d9c17085e10942129c0ea85f1013e09740638252832701940368ddd006e018435f8192838f20bc03441c597ee064a03cc079159d03be03c80ee819301e4064405d80f20172016c0790059023603c808c831b01e40c641c380f207aa053c079014d03fe03c80fe802301e400841bd80f22b520dac07908fd00de03c8036836301e438d41af80f222720d2c0791211068603c8506832701e4611418b80f22ac20c3c0791501060e03c8a6c830301e452c417f80f22a8a0b7c079186505a603c8c5e82cf01e456e416380f226ba0b0c079141d057e03c895082b701e44c9415980f226d2094c0791341022e335839d1c4e0c5404582ef0d0223e4036877d025205f2058c38501610546450877b04cd053627980688243041410b40f9893601a2077c08b0d6e1ad456a85370bca1f4206fc0690a3614bc20d81fc81b328444ca8a5b1506008456b409587da01a2040c3ed0ded00ae85390a10a463f2a00bc51b01f2172c0a6812101b200ac21181d722421fe403480ef0c0a037c331815303be082404a8017010220fc278414d8c0603e62e585c70846170c179806901b203dc89081531e1645941b780df0ae20b3c357820908a6067449a40818e4210cc469402b8b96053439a8069029a448430780df01f200ac331800900d203e40a691210c1e037c015808101b20b0c09e896c81c70fbc034408181f2062c06f86630102038c2ba82f1002e05440ac815b04da10cc80a415b88661fd20acc42d02a305640a8826d08563aba0acce8f04da3aaa040c18b0102056474782731c9d05660a88273085639520a8c42b1d29020621684330c3100ae0159209010204f4464843318cd053607c813e81bf03642e3821281b3037c785845b01b1049621f8d2881bf180c06cc12501be146c09f85a101b2109c3ff413f83fa113c03441258a3603e60a9912081bf037c17180df0cc6146c30787f90b8e172c18d84b318b601a400c807103f9037e33182fd01be0a4c09b81df002e146c07c40178a9e005a06fc51b024a1a4c34b829505fa15d43fc80df027e1534090413f819a131c67841258a361a0409280d904560bf421382f11142116c0fe413d834e10d43f984330856064a09bc6930ef104860008f0a81a712dc2c581208027004c06941358026456a094c01305c9049e0098254824b004c20441218026304a08dc0131259046600988448223004c89f410d80261e62085c01307c1041600981f88207004c34c40fd802618fa079c01d003e1632014c36703ba07341c6802881cf195403440d98b9601a2067c3f100d101fe00986ca80c3018403f40a3882a01a203fcabd045a4b0411387e480c3172c0348aa70b8609e201fc20b118900e632182252216060c89a86d90c3a0c2a011c3ff01764212009c0a30c42004c01180390c061ad201cc039007e004a011c0230072004c252848b038a154a009c02300261a3430884930072188489586c90ade17f42278c2f001100fe2528551004500e601c806900c210dc01f4061807201a432486470c963364653811b0de900e60308cb30046192c323806919b2329c2148039195d0186034842d007f01a4324864b07fe01fc011864700c200e62b6851e804719243258039004601a401f83ff00ff10cc0fd403f82ae01fa011c0230892008c25281190046180c71e848301ce383c0d880131bc60a9401c80d7084e)))) (q (q (ReplayFast.packedGroup 6 0x183c8d0844b0ede055407b801714e6006400dca25181e082c16583f31ff5005e00285c7001200342e1860f2342112c3b7841d003a055407b8233114201a400d80210046088c00f80171415008e0408baf202900861f69044803700142e38009001a170c307844b0ede107400e815501ee08cc00d801f145201a48d08b1b0446041c165845307da3faa00fc645165e28e46308bab06ea214200dc009001a170c225841d003a055407b823300d20fc45568063003635743de872d14ea00fc50a401b8446054c003401997fa288c0108b12802f0fc430c400f94ea27741ba899c801b00242e380050b86180c307844b083a1dbc45080a1003a0064025813705da01fc0aa81bf2342045c1d488a1001a054c3b6400d8176008c862900f207e05ac79a40098cce0cec0aa867e800b00340048029000a13fc01385c70b9601a4007836504e2198c30686810bc20ffc2608017005a074c2758ab700d6006c00f80f3097603f41a9829b02a20172016c005001a003c01380090b8e172c27f83ff012602440354029804e172c03485c7001a00a41cd83ff067609c489081550ca900a601b80270b8e00a403980e0805300bc01b8027005201cc5004029805a00a4165866d00c900be01b802700e6261a014c037004e00bc014807314c100be01385cb00d2171c0068017073600bc5b0817b16c500de01385cb00d200dc27e8db100c100de0048046805f00240cd4027805e00140218027002e00da021c00d073605fc0368079002e1ce40de402f801a00241b284ff011200a42f0806d002201e435a80650bca18142c98d670fcd00b60168187001a002400581a3000a17741b881af039100b600680090b8e00b41b5860d005e07640378004805f00b400680610736172c034800914e600bc25880471b860192017c00d005a0e6c53985cb0b8e1a044d586cf00d200245d284fd07da126c138896e805b171c0068009001e1774014802f005a010c229821304ca29ec59a87b30f7a1f1c39e8a5d13fa0194126856704ea3fcc13b83170b6202b2021c02f0b8e29ec0078029005e171c45e85e5005a114c59a87b30f8e297406089fc805f0754006402d802e29f2014c00d0012068a007c00d0012068c002400d8092010c034800d000a00bc0148017037a17340078089098208d420a802c809301240218069002e171c565841515550126021806907de1e12021c029002e17242e58037837a00ce03c80e9006500be006802f000900360148017004e012401b83950b9a03dc0a0800c806f010c340807b026a01240148027002e0db42e68e2905de0e740248029004e177433580170d0200dc33e854b055e1df4093407b80ca1a0400b8029004e012445e839d008622ac1b6806900f604341b7808b013e114c03e86130772282453381bb0ec1027e109806900e60cec1ff90070852400a045c029004e22f4455836f0c8634f403ec93508a501ee0de817b00f1012601480270091010e0148027008601262e5804580ca01f403c40438d2600a43358043117a1acc1d280090aa6450c05f81448087180c0148043002e009c2e6806900e60ffc0aa827a8087005c0148027006f19ac8bb85cc801b177400b86810cfa0032014c017005218c43358663000a00440de800b07aa1dac01b4029808a001403f80090a6a01140028009009200a43fc81468053002402280050052181417186b507420792014c0090bc2011400283630092172c0978069002e01fc03686810226184401480b510c6010c053807b06a6169a03dc0c509a21324085858d09a900a600485e1000a172c09786110bf6130401480a503720332024c5e1008a00141b1806d002e002400885cd0d6a1adc302809f2286091c2ff4045801201b403d807900ca34f41038017037a177438a83e9008a180c307812f0d6a0bf42d4404580c20194036807b00f2377400b808b009201142e6813f09de14540da80ef146a0dbc73340458d9a011203dc06d0012172c0348073067644841ff812f0d9a01ea053c5cb0d39029635986b7074213c204fc5e5002e172c0de80651bba0324376407d81d234f2014c06d06c61832002c0050052198c00482f70ff215240544005800a00a203dc07d04f501ae034807100bb09ec09f404384f61d3a014c06d005100de19f805d000d00a600b81bd1bba00a4074800b006e06040c182eb030d00de005816302520af40ac40338afa1b82014c67100f1005e2e28061107616fc03485370012170c03c8065002e20d43d987bb22c61e040e2849b08d9005e07180788013018400b80650012022401486b30a6e000c03c852b02fd00a600b806100ca00240448455036a03bc00180790bca17d435885d7037a1f2c3db81a900d2129428c80288013018400b800300f200cc2f285fd0bea06f4032857d08aa175c3e587b7035201a447485370d5a115c0d280088067005c0018ddd006623a429b88030f42029a019c017000601e403483ef00661784030806508aa37740eb80370d6614dc40191090f0212d407f846e806f01a400b800300f219a40bd81bc8067019400b8037001600ca01bc06108aa005c01b8669014a005c33481bd0cd618bc00184a511d2143499682130ba203a40a584631fd900de00b86b5006e02941678458806f1ad43668061002e000c2e2807900d20fbc22a8681042603a48098c810f76) (q (ReplayFast.packedGroup 6 0x25406280a10b06066401d8961004a002c057808b0186267a063c03700da002402586110bc2048c80480f91315031657a884f0efd030601680eb1d85019e00587068047008c0138ebc801b02fc00680b500cd02fe060802d017d030676680272199015602a82c500f102fe0758ece811f006c04740bd80da02f2006c00d01d600b477240bd81da039434e813e816b14e402340b381560112018c031005a10d2018c031004e03ea056c03f10d100ce01983ac80df00cc037400f8066003a04bc0330da1000e04b8002815700cc3fb40678066019a054c0330a8d029e4d58002814b00cc22940a1a242000a04fc03322bd02763f0800281370cec00140958cce000a049c665000502460198a72811f00cc4a1408d80660ea2045c033075d02260198a7c810700cc4c14081806629ea03cc033150501d60198a4680e719f4001406b8cfe000a034c50f0005018e28e800280b700841ff4057806629d202ac03305aa1bba00bc017126d012e00185cb0006171c001804b00ae145c4d4815501cd012e00185c70006401c02b851b0096262c02a898900ae13bc6fb805b0a6e139a02dd0b50a7a0166002899480ab000c01990070096016476080570a36262c0cb8041047e001c83f82b705ce00142d6805501b901660aa80568097401c02b805920fe012c0aa8ec0809708fc02540598006015c2e182dd02aa000c02b85170096065c003823118fa039a025c00300ae145c0254057a166009c76080230686428a02ac53d2169010e00d89528043145c001401f8a36000a00dc0030066005c00285c715062acc568851700e6002c2e1899514b6036456b8661044601fc53782c50211005e0018037007e005c2e3801b155a0064555401b8006171c02380210a7a019407c80430ac2179c3d4875f1595005e001803f006e005c00d857101bd006e0308003006600dc297850f0036106c1bb85c712421a741f4803f0d36005c3a8810f0ab6032c37f8493091e007c032826900aa05940358fc51fba174c7f2405594d2260453380ab1489007e019807f22be184434a82aa803700fc01b8571002f000c3a8852f0a1e106c0e781890872005c26983bd0bf20fa40a585c70c1e1a740328217046629e43c7898c802f000c20d862f0cfe052c26d801f00060fa42e3860f003608cc032801700aa39943c78a5280ab00cc53a805f1305002600480028053400c0148e8c80a3195c32c8aac80970ffc05d90a28067000c2e580030b8e000c028803307fe087c023833d000a012c54b8aa501f214f48518ca9214d012e00185c300a2012c00180f709de186a028c033017a1032025caab01462b2a019c27f000500ae019802a809339c403a84e11559011675d8027213500ee1848002806700a440240178c86067402f8aaa8017000c2e580030d2e1a4c03980330b8e005c33f862f001600ec20184d1124218540a18768802f000c030852f000a1a4c2e380330a661a5c022803b0ffe050c0248016808b000c299852f01ee13240a985d9027d00ce02280030096018429780050aa203dc03985c30b8e084c019806f009f000c8108027005a3a5c004901e806714ec019404b8006018429780050aa201cc34985c30b8e160c130821313160d1c7f84045800a000c2c780f700e60184297806f01c644d201fc5c3000500ee26984d711ba002c01d806d01061a5c349860f026100ee26b8149027d00de2e580028017000c2e583bd006e135c025800a806f0ef402a805b026e183c1de804f0a5e01840028016806701f429c80191855005e2a88047002e14e429d8ab2802f03e4006d0e1004e3b8a005c05900ae014409f860f026d000e030800d002e00140058003007e06f410e8064801b16fc005c01700c2062c0068063001601e432185b303050036006816100f2190c00586850e7a00dc0af400b8016061a00bc00502cd005676180292149002e0058017002a0112005c5bf0015006607187148017002c03080170066000c00285df010200ec00c8461013601a2040c0050066000c0308551007e468c00c8461013a02343d3806480d301942a8803f011a1e9a019c1bd002e00540194017800a005c6b38068802f359c00b407d955a15142dd407b80524252037c453131603740bb80f480d700b40138e8280d3059c023818b033e387a031c1d7001a068a02ec09512e5012613f85d880870084154403f836205a429c816e807b009c21a4017802e07840c340378822056a00bc00d02c21f3c3b08016805f10a4034402d885e01a2014c42d00d1009e2198068804710ac034402189ee01a200fc5a10ffd006e2e380a68027004c0f94019800a023a009c2c30025004606b803c801b0014006818300c2059c00580111bba061c1b98de90315004600680030016011c0c181670022061a00bd2ef02b50046078818a801b019403680791bba15fc3f387cd001a091c6838060801b00140058ddd00f21f942bf818702ce00441b1835705d20bbc0c0865b06ea1f54030800502ce0d8c34189650962011c0b6817e80134684225841d0096055407b8009031e2b9c2ec4009a342002400685c30c1e112c3b7841d003a055407b8233114201a42e380170032105400d81530601006e03485c709e6006c539401980d210544f68977139a0fc42798618802f170c00b898f0b8e261c39c89d4802f171c004800d0b86) (ReplayFast.packedGroup 5 0x15044e940098002018c00e80210076039a003c06d000200840318003012a26a430a8ce70162039c0a080030002185404a8ce70162183c0918303042604b40768007013a041409080090656025c06d8077006500261188cd100ee02a2003c00305ae32e41004003800605040004003807e0004031801d002a004c002806d004a06744ca8003000e008c00480bb0f9e400c407898b01ea02943cf89888013001427f808d01560022011c06d00b60002003c06d060609ac2f081f107fe02ec75e8303030a15ec08d8f2c800700940098015003a01b401180070606061400082130c2a09ac0f8800301763af47cc802b164e15ec796402b9d7a001483d82a301ae0b4c3a280e703322584706808b0012428423e8214804b005400e806d0606000401282130c2a029c00180e700c2000403680031c1a03440c8802a804b01b4000805b00260074036802314f2183c0734023846a08cc0cc869d01cd00760aa8000802b005401f8013003a008c4bf80471312020c0f780588047001c002802314aa028c526402384462ab40238ad703de022200ec013015208d200ac0630001004e00f8000801301ec75d4001806e000400e860f007e012400980a300da0024109801507fe1a74033823300be263a009c001003a183c035862f007e01240368009042600544d680131311007601f806d009600dc0608025000200d4022802f00920074052802301760ffc01690a4805f012c01b8001018200d40228049003a014403680f5014a01041ba802f0d52201c4078a0914161ed42be81c6806b05cc68191a30baa013405e8034808b00b4804402f8a8a0182011c4390a6e0ec44bf4001809200dc01f80230012012c000802d015d0006036802f01420004012402f82e6013405e8216800300242f086110002124c45082530525008e01180a10182012c00a806d0c1e1784301806b004a0d7c31784a301aa0ffc34e807f03ce023453c80b28047008c02480ad122a01b401b803f0bc2014c45085d106fa096400a4023809200bc0b840158046005200ec037008a02bc00e4045803a00b4307804a803b0074017c09300d500760508ad7014226540178045016e02844ca806d006e01ac04a8233109e1a7400e807100461dfa022c045046a012604a806a808b02844ca802f800e088c050806b012a296a012c02f004a0024016804a805f0094036803f00d6030404a804b0c061824011858312c2248409980270091004e02b8303014229e4668801302e202140228a1506ea28b2012c03f006e02bc0128603009603040178343214902be01b860f0096030464d802f2149009601b80c70182012c00a860900d6))) (q (ReplayFast.packedGroup 4 0xfc002800700c21544037804f016a01f4009803f000a001c0548235013e00240078603001a04ac00f803d1329003e0038031001e02fa00ac00503ae00fc003801b00862534032808f002e021c4a04001800a0002008c021001600740df84db017a3212000c0070001003674c80272045000602a803f000215740468021002a01842a88037001a00b424b8057155a02e45908b71063e2652000c055011a000401b803f155a00a425e852f00d2019c01285710021009603480248023004403084db0f6211740178033002a00aa019d0c9219e148c7eb402f83660262015c1a10f2a480c0138ed11ce622cc72e402980ae299458c8c2512be04ac2c24001806e00a40158013001602340008061005b154405a8ed1004e433a015c08d00d215c403381c0805302340108037004b005405f4023807e04ac56580230c8639940958088804704ac01f8a54803f16c474340018276000200ec14f000100560a98000802701cc000401182960002004c1b70115001e04d800080070004010800b088e0652000c0050002007c01f806d001203b40008063001212ac0018001003a00243078303000e008404a80cb002229e41188a2f024d00460008063003a001c0108009007600a424584730c1e180c24b80bb132a040475e90a720f642a42f580110146) (q (ReplayFast.packedGroup 2 0x1e12003c0070002163c0118009006e00fc00583751ba2196c40887c302ea2a7c06780388017006452a4009800a01e40368009007e0222004c0010102020c048812b000e01d40ba87c10f6a0452001c4af029a0172000c01300160004001801d00220a1c26d4001806e000400a84ff0026002c036807f0426) (ReplayFast.packedGroup 1 0x403680370006261c4c68989029a36e2001c037000200140368a9d00062aaa002c001000a001c01b8aa5019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40035 : (runProg 6 (evenMask 217) (s40035,get4 s40035 0) p40035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h35 h38 h46 h54 h61 h64 h76 h80 h84 h90 h99 h102 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s40035 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7522 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z5198 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u102 102),(R (R Z5757 u107 107) u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4268 u26 26) u90 90),(R Z7693 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5350 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5950,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6773,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4603 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5439 u117 117),Z1358,Z1358⟩,⟨Z2256,Z6118,Z2256,Z2256⟩,⟨Z3415,Z6898,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1574,Z5580,Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6366,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z7209,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4050 u84 84),Z7561,(R u65 Z24 65)⟩,⟨Z924,Z5257,Z924,Z924⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z5798 u107 107) u117 117),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u121 Z2949 121),Z6626,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4316,(R Z7742 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2062 120),(R Z5990 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3230,Z6813,Z3230,Z3230⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨Z1378,(R Z5480 u107 107),Z1378,Z1378⟩,⟨Z2308,Z6168,Z2308,Z2308⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z5100 u84 84),Z696,Z696⟩,⟨Z1595,(R (R Z5628 u109 109) u117 117),Z1595,Z1595⟩,⟨(R u116 Z2602 116),(R Z6409 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3739,(R Z7254 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4126 u26 26) u84 84) u90 90),Z7599,(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5309 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1857,(R (R Z5824 u109 109) u117 117),Z1857,Z1857⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6700,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4416,Z7771,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2157 u46 46),Z6030,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3319,(R Z6843 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4937 u26 26) u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1447,Z5511,Z1447,Z1447⟩,⟨Z2411,Z6212,Z2411,Z2411⟩,⟨Z3546,Z7024,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R Z5133 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5667,Z1637,Z1637⟩,⟨(R u116 Z2695 116),(R Z6454 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3786,(R Z7333 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4208,(R Z7644 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1070,(R (R Z5330 u26 26) u90 90),Z1070,Z1070⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5856,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z6742,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4498 u117 117),Z7843,(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),Z5419,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u35 Z2198 35),Z6070,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3353,Z6874,Z3353,Z3353⟩⟩,⟨⟨Z603,(R (R Z5032 u109 109) u117 117),Z603,Z603⟩,⟨(R u126 Z1530 126),Z5545,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6264,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3615,(R Z7131 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5167 u84 84) u109 109),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u65 Z1695 65),Z5687,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6516,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3837,Z7387,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7527 u28 28),(R u1 Z12 1)⟩,⟨Z868,(R (R Z5202 u26 26) u90 90),Z868,Z868⟩,⟨(R Z1764 u102 102),Z5769,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6577,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4286 u26 26) u90 90),Z7706,(R u38 Z263 38)⟩,⟨Z1115,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z5960,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3198 126),Z6794,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4616 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),Z5448,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2266 u12 12),Z6128,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1580,(R Z5589 u107 107),Z1580,Z1580⟩,⟨(R u121 Z2542 121),Z6378,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z7221,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4066,(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨(R Z942 u3 3),(R Z5279 u107 107),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u35 Z1819 35),(R Z5805 u107 107),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u121 Z2953 121),Z6660,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4336 u107 107),(R Z7747 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),Z6000,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6819 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4702,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1386,(R Z5486 u109 109),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z6180,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3510,Z6988,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5107 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1601,(R Z5634 u117 117),Z1601,Z1601⟩,⟨Z2626,Z6418,Z2626,Z2626⟩,⟨Z3759,Z7262,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u84 84),Z7618,(R u65 Z62 65)⟩,⟨Z1025,(R (R Z5315 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u116 Z1861 116),(R Z5831 u109 109),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6717,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4434 u107 107),Z7783,(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5402 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2167,Z6038,Z2167,Z2167⟩,⟨Z3324,Z6848,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1464,Z5516,Z1464,Z1464⟩,⟨Z2417,Z6222,Z2417,Z2417⟩,⟨Z3574,Z7047,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5148 u84 84) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1644 80),(R (R Z5672 u107 107) u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6464,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3803,(R Z7353 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4228,Z7654,(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1075 u117 117),(R (R Z5335 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1931 38),(R Z5865 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3055 121),Z6747,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4510,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5425,Z1235,Z1235⟩,⟨(R u35 Z2207 35),Z6082,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩,⟨⟨Z612,(R Z5052 u117 117),Z612,Z612⟩,⟨(R u126 Z1542 126),(R (R Z5551 u107 107) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6278,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3620,Z7149,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),(R Z5172 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨Z2842,Z6524,Z2842,Z2842⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7533,(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5207 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u35 Z1770 35),Z5777,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6588,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z287,(R (R Z4295 u26 26) u90 90),Z7723,Z287⟩,⟨Z1121,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z5968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),Z6800,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z458,(R Z4630 u109 109),Z458,Z458⟩,⟨(R Z1366 u28 28),Z5453,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u76 Z2281 76),Z6136,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3443,Z6951,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1584,Z5597,Z1584,Z1584⟩,⟨(R (R Z2581 u52 52) u54 54),Z6386,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3713,(R Z7228 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4086 u107 107),(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5288 u109 109) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u35 Z1825 35),(R (R Z5812 u107 107) u117 117),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4364,(R Z7758 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3257,(R Z6829 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z522 76),(R Z4720 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R Z5495 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6190,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z6996 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z5114 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1605,Z5646,Z1605,Z1605⟩,⟨(R u35 Z2632 35),Z6432,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3764,Z7269,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u84 84),Z7623,(R u65 Z66 65)⟩,⟨Z1041,(R (R Z5320 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4478 u107 107),Z7808,(R u7 Z335 7)⟩,⟨Z1203,(R (R Z5407 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨Z3331,Z6853,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4950 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1476,Z5522,Z1476,Z1476⟩,⟨(R (R Z2448 u107 107) u109 109),Z6238,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3596,Z7090,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z794 80),(R Z5156 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1659,(R (R Z5676 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2732,Z6480,Z2732,Z2732⟩,⟨Z3820,(R Z7359 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4248,Z7673,(R Z190 u84 84)⟩,⟨Z1082,(R (R Z5340 u26 26) u90 90),Z1082,Z1082⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5890,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z3071,(R Z6754 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨(R u121 Z1276 121),Z5430,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z5061 u84 84),Z621,Z621⟩,⟨Z1554,(R Z5558 u107 107),Z1554,Z1554⟩,⟨(R u80 Z2489 80),Z6350,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3647,Z7162,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R Z5185 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1726,(R Z5698 u117 117),Z1726,Z1726⟩,⟨(R Z2850 u56 56),(R Z6538 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,Z7498,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3903 u84 84),Z7554,(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5227 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u35 Z1777 35),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u35 Z1777 35),(R u35 Z1777 35)⟩,⟨(R u57 Z2941 57),Z6610,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4306 u26 26) u90 90),(R Z7736 u28 28),(R Z296 u102 102)⟩,⟨Z1126,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1126,Z1126⟩,⟨(R u38 Z2031 38),Z5980,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6805,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4646 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1373,(R Z5474 u107 107),Z1373,Z1373⟩,⟨(R u76 Z2286 76),Z6150,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3451,(R Z6961 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z690 80),(R Z5089 u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1589,(R Z5618 u107 107),Z1589,Z1589⟩,⟨(R u116 Z2589 116),Z6400,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3733,(R Z7249 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R Z7593 u28 28),(R u1 Z36 1)⟩,⟨Z971,Z5298,Z971,Z971⟩,⟨Z1836,(R (R Z5819 u109 109) u117 117),Z1836,Z1836⟩,⟨(R u121 Z2961 121),Z6680,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4392 u109 109),(R Z7763 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3261 u128 128),Z6835,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4907 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1427,Z5502,Z1427,Z1427⟩,⟨Z2402,Z6200,Z2402,Z2402⟩,⟨Z3525,Z7011,Z3525,Z3525⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5128 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z6440,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3780,(R Z7310 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u84 84),(R Z7633 u28 28),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5325 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1888,Z5846,Z1888,Z1888⟩,⟨(R u57 Z3030 57),Z6735,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4488,Z7814,(R u7 Z341 7)⟩,⟨(R Z1208 u56 56),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z592 76),Z5000,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1496,Z5527,Z1496,Z1496⟩,⟨(R Z2452 u107 107),Z6252,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3610,Z7103,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1677 1),(R Z5681 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6500,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3825,Z7372,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4256 u26 26) u90 90),(R Z7688 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5345 u26 26) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6759,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4592 u107 107) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5435 u109 109),Z1341,Z1341⟩,⟨Z2248,Z6104,Z2248,Z2248⟩,⟨Z3388,Z6893,Z3388,Z3388⟩⟩,⟨⟨Z637,(R (R Z5069 u84 84) u117 117),Z637,Z637⟩,⟨Z1564,(R Z5565 u109 109),Z1564,Z1564⟩,⟨(R Z2501 u128 128),Z6358,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3661,Z7182,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z5192 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5707,Z1746,Z1746⟩,⟨(R u120 Z2858 120),(R Z6550 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3866,(R Z7512 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R Z7523 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),(R Z5759 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6566 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4274 u26 26) u90 90),(R Z7694 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R Z5351 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u35 (R u7 Z1995 7) 35),Z5954,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6774,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4604 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨Z2259,Z6120,Z2259,Z2259⟩,⟨Z3422,Z6900,Z3422,Z3422⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1577,(R Z5582 u117 117),Z1577,Z1577⟩,⟨(R u57 Z2521 57),Z6368,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3689,Z7211,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4056,Z7563,(R u65 Z25 65)⟩,⟨Z926,(R Z5268 u107 107),Z926,Z926⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5800 u107 107),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u121 Z2950 121),Z6628,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4319,(R Z7743 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2064 120),(R Z5992 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3231,Z6814,Z3231,Z3231⟩⟩,⟨⟨Z509,Z4670,Z509,Z509⟩,⟨Z1379,(R Z5481 u109 109),Z1379,Z1379⟩,⟨Z2310,Z6170,Z2310,Z2310⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩,⟨⟨Z703,(R Z5101 u84 84),Z703,Z703⟩,⟨Z1597,(R Z5631 u109 109),Z1597,Z1597⟩,⟨Z2611,(R Z6410 u28 28),Z2611,Z2611⟩,⟨Z3754,(R Z7256 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4131 u84 84),Z7606,(R u1 Z41 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5312,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 Z1858 116),(R Z5826 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6706,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4420,Z7772,(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2159 u46 46),Z6032,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3321,(R Z6844 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4939 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1458,(R Z5512 u107 107),Z1458,Z1458⟩,⟨Z2412,Z6214,Z2412,Z2412⟩,⟨Z3547,Z7026,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5134 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1638 80),(R Z5668 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3787,Z7337,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,Z4216,(R Z7646 u28 28),Z141⟩,⟨(R Z1072 u117 117),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5858 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3045 121),Z6743,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4500 u117 117),Z7845,(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),Z5421,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u35 Z2200 35),Z6072,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3355,Z6875,Z3355,Z3355⟩⟩,⟨⟨Z606,Z5041,Z606,Z606⟩,⟨(R u126 Z1535 126),Z5546,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6272,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3616,(R Z7132 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1703 65),Z5688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z6518,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3839,Z7388,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R Z7528 u28 28),(R u1 Z13 1)⟩,⟨Z877,(R (R Z5203 u26 26) u90 90),Z877,Z877⟩,⟨(R u35 Z1766 35),Z5772,(R u35 Z1766 35),(R u35 Z1766 35)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6580,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z4290 u26 26) u90 90),Z7708,(R u38 Z266 38)⟩,⟨Z1116,(R (R Z5356 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2012 71),Z5962,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),Z6795,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R Z4618 u107 107),Z436,Z436⟩,⟨(R Z1363 u28 28),Z5449,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2267 u12 12),(R Z6130 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3428,(R Z6922 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1581,Z5591,Z1581,Z1581⟩,⟨(R u121 Z2547 121),Z6380,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7222,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4068,Z7580,(R u65 Z29 65)⟩,⟨(R Z943 u3 3),(R Z5283 u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 Z1820 35),(R Z5806 u107 107),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u121 Z2954 121),Z6662,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4340 u109 109),(R Z7754 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u102 102),Z6006,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6821,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4706,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1388,(R Z5487 u109 109),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),Z6182,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3512,(R Z6992 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z720 7),(R Z5110 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1602,Z5638,Z1602,Z1602⟩,⟨(R u35 Z2629 35),Z6426,(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3760,Z7266,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u84 84) u107 107),Z7619,(R u65 Z63 65)⟩,⟨Z1028,(R (R Z5317 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u116 Z1863 116),(R (R Z5833 u109 109) u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6719,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4462,Z7786,(R u71 Z332 71)⟩,⟨Z1193,(R (R Z5403 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4946 u26 26) u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5517 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,Z6224,Z2427,Z2427⟩,⟨Z3579,Z7049,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z788 80),(R Z5151 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1646 80),(R Z5673 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6472,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3805,(R Z7354 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4236,Z7661,(R Z164 u3 3)⟩,⟨Z1076,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨(R u38 Z1937 38),Z5868,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3057 121),Z6750,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4554 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1248 57),Z5426,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u35 Z2209 35),Z6084,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z5053 u117 117),Z615,Z615⟩,⟨(R u126 Z1546 126),(R Z5552 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2484 80),Z6280,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3642,Z7158,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z5173 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1717 38),Z5693,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2843,Z6532,Z2843,Z2843⟩,⟨Z3858,Z7493,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z7540,(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5209,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u35 Z1771 35),Z5788,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u57 Z2937 57),Z6592,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z290,(R (R (R Z4298 u26 26) u90 90) u117 117),Z7727,Z290⟩,⟨Z1123,(R (R Z5361 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z6801,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4636 u109 109) u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1368,(R Z5464 u107 107),Z1368,Z1368⟩,⟨Z2282,Z6138,Z2282,Z2282⟩,⟨Z3445,Z6953,Z3445,Z3445⟩⟩,⟨⟨Z683,(R (R (R Z5086 u26 26) u84 84) u90 90),Z683,Z683⟩,⟨Z1585,(R Z5613 u117 117),Z1585,Z1585⟩,⟨(R (R Z2582 u52 52) u54 54),Z6390,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3716,Z7232,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4088 u107 107),(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5290 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u35 Z1827 35),(R Z5816 u107 107),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u121 Z2958 121),Z6674,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4366,(R Z7759 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),Z6014,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3258 u128 128),Z6831,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4730,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,Z5498,Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z6192,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z6997 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5115 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1606,(R Z5648 u117 117),Z1606,Z1606⟩,⟨(R u35 Z2633 35),Z6434,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3775,Z7278,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4174 u84 84) u117 117),Z7624,(R u65 Z67 65)⟩,⟨Z1044,(R (R Z5321 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u38 Z1876 38),(R Z5839 u117 117),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z3021 57),Z6726,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4482 u109 109),Z7809,(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2183,Z6054,Z2183,Z2183⟩,⟨Z3333,Z6858,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4951 u26 26) u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1484,(R Z5523 u107 107),Z1484,Z1484⟩,⟨(R (R Z2449 u107 107) u109 109),Z6240,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3606,(R Z7097 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5158 u84 84) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5678 u107 107),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2735,Z6484,Z2735,Z2735⟩,⟨Z3821,(R Z7361 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z194,Z4250,Z7674,Z194⟩,⟨Z1088,(R (R Z5342 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1977,Z5898,Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),Z6755,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4570,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5431,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z6098,Z2244,Z2244⟩,⟨Z3384,Z6890,Z3384,Z3384⟩⟩,⟨⟨Z623,(R (R Z5064 u84 84) u107 107),Z623,Z623⟩,⟨Z1557,(R Z5559 u109 109),Z1557,Z1557⟩,⟨(R u80 Z2493 80),Z6352,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3649,Z7163,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),(R Z5186 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1729 38),Z5701,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2851,(R Z6546 u28 28),Z2851,Z2851⟩,⟨Z3862,(R Z7502 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,Z7556,(R u65 Z21 65)⟩,⟨Z917,(R Z5231 u117 117),Z917,Z917⟩,⟨(R u35 Z1779 35),(R (R Z5794 u107 107) u109 109),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4307 u26 26) u90 90),(R Z7737 u28 28),(R Z297 u102 102)⟩,⟨Z1127,(R (R Z5375 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u38 Z2041 38),Z5984,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z479 76),(R Z4648 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1374,(R Z5475 u107 107),Z1374,Z1374⟩,⟨(R u76 Z2287 76),Z6152,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3458,Z6965,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z692 80),(R Z5090 u84 84),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1591,(R (R Z5621 u107 107) u117 117),Z1591,Z1591⟩,⟨(R u116 Z2590 116),Z6404,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3735,(R Z7251 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4120,(R Z7594 u28 28),(R u1 Z37 1)⟩,⟨Z973,Z5305,Z973,Z973⟩,⟨(R Z1844 u52 52),(R Z5821 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2962 121),Z6688,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,(R Z7765 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6026,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3263,(R Z6839 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z576 76),(R Z4919 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1430 76),(R Z5505 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2404,Z6202,Z2404,Z2404⟩,⟨Z3531,Z7012,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5129 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5664 u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),Z6446,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3782,Z7314,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4186 u84 84),Z7637,(R u65 Z71 65)⟩,⟨Z1050,(R (R Z5326 u26 26) u90 90),Z1050,Z1050⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4490,Z7816,(R u7 Z344 7)⟩,⟨Z1210,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1210,Z1210⟩,⟨Z2188,(R Z6062 u28 28),Z2188,Z2188⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z596 76),(R Z5024 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1497,(R Z5528 u117 117),Z1497,Z1497⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6254 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3611,Z7112,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5163 u84 84) u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1678 1),(R (R Z5683 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6510,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3830,Z7383,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4260 u26 26) u90 90),(R Z7689 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5346 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5930,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z3106 116),Z6760,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4594 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1352,Z5436,Z1352,Z1352⟩,⟨Z2250,Z6106,Z2250,Z2250⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨Z646,(R Z5071 u84 84),Z646,Z646⟩,⟨Z1565,(R Z5573 u117 117),Z1565,Z1565⟩,⟨Z2507,Z6360,Z2507,Z2507⟩,⟨Z3663,Z7202,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5193 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,(R Z5754 u107 107),Z1752,Z1752⟩,⟨(R u120 Z2859 120),(R Z6552 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3868,Z7514,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R Z7525 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,(R Z5766 u109 109),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z247,(R (R (R Z4278 u26 26) u90 90) u107 107),Z7697,Z247⟩,⟨Z1113,(R (R Z5353 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u35 (R u7 Z1996 7) 35),Z5956,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6775,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4608 u107 107) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨(R Z2264 u12 12),Z6122,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R (R Z5076 u26 26) u84 84) u90 90),Z652,Z652⟩,⟨Z1578,(R Z5583 u117 117),Z1578,Z1578⟩,⟨(R u121 Z2535 121),Z6370,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,Z7216,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4060 u26 26) u90 90),(R Z7568 u28 28),(R u65 Z26 65)⟩,⟨(R Z938 u3 3),Z5272,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5801 u107 107),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u121 Z2951 121),Z6654,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4322,(R Z7744 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5381 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2073 120),Z5996,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6815,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4672,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1384,(R Z5483 u109 109),Z1384,Z1384⟩,⟨Z2313,Z6172,Z2313,Z2313⟩,⟨Z3505,(R Z6982 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z5102 u84 84),Z705,Z705⟩,⟨Z1598,Z5632,Z1598,Z1598⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z3756,Z7259,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4136 u84 84),Z7608,(R u1 Z43 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5313 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1859,(R Z5827 u109 109),Z1859,Z1859⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6708,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4422,Z7775,(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),Z6034,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3322,(R Z6845 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4940 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1459,(R Z5513 u109 109),Z1459,Z1459⟩,⟨Z2413,Z6216,Z2413,Z2413⟩,⟨Z3550,Z7027,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z5136 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1640 80),Z5670,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6460,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3789,Z7339,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z160,(R Z4220 u107 107),(R Z7649 u28 28),Z160⟩,⟨(R Z1073 u117 117),(R (R Z5333 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1925 38),(R Z5859 u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z3046 121),Z6744,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4506,Z7847,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u120 Z1228 120),(R Z5422 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u35 Z2204 35),Z6078,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3357,Z6878,Z3357,Z3357⟩⟩,⟨⟨Z609,Z5042,Z609,Z609⟩,⟨(R u126 Z1536 126),(R Z5547 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6274,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3618,Z7139,Z3618,Z3618⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5170 u84 84) u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1704 65),(R Z5689 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z6520,Z2825,Z2825⟩,⟨Z3840,Z7394,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R Z7530 u28 28),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5204 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨(R u35 Z1767 35),Z5773,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u120 Z2920 120),Z6584,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4291 u26 26) u90 90),Z7718,(R u38 Z267 38)⟩,⟨Z1118,(R (R Z5357 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5964,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),(R Z6796 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R Z4619 u107 107),Z440,Z440⟩,⟨(R Z1364 u28 28),(R Z5450 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,(R Z6132 u28 28),Z2279,Z2279⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1582,Z5593,Z1582,Z1582⟩,⟨(R Z2556 u117 117),Z6382,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,Z7223,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,Z7582,(R u65 Z30 65)⟩,⟨Z956,(R Z5284 u107 107),Z956,Z956⟩,⟨(R u35 Z1822 35),(R Z5809 u107 107),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R Z7755 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨Z3254,Z6823,Z3254,Z3254⟩⟩,⟨⟨(R Z519 u3 3),Z4707,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),Z6184,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3515,(R Z6993 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5111 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1603,Z5642,Z1603,Z1603⟩,⟨(R u35 Z2630 35),Z6428,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3762,Z7267,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4162 u84 84),Z7620,(R u65 Z64 65)⟩,⟨Z1032,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1032,Z1032⟩,⟨(R u116 Z1864 116),(R (R Z5834 u109 109) u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3018,Z6720,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4466,Z7787,(R u71 Z333 71)⟩,⟨Z1194,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1194,Z1194⟩,⟨Z2173,Z6046,Z2173,Z2173⟩,⟨Z3326,Z6851,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4947 u26 26) u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5519,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2435,Z6230,Z2435,Z2435⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5152 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u80 Z1649 80),(R Z5674 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6476,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3806,(R Z7356 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4240 u117 117),Z7662,(R (R Z165 u3 3) u12 12)⟩,⟨Z1077,(R (R Z5338 u26 26) u90 90),Z1077,Z1077⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z5871 u117 117),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z6751,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4560 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1250 57),(R Z5427 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨Z618,(R (R (R Z5057 u26 26) u84 84) u90 90),Z618,Z618⟩,⟨(R Z1547 u90 90),(R (R Z5555 u107 107) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2485,Z6284,Z2485,Z2485⟩,⟨Z3644,Z7159,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z819 1),(R Z5178 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u38 Z1723 38),(R Z5694 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2848 u56 56),(R Z6534 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3859,Z7495,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3885,Z7542,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z913 u84 84),(R Z5213 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u35 Z1773 35),(R (R Z5790 u107 107) u109 109),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7733 u28 28),Z294⟩,⟨Z1124,(R (R Z5362 u26 26) u90 90),Z1124,Z1124⟩,⟨(R Z2024 u99 99),Z5976,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3208 126),Z6802,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4642 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,Z5467,Z1369,Z1369⟩,⟨(R u76 Z2283 76),Z6146,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3446,Z6955,Z3446,Z3446⟩⟩,⟨⟨Z687,(R (R (R Z5087 u26 26) u84 84) u90 90),Z687,Z687⟩,⟨Z1586,Z5616,Z1586,Z1586⟩,⟨(R Z2585 u54 54),Z6392,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3725,Z7242,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4092 u109 109),(R Z7591 u28 28),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R Z5291 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1831,(R Z5817 u109 109),Z1831,Z1831⟩,⟨(R u121 Z2959 121),Z6676,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4376,(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3259 u128 128),Z6833,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4904 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1393,(R Z5499 u117 117),Z1393,Z1393⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6194 u28 28),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3522,Z7001,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5125 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5649 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2635 u52 52),Z6436,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3776,Z7283,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4176 u84 84) u117 117),Z7627,(R u65 Z68 65)⟩,⟨Z1046,(R (R Z5322 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u38 Z1879 38),Z5841,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3022 57),Z6727,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4484 u109 109),Z7811,(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R (R Z5410 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2185,Z6056,Z2185,Z2185⟩,⟨Z3335,Z6859,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4953,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1487,(R Z5524 u109 109),Z1487,Z1487⟩,⟨(R (R Z2450 u107 107) u109 109),Z6244,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3608,Z7101,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5159 u84 84) u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5679 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2738,Z6492,Z2738,Z2738⟩,⟨Z3823,Z7364,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4252,Z7675,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5343 u26 26) u90 90) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5902,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6756,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5433,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z6100,Z2245,Z2245⟩,⟨Z3385,(R Z6891 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z625,(R (R Z5065 u84 84) u109 109),Z625,Z625⟩,⟨Z1560,(R Z5561 u109 109),Z1560,Z1560⟩,⟨(R u80 Z2495 80),Z6354,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3651,Z7167,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5188 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z5703 u117 117),Z1740,Z1740⟩,⟨(R u120 Z2856 120),(R Z6548 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3863,Z7506,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3927,Z7557,(R u65 Z22 65)⟩,⟨Z921,(R Z5243 u117 117),Z921,Z921⟩,⟨(R u35 Z1782 35),(R (R Z5795 u107 107) u109 109),(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u57 Z2946 57),Z6618,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4308 u26 26) u90 90),(R Z7738 u28 28),(R Z298 u102 102)⟩,⟨Z1128,(R (R Z5376 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u38 Z2043 38),Z5986,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3228,Z6810,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z481 76),Z4650,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,(R Z5476 u107 107),Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z6154,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3498,(R Z6972 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5093 u84 84) u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1592,(R Z5624 u107 107),Z1592,Z1592⟩,⟨(R u116 Z2598 116),Z6406,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3737,(R Z7252 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4123 u84 84),(R Z7596 u28 28),(R u1 Z38 1)⟩,⟨Z976,Z5306,Z976,Z976⟩,⟨Z1855,(R Z5822 u109 109),Z1855,Z1855⟩,⟨(R u121 Z2963 121),Z6690,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4404,(R Z7767 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨Z3317,(R Z6840 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4921 u26 26) u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u76 Z1439 76),Z5508,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2407,Z6204,Z2407,Z2407⟩,⟨Z3534,Z7022,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5130 u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5665,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u99 99),Z6448,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3783,(R Z7322 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,Z7639,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R (R Z5327 u26 26) u90 90),Z1051,Z1051⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5849 u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3032 57),Z6739,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4492,Z7833,(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R (R Z5417 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u35 Z2194 35),(R Z6064 u28 28),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z5027 u107 107),Z599,Z599⟩,⟨Z1498,Z5530,Z1498,Z1498⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3613,Z7122,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5164 u84 84) u107 107),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5685 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),Z6512,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3833,Z7384,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4262 u26 26) u90 90),(R Z7691 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1104,(R (R Z5347 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5934,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u116 Z3117 116),Z6761,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4596 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨Z2253,Z6108,Z2253,Z2253⟩,⟨Z3412,Z6896,Z3412,Z3412⟩⟩,⟨⟨(R Z647 u109 109),(R Z5072 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1566,Z5576,Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R Z6362 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7204,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5195 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z5755 u107 107),Z1758,Z1758⟩,⟨(R u120 Z2860 120),(R Z6554 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3873,Z7516,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z7526 u28 28),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5201 u26 26) u90 90),Z864,Z864⟩,⟨(R Z1763 u102 102),Z5768,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2914 120),Z6572,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z261,(R (R (R Z4282 u26 26) u90 90) u109 109),Z7699,Z261⟩,⟨Z1114,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5958,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z6793,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4614 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R Z5446 u109 109),Z1361,Z1361⟩,⟨(R Z2265 u12 12),Z6124,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3425,Z6911,Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R (R Z5078 u26 26) u84 84) u90 90),Z657,Z657⟩,⟨Z1579,Z5586,Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6372,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z7217 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4064,Z7572,(R u65 Z27 65)⟩,⟨(R Z940 u3 3),Z5275,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1818,(R Z5802 u107 107),Z1818,Z1818⟩,⟨(R u121 Z2952 121),Z6656,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4334 u107 107),(R Z7745 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2075 120),Z5998,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6818,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4674,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1385,(R (R Z5484 u109 109) u117 117),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z6178,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z6986,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R Z5103 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1600,Z5633,Z1600,Z1600⟩,⟨(R u35 Z2625 35),Z6416,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3758,Z7261,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4142 u84 84),Z7609,(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5314 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u116 Z1860 116),(R (R Z5828 u109 109) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6713,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4424,Z7782,(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨Z3323,(R Z6847 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1461,Z5515,Z1461,Z1461⟩,⟨Z2415,Z6218,Z2415,Z2415⟩,⟨Z3572,Z7031,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5137 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1643,Z5671,Z1643,Z1643⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6462,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3801,Z7347,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z4224 u109 109),(R Z7651 u28 28),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z1074 u117 117),(R (R Z5334 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1928 38),Z5862,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3048 121),Z6745,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4508,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5423 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u35 Z2206 35),Z6080,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3359,Z6880,Z3359,Z3359⟩⟩,⟨⟨Z611,Z5046,Z611,Z611⟩,⟨(R u126 Z1541 126),Z5550,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6276,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3619,Z7147,Z3619,Z3619⟩⟩,⟨⟨Z811,(R (R Z5171 u84 84) u109 109),Z811,Z811⟩,⟨(R Z1706 u99 99),Z5691,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2836,Z6522,Z2836,Z2836⟩,⟨Z3841,Z7489,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,Z7531,(R u1 Z15 1)⟩,⟨Z909,(R (R Z5206 u26 26) u90 90),Z909,Z909⟩,⟨(R u35 Z1768 35),Z5774,(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6586,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z268,(R (R Z4294 u26 26) u90 90),Z7719,Z268⟩,⟨Z1119,(R (R Z5358 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z5966,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),Z6798,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z447,(R Z4624 u109 109),Z447,Z447⟩,⟨(R Z1365 u28 28),Z5452,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,Z6134,Z2280,Z2280⟩,⟨Z3441,(R Z6949 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1583,Z5596,Z1583,Z1583⟩,⟨Z2560,Z6384,Z2560,Z2560⟩,⟨Z3712,Z7224,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,Z7584,(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z5287 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u35 Z1823 35),(R Z5810 u107 107),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u121 Z2956 121),Z6670,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4350,(R Z7756 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3256,Z6825,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z520 76),(R Z4716 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u126 Z2386 126),Z6188,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z6995 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z5113 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1604,(R Z5643 u117 117),Z1604,Z1604⟩,⟨Z2631,Z6430,Z2631,Z2631⟩,⟨Z3763,Z7268,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4170 u84 84),Z7622,(R u65 Z65 65)⟩,⟨Z1038,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1038,Z1038⟩,⟨(R Z1866 u99 99),(R Z5837 u109 109),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u57 Z3019 57),Z6723,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,Z4474,Z7791,Z334⟩,⟨Z1199,(R (R Z5406 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨Z3328,Z6852,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1475,Z5520,Z1475,Z1475⟩,⟨Z2437,Z6232,Z2437,Z2437⟩,⟨Z3591,Z7089,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5155 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1654 u128 128),(R Z5675 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,Z6478,Z2731,Z2731⟩,⟨Z3818,(R Z7357 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z4246,Z7663,(R (R Z166 u3 3) u12 12)⟩,⟨Z1079,(R (R Z5339 u26 26) u90 90),Z1079,Z1079⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z5878,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R Z3069 u107 107),Z6753,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z370 71),Z4562,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨Z3378,Z6888,Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z5059 u84 84),Z620,Z620⟩,⟨Z1553,(R Z5557 u107 107),Z1553,Z1553⟩,⟨(R u80 Z2487 80),Z6292,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3645,Z7160,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z5181 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1724 38),Z5696,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2849 u56 56),(R Z6536 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3860,Z7497,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z7552,(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5223,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u35 Z1776 35),(R (R Z5791 u107 107) u109 109),(R u35 Z1776 35),(R u35 Z1776 35)⟩,⟨(R u57 Z2940 57),Z6606,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7735 u28 28),(R Z295 u102 102)⟩,⟨Z1125,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1125,Z1125⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6803,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4644 u109 109),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1372,Z5472,Z1372,Z1372⟩,⟨(R u76 Z2284 76),Z6148,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3447,Z6959,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z689 80),(R Z5088 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1588,(R (R Z5617 u107 107) u109 109),Z1588,Z1588⟩,⟨(R (R Z2586 u52 52) u54 54),Z6398,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3729,Z7244,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u117 117),(R Z7592 u28 28),Z35⟩,⟨Z969,Z5296,Z969,Z969⟩,⟨Z1833,(R Z5818 u109 109),Z1833,Z1833⟩,⟨(R u121 Z2960 121),Z6678,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4390 u109 109),(R Z7762 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3260 u128 128),Z6834,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),Z5501,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,(R Z6196 u28 28),Z2401,Z2401⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5126 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5652,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),Z6438,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3778,Z7287,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),Z7629,(R u65 Z69 65)⟩,⟨Z1047,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1047,Z1047⟩,⟨Z1885,Z5842,Z1885,Z1885⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,Z7812,(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R (R Z5411 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2186,Z6057,Z2186,Z2186⟩,⟨Z3337,Z6860,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4997,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1495,Z5526,Z1495,Z1495⟩,⟨(R Z2451 u109 109),Z6248,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3609,Z7102,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5160 u84 84) u107 107),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5680 u109 109),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6496 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,Z7366,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4254 u26 26) u90 90),Z7677,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5344 u26 26) u90 90) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z5906,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6758,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4590 u107 107) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5434 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z6102,Z2247,Z2247⟩,⟨Z3386,Z6892,Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z5068 u84 84),Z628,Z628⟩,⟨Z1563,(R (R Z5562 u109 109) u117 117),Z1563,Z1563⟩,⟨(R u80 Z2498 80),Z6356,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3656,(R Z7178 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5189 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,(R Z5704 u117 117),Z1741,Z1741⟩,⟨(R u120 Z2857 120),(R Z6549 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3864,Z7508,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3939 u107 107),Z7558,(R u65 Z23 65)⟩,⟨Z922,Z5256,Z922,Z922⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5796 u107 107),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6620,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4310 u26 26) u90 90),(R Z7740 u28 28),(R u7 Z302 7)⟩,⟨Z1129,(R (R Z5377 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2055 u56 56),Z5988,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3229,Z6812,Z3229,Z3229⟩⟩,⟨⟨(R Z491 u90 90),Z4654,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R Z5479 u107 107),Z1376,Z1376⟩,⟨(R Z2289 u107 107),Z6160,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3500,Z6973,Z3500,Z3500⟩⟩,⟨⟨Z695,(R Z5097 u84 84),Z695,Z695⟩,⟨Z1594,(R Z5627 u109 109),Z1594,Z1594⟩,⟨(R u116 Z2599 116),Z6408,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3738,(R Z7253 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),Z7597,(R u1 Z39 1)⟩,⟨Z982,(R Z5308 u117 117),Z982,Z982⟩,⟨(R u116 Z1856 116),(R Z5823 u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2964 121),Z6698,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4408 u117 117),Z7770,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6029,Z2151,Z2151⟩,⟨Z3318,(R Z6842 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4929 u109 109),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5509,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2408,Z6210,Z2408,Z2408⟩,⟨Z3545,Z7023,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z746 71),(R Z5132 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1635 80),Z5666,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6452,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3784,Z7326,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4200,(R Z7643 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R (R Z5328 u26 26) u90 90),Z1054,Z1054⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5852,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4494,Z7837,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1217 120),Z5418,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2196,Z6068,Z2196,Z2196⟩,⟨Z3352,Z6873,Z3352,Z3352⟩⟩,⟨⟨Z602,(R Z5030 u109 109),Z602,Z602⟩,⟨Z1499,Z5531,Z1499,Z1499⟩,⟨Z2459,Z6260,Z2459,Z2459⟩,⟨Z3614,Z7124,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5166 u84 84) u109 109),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u65 Z1694 65),(R Z5686 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6514,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3835,Z7385,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4266 u26 26) u90 90),(R Z7692 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5942,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u128 128),(R Z6769 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4602 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,Z5438,Z1355,Z1355⟩,⟨Z2254,Z6114,Z2254,Z2254⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1568,(R Z5577 u117 117),Z1568,Z1568⟩,⟨(R u57 Z2512 57),(R Z6364 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,(R Z7205 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5196 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u102 102),(R Z5756 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2877 u117 117),(R Z6558 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3874,Z7518,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40035 ok40035)
