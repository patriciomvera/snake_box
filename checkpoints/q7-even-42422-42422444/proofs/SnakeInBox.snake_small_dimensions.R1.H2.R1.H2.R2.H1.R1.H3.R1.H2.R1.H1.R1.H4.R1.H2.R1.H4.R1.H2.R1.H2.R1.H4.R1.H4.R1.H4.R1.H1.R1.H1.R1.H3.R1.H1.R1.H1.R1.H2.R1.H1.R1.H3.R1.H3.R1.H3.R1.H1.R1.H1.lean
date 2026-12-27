import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s20347 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026937269984591944) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 6124994647185017716744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48384216432660) (lf 123157517262902)) (node (node (lf 1400971) (lf 136354072559722) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 972854492306014220) (lf 62126769446957) (lf 62126769446957)) (lf 1099008066820260004) (lf 1008906382558543900)) (node (node (lf 10537312403) (lf 138001461182484) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 855780697632538666) (lf 12953526453) (lf 12953526453)) (lf 1728691) (lf 9150666019036560490540)) (node (node (lf 86322065875085) (lf 134701315325990) (lf 86322065875085) (lf 86322065875085)) (lf 1026937276495052932) (lf 3293463) (lf 1116998268757737530))) (node (node (node (lf 1597575) (lf 1035953265466703944) (lf 1597575) (lf 1597575)) (node (lf 101166882259080) (lf 7305658325498614562824) (lf 101166882259080) (lf 101166882259080)) (lf 8120901705) (lf 125351037042695)) (node (node (lf 7527046286980976582794) (lf 9150666049822886068324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817457) (lf 101165136936982) (lf 16174817457) (lf 16174817457)) (lf 1108012517094375590) (lf 1035951070067343388)) (node (node (lf 1237015) (lf 134700241584150) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 107764891713604) (lf 864796144030826654) (lf 864796144030826654)) (lf 1121531563521802424) (lf 1080962874132201524)) (node (node (lf 158331889221648) (lf 138001058758704) (lf 158331889221648) (lf 158331889221648)) (lf 57730333745221) (lf 3162411) (lf 125359358771258))) (node (node (node (lf 4630683653) (lf 8486529206778466173004) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 104462732296200) (lf 26941055131661) (lf 26941055131661)) (lf 15101305045) (lf 15034171527)) (node (node (lf 1140957193) (lf 1130496974085505032) (lf 1140957193) (lf 1140957193)) (node (lf 3557179412) (lf 7305658338692754096160) (lf 3557179412) (lf 3557179412)) (lf 15906676941) (lf 9150449846254446313516)) (node (node (lf 14563844233) (lf 1130500274231050272) (lf 14563844233) (lf 14563844233)) (node (lf 1153027620231119024) (lf 108864402686022) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 17248952545) (lf 9150620987438333214772)) (node (node (lf 2886000675) (lf 134704671424600) (lf 2886000675) (lf 2886000675)) (lf 5167939596) (lf 3244399) (lf 123158187802688))) (node (node (node (lf 1237127) (lf 1035944469642133588) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 7305631306099873546252) (lf 3288719403) (lf 3288719403)) (lf 15504023779) (lf 1117018061242564708)) (node (node (lf 1812111379) (lf 1130493675819008012) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 891817190830424100) (lf 135802505322663) (lf 135802505322663)) (lf 811059) (lf 8486457131592242069548)) (node (node (lf 1270046982567772170) (lf 134702926430244) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 8338874188302428700867) (lf 3195149) (lf 1116992771199664182)) (node (node (lf 12148121765) (lf 134704670769240) (lf 12148121765) (lf 12148121765)) (lf 16107798672) (lf 119858311290924) (lf 1080987068757049408)))) (node (node (node (node (lf 548871) (lf 1117009263874179144) (lf 548871) (lf 548871)) (node (lf 12416589991) (lf 7305586267904576503816) (lf 12416589991) (lf 12416589991)) (lf 121510330671253) (lf 126453166161978)) (node (node (lf 42334217805837) (lf 1080989269927788644) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 828750302298767380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1892455) (lf 9150449837458353291292)) (node (node (lf 117108525670547) (lf 1130488178931875862) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 101166479114282) (lf 16711622837) (lf 16711622837)) (lf 2007253) (lf 123157382381620)) (node (node (lf 990879889489084556) (lf 138001058709546) (lf 990879889489084556) (lf 990879889489084556)) (lf 6912811079) (lf 3178785) (lf 126450682888250))) (node (node (node (lf 1335443) (lf 126450951569480) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 855777396815904776) (lf 58827831877675) (lf 58827831877675)) (lf 16711885013) (lf 9060565064)) (node (node (lf 1215997189231296518) (lf 1117024657037197418) (lf 1215997189231296518) (lf 1215997189231296518)) (node (lf 3691421747) (lf 7969885235038023893014) (lf 3691421747) (lf 3691421747)) (lf 66528037642343) (lf 8855464061865049227292)) (node (node (lf 100615985488019) (lf 1130496975293464602) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 891820490707484740) (lf 864796144030826654) (lf 864796144030826654)) (lf 2056429) (lf 8486457135990288580660)) (node (node (lf 15100813471) (lf 1103490772168654896) (lf 15100813471) (lf 15100813471)) (lf 1663051) (lf 3309873) (lf 136354475212858))) (node (node (node (lf 10000375941) (lf 9150666036628746534988) (lf 10000375941) (lf 10000375941)) (node (lf 24741830492172) (lf 7453376393276635529224) (lf 24741830492172) (lf 24741830492172)) (lf 14832803997) (lf 14630600711)) (node (node (lf 3288473609) (lf 138001461084168) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296319140) (lf 101165808025632) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7584178279) (lf 123156845625388)) (node (node (lf 14564139169) (lf 1130511269347491872) (lf 14564139169) (lf 14564139169)) (node (lf 5033746499) (lf 891820485338775620) (lf 5033746499) (lf 5033746499)) (lf 3187075) (lf 100060390441014)) (node (node (lf 15235063971) (lf 138001864179780) (lf 15235063971) (lf 15235063971)) (lf 112713566560397) (lf 3187075) (lf 1116998268757803072))) (node (node (node (lf 1188959098322862084) (lf 1117009263874359380) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 385067) (lf 855777397084340236) (lf 385067) (lf 385067)) (lf 15504007331) (lf 131950724382826)) (node (node (lf 12013707411) (lf 1103478675124649996) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 828755801064947750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056437) (lf 1035947772606201900)) (node (node (lf 8043492070650799079562) (lf 1130514568150859812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 55530505183301) (lf 3162383) (lf 8855392018564662329398)) (node (node (lf 15369281669) (lf 6493884492663606050824) (lf 15369281669) (lf 15369281669)) (lf 696403) (lf 1116987273641295879) (lf 9150611986836148224064)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630600776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 855768600722751496) (lf 11879620745) (lf 11879620745)) (lf 9003002018649834291348) (lf 131950724382778)) (node (node (lf 95118293082253) (lf 131956428636266) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 7969876226739257507860) (lf 12953460911) (lf 12953460911)) (lf 6912794663) (lf 1035913683047874588)) (node (node (lf 14295474325) (lf 1130496975025029142) (lf 14295474325) (lf 14295474325)) (node (lf 2039993) (lf 972881984525893674) (lf 2039993) (lf 2039993)) (lf 16577781943) (lf 9150449850652492824628)) (node (node (lf 10805829783) (lf 1130511270018580522) (lf 10805829783) (lf 10805829783)) (lf 15436669062) (lf 3178789) (lf 123159530078266))) (node (node (node (lf 1089541) (lf 136347495776328) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 882806691161735176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1126020867820241050) (lf 136348770959432)) (node (node (lf 1433745) (lf 1103464381204840456) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 855771900465643546) (lf 12282405043) (lf 12282405043)) (lf 62129454227529) (lf 9150666010240467468316)) (node (node (lf 14563860629) (lf 1130511268944838682) (lf 14563860629) (lf 14563860629)) (node (lf 532528) (lf 108864000032838) (lf 532528) (lf 532528)) (lf 2105565) (lf 1035951071677956148)) (node (node (lf 106113677893777) (lf 138000521297968) (lf 106113677893777) (lf 106113677893777)) (lf 120410282221763) (lf 3227975) (lf 126450951569466))) (node (node (node (lf 13221666949) (lf 1026943874570682452) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 828743704692031500) (lf 95119232770189) (lf 95119232770189)) (lf 17248821465) (lf 136354072715384)) (node (node (lf 11879456909) (lf 1103492968507588616) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296204436) (lf 972865487422292000) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1648379043383132206) (lf 1116987273641525292)) (node (node (lf 972878685320429716) (lf 134700912672800) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13624713411) (lf 909835983359918150) (lf 13624713411) (lf 13624713411)) (lf 3285391) (lf 918834384642572342)) (node (node (lf 8338730055520019054755) (lf 16845881448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14832738445) (lf 119857237549084) (lf 8486457142587358347328))) (node (node (node (lf 1187977) (lf 131956429504624) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 891813890684928012) (lf 12819243183) (lf 12819243183)) (lf 57731139264549) (lf 1008900885000323100)) (node (node (lf 14161207443) (lf 138001461116940) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 972878685722574886) (lf 12416639157) (lf 12416639157)) (lf 2056439) (lf 8486529189186280128556)) (node (node (lf 1286173) (lf 1130500274633703462) (lf 1286173) (lf 1286173)) (lf 125907840311491) (lf 3293455) (lf 1080987068085960758)) (node (node (lf 10846928735012479320070) (lf 5534689829625983565832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14295916691) (lf 119858848161844) (lf 1080969471202246720)))) (node (node (node (node (lf 1335429) (lf 126458870415432) (lf 1335429) (lf 1335429)) (node (lf 101166882275492) (lf 6493992579054663139336) (lf 101166882275492) (lf 101166882275492)) (lf 581655) (lf 1035933476740448320)) (node (node (lf 112711552966797) (lf 8855473108646722584676) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 972858890352525332) (lf 16174686381) (lf 16174686381)) (lf 135255434215590) (lf 123159933321244)) (node (node (lf 99516339626117) (lf 1130511268676403222) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959767066) (lf 101166881767472) (lf 3959767066) (lf 3959767066)) (lf 991320) (lf 123157382496308)) (node (node (lf 12819095703) (lf 1130522265135022122) (lf 12819095703) (lf 12819095703)) (lf 40136939708425) (lf 3227943) (lf 1117009263874179130))) (node (node (node (lf 4630585349) (lf 9150539935839179931724) (lf 4630585349) (lf 4630585349)) (node (lf 94569476931722) (lf 101164197412872) (lf 94569476931722) (lf 94569476931722)) (lf 15101305051) (lf 123159530528852)) (node (node (lf 1433735) (lf 1103472077786349576) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 101165405372442) (lf 12282388627) (lf 12282388627)) (lf 58830449360938) (lf 819749695013699628)) (node (node (lf 14564139159) (lf 137999044902938) (lf 14564139159) (lf 14564139159)) (node (lf 106115691323553) (lf 891820491110137924) (lf 106115691323553) (lf 106115691323553)) (lf 1153058959936815324) (lf 1026919678201331764)) (node (node (lf 8265006124671624773776) (lf 134703463465030) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 119860392116362) (lf 3244363) (lf 136347495776314))) (node (node (node (lf 188423) (lf 1117015867118256212) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 855768600991186956) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1859683) (lf 136354475335800)) (node (node (lf 11879587985) (lf 137997836943368) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 855780697229885476) (lf 105015777091751) (lf 105015777091751)) (lf 16175177905) (lf 9150503889449974857772)) (node (node (lf 1269787) (lf 1130496975964553252) (lf 1269787) (lf 1269787)) (lf 14161600707) (lf 3227913) (lf 1026920777310076982)) (node (node (lf 11611185315) (lf 1103500669249847366) (lf 11611185315) (lf 11611185315)) (lf 15101173905) (lf 1035913685531148316) (lf 123159933616192))) (node (node (node (lf 352267) (lf 126458467795046) (lf 352267) (lf 352267)) (node (lf 855780697969082534) (lf 7305793435686459179020) (lf 855780697969082534) (lf 855780697969082534)) (lf 55531914428452) (lf 1008905283046899740)) (node (node (lf 1220629) (lf 1130514566540247052) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 7969885243834116915238) (lf 136902151184567) (lf 136902151184567)) (lf 2056419) (lf 1035922479409578028)) (node (node (lf 18143888187405) (lf 1130511269750145062) (lf 18143888187405) (lf 18143888187405)) (lf 125908377182341) (lf 3227925) (lf 9150620988537844842550)) (node (node (lf 15503515811) (lf 7969660047360073564168) (lf 15503515811) (lf 15503515811)) (lf 48933972369429) (lf 1116991671687872523) (lf 123158993141832))))) (node (node (node (node (node (lf 286725) (lf 1035944469373550664) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 828744803935240200) (lf 11879637157) (lf 11879637157)) (lf 119311307530437) (lf 1116992772475125814)) (node (node (lf 1663115) (lf 1117024663613931632) (lf 1663115) (lf 1663115)) (node (lf 62125695672337) (lf 675621314945531924) (lf 62125695672337) (lf 62125695672337)) (lf 1099004218327990436) (lf 123155771768860)) (node (node (lf 12147925139) (lf 1103489670777962516) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 104465954062378) (lf 12953526453) (lf 12953526453)) (lf 9224480056518695862450) (lf 819754093060210740)) (node (node (lf 88521223348365) (lf 137999850209318) (lf 88521223348365) (lf 88521223348365)) (lf 8412670172895966150788) (lf 3195163) (lf 116553870278714))) (node (node (node (lf 1204363) (lf 125351439925320) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7453232278088559411208) (lf 1400875) (lf 1400875)) (lf 66526426865737) (lf 125353386082376)) (node (node (lf 7527046286980775231620) (lf 1080990361923174502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 7305793441184017317910) (lf 16174686353) (lf 16174686353)) (lf 62129454243941) (lf 1080987066341130268)) (node (node (lf 1252030384766599174) (lf 1130491477735243802) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105565935550638) (lf 108864403341382) (lf 105565935550638) (lf 105565935550638)) (lf 1153058410180837560) (lf 1116991671688036404)) (node (node (lf 10805829789) (lf 134702926528560) (lf 10805829789) (lf 10805829789)) (lf 48933166948361) (lf 3195179) (lf 126458870415418))) (node (node (node (lf 4630814725) (lf 9150611993433217990732) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7305793433487435923464) (lf 24741897609229) (lf 24741897609229)) (lf 15101305037) (lf 15034171531)) (node (node (lf 2214731789) (lf 1130500272620437512) (lf 2214731789) (lf 2214731789)) (node (lf 29140413874196) (lf 7305703374689027883040) (lf 29140413874196) (lf 29140413874196)) (lf 15906676909) (lf 918828887084433452)) (node (node (lf 14564139157) (lf 138001058627616) (lf 14564139157) (lf 14564139157)) (node (lf 1153027620231119008) (lf 118760007336024) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 17248952513) (lf 1080962874132480052)) (node (node (lf 11208532131) (lf 138003206307928) (lf 11208532131) (lf 11208532131)) (lf 13758980293) (lf 3285391) (lf 1026926274868215872))) (node (node (node (lf 1368199) (lf 8855473099850629562452) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 855774098549407756) (lf 3288719399) (lf 3288719399)) (lf 15369789635) (lf 126453166194790)) (node (node (lf 1812127763) (lf 1130494775330652172) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 7969885242734605287460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 679987) (lf 8855392013067104190508)) (node (node (lf 87421711769747) (lf 138001461313572) (lf 87421711769747) (lf 87421711769747)) (lf 1613893) (lf 3244301) (lf 1008922876978036790)) (node (node (lf 15369347237) (lf 5534653800828964536328) (lf 15369347237) (lf 15369347237)) (lf 131956429389968) (lf 1026915282369413164) (lf 1117015865776078912)))) (node (node (node (node (lf 286739) (lf 15034171464) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 7453160220494521352200) (lf 11879637129) (lf 11879637129)) (lf 9003002018649834406084) (lf 7114014727)) (node (node (lf 80999653353768227677749252) (lf 1117018066946818148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 855771900062990356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 7047274567) (lf 954848888547246108)) (node (node (lf 117110136283283) (lf 1130491477466808342) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581241) (lf 882809991978319914) (lf 1581241) (lf 1581241)) (lf 2007221) (lf 98963160514612)) (node (node (lf 990878240020267148) (lf 134702926479402) (lf 990878240020267148) (lf 990878240020267148)) (lf 12027736542807803314182) (lf 3211553) (lf 131948912115770))) (node (node (node (lf 1597587) (lf 1080990361923141704) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 7305676339897124077576) (lf 58827831894059) (lf 58827831894059)) (lf 16711950553) (lf 9329000520)) (node (node (lf 1187979) (lf 1103458883646619656) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 891795196571336726) (lf 3959857203) (lf 3959857203)) (lf 62129454243913) (lf 9150611967044938924060)) (node (node (lf 819742003734659206) (lf 1130500273828397082) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 972885284000301124) (lf 105015575691422) (lf 105015575691422)) (lf 2056413) (lf 9150539922645040398388)) (node (node (lf 10805813393) (lf 1130512369932877872) (lf 10805813393) (lf 10805813393)) (lf 1486229663507824650) (lf 3350935) (lf 125351439925306))) (node (node (node (lf 11074117765) (lf 119860995375188) (lf 11074117765) (lf 11074117765)) (node (lf 26391299260428) (lf 7969885227341442498568) (lf 26391299260428) (lf 26391299260428)) (lf 14832738461) (lf 14630838378)) (node (node (lf 3288604689) (lf 1103489669972656136) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319124) (lf 7305793446681575456800) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 925803) (lf 1026915279751938092)) (node (node (lf 14564139145) (lf 1103490771094913056) (lf 14564139145) (lf 14564139145)) (node (lf 5570650179) (lf 909834883848290372) (lf 5570650179) (lf 5570650179)) (lf 3195139) (lf 123157516599350)) (node (node (lf 11476983971) (lf 138001998397510) (lf 11476983971) (lf 11476983971)) (lf 14832738501) (lf 3219847) (lf 9150503900445091135552))) (node (node (node (lf 9740205138888510980100) (lf 9150666041026793046100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 385063) (lf 7305676342096147333132) (lf 385063) (lf 385063)) (lf 1035953273856082082) (lf 136348770959466)) (node (node (lf 14161191059) (lf 1130500272888872972) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 7305676356389798494246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2007267) (lf 119858311020588)) (node (node (lf 981871590655615114) (lf 134701181108260) (lf 981871590655615114) (lf 981871590655615114)) (lf 55531042054213) (lf 3211535) (lf 123159933534262)) (node (node (lf 125906229502117) (lf 828739306377019400) (lf 125906229502117) (lf 125906229502117)) (lf 5704933395) (lf 1116987274916986924) (lf 1035933474525855808)))) (node (node (node (node (lf 1106053) (lf 131956025983048) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 828750301493461000) (lf 12416491657) (lf 12416491657)) (lf 729159) (lf 136347495383051)) (node (node (lf 112710479126669) (lf 136354475212906) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 882786897804951572) (lf 16174686383) (lf 16174686383)) (lf 127008828350631) (lf 1080949679992668188)) (node (node (lf 12147925125) (lf 1130500273559961622) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 882798992432857130) (lf 32439015923739) (lf 32439015923739)) (lf 2039929) (lf 918833285130944564)) (node (node (lf 12819112095) (lf 1103490771766001706) (lf 12819112095) (lf 12819112095)) (lf 126457193447558) (lf 3195173) (lf 1026937269984591930))) (node (node (node (lf 872488965) (lf 1117024657037197384) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 891813890416492552) (lf 783720904639398026) (lf 783720904639398026)) (lf 1126020867820175514) (lf 1080976069815566412)) (node (node (lf 1302667) (lf 1130485978969063432) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 7305631313796454940698) (lf 12148170915) (lf 12148170915)) (lf 66527500738633) (lf 810742495758942252)) (node (node (lf 10805764233) (lf 1103490770692259866) (lf 10805764233) (lf 10805764233)) (node (lf 532512) (lf 972888582535184458) (lf 532512) (lf 532512)) (lf 2007277) (lf 123157382774836)) (node (node (lf 123708011454621) (lf 16443228344) (lf 123708011454621) (lf 123708011454621)) (lf 981896882577490058) (lf 3293511) (lf 1080990361923141690))) (node (node (node (lf 13221798021) (lf 1035951073825439828) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 855765302456254476) (lf 97318390243469) (lf 97318390243469)) (lf 15101272225) (lf 125359359058020)) (node (node (lf 1187981) (lf 1130514566271811592) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 855775199671664676) (lf 1499191) (lf 1499191)) (lf 1974385) (lf 7822338316140471222316)) (node (node (lf 972878684649324680) (lf 137999447556128) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161584323) (lf 972886378143219782) (lf 14161584323) (lf 14161584323)) (lf 3318163) (lf 954863182198407222)) (node (node (lf 1351717) (lf 1103490773510832196) (lf 1351717) (lf 1351717)) (lf 15906480269) (lf 1026906486007955484) (lf 954868681233039424))) (node (node (node (lf 1138699) (lf 136354476015736) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 972878683977744396) (lf 11745452199) (lf 11745452199)) (lf 57731139018789) (lf 8486276978811053899804)) (node (node (lf 12013756563) (lf 1103489670241091596) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 101166210678822) (lf 136901614297269) (lf 136901614297269)) (lf 2023651) (lf 1026915280154820652)) (node (node (lf 18143888236565) (lf 138001058676774) (lf 18143888236565) (lf 18143888236565)) (lf 125908377182403) (lf 3326223) (lf 1117015865104990262)) (node (node (lf 10847144907794593103878) (lf 828743704423596040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14698569923) (lf 123157383045172) (lf 1116998268758081600)))) (node (node (node (node (lf 1597573) (lf 15033253960) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 855774098280972296) (lf 96768164659336) (lf 96768164659336)) (lf 1777753) (lf 1116998270033264704)) (node (node (lf 6346382602072256233604) (lf 9150621013826612281444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 7305631311597431685142) (lf 132504104607917) (lf 132504104607917)) (lf 127008761233574) (lf 1035947771532460060)) (node (node (lf 117110136348821) (lf 1103490770423824406) (lf 117110136348821) (lf 117110136348821)) (node (lf 32438948806682) (lf 7969885249331675054128) (lf 32438948806682) (lf 32438948806682)) (lf 1153058410315284696) (lf 1026919677798449204)) (node (node (lf 855771900802187414) (lf 134701583761450) (lf 855771900802187414) (lf 855771900802187414)) (lf 57730333745223) (lf 3260711) (lf 126458467762234))) (node (node (node (lf 1409392645) (lf 123159933714508) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 882809989696618504) (lf 95668988559498) (lf 95668988559498)) (lf 14832853205) (lf 116557561544788)) (node (node (lf 1433759) (lf 1103473177297993736) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 7305793443383040573466) (lf 1482805) (lf 1482805)) (lf 16175177957) (lf 1116987273641410604)) (node (node (lf 10805747849) (lf 1130493677161185312) (lf 10805747849) (lf 10805747849)) (node (lf 106115288670369) (lf 972885284402954308) (lf 106115288670369) (lf 106115288670369)) (lf 17249018097) (lf 9150611980239078457396)) (node (node (lf 1335331) (lf 138001998348358) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 3260747) (lf 1117024657037197370))) (node (node (node (lf 319495) (lf 8486529211176512684116) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 7305604284502109274124) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6913040483) (lf 1080989263955099748)) (node (node (lf 1319057) (lf 1130485979237498892) (lf 1319057) (lf 1319057)) (node (lf 105015777091735) (lf 972878685588357156) (lf 105015777091735) (lf 105015777091735)) (lf 17248952497) (lf 981901278542725164)) (node (node (lf 32437539397651) (lf 1103478676735262756) (lf 32437539397651) (lf 32437539397651)) (lf 15235342531) (lf 3293449) (lf 1035927976699035702)) (node (node (lf 12148056227) (lf 134703462809670) (lf 12148056227) (lf 12148056227)) (lf 16175079569) (lf 1116978478823964700) (lf 119859653197888))) (node (node (node (lf 614411) (lf 1080990369036763238) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 7453376395475658784780) (lf 1450033) (lf 1450033)) (lf 57181383196708) (lf 8486313007608072929308)) (node (node (lf 46732801187861) (lf 134699570495500) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515703) (lf 891803992664358950) (lf 1515703) (lf 1515703)) (lf 2056371) (lf 9150620983040286703660)) (node (node (lf 15944663597068) (lf 1103490771497566246) (lf 15944663597068) (lf 15944663597068)) (lf 1026937276964839618) (lf 3162391) (lf 9150666024534118629430)) (node (node (lf 12282355879) (lf 666607518621007880) (lf 12282355879) (lf 12282355879)) (lf 48384216547396) (lf 1116991672963498036) (lf 1035940071326974024))))) (node (node (node (node (node (lf 548869) (lf 116555346772040) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 855766401699463176) (lf 12416508069) (lf 12416508069)) (lf 121510599237829) (lf 14630871098)) (node (node (lf 1155085) (lf 1035953273654001764) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 828747003763834900) (lf 62126769446929) (lf 62126769446929)) (lf 9003074083391570215076) (lf 1116978477548388380)) (node (node (lf 14295408787) (lf 1103490770289606676) (lf 14295408787) (lf 14295408787)) (node (lf 1515701) (lf 891813892698193962) (lf 1515701) (lf 1515701)) (lf 2040053) (lf 819754095341912116)) (node (node (lf 720662262378037388) (lf 1103478677137915946) (lf 720662262378037388) (lf 720662262378037388)) (lf 1026937276964839556) (lf 3244315) (lf 15032975418))) (node (node (node (lf 1335435) (lf 1080989262411497544) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 6494019600652427411464) (lf 32438747504683) (lf 32438747504683)) (lf 136904298930389) (lf 125351037042699)) (node (node (lf 139275) (lf 1117019159479009382) (lf 139275) (lf 139275)) (node (lf 8855301943827497320592) (lf 7969876227838769135638) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 66527500755045) (lf 1117015863360159772)) (node (node (lf 12282159251) (lf 1130493676758532122) (lf 12282159251) (lf 12282159251)) (node (lf 105565935550622) (lf 111063426596938) (lf 105565935550622) (lf 105565935550622)) (lf 2056411) (lf 9150503893848021368884)) (node (node (lf 106113677910173) (lf 138001461411888) (lf 106113677910173) (lf 106113677910173)) (lf 57729259970569) (lf 3244331) (lf 15033253946))) (node (node (node (lf 9463472261) (lf 9150621000632472748108) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 7969876220142187741192) (lf 26941055082509) (lf 26941055082509)) (lf 15101304989) (lf 126458468032614)) (node (node (lf 3288473613) (lf 134702523547656) (lf 3288473613) (lf 3288473613)) (node (lf 3557064724) (lf 891813892027105312) (lf 3557064724) (lf 3557064724)) (lf 15906480301) (lf 954857684640268332)) (node (node (lf 12416458889) (lf 138001461280800) (lf 12416458889) (lf 12416458889)) (node (lf 1153027619828400288) (lf 7453376426261984362564) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 17248821441) (lf 1116991671688314932)) (node (node (lf 11476967587) (lf 16443179112) (lf 11476967587) (lf 11476967587)) (lf 14832738507) (lf 3342703) (lf 1035933474257174592))) (node (node (node (lf 1630343) (lf 9150621005030519259220) (lf 1630343) (lf 1630343)) (node (lf 401455) (lf 7305658327697637818380) (lf 401455) (lf 401455)) (lf 15369789603) (lf 1080990363735162982)) (node (node (lf 10134659219) (lf 1103475376589717516) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 891802893152731172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6577340466) (lf 9150539918246993887276)) (node (node (lf 120407060603027) (lf 1103489671851704356) (lf 120407060603027) (lf 120407060603027)) (lf 42336097181763) (lf 3260685) (lf 8412670160794827784246)) (node (node (lf 12148056197) (lf 6051162634893771505672) (lf 12148056197) (lf 12148056197)) (lf 16107962512) (lf 1035922481624170540) (lf 8486529200181396406336)))) (node (node (node (node (lf 548883) (lf 125358956118088) (lf 548883) (lf 548883)) (node (lf 12416508041) (lf 7969669054559328321544) (lf 12416508041) (lf 12416508041)) (lf 9003002018649834406036) (lf 7114014731)) (node (node (lf 81000833945388945089052676) (lf 1080990369439416422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 972878684514615316) (lf 11879702701) (lf 11879702701)) (lf 7047274535) (lf 123155771883548)) (node (node (lf 10537312389) (lf 1130493676490096662) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 891817191233077290) (lf 16711688377) (lf 16711688377)) (lf 16712130791) (lf 864790089333997620)) (node (node (lf 990879889489035404) (lf 138001461362730) (lf 990879889489035404) (lf 990879889489035404)) (lf 13356253318) (lf 3244321) (lf 136347495497786))) (node (node (node (lf 1597603) (lf 1117019159478976584) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 855780695350837256) (lf 58827831861283) (lf 58827831861283)) (lf 136354476007636) (lf 131950455947336)) (node (node (lf 1187975) (lf 1130480481410842632) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 972859989864153110) (lf 3959873587) (lf 3959873587)) (lf 66527500755017) (lf 9150620974244193681436)) (node (node (lf 10805764245) (lf 138001058578458) (lf 10805764245) (lf 10805764245)) (node (lf 1581121) (lf 107764488405060) (lf 1581121) (lf 1581121)) (lf 2105589) (lf 1080983769416859700)) (node (node (lf 12953329821) (lf 1130514568956166192) (lf 12953329821) (lf 12953329821)) (lf 1486246156249423882) (lf 3162439) (lf 1080989262411497530))) (node (node (node (lf 13221601413) (lf 1080983771564343380) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 891787499989942280) (lf 97318390292645) (lf 97318390292645)) (lf 15101305049) (lf 14630871146)) (node (node (lf 9731940489) (lf 1103490769484300296) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 7969885240535582031904) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 925799) (lf 1035922479140896812)) (node (node (lf 828750302433935496) (lf 1130512368859136032) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 6644392003) (lf 972885278631592004) (lf 6644392003) (lf 6644392003)) (lf 3219847) (lf 1116992771199549494)) (node (node (lf 12013887651) (lf 138002266832970) (lf 12013887651) (lf 12013887651)) (lf 15906480325) (lf 136348770959367) (lf 1008922877649125440))) (node (node (node (lf 9740205138888510980100) (lf 125359359737956) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702699) (lf 855780695619272716) (lf 11879702699) (lf 11879702699)) (lf 1876069) (lf 1117024658043895920)) (node (node (lf 10403111059) (lf 134702523580428) (lf 10403111059) (lf 10403111059)) (node (lf 106115288719541) (lf 104465954029606) (lf 106115288719541) (lf 106115288719541)) (lf 2007251) (lf 1117012565899018284)) (node (node (lf 981870491076804746) (lf 137999715991588) (lf 981870491076804746) (lf 981870491076804746)) (lf 55531042086981) (lf 3244303) (lf 1117012566570106934)) (node (node (lf 125905692565637) (lf 855760904141242376) (lf 125905692565637) (lf 125905692565637)) (lf 14698586323) (lf 98965106786356) (lf 8855473088855513284672)))) (node (node (node (node (lf 1138821) (lf 136354072559688) (lf 1138821) (lf 1138821)) (node (lf 12416589961) (lf 7305631303900850290696) (lf 12416589961) (lf 12416589961)) (lf 729111) (lf 136348770959418)) (node (node (lf 95118293049477) (lf 1117024664016584816) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 7969885233938512265236) (lf 12953460909) (lf 12953460909)) (lf 135805189808295) (lf 1116978477548503068)) (node (node (lf 14295408773) (lf 138001058545686) (lf 14295408773) (lf 14295408773)) (node (lf 3959832618) (lf 891813893100847152) (lf 3959832618) (lf 3959832618)) (lf 8121024600) (lf 954862082686779444)) (node (node (lf 10671579287) (lf 1130512369530224682) (lf 10671579287) (lf 10671579287)) (lf 48933166964805) (lf 3162407) (lf 1035944469373550650))) (node (node (node (lf 1409359877) (lf 981901280690208844) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 909828288926007304) (lf 783720904639398026) (lf 783720904639398026)) (lf 9224362949183415074970) (lf 1117004867103031372)) (node (node (lf 1433739) (lf 1130488177992351752) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 891813891624452122) (lf 12148170899) (lf 12148170899)) (lf 66528037642313) (lf 810742498040643628)) (node (node (lf 14563942551) (lf 1130512368456482842) (lf 14563942551) (lf 14563942551)) (node (lf 106115691389105) (lf 111063023288394) (lf 106115691389105) (lf 106115691389105)) (lf 2007261) (lf 1080987067951743028)) (node (node (lf 12953329809) (lf 16845881528) (lf 12953329809) (lf 12953329809)) (lf 112163810721930) (lf 3342663) (lf 1117019159478976570))) (node (node (node (lf 1105927) (lf 123159530258516) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 675616916899020812) (lf 792728653582860428) (lf 792728653582860428)) (lf 17248821409) (lf 15033524330)) (node (node (lf 11879456905) (lf 1103500665089097736) (lf 11879456905) (lf 11879456905)) (node (lf 3691397158) (lf 828755800930730020) (lf 3691397158) (lf 3691397158)) (lf 7584161841) (lf 8412634126500250615852)) (node (node (lf 972878685320429704) (lf 1130494776941264932) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15235326147) (lf 972888577166475338) (lf 15235326147) (lf 15235326147)) (lf 3178761) (lf 119858981830710)) (node (node (lf 55528894341157) (lf 1103500669115629636) (lf 55528894341157) (lf 55528894341157)) (lf 8707854107422429315212) (lf 1026906486276390940) (lf 8855392024062220468288))) (node (node (node (lf 106507) (lf 1080989269525135460) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 101164465848332) (lf 12819226795) (lf 12819226795)) (lf 57181383442500) (lf 9150359765465805717532)) (node (node (lf 14161240211) (lf 1103490769752735756) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 882809991709884454) (lf 12953526455) (lf 12953526455)) (lf 2023635) (lf 8855464070661142249516)) (node (node (lf 18143888236557) (lf 138001461329958) (lf 18143888236557) (lf 18143888236557)) (lf 125908377247941) (lf 3178773) (lf 8855464076158700388406)) (node (node (lf 10847144912193109417990) (lf 7231790284410349322248) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14698569875) (lf 1035926879670681652) (lf 9150666030031676768320)))) (node (node (node (node (lf 1204359) (lf 131956428636232) (lf 1204359) (lf 1204359)) (node (lf 101166211170440) (lf 6272640657369000624136) (lf 101166211170440) (lf 101166211170440)) (lf 5973385289) (lf 14630871112)) (node (node (lf 7526974222789667537028) (lf 1080989262411546724) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 720658410730946582) (lf 132503030833297) (lf 132503030833297)) (lf 1108012517094375590) (lf 1117012564825276444)) (node (node (lf 117110136283269) (lf 1130512368188047382) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691372719) (lf 891809490222497840) (lf 106115691372719) (lf 106115691372719)) (lf 1153058410315284664) (lf 1035926877187407924)) (node (node (lf 1318945) (lf 138000118644778) (lf 1318945) (lf 1318945)) (lf 48933166964745) (lf 3309863) (lf 14630600762))) (node (node (node (lf 2483134469) (lf 1117012568046501964) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 891817188951375880) (lf 1417261) (lf 1417261)) (lf 14832853197) (lf 1117009264881107028)) (node (node (lf 783713206245867654) (lf 1130494775062216712) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 29140480991253) (lf 7969885237237047148570) (lf 29140480991253) (lf 29140480991253)) (lf 16175177933) (lf 864785691287486508)) (node (node (lf 12416458901) (lf 1130494776672829472) (lf 12416458901) (lf 12416458901)) (node (lf 141300197695665) (lf 107764891058244) (lf 141300197695665) (lf 141300197695665)) (lf 17249018081) (lf 1035926877456089140)) (node (node (lf 2617548835) (lf 134703731900490) (lf 2617548835) (lf 2617548835)) (lf 42336231399437) (lf 3342667) (lf 954868679756546112))) (node (node (node (lf 581639) (lf 1026937270387376212) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 828750301761896460) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 7181475939) (lf 1117018059967332359)) (node (node (lf 1450129) (lf 1130491476795719692) (lf 1450129) (lf 1450129)) (node (lf 105015642841239) (lf 101166076461092) (lf 105015642841239) (lf 105015642841239)) (lf 140753663525040) (lf 1008922876306948140)) (node (node (lf 10404224881745549475850) (lf 1130500274499485732) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 14161633475) (lf 3326217) (lf 100062672257078)) (node (node (lf 15369281699) (lf 138001997692998) (lf 15369281699) (lf 15369281699)) (lf 16107962572) (lf 94567328710700) (lf 1117012567241195584))) (node (node (node (lf 1155211) (lf 1117019166055792742) (lf 1155211) (lf 1155211)) (node (lf 35737416622125) (lf 7969885229540465754124) (lf 35737416622125) (lf 35737416622125)) (lf 125909316706469) (lf 9150395794262824747036)) (node (node (lf 10182836931262867980292) (lf 1130485979774369812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 972868785957175334) (lf 16711622839) (lf 16711622839)) (lf 1859795) (lf 1080958476085968940)) (node (node (lf 88521223397525) (lf 1130512369261789222) (lf 88521223397525) (lf 88521223397525)) (lf 954875284410613892) (lf 3227927) (lf 105557948629050)) (node (node (lf 15503581351) (lf 5682272789415183171592) (lf 15503581351) (lf 15503581351)) (lf 48384216547348) (lf 100064618414134) (lf 1117004865827602504))))) (node (node (node (node (node (lf 286727) (lf 1080980466318344264) (lf 286727) (lf 286727)) (node (lf 11208532105) (lf 7231799291609604079624) (lf 11208532105) (lf 11208532105)) (lf 119311307415701) (lf 15033524282)) (node (node (lf 42333143932933) (lf 125359358820452) (lf 42333143932933) (lf 42333143932933)) (node (lf 11215908654132681342992) (lf 855768601528057876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1099008066820014244) (lf 1008911880116764700)) (node (node (lf 99516339626131) (lf 1130514567077117972) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 972878685991010346) (lf 16711622837) (lf 16711622837)) (lf 2007269) (lf 98960878813236)) (node (node (lf 990879889489084564) (lf 1130500274902138922) (lf 990879889489084564) (lf 990879889489084564)) (lf 1630279) (lf 3277083) (lf 125351037042746))) (node (node (node (lf 1597579) (lf 1117018059967332424) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 828755799051681800) (lf 58827026571307) (lf 58827026571307)) (lf 15101272277) (lf 126452897726536)) (node (node (lf 385035) (lf 9150666050922397696102) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 882787997316579350) (lf 1466419) (lf 1466419)) (lf 57731273498697) (lf 8486529180390187106332)) (node (node (lf 12282224791) (lf 1130494776270176282) (lf 12282224791) (lf 12282224791)) (node (lf 105565935485086) (lf 12752191592) (lf 105565935485086) (lf 105565935485086)) (lf 2105595) (lf 1008922876843819060)) (node (node (lf 12953329823) (lf 1130511270421233712) (lf 12953329823) (lf 12953329823)) (lf 57730333745161) (lf 3178801) (lf 131956428636218))) (node (node (node (lf 13221568645) (lf 1117004865827848268) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309604) (lf 882780300735184904) (lf 26391299309604) (lf 26391299309604)) (lf 14832804045) (lf 126458468065382)) (node (node (lf 2214731785) (lf 138001058430984) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 972878685319921696) (lf 99517816152213) (lf 99517816152213)) (lf 1080994217999302828) (lf 119858310742060)) (node (node (lf 14563942537) (lf 1103489671583268896) (lf 14563942537) (lf 14563942537)) (node (lf 1597507) (lf 7969885260326791331908) (lf 1597507) (lf 1597507)) (lf 3162371) (lf 9150666023434607001652)) (node (node (lf 12013838499) (lf 16845832296) (lf 12013838499) (lf 12013838499)) (lf 13758980237) (lf 3252619) (lf 105560230395968))) (node (node (node (lf 1122313) (lf 1080980466318524500) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 828755799320117260) (lf 3154468903) (lf 3154468903)) (lf 15504007363) (lf 1117019160754192486)) (node (node (lf 10403094675) (lf 1130496974353940492) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 972867686445547556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2023669) (lf 123159933452332)) (node (node (lf 711654513434574986) (lf 1103490771363348516) (lf 711654513434574986) (lf 711654513434574986)) (lf 46734412161093) (lf 3326221) (lf 8486457137089800208438)) (node (node (lf 15369412773) (lf 6272523563778688778248) (lf 15369412773) (lf 15369412773)) (lf 1728595) (lf 94567328989228) (lf 1026926275271098432)))) (node (node (node (node (lf 548899) (lf 126458467762248) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 675614717875765256) (lf 12416589989) (lf 12416589989)) (lf 9003002017000365523092) (lf 9329000506)) (node (node (lf 81000834017446539126980612) (lf 1117019166458445926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849709) (lf 7305793440084505690132) (lf 132503030849709) (lf 132503030849709)) (lf 57731273252903) (lf 1026906483658915868)) (node (node (lf 12147990677) (lf 1130494776001740822) (lf 12147990677) (lf 12147990677)) (node (lf 16711688377) (lf 909831589742592042) (lf 16711688377) (lf 16711688377)) (lf 16712130743) (lf 864790091615698996)) (node (node (lf 10805829787) (lf 1103489672254357546) (lf 10805829787) (lf 10805829787)) (lf 126457193447558) (lf 3277089) (lf 1117004865827602490))) (node (node (node (lf 7158066364012550996100) (lf 131948912394312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 104465953783816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1126020867820241098) (lf 136348502523976)) (node (node (lf 1302673) (lf 1103463281693196296) (lf 1302673) (lf 1302673)) (node (lf 3959840787) (lf 828750302701420570) (lf 3959840787) (lf 3959840787)) (lf 66528037642341) (lf 1116978477548781596)) (node (node (lf 10134659209) (lf 138001461231642) (lf 10134659209) (lf 10134659209)) (node (lf 4362469408) (lf 972886383511928902) (lf 4362469408) (lf 4362469408)) (lf 2105581) (lf 1117012566435889204)) (node (node (lf 15100813469) (lf 134701986414640) (lf 15100813469) (lf 15100813469)) (lf 1486246156182241290) (lf 3211591) (lf 1117018059967332410))) (node (node (node (lf 11074183301) (lf 1117012568583372884) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 972852293282758664) (lf 97318390292621) (lf 97318390292621)) (lf 15101304993) (lf 131956026204272)) (node (node (lf 10805715085) (lf 1130512367248523272) (lf 10805715085) (lf 10805715085)) (node (lf 1098977826827436180) (lf 891800694129475616) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 876647) (lf 1080958476085690412)) (node (node (lf 972865490509791368) (lf 1130514567882424352) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13356277955) (lf 7969903275824812474438) (lf 13356277955) (lf 13356277955)) (lf 3252619) (lf 864791188845625398)) (node (node (lf 15235113123) (lf 138003206357080) (lf 15235113123) (lf 15235113123)) (lf 13758931085) (lf 85771235688476) (lf 8412670166292385923136))) (node (node (node (lf 1188989885118226438) (lf 126458871365734) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11879702695) (lf 7305703363693911605260) (lf 11879702695) (lf 11879702695)) (lf 57731139264581) (lf 1117024658312331376)) (node (node (lf 12013723795) (lf 138001058463756) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 891813892429758502) (lf 12416639157) (lf 12416639157)) (lf 2007219) (lf 1117015864433901612)) (node (node (lf 981871590588432522) (lf 1130496976098770982) (lf 981871590588432522) (lf 981871590588432522)) (lf 117111747289283) (lf 3260687) (lf 1026943872557416502)) (node (node (lf 8412526040113556504708) (lf 7305541231908302716936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916739) (lf 98965375221812) (lf 9150620994035402981440)))) (node (node (node (node (lf 1204357) (lf 125359358771272) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 6272631650169745866760) (lf 828759099600830600) (lf 828759099600830600)) (lf 679959) (lf 105562176553024)) (node (node (lf 112710479093893) (lf 1035953265735155812) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 891794097059708948) (lf 11879686289) (lf 11879686289)) (lf 135255434215622) (lf 9150539909450900865052)) (node (node (lf 14295670933) (lf 138001461198870) (lf 14295670933) (lf 14295670933)) (node (lf 3959832602) (lf 972878686393663536) (lf 3959832602) (lf 3959832602)) (lf 991336) (lf 119858847612980)) (node (node (lf 12819095707) (lf 1130514568553513002) (lf 12819095707) (lf 12819095707)) (lf 57729259987013) (lf 3211559) (lf 1080980466318344250))) (node (node (node (lf 2483101701) (lf 8486457149184428113996) (lf 2483101701) (lf 2483101701)) (node (lf 95669055742090) (lf 972878683709308936) (lf 95669055742090) (lf 95669055742090)) (lf 1126020317460381850) (lf 123159530496084)) (node (node (lf 1302663) (lf 1103469878763061256) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 972878684917268506) (lf 12282388643) (lf 12282388643)) (lf 7181262891) (lf 9150395803058917769260)) (node (node (lf 14563860617) (lf 1130514567479771162) (lf 14563860617) (lf 14563860617)) (node (lf 106115691389089) (lf 118759604682840) (lf 106115691389089) (lf 106115691389089)) (lf 1941725) (lf 1117015864970772532)) (node (node (lf 15101075617) (lf 134703329247300) (lf 15101075617) (lf 15101075617)) (lf 119860459298954) (lf 3195211) (lf 131948912394298))) (node (node (node (lf 73735) (lf 1080987070099226708) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 828747003226963980) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1153045214430691488) (lf 131956428636167)) (node (node (lf 1187977) (lf 134699302060040) (lf 1187977) (lf 1187977)) (node (lf 3691397142) (lf 855777398694952996) (lf 3691397142) (lf 3691397142)) (lf 7584153648) (lf 918828889097732140)) (node (node (lf 972878685320413320) (lf 1103475378200330276) (lf 972878685320413320) (lf 972878685320413320)) (lf 13624729795) (lf 3211529) (lf 123157516714038)) (node (node (lf 10773132750418740527108) (lf 134703328591940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16175079629) (lf 1035913685262712860) (lf 9150539929242110165056))) (node (node (node (lf 221195) (lf 1117018066544164964) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 882809989965053964) (lf 12819226791) (lf 12819226791)) (lf 57181383442468) (lf 810733699665920028)) (node (node (lf 7748434236364146507923) (lf 1130512367516958732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7305793449980110340134) (lf 12953526455) (lf 12953526455)) (lf 2023603) (lf 9150611975841031946284)) (node (node (lf 15944730714125) (lf 1103489671985922086) (lf 15944730714125) (lf 15944730714125)) (lf 125907840311429) (lf 3195157) (lf 9150611981338590085174)) (node (node (lf 12282290339) (lf 7305577260705321746440) (lf 12282290339) (lf 12282290339)) (lf 1744981) (lf 1080962875944468532) (lf 954875276826345544)))) (node (node (node (node (lf 1335431) (lf 136354475212872) (lf 1335431) (lf 1335431)) (node (lf 101166882275464) (lf 855775197792616456) (lf 101166882275464) (lf 101166882275464)) (lf 8120901717) (lf 15033491528)) (node (node (lf 7527046280383705464964) (lf 1117018059967381604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 747680008495218710) (lf 12953460881) (lf 12953460881)) (lf 135255433986214) (lf 1026943870812586012)) (node (node (lf 7822230220957683957892) (lf 1130514567211335702) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372703) (lf 972874283515314224) (lf 106115691372703) (lf 106115691372703)) (lf 9445854497302812229816) (lf 98963160629300)) (node (node (lf 1297071879269613584) (lf 134702523875376) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 57729259986953) (lf 3326247) (lf 136354072559674))) (node (node (node (lf 2483200005) (lf 1117015866581385292) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 909831587460890632) (lf 26941055131685) (lf 26941055131685)) (lf 14832853149) (lf 1117009265149542484)) (node (node (lf 1187857) (lf 1103475376321282056) (lf 1187857) (lf 1187857)) (node (lf 3557179428) (lf 7305649331493499338784) (lf 3557179428) (lf 3557179428)) (lf 16175177901) (lf 864785693569187884)) (node (node (lf 14563942549) (lf 1130496975696117792) (lf 14563942549) (lf 14563942549)) (node (lf 869299194036617376) (lf 972886383914582086) (lf 869299194036617376) (lf 869299194036617376)) (lf 17249018049) (lf 8855473082258443518004)) (node (node (lf 2885984291) (lf 138002266783818) (lf 2885984291) (lf 2885984291)) (lf 5167988748) (lf 3318163) (lf 119859652919360))) (node (node (node (lf 1122439) (lf 9150611997831264501844) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 855771899526119436) (lf 1433647) (lf 1433647)) (lf 7181492323) (lf 1117018060974129252)) (node (node (lf 1543675923) (lf 1103472078054785036) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 882809991575666724) (lf 105015642742935) (lf 105015642742935)) (lf 811091) (lf 8412670155297269645356)) (node (node (lf 1270030489893355530) (lf 138001058660388) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 15235375299) (lf 3178765) (lf 1080963973643829302)) (node (node (lf 125905692565667) (lf 138002266128458) (lf 125905692565667) (lf 125905692565667)) (lf 15034056848) (lf 954857688331354156) (lf 1026943873228505152))) (node (node (node (lf 1269899) (lf 131956025983082) (lf 1269899) (lf 1269899)) (node (lf 35737416605713) (lf 891789699013197836) (lf 35737416605713) (lf 35737416605713)) (lf 1099008066820260036) (lf 819740898920677404)) (node (node (lf 10182981046450943836164) (lf 1130493676355878932) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 828759099868315690) (lf 16711622839) (lf 16711622839)) (lf 1859763) (lf 1116987273641803820)) (node (node (lf 88521223397517) (lf 1130514568285077542) (lf 88521223397517) (lf 88521223397517)) (lf 1026932878448541828) (lf 3277079) (lf 105560230330426)) (node (node (lf 15503646887) (lf 5903633718300100444168) (lf 15503646887) (lf 15503646887)) (lf 46734747664404) (lf 119858982379574) (lf 123159530078280))))))
set_option maxRecDepth 524288 in
private def p20347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c10b4005800a01b24d5c5c70b61269e16d8218930f016c02e897c92bb06ec11d40a5838207ca021c00912e22e7c5ec80a5017e010c0cc8bdf130e269c02281c104d626ac2cb854d12b926ae135805b17a1269e46180c712822e9410f495d80fa168c2db81c9135a12dc11783ad047a0eec04f41c980fa14945d5404397b22e7c004897104d6016c489804317be261c0e0895d1186031c4a08bc5175a24ac0f880e30392166a4aec009173e010c5ef8bd9017e26840228971130e01f429484f909e213a41098499136225742408257091a027c1e783c7134e26b423984b7112d010e4898bd9017e02945cf800912e209ac27c84f10176065c0c9892b1282038c06388c3071e084c24c89b1091a010a1c7c52709f613c417483450645010e022807d00b614a44ae81bd03e6165c2a6854b071e00b41a3823b0022095c021809f079e269a1c7c38f083226aa5eccb9f00fa00244b8826b00b62f6405d8197125601dc054856d0a9e16644d8848d03e606ec0e0823b130d2f665cf807d001225c45ee8bd897c315b40544bdf80fa09d411b8251064e0cac17a821897bb01dc03c892b130e2e3413a8bdb805208ea5ecc26b00b602a42b6854f0b322f64169832b04ea261c0e08bd097b3016c0f88ba10376261c13a823a975b0b4c5d6832297af2f144a04b9f801225c4135805b178223ac5d38075130e2e7c05481c104d6016c2b6854f0b322f460f9848d13612e7e5cf832311d6030c4a08bad866e26825cfc00912e22f045d38987038209ac02d82d303e216642a7856d11d601d427d84f10152030c4a08bad11d601d405480c10266230a5c8c4b706920eba470c07f173d00265c88009178209dc03188e103262edc19581ff134223bc1208bd117ab036c05e4bd18bce271e26785e491c3149c470834506460b7c4d0826900f223bc12080c5122a016405485690a92169c14484d5138d2386134807917822e9c13b820505b20834191832b065a06645e8800711ba236c4708b9911592f464a0895d11862e64489400780f209040628006972300245e08ba704ee262416c8bd10655000603480010245243604180bc80130024102800904ee01f45e58527121a06640cb8193068a0c8c1698207122a268447f8b90927724ec0544bd38b8e15f23f6c7f1099e1fb25e6c5290a4e13725c8c8c700b20994064892d17aa038c49dc56f03930724091490d84ee2e4403e8063017916a62a985a8800b00141c5400784ca14941438b9d0b4e001c02c805d0a92244448e85a116e608bc25b891e91ff01dc03c8928801309dc03e806300120cac16c8b910179060e03e8183172d0026294827700fa2f2c12b80af0332065c0c98bd100f209a4004895d121a249449d80cb17a601f40b881730136012447f400984ee01f45e58bd104d201e40c98199001225044898b99179a230a5e9c05917692f3610689a09733016401b80c7044f01a40548b990aa9002613b807d179600245e881bf04d201e40c981990a52095c031852509f213c411f822717a60b641918201065a0a1c24b85a716e615242d0822f096e247c02c8bcc844f01f429280cb044e2eac4a74bd5922a01640544bd380fa14941138bab137d2f460c981970332261c4948911127e099403b8059019602a42b485490b4e262413282d906460cb414586eb89aa26722c3c5c30b0d089e29286ea801300a45d9802d003214a413b807d1796095c293852503ee07e41918b9306560cb404f809b0332064c1dd817107720d1410684dd0012089c489890d123e08fc375c4b70dd5089e02c8bcd096e089c5e7c6fd099a1be2113c4b70a4a089c11f896d09aa21fa113c9411186031c1134009801224425c8c527015e033c5c84bcd84d201e44d68969129e08fc0658b9c801324fc4c38929132e032c132807701c600225e5c1cb04752f2619a82d906452f1e131805b01522e742b6832d0a9e0c8c2cc82d303e12f160bf8bbc978717242ca4bc18a52096412e808104ea071411d4bbf8b9216b22a8c5cb0ad500260af85830b0e15342a8856b0b7602a400483aa8673064c1388339064d089e02c80790a4a16240548225044e1e725dec525177701fc0b54bb9865609c41a24b9589f613c4030806305d22e525dbc193066e0c9a5dac0a90b1315a42a4858903412ece0cb8b8c9763048c034857b0b9215525d7c5cb0aed2eb617d82e8974f02045d34bab878e0eda5d4c59d0152154c2b84b9f8a4a2e7a5d3c275046d2e9616d833706452e8e03f8b9e974307040f84b9f81da05ba5cec287173702a42d38b998b9215a25cbc04901352e5605b80b906552e4e05780b106552e461a28326971f079c5b84b8d8a4a2e2e03f816e864b13e4278849886470c9405d8322970b142c5c24b8984f60cc25c3c3e907f92e1615882ca9707141429d851c9703141417f852096ff10f429c451b8a0a146a5bec4f909d62d825bdc27304692de620e8b7787d20fea5bac01700560df25b9c08306ae0ee25b8c50b06020b22291c53d0a4507262e1857e838f071c0e4850296df01941c64b6d8a7e148a5b5c50d0a412da605680b703712d9e282852296cb1154227853896c7142c0f384868767020c1a883b2871f017c1c743b387860eca5b0c44b0a7108ce0e5823296bf110c29c4b5d883e215a5adc3ef07e200ba5acc1cb04e608025abc4210ead) (ReplayFast.packedGroup 6 0x7d4496422586160d020c0c239046e00a405d8b8c81fb0754257896c8087129428b403f862e0c6415782ad055608942bb803f008622d44968215042624ac11f8924807f08f449788c90e0a23c42ca89170302240402c81230af615fc2e485c30aea166c07e8ba1007e25d410389628e0b090c1208963042226922bbc705125e23844a2818f178a23c4060857691c3031c2bb4595832a23822bbc93b00ae08f403485550aae17242e585950aee2e844ba80fd11e2090c12089630406269207ec07f0a4a060448080fd02e205ac0b680af002e026a0c0c07f0a4a060249dc07f0a4a00cc01a88f112020606073818102d91c1602b8079126e010c38283270332064c4848923018e24ea4a9c56f01511c1649682f506021c12021c937032e23040218326926f09c40364043832e238445184e909f613c402182a105220cd419582cb05d207fc3a184cd0e79241e156831691bb0aac18b48d3925212dc49b48c184f601b2456c26104c625ba339c0cd0ce5228e0738bb28fdb02bc0598b968dd70aac15f469b8a4a0edc2a483bb0066023233dc58d0a9f171c2ac433780b61a6a036c06d0086002427d84f103ea0ba41c7832303b209d419b832d1312001c0e488ee866f07d419b89be8a9b0c9c17a832a8a9314940418b73076e0f1c47b43378086002433d86eb115a12dc2a480cb0a9a0cdc2a7454d8a9219ec45681c1096e016c03d804304ca14a4293832305a62e842cb854d0b4608bc13f828309ba1fc22a4c8ad0cf601ec2a480428aa71fac26687ec83eb0c2c0fa454f8a52149c27c84f109ba126445189528a93016c13280a90ad215b42a4854f0b4e16640528553174122b6375867b00b601ec0218265115a2e9c46980a90ada153c2cc88dd1182084c4ce8959091a06f40f948dd80b602a42b6854f0b3215a42a4855500d2000c4ce848d03e5234e5d380cb019224fc0a288c0915b1bac33d805b00f6010c1328529047a22b412b8213133a230426a80c9051122b65e0807d047a19ec03d806d0086002429485270a4a13e42788275047607640dd8bc70196137424c895309aa123443d48a389aa123445146eb80da2454004806d071e076413a80b509e213ec1748323065a064c5c9867b00f6010c1328989000e23bc5e2892d01c61bac06488c7028e10544e146eb8382016c5e380a9047a08fc2b5895f0a9a012c2c1809b02e2057a33dc0090cf625ca34dc03500d119ee00480430cf624f419b85290a4e13e427884dd0932260c26a83330fd919ee004804300da243c02c807b04ca032c05485690a92169c4c184d505160cb40fac2fb0645076627d84f103262edc174832a80db00240ec806d001207d433d869b12fd1a9e2e5856085132e6c144469b801214945b9897d0916260a33dc06d03ea1494246867b16e6277a33dc491091a27720fac06d03ea12dc29485270a4a133426e887e83eb066447088ff00da010c132800912de016c33d80a90ad215ac2b685490a9a153c2d385b70b3207d40f8855385a60c8c19684cd051507d62928491132a2dcc4cb800f099e0eba0aec04b013501b60cc88e100860994004852500da2dcc0ae81d912de24a44cb807b0cf6016c2a980a9173a15b4196854f0646166416981f48cf7032c064893f026623022a9c19900f6016c470823d0cf602a405f80c9018a230447385530ce519ee11e807b00b615ac2b6854d0a9e160c2db859903ea07cc169800b001e2e4c195815f075602d40b883bb0112028447341d98332020413a823704760cac0ec89a685b701e402d81c1014a08bc2cb85cb0b450576004804300da06640ae82db096e149427c84f10c93126443c42db80f214945b9897f03822f1c06580c9129e04cc469415d80f214945b9826502ba1354141864912fe016c16d46498a4a12dc324807917c2153c2cc80a51305060e0d9834482bb057425b81828b83016c05241838a52149c26e852510fd0576120823f047a01e42928b7304ca23e44bf896900b6029402585970b3215342a785830ada1704268822900fa14945b988e1126e0994069809b02e202a40ae80cb01c2253c0c189068b5b0da423d406d80da19ec00484f109f2128402181c9179a1a6c2d684d513bd1a6e29284b710f119ee0368009130e13c427c84a1008609942928bc10cf61a6c03c88e311ba02940658ba88cf7010c33d80c9018a04cc456467b978201b400484f109f21284021898704ca149433d869b84821ba233dc07911c60b6e5d480a480db00244c384f109f212840cc88e10086099416d867b12de265446080c90d4e239c036839d133204d447389290a5614940c4893f02ea1a6a353c6a705b6002433d88c1132a01f44d883991322034c1e7804d013d1a9e16d80090cf623044ca819911c214ac2948bc104ae078c03e89b100960e741cc89991322034c1e78385013a101c1ef8453030d19ee0408275046e26b45e042db8332149c33d8275064e0cac16d8133068919ee00484f109f2128402185290a4e1bac26e85ac8ce701f4022809a8b6719cc33d81d50d4d16b6292887a8aa714ac099812f030d01b6019800500da07cc2aa800f0a9216b41c540058b2a16742a485530aaa16cc00249b1801226b44c3804304ca25bc4ca88c1019207244cb8349071616b42d985490aa615542ce806d000607ca4d6c07d033209d411b832b04a2)) (q (ReplayFast.packedGroup 6 0x15c2928037037e00441178347051712dc306425f800e00242bb80070012097c13987051319097e0038273001200c4053800704e623fc02b828883e315a405440318b022632003c007033200c40ecc26b12e900c60188007033207640f8897504be06642ac425f80ae01dc0cc815d0922122405d80b70166272c4c6823b005a0e4a0f8c0070332029c49741d9800e0664053892f0062015c03b80a90ada171c2cc85b10ad6172c2db85690b92157c0038191033202cc29281d916e60edc1dc83bb068e0d440e481f10516097c47b81750d350a2e03b897911c600e40ba808c84bf015c052c491014907c602b893d129a252424881f083b301dc29289cd030312dc3ce83af06260482018c00703220664005c0c71289001e00380a7017602cc02b8909121e01dc0058031122208ec016826b03b2057406480c10302244a0ecc0b7091212441c9891c82bb2ea40f94031800e243c13380a7121201dc05d80570a4a00c448f84b70f3a0c4c48b81d91216031c054856b0b9616dc1d7812186960d3427240318016029c48480770166015c2928b73077224741a383510922246401c8399071616bc2d885cb0b8e152c2b680110152038406388fd121604f448a400b817602cc0dd81c104762442003c00b0062251412f8121065e26d400380a7125e01dc2ac80bb00ae1494135815d134a0e3c0f9859d0b7e15c4054856f01822734478860b0ac21f6a0aec26b00ae032405485690ada17242e385a70b320a2c0f984d3099212242a94007814e24bc03b80af017602cc02b81a5067626940648263173a08f411b898d000e08fc478815d12c5002e05d81210062029c0ec89230016250c19a806c865f00c409080a701760cbc49781d912450cbe018832d04be002c135855900ae0e3c0f9859d0b7e0cba2b7c5250de50e3e24689d0865f01dc02b857101520324197400b84be00c409080bb03b20c8c169826b00ae15d42bf85c30b36002a12fc031024202ec49e81d912e900c62b7857b071e00c4169825f12e50e3e2b7819d024207d41c7457b8a4e16141698323033a15ec0fa83448af7161416980c7014e02dc02b825f125a01dc071857b12be00dc0de82510aaa17242a38011068e10641c689ba8af7029c4968077018e015c12685a51312162413380a884a3015c1284559817602cc0dd81c10ab115be0ce8121014e066a037c05700dd00c606380a700ae15f42c2892700ee15d42bd857f0b92170c2aa856f015200c44aa8251806e01a2018c0c7015e02cc02b8069006200cc4718253013625c412888ac8afb15f42c2c0c704d600022bec0a702e2015c493807701c615d42be85c70b0a057a113c057044d160613089a4846309a405440a7814e065c4ba8231032e160429289cd0de72dcc20c89ca8b0309cc0ac803f032e158625b898c83e30e641c5400b817602cc5d081f112ba24fa000c057000216fc2ce81f10016000c5d8400180ae156c2c08000814f029c118c1970461060630588da814f063c0cb80bb0166015c292893b128a031c03485550aae17242e585690ac21bcc053826304ce26944c681810c1608ec11e88f10052022c0b8816c8de7065c0c78945018e015c292841913962dcc4e6807b0151154600880a90aa2152a35fc19905c909360e2824c8b6b16ac2da460b80fa093c11b4273810209ca2d2c17102ea094c477424d8102093411c45a18cf6067a2cac54f0ac515d607181228a9b09c419344e980ae031c0cf812317a61632129c07d01a2094c0ae4273839609cc11d425f866a0c8a118c595122d05ae2ca892c81fb0aac160403f8a4a00fc07e823109d215342ca89a5122e01642ba8945019605ac05d85a1131a08ec5e5802d12ea0ee413185a482d7165448b8575128a01644d284e90a5614940b7816b0052039c0c6825f0c1518361dc89cc8c1726944c685a184c201e406585a084bf165448b80cb00b214940c0823b0132097c1db85a5939a01ec2d0c2890aef13544e8457589d2165448b8059134a14940c7816f02d62f1401480e702e223c44808075018a00ec04585610abe172c2e4856b0b4215d411d825f015115d64788075134a2634130822f038206fc4ba8963040a26d22acc23b13191536118892e89d314a4040807d04b2179a157c2fb05c908c647080fd807e13ec27880fd126e08c42ca8575032e153419382e9052a0a840ff8bce846300fc07e823106460cd44964231807e03f427484f10a4e08c414a833505422e9c37e8929055e07fc28e89390df212a437f42af924e099c26682da846300fc07e893709f613c41938199046207d41744231926e0c9c0cc890901660ce4491820304162f2c49288b5125223fc1348b9881fb26d413d89d1066213e4274820f0a52120407e820909e21afc3f382990fe2128c24c87ea81fb0a5418682a10dfa1bcc25786fe807f13ec278803f046203f449b82af0b2a15d40cb854d064e0ba415081ff0f6e13343d842af855e03f6118803f136a09ec27484f90a52083c24087ab06621dfc186830105421ee438580fd0f6d08c601f88e1125626944da823106161dfa118c9b504fe09f411e81810c1a182c4c68577047e25d44b181c1042608c446485a51276171c2ac8068925724bc470c2af126e065c460854d13411c164da8577840a08244b1823f1349060603f81808aeb24dc0cb832a855f) (q (ReplayFast.packedGroup 6 0x149421a438f8a4a10ba095c0610255027603e809c813701f404d40a180fa02821c6c50708fd0d362838486866f141c24143358a0e1212197c50908210c96284840a8627142420742cb8a160b2a168c50b05a10b2628582c885b3141428e428b8a0a1482144c5050a3d05a603f816882cf01fc0b3416d80fe05b2138c525086d09a6032839084bf0d5c5b7422f80c62d620fac007119d07ce00388c283b3001c45e41c9800e22ca0d8c00711b105be260853880d31684034415b81920cda090c4c504ad036603283928063002c06c83230a4a13e42788121054200c2090c00b01b20c8c27c84f10241036600584f109f60364174815b04e20664193852509f213c41508499071a133443c416b8b5616f20adc00b04e213c427d80d905d2066419384f902430a8424c84cb071903660fa800a817f00ac00b83808153001c463406d85561392005c00b000e232410689b48017002c4d284f909e2149c29484dd0932274426a838c807f016c0f9400d85320f82005c007119208544da4009852602f2003c00b001a001c13b832b05b20c9c0318527001201fc5de803f068a06c405e403f800e002c13b80be8013002c006800704ee0cac16c800912590036006806d001500360058009000e13ec2788271064e0cac19a816b05d1002e00480070a4a24bc03f816f00561834004803f001625d41398560801700344d28009125e149403f800702de039c480800b066e15542e4856904c601ec02b80a88017001c06380c917ae002a006c009007e001c292892f00fe05bc015828b001a09b44c640bf8a56149403f8bbd02de007407380bd01a203640c640a5977e1552006c009000e1494497898d00fe2f6c0b74009801a01b40068009018e09a2006c00901922694003800d00c609bc197400d801a001c00480c1017e149427c84f111e201f40e489cd096e192c05e8293006321fc2668648801b002406489a5001203040ad4009801201b41c7800900ee015c29280a504e600c4054856b0b96160c2d185b703b204844e58b73139a0c4c25b834d075a003400783bb02be08bc0b8823d048223c406980a08243076403b8057071e00240528273006202a42b585cb0b6e15a42e4855f0a4a2e444e680830392048447841d984be02920ddc05700d1029605289cb00ca0c941c840a580ee015c0ec80a90ada171c2cc81bb014a25d20ddc4f109f20e1c25081d9071e01dc02b852512ea2634040849110f205740dd84cb047208f4144438f801201b400489a4871b14940c0c87f099e21ea004c18104de09cc0318159000e14ac292838d06720c9c195832d05a60b7c1c780dd001202f403e864d031212dc2e8894f02ea23e21c7c007127e244406e80e3017a13a403e817511cd0e360c0826f00c6001c197c0dd001202f418989cc830306041388007064e0cd45ca8525065e037400480bd12fe020432684b712dd0cbe0c08271000e0c9c19a8b950a4a0cbc4dd8b7301ba26fc05e80810c9a12dc4c4432f830209c40038327066a2e5429284f909e20e1c25084910c8e037405e4269800e09c419383350672250a0c0c0dd00ee001c02b852503b202a42b585cb0b6e09a44e5806516e6273418980bd04da06044c643138a4a02042b0864c84d325d429284f909e20e1c24884a10c8a191c43c879b017a132c136887b131a0a3c11486e88463020413680bc8327020c1db415b91e2056c4c6416181a205820c8c08307710586031826f0179056e136860a824309041d780a68013020c29280dd00120ee2053c033011d002e06480c111d5002601080bc800f002c0c98191122e001c20a89ce800f002c0c98009014e001c0608549139a12dc47880af0a4a114c40883df079e27241d289d0800f001c005819304bd029e2b7800b8012032406380071282002c5e489428017002c004c0a70a4a056c004893516e60e3a004c15b014e001c13988ff00ae00240c88193065e02a42b585cb0b0616dc29289cb16e6263448b80e302c20c4c4e6812106990026003827304620cbc134800917922622118c0070012056c053827311fe015c054838d179215642a9852516e6029c003827311fe015c054856b0b9616dc118834d137d08c605b82308ab3056c4dd4553800e09cc4c4438d8ad6172c2db858311fe14941c6815f001a26344e58b73069a27321c6c0af016614940b8898d139625145b9817302ea273448088f1096e01241d683bb01390d2e2b980a8865f09a412fc273131908c61a3838c82b7029c003827311fe015c0ad89290aa608c20adc52502b61e741c384f909e2133c24b879a82b7056c19780a7000e09cc47f805704be1564054425f865e0024053800704e623fc2b585cb0b06057c071825f122d0cbe053800704e623fc02b8199131a09a4054856b0b9616dc1978b9113990cbe053800704e623fc02b898d04d202a4059852507720d2c1a889c882b7056c197856f8322064c20c89168ab309a420c8910865f0cbc0cc8009000e2f2420c8914865f05c400480a7000e09cc47f8057131a2514134817302ea02a448088f10ad6094c3f685cb12c608f42a585a3065d154e05380b30a4a0e3c1dc834b06a224c21d7c3bb076d0e3e0038273014e234c01f434d896e0eba1a5c5690b92155402b8039073201aa12fcbc912290026003825f00122692197c00704e6263405388ff0166) (ReplayFast.packedGroup 6 0x141c1c044098042004c1e5840906f900c60318030928728e41cb8a3092830e945a9493f815a0f7a26ac17509a924f623083b69277017c10d493983e2155249bc305023d126e24f84f3093524d6032893192620e9c1ce8b3092632cbc1cf8b36925f24bc1d28399166124be594839f165924b626c821e89ab00cc26a808c801f05e4007492b92562acc0bb8a60925705e40b98a5a8c67141c29c84c1097618ca0aec1bd02b924a60108013097a12ec1bf492786920eaa492c0b7003a2d840b44435823e053202bc1d508f5003e046843501fd000e007800300ad248e25d838c85f3143c17c88e6923f130c29c491d8a4a02b41ef8b7f0b4302b41f284bd07bd167e05c80b700c6018416d850f11ce0c9a268c5a1059110ce230849c82bb098c0ae4005800a00fa070c0e102ee057a127c35f0a0508ce137824f04650a0e078812a80d7124403d84b70382057401f806b0b3e0a0c21984d092330fbc1bf491786d6245622e847492270bc45c2417d87da114c1d6817d0b392446230838c921f129c485c45b08e9242615a810b059d2406262809904b12366213859c915b143447347db8ba20c2c05a80b300fa020414a82590a5e2362308c5d100fa020414a81e104a9183e0f082d08ba317443ed86110996183a3edc30b0ba20a8405a87db016623623dbcb0914ea090458c46018856172a2e8c30b0c0215142e887b708560a242f3850d138d1ede1858545115a08a4041807f0f6e1932456c0b5016602041958b028ba3180445685d1061617ac2ed890107ae19bc265866a920318d40448901045219aa480c07d0102299a321c1d5048d18062e886430bd6180447fc63b0cd523f622f84e491f3091453348f781f20ff2478c08300fe10fc1c948eb8a1a0b62321c8eb0c8523be18588e691d714fc18588e305b1239e29f82d891c7020c03f84f504e1180630085d10c0614fc185808300fe17fc3dbc439072213d42f9c42b05111746041807f0ba218042ff85dd88720e4a2e8c5dd0be6174443d8643036e21ec18584270f6e1876210861c8ba321ec2e8462b836e0d122eec5dd0c5618ee15681ce8c5718ec28c84230c5523860db83428be722b42f9860091b70db41fd45f3855a01f403f81ad030a03e408782c10be52366195834091a72a24542817514a1177628c84210bb9233e0f18254919301f4040829b10f1231e15482c0915b01f403f88ac9187075437548bd848608fc53648b594c6090456c48b388ba11da456c4450366062243dc08300fe10ec43d487f81f20b0243dc3ed072121e625f8258902300cc2b047b180fa01fc3d5c7b10f562a2c0bb8a5e8f631ec455847f18a1614e23f6c1ad06851fae03e807f088a06bc0c447e7804602cc09547db8a8a181a3dbc07d00fe2adc5398175158d1ec6543817914b11eae0b9817514a51e76026809e839f08a418a41cd839a073c281479b82260b423bfc4b3095e20aa385c4a9095a1294412470588ba11e237ec28106611be6029802e8de7119c28885028dd30654076812a8d3702241e0467b889602640c6464b8856103a324c1b70882115a323c45b09c9191622d84768c1b10ac22284568c170a541a245cb861a102a2e4c3090b8f043c16545c583c20b222e1c11706060b2a2dfc0e702cd16f627b85b786120b2a2d8c4fd071916be1f683248b570dac5bc45a787d210741fe45a58a7614e21c2c4e108f10dee1bd801b0709168e069809e879301341e4835106f9168627f83348b3b10ec1f683ae8b370fb4189459983ce0b322c9c543054213722c7c5410a71162615482d686a713f41db838d00a60d4c1be458585620b322c1c3750669160620f83fc8aff1194017457d8a860a841a2457b88ca118c017457987da0e3a2bbc41b0a3115d608883ae8ae7107c28c457183ce0b2218dc2ab063515be0e282348adb0c04168456b852a0d020f8c07b03e115a621e83908acb013404e456186920e7c02b40a5888a063202bc38b014a015a022c0450139157e26283d481e703cc0b345598816103c0dc41c78a06071c017846303dd05f6073818f02fa059a07ac167177603d41c7435b889214e21acc35b06b2140a2a9c48106f9153e27982d889b70ac416444d989b6136429c451d818214722a5c4470a71152625f825a8a8f0394095452383420234353858a8a4312041c04435886a158a28fc67b0341147601981ba89d30aac18a44318aaa056a0cfc34f16dd016607185630aca2f4c2188059033e0b4c19683208117022c26ac5630943153c0dd448781a60f3c04f4485869e0e02241c443037112061aa83530a0511fe15482be886f14ec5b342eb81b60f7a171c36707f50b6e17184f705d5057602d815c800b017400240a780ea029a035c26705b5015e02b806a811f01d4047415f80ee057a1c5c05d0715022e03a808a875701ec1d5408d80ea023221ac5c70af107c62e481f08247172409144338b561712218c5c30b1d00462e58010885f172c2c940118a960042091c547002101a6063805700d1016602c8122882302045bd440f8a0a148a206c50516d5102e2828b6c8773035c1f240a380fa028a04fc07d013d0ede2838480859b142c16642cf8a160b3a1dac0830769080603182008477020411d4235810208d211bc081046d08ce04082328473020411c43af8a1210321d6c52508610e4e29284328723)))) (q (q (ReplayFast.packedGroup 6 0x298403a80c103420a1c2b1808d0776083c55f8251037a155c0088baf06ca03fc56583f706f90a1e0328a61018212820d0c06502e224ac00e80b702cd056e0008065001e010405b801d034205c40ad81671255056e0008041001e01940d0817100c62b040ad855b0b52098c06480ad0026026c11e8333050d07c61d283cf1595068603280611536037c0318ac102b6155c5d786a7019200d407f83f703422b2c1d28ace83430194010801306fa0eec1e7808d14c1016600080f900c2017c0a6400f808200040638035016e02b4032801d03420f7c1f283bb08a20f4400781f1089610f41e58169125601641d285550ac6168453f4555818e128601a84a080b302e405b806500c229e45518abb0b42016459c41f18776031c01a806500be07d402a84d90ba60e940dd85550aae1a9c2d08a6f14f2098c1e181f114f5174e01a8a7f163a16842ca815a801f03e403280610a0e14d44a2891b13a623d40c680df02f2003c1b585d287a302b41f283df00ca0f3c1e383d10c66142428289d3074610b44ec4633818e00d4032805f03ea015426c826b0c660e945a28939037518ce13580c700ca01545a88b1d086307c42184451815a0f7c02080650002018c2288a65079e2bdc1d28afa88a302b41ef83bb018e00d422a41a180820004063803508a206822c6c44d12391146250858c8343010406381a1016e05c400e806500020104319892b02d210e40bc80f908a20f3453c83a514fd1146030806511ea017c0fa853908a2053a319c17302e202dc056801d0026027422183cf0c6605a40568013013a0f1c221806500be07d432984ed071d194e0568013013a110c07c806100be24740a7463380ca017c0fa8933157624741d18abc8b4305e42d045b180f2070400845a1818602322c5c17f029d148e01080130882257222ac1790a45010622a805f00ca23340fa800101f2008400985a1142a16c42268451084e10ac31983d706fa255452189ef008205e406181a10b160ed43538a49077a0232319c06500be29340fa80ad07c20eec32984b3096a18cc32d465380ca017c52688cd03ea19b4258816f0cbd16c62d0805f00c2053a2d0c05f00ca01845048453082a292a22ac00100be019451980f908aa194c52684b30cb111562d080ad07be019402f8061141210545258311085a100e2238375006316c41894001880600c4032805f0002250c519400188060004032805f08aa050c4fb491d88a214e429780ad07a625541f044558062100c22a80008c7b018402f851f940e0e5c507445588aa017c1cb814313e9115602f814313f5101628f81ba880718f41d2840308aa10140328a9688ab00c422a464188a6168231ec0650062100c594800102862a3a26ac4bb12211156032892e880700c4032892f000200c41cc839f02862a4a018c0310002050c02f840300c210644f8839f150510160a1800088070004201844d00ca017c0fa8945079a04f2201c031000202b41ef83cb07861014201838f0c811016188842c8063251400080ad00c6017c0548031079a1014204c92d07c9101602f80a9027b114429c403180020084009840507960df2000c0ad0042004c0008031027a10241e5837d08820f7a204c06500be102451983a3165110261ce8395146104f6018800100ca017c5468a37165e10241cc8b2a80630004010801d002600c4221844508820df422a89370279115600e801308aa047c184863c88ab019402f845513ee0e8c5474455873a0e544fa4031800202b4030805f07be0f2c223844b006204f431e814f061e2da209ec06500be27e454a8399152100c6000852b0a6e02b41ef85310a6a247449283d10896111c1e583bb00c2017c00e8013027a047c184863d006210645068399154900c6032805f14962b3453e8abd018e1352000c06108aa00041cf839d155a1064000c45500ca018c0008af9074e2bea000c45500ca01840008aa9074e2aaa000c03108aa0194000800796360e9c58e400184c611540648031125224d400082d3082a001c03289d9167e252429c8963879a25024a4c0b9016e15141944935926a02b41ef806300aa258c1cf895f163e2bf41e183cf0192098c5aa89491501258e49a80ad07be0194031805516362be44a080c904c60f0c1e78b4f14fa25260f880330aaa06ea49ac4210cb30c4432c4929926a1156032805f08aa292c030896c88ab104c032806100be25a219ec39b0742290a018c06500be00c419e89f713f20e6c4fd433d80620cf41cf839d15310cf60328a95074e2a5a018c031015a0194030805f067a24d45198a37118a0e5426c8a3107ca0f345b28154867b24a419e852d006202e405684d907ca0f8410782a508aa0eec11e896312de257c1cf839d079e2b445738949150125be030805f082625b620c8a0c92c702b41f0806500c2017c4b18a4b12d310545044963877601944a083cf12c60e9c5718acd129229f24b1c065159e2b9453f8949818e00dc1288595011d25064a08b47074e2d224a0c3a3128124a60328929128a25244af89d90746274a4afc399073e0e745a64929806214e409e84570b41170613385c0879b02b41e6892907c118f6210841d0c792576221837c9277018c49d4959949a0e5452349558026168c4a7c4bf0a7125365258a45072e293a4a4c06500be235446683951195251601080130a12) (ReplayFast.packedGroup 6 0xcda4e8c30d0af9273e067804d0315273629781c8939712ec49e49c789760d324e1c30b02ad033e0c3818b019e027a4dfc36716f126ee00c802d06f926d63ff8518936307a41a649ad8e6e1c642118726934f1d8c2118756934b02ac1f247ff8ffe107c4d247ff90b210843ff49a5883a207a035cb2f15e22c5c583806b1665268604283c0933b12d438e49998a5e0eda4cbc07f00fa062a4cac0d307c925161ba89449323081416c498d862210324c3c51103fe118424c49838976147a4bfcb6f093925f62608375122125e61b18b7692eb074c19b497388c20cda4b8c37509822572411c971095e12d44114971913a12cc417496f89820e324b6c4290b9525a6149821692c70754382495f8eda0d7437644698a2211a428141f1889207c24aec465071900c6088803092ab106c28a49438586250c23c494f88ca07741db48b5897622d24a4c46503be0eda4a2c3510769250e1b180f90625250628c82a908360b0407c859c918f231c28c80f908360eba49fc53b0391064625d819088df11bc2724385870a0afa49cc053070124de0168234832316040c8493589ce13ac24b493389ee13fc24b457f869a0edc1bb857e92630a841a0492f8a220ba2496c91106c62de2235c4610a2211aa495c1d5082124a629d891c80130a8c004491b8a22246a492c4b3122d2476287891b85fa0b6246dc04b01450d760ea847e849f0d7412748b58b020ed2458c089077d092604482488eff0aa4353470b8532095a235c1ff0939098620d826086bf0d7c23546a783a60afa336c221008a0972061c0c307fd197e21088048cb70fa41ff465987d2236a329c2fb0431190625784b30e4118f62878b808c6f12bc25986928c6712bc25888308c5f10a41d74629884e0c9230fc42708ad185e000862e8c1b000430b45ed81f203f22ebc29904b9068e0d180bc8ba7108c28c458186be16022d8c4b50a2d16a643588070b4b108428c45a18952145a2cbc423103505a60ca80ed02d1163606d83e48b030d441c6456388c2156a2aac55510cd156e28684968aab133443045478996133c41545238996133c43144d987d2136228fc5050b4900160028154803f007c05c823a89c7052441744d981f6160219ac0fb118d07b60f6833489430004314448389be0fea22ac6b101f621aa228c0010c3d113e07d82c0886312b4442441181f60b12204c0010bd910160f1834c87ef0dac38243d18962245a1e6c4e70a71063e0c781b8801f003c28c426187fa030e27182c080d709840354041818601021e5c8bd1169016e02d85b08767257c4a0417d888205f21b2c1af0c190cee252877e807700ec2d0430989461912053c0c1014d0a1e087891284c7064c1da83ed06a20c4a128c07700f20c6a0f8c1110625072e1888b6683930c4416c41c38a1a23ba0dec2bf09c60fea002c54702ad000e0018004809f013c08f41bb86da1c120b3c441075d056e25884ab096a226a0a4c4cd099620a209ec71b100203ec34740ff894612c4257882c819b209c3858820811700cc0454045819a011206fc3ed0759031e234802e815b072c208408b8182022a054c1cd0475023e29d805986120b6202ac4450a82253a00ec1990651004e0e18200801f107c31b400785521392000c061000e0074000800f073a0e7c556400f80c2017c506839b141d0006030805f003a003c0038001002605244ff4013873e01840a48a9c8003015400e8007000203e40ce8059073e24fc009808d00c201940318a55153e126c0bc84910bad004e1cc839f00c2017c0e48013154d016602a80ad07be000400e806100be01644f18179033a001c07c808d00be01840318a0100ca283c24d848f0bad0236225818c80b30074003805f00c20724009851e80ab0074003800100aa0e7c2298061153a0e7c1cc8061006a2a9c030805f0392004c52a4035818e00d40bc840480ab018402f801d0392001c4588021079a18f2020c03b08a900fe2cb803e8043113409e4013928a004a00ec419000d003e02f800f000e250c02f800f00c6231405480ad00420f2c2048059000203e4030805f0039008600080f9015a018402f83df00b20076229815280270f3405683cf07be0f842a085230a71003e00380ad00ca0e7c00780c1018e24bc4988a7515920f3c22983de801f000401a81bb000e0e7c0008035017202b4032806300c2015400f85570d4e24bc4988af31542016422980df07be0eec1e183cf166a29d41a4808f0b6208f411a8b08800f01940208007125e004c020800100ca001c0078035016e02b400e845307be0eec1e78a71018206ec2ab86a7011a05c40bb81671569004e02080651262001e00780410002019407f81bd000e06f40ad80010082032407c806500c6015400981f1074e2bec0108b5083e30324032806300aa2be45a7802184c610c2009c02100260f0c1d9859d06f906f60a4800e82b7003c02080650292250207fc1bd01fe056a0dec64100ca258a0adc06501f202b4010801302b605244a083df06fa0dfc22783af09fa068610783b682b70cec0ad806500be07d40568b6509b20f920adc0b7015a112c24140ff80ca25144ed8011874a274a007c041000201940078ac502b62b0c00880ff159e01944a5805f03ea02b41d38acd0b1a0f7a07fc06503e22b3a008c06500c22a6c06f8063158200d402a80210026)) (q (ReplayFast.packedGroup 6 0x12bc350893d0d3d228e0e1830d11ce1a8427b84f316e20edc33c869f03aa128c56e4681894e12cc35081c30d4918be31785930d4518be31786a103a61684352868106121a7a340c1d303ce19e417c864988fe1a02317c1c30d4a145c2c986a3096a1a322f9c1c30be5089615085430449175e14a85d70d3e18bc2f9c5f30d4918be0e1853f0d42133426e86a28be7145c259868c8baf0a540f182570bae1a9428b83b708c21a84256868c8baf070c18682f9045e08622d7c2ed17090d2e17684da80f712442468b3080bb0d2402e807b069605ac1d540df8876037a2bac4490ae9165e18581548b1f12fc2a1829b09b9162e230806500c6298a2afc0990abd160e224862e894313042c143658a7a0d921e4c4c3129109e621d85ae8357143c29e82ff0be5068e2a286488323078c49e417f80a20df20b2c12b056a0b2a048c42702cd003e2cb8854800712ec00181e7060a29fa001c4bb0006003c04c81e30bad003e00183d7001d01ae03e808307a900c61d9894c801f000c22584bb001e0dd4018400f80d6003c30b406b80060ddc25d894f00d60e34231809102ca23c4017406b80060ddc25d894f06e201ac27e809102ca2a54017807f0ad105962258a5881231ffc04840ed824a0ba2048c51910e501ae25d83b700d6074c0d581d30a3226b43758a9280d7000c1bb84bb129e0dc40178101089601ac1fa81650ad20f240c5406b80060ddc25d894f06e200bc08083b70472024421687ff032203b417d812506a6054c06c8207042201aa076c10108960c8c07683cf031503b608080ed04f2054c0a88207042205fc0d14279841e0814109858b0347112c0c6827903450dde25d83771361024622584bb0a0e150c5be8539071a0f3c0d688a2800712ec283800303c60a641db825d09f202442c783de86a714440ff897e82c7118c1b9838c82130d341db846306f9000e001844902c604220d5c5fb0dd61852084c4bb021224f40e9800309aa0dcc2308339129e06ac55b8a6700c6019455f8aba835704240d584d4821304242a08003038f112446041098976253c28384bb000611241a98ab709421374293833916b625741a6838d062613fc2798109038d25760018ab709420ce41b981ab14cd128600084a08357000c22483390b46101c0d5433989760de44d8400b8672002a250c4a1099e189a1a9c00308922b040b1c5411181000e25d8a79151a1ffc25d800314f21374283835312ba26c41a6838d08c628dc27c8a8709e613fc11c82fb14b6058c080802f00fa29920b1c2fb14b614c40678997038e04940b182e905ce07ec1934a3783a628dc546c54109b92a1e2a184dc94f312ec001834d041e080c14982a1071a13cc27f8a790976000c1a6838d08c613e40e983530a0e163c51bcabd146d29ce0c286e9029928de5438a8c8007000c25d8487088a141c558400396ea2a4400180af090e0bac0c48aa51715000e54780030f3a28dc0ee8ab505f61ffc532c42d154e14643774a37897613742938507076e13fc2798553008e0bec1104003951e0a8c3ce8aa114ca07a41088203041e0df41a7842d0ffe2cdc5978b0714e628dc578839f091e0304133800294cb12ec0b88507076e13e427f84f30aa6011c5324a8f95222a3c28384bb076e13e427f84f30aa6013402881ab831a06ac1ef4a8d8a322a32560c2a307bd2afe288849c94cb10b417d87ff14e62994583824315b52a3e0e98abd0a322a3c39b4abd935a11fc4d34a918a622a4255dc409000211fc2fe49a7934e1dca484c37912112ade2248111132d2ad611d8ab381620f7a558c1af0b1e02940c4852502022a64005428f84b60974147823a918306bc30f46f385621bca3dec41f0f7907ce46081f2955b08fc1984aab847e13a2554c4bb076d23e657f88f915a92a9e5838b17048229ca1e5c3cb160229a41228ad6952b020c54a4aa589760d4c45a8a5e954713d44bf4a5982ca2962550c26d046d2a7e05783de953b014c1c64a9b838a08e2123c229048d2a660cb8b8a952f08a418d48a383120634451800a952b0d440174a938f0a108c3c84a91889612ec26e80dd07bd09d613a823a951f0afc37582a90e992a363978a8b8dd61e7a544c3d70b452a1e1da8a5e950b0fa44274a8384de1262540c2e901e2140a53fc3b709fe0b22083c107005d29f615982b5005d24261b9890894f70adc53d4a5b80c602e452d4487809a121a53dc2b9005d242608d890894f30b941748199064d242648482cf056600ba537c7b9099e1ed2533c44916b600bc08483ae8b1f11142c74a65946e022c53940eb821e0b42074c0e901d6140a531c50d0939068e0d581a294c3062409f818a8abf112c2af4a5f887e0e3a52dc061016e0c9c16d4a5987ea0eb252ac1e304b5197e20f865e8f7b10843de4a538dd2061a528c74709621c8a527c4a7114d2936180857c9497282416447fd86da1ff2523c70103aa1d1a522c659108d1ff61b587fc87b30f6405e4a43835a2802063c467018d28560ea8476941f11a4017436f86de0c4a498c543126127de0ea82c5057e03e427089f7062528260ed81e5005d2806185857c8c8b129432249ff83ca0b3a4fcc2f313f1025e04b808c93f705640c3491b8a76246a4fcc11b059527de1b184788c5f0444317487f90fe061a4fac4bd0a3d27be253864493bf0c142e349dd83ce) (q (ReplayFast.packedGroup 6 0x31414c85eb0c2a08a40af820b042a03820afc081091628aa062c0b5015601f404080c50549038e05a80ab00fa020448e89290a5e295415240e195d2123c582408780ba11ac01f405d807e017404380e10416126a070c46101c228dc2e840e188c202d40598321146e02d405582a51396083c517408781c60f7c01f805d010e099c0708aa681c700fc02e80870532099c1bf408780fa020404380c589862952043c211042a02d405585d1054a12ec1db84f3170602d40598321004a08044ae866680bb017401f818507bd01ce03e808113ce01cc4f2823f13d101ce12082431431017601f808300fa01cc040807f0426158c2e6866b0fce185451e8a11145227b451f8a2d140a08ac11680c50692038c02e89530aa2161c043815e8b771dfc1db4563807e084c2b1826706fe16e629d841389761372133c0b5004a08041338a2086ff1994265866281c303843318267891e0dfa109c267082616e42dd86710796084c52b82d90bab238c2f843cb80fa02041e545bb8b7206142f088e30a36052c16c45b98a7a14ec2b185490cca133c334454989961952209c4130a7a181a209c0b5004a0c4416c850d040225743044267830a17ac33586030c7618520c2c07d0102233a099c30b04cd00fe01f813303090f7e05a80b30a9106160c286610c62199c20983de8a9317441904413816a02cc19543df810201f424d820b040e09541e585ea830b104c29d80b5016601f40138015004a01fc18882d916ce051c286842b028210a40c2832b04020e042a483df042216e435087ab0bb116e603e807f030a1ec42ea43df81560054012821909ba07bc26283de8a9314ec1888b67028216f416c441388260c4420789a4882710ac4d2413382660ef6494891d0a7a2692099c661026619bc2518667075714440ff849e826700fc33583ab08261524177813303fe0ef2099c07d00fe0b6c14381328a93020430a807d002a00942a481ef042221e2099c5db026604bc3d5454980fa02042a480810bd623041148ad688270cb4203c0b501660c9a1d5c66b002a009430d82a111920eac0f7894d077b133c33343ab8c3600fc526813b0b5d0e2e10388f885bf0ef431a403f871600fc05a80b3010602041d5866705f20c9c51f82df0cc50eae2458a48871700fc1c58a4886ff02d401282010106288c040837f0916198a1c5c0b5004a0804059832b01c2198c2478a1e81c3020416f80e086ff12dc50e42df896e28a2070c083147d00fe01f8419149100fe070803f0166008c09582df093503862448a49010601f4013801500fe27f44f18a0b06920dfc1d585b90b7626ac2c3838b01c2104c1cb89f1141a281c203838086ff020c505807d13c6009c00a837e807f292401f86a70fce28921bfc3bb077a0dfc5034a258832281250dc081144d285e05a80ab00fa0204110825b05491a9e28682fd038100fe51782fb145e12245248603060a17ec15486a7060a0204514807d1436230412a87e7041200fa133c07d0102174414a856b0a5e09620e0c1ff093a13fc172403f810601f403f89ed147e28445028a1f14360d240718267038200f401f49e793ce285c1228a2494932abc558866b010228ac04184b714912ac603f80811456020c524850d06222ad2557caaf156e0c445584ab78cc218c62538630956301fc0408a2b010629245588ab585b214c41c984b70c992ac605a80250a1e0804510c48d14412abe333831114652a9e0408a2b0106292425b866b0ac6198a2bfc4c10afd194e0ff82990ca508c625f851e803f096c12e801f04612a961f9838e83db130c1bc81ec9543096c548c0d10139077e23281df094116560f08256814f16540534a8f89c20afa1e3c3c701a60f82546c1b308ad2a1e1d189d68acb034c1e7856494f3141c282850b0e7603ec3554a67836e2802532c52d0a661372531c6a501f6216252ec5070a12121252cc5070a0a142452c4a5b900212bc4034a5990be21ac2588808938706b44e14a5783a61baa1adc50906b528de0f184c3076d27e62238375064926662848525087614e2478c427065d012e02585a28323130c0c84177933205dc47849b189820d32189c449062526b617784da933305e4478495d9646123c576494d85ea07fc10c49498a7a109428d48f194ba05cc52b417782ee2aba460c6610bd607542fd4069865a01a2451c0dd07c11bce1a4838a8c3f110430f46a3802e00ac1bf46a18d42123c570847316711a86569847315e91a7e1ab80d880b712ec2c9403f80b600fa343c52f04ad1a0e25f82568d03045c16846798a5e2442338c30703ce0b2427b84ff13320b621aac30506a9192653e802f02060b2a2f9c1fd06550d5625d81e7129e2d8c1db82cd06aa0144081802e8baf142c37945a1856227e2184c687061217cc2d086a50bae192435145d7861a0a842eb89d08c93133435045d78816051c11045a18be61a842eb86490b421a8a324c4bb00861a7a2f9c5d70d0e070c35285f309761a7c34686810a2d17ce34385d70d46070c2f9869f0c8b13041ee45f38d4a12bc28b86a486131a1c0e986830d3e0c242f986a086130c2435188a30c8a1a9433889290c9219e2451c30d00861a92341c1e70cf2228c15586829147079c35386788ce32934473840b09ee04fc165462f844613a22ebc6870bae19c431785930d46228c35285170b42) (ReplayFast.packedGroup 6 0x109c2e1850106162e14326836f0b5a19042f986610cca12bc25a88168ccb2224331c4b3103919862d6830b0c9a2e142238429084e170c280836f0c8217cc330881f096222522f9c44706162e14150857d1262069c0a385f3043d19862238429084e222a2d6c4470852109c330888b088e10a42b685c30a020dbc21381d30cc616b441f4663888e10a4213881e8cc3255422341b5861606d2320c0cd0c820a845008147043d031608b80c4888f045c2e18501075e111c04883dd0cab0bac500464d8566170a201c4c108050cbe224832e8c832acc100463f883e1b7231cc7bb09621e32319c823113e18cc4544637885a1ffc59b46358a5a0d12318c4c1127918761b683c084b309cc12c461b8a4a140c1fac3f507e600ba30cc303067d18465ae88948c13065c07946078ff620dc1b588408c0b02bc1f2454b8a12152a301cb13096e2d2a03dc07b15e517fe06e83e48bf713dc27f84988bef109c2f681668beb078c14c89c70be3159412e45db8f62176a109cb75042517be3208a508bcb1a8c08a417382e60cca2f0c4f709de13ec28080a88bbb18dc35445d981de0c9a21ac4ff09ee09cc24c4115886a0e42082c105022a00ba2ebc3b1154901be064806e88d313f423445b18a8a16c2179c54305e50dbe223836e82c301f40b04579887615e20cac1951745175615c8a80851f12fc14741a3884e068a234c3f315450ade15b846884cf099c10f45d184f6135a1bfc37f0e650d6e25f835a8b0f143449e8205086515d629e82d88ad3109c2ba456381f227ea250c46109410dfe2b185870a7a1d143a185450e1e174414086b50a2e1d0c1bf84af0ad117462c3854506621c3a2e6c50d08c224f44c8897e8b63111454645878ac61d0c266873d0b0e1d14215850d0a3516562158311081d161e2b187430b621c7a2b8c507123d15a60c887388ac715843a285a50e3d1586215818485c70fa417145518a92229c26788a88a93132c26688a4893f09dc1004481859213dc14441b5836a120224aca8f08ed124e1b5840089030a7c1a2446b8a7601ca21ac38f02d91056014802d137615fc1c043e380a214820dcc2f70fd902ce05580b30371057e1828441022e0ebc28083ef07e2057a1efc2b10bae283a179c4bf13310126024809c82b70bcc5c240cd819a056c1ef84b3095a22621efc15b114211b40ad8a4e87970c1407543bd897a15045af435387de0d4a167c33709fe0b3a178c2b105e2044c16643ab83c226b21c5c52f06810e0e25f84c507c10dfe39e84a90e850b5e20a82d68677294c0a640ff8a6214bc1ea80d301350336066833b01fe20ca1acc3e108860f921a4c493092a140a193c19902550c861ac8b6e85cf120437c42df897e0a642ca417782ee234a133c0130441092e3eb868901f61c42116c9db09222602115c0530705084e028811e83971234245897a809b013452e41c18352115a0c2c53b0395057e50482cc82670a8411040e383fe087a070c10f132d01fe17882b10ae100fe070803f10f601fc28c841f0c7101fe041807f0bb9038601f861d0a3102d626080b4818b16bc30840b5888e0dd4035408b810601fc1c9408780fa0204297825a807f00fc0138b6e80e70a6426e403f811600fc04380c500e5021e07080e280e70ac4177850f0c7a101c1738131170900fe070808b016a02cc01282010c220c8401f86150c120c1c4ae403f81161844070803f00ce021c30d80730c31021e070808b007e019c196813300e6180c1568305016a02cc045832d064203840128201007e019c041807f043a087c59281d303ce078413d86610bd6116c32884e507ce092c23c856905bd01ce05a8025040202ac0408307043a087c0f082a50a760b644718073010e1782099c0b50166022c196832101c20094100803f00ce199c183821d026607842f282290cc50386045803f00ce020c03f848901c20314183850d00ba0b640ff852f0a6214f429d8a17072607840af85490cd1057e30380b501660ca409982290bc104ce03e808102bd0386244808b007e019c03e80810c2a038424d8933026617ac1ef866b0452057e53480330182020c0408b0f0ac22c32099c07d010207842e2820904a9038630a82ef056207fc2e2821f043a17ac13d81d3048e19aa045c08b075600fc07080e38cce133c335408b807e03843018133007e03843ed861b0c0602d4059832101c619bc2fd80ab0102176c0af808b050217ac48087eb07c5022e03e8081160211fc53688bd0115057e5c4861a81c700fc07080e30c2a180c14c88ff0bd504ce2fd865110f60cd431f40e3807e03843ed86030bf602d405980e30bd60c843bf83ca81c701f4040887881c30314188806701c604cc3f385d501c104ce05a80b3018a0c44193850f125207042fb85f5095617ba071c0670156038c49481ab07c9038e05a80c5062200943f380e10a1a238c100821d03a611fc2ff40e1816602ac03e8023002a01fc14582d9085610a42988a61037210d2062c0b501660be4195813280bb143424f403f80ba0ef401f40878c0a08a43264073891a122c575403f807e03140c2808700ba020433586670bd601cc30a822905f60382039c03f018a06142f5866b0c2a08a40718073040a286a071c07d010208341c540c5810e017406282f9054219ac33384c90cdd0316043805d007e0204071866b0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x142c4ef810f079613ec025438b86462934533815e866f18ec3d643258f6612b43c542cd895a12a436742938d8a12b437041dd86e225ba0a4c46108660d3c4bf40db8982036a094c12909522672094c721095a1cfa05ec03f02520774192405180a202f425a8987029107761f783f102cd02f605e81dd095a133c41741dd817a07742d2882a83bb261c02841a985ea0a540c1416783d207740174129866e0d3427e862a81ef041404840bd80a203dc05e84bb02c60ce401f894f0b3604a42bb8166825300fc08241258d661c4c34d8676817b014407b851300060f5c05e85410976137402881e90976049401f82030422083c00481291246084c093412989fe13cc2bd812905d102f602880f70a8212ec26e805109760a4c151834d01ee144c00183d70212011c0928213007e02f417d8127824e06a40a64125929e00fc17782b103ce2d8c1db82cd08c6042c0bf40f780a212ec4a78513000600fc17d805b0716058c19c859b020a16b4017812501ee15dc0a8815300e2063a1c5c513136909e601f827885cf141c01f857b05ce248a13cc02f0af60dc449140db807e0d341b8857e80a311a4212838b01b609e402884270cde10c2234c05104f2036c1c58425096612942208541084e19a43e24425884a11a42568573100111a613c84251042174c42d44318fca12b43e1442584f2129425983df8ae6200a1c9c4b308610e2e1c58393095a205a1c9c38b04f222121c5c279094a12cc40c40f5887214e206dc05114ce0e2c18f831d00a20a842a1859305ea0d1406d86230a6e06b407a839310da12cc405412d825a0b6a1c5c2f5126201420d2c1a506850d4e2a1838b09b9039e08a80e7072104761c785350a05042e08e810a856f14dc29884dc84f307fc28884990936119c5b740518a2603341a9817103fe14441ef8051095e12cc17d80ed04f20adc409416d81ce05b21a9c3df00a212cc2348353084911a602884af0bb90f7e02884af0cc50ae606e82a48217042c01742b7887211a408a427984be126a028c6a30d4e12d4350864d101a10e40ff84690a4a12d43478511007e0bec07682b90e36136428c88010836142413c859d056e01442fe8114857314440ff82fb01da142c17883de81db0ae407646a18d421a9e28980cc8d431a84351c5a510491a8632684b50ae620041a9c3530ad11a260fb81db04390bc60f282f08c9b205c25a88888c5714dc19245ef8616162a212c57314b50bae19a872280cb0344032881e85af295c05b406580ca299c0bec0d1103e034403285410f9205f420d8815087219a20bec0d1104e01943c6876102fa2054212880882fb0f5c3fe8b7682bf164c25e82ea81a301940be815f01a20b5c3c28817084a031438b835d0b1e1b1a16bc17d034603460af806502fa17bc28c80d10c560ab416b462b8f0615b40db8335149a1c1a0afc06502fa1d643a4815f018a1c0c2c7864c82fb019431586a102fa1e14483815901be202a0bec51908361a24220854108ae05f43df46a18e9e1d5c28c8689883619be2a084410cd30ccc0ce84568c57019428c87ff0f7a106c199819d0a820cc413d84570a6e1372025c1af014a01541de804a8bdf18ac2f7851908360444332c59d101518ae2f789b48c3712fc38545ef80ca11142a085190836186a0afc5730ea50196032815f0ec21e3440a8425920e056406f415f80ca057c28b84250c5617bc2578941102518ae28b842502be019438d89411019057e28b803f00ca18ac25785190836057c40e462b80ca146420d880d022e16722c5c5450c550196032883308d7132c41840658a2e296c20f851714b611ac2c580650849162e41284cb0c65110e221858a884b10943ac4195888a06bc0c3819502a10346068868a839b073411c466187da10ec4fb464d91861ae2324c6eb0f19190623f874e8c5b109c0af40c5822e031214bc28d052e02f2313c7050c6507e62cd81f912fd11ae235878c86a713f41a9461b835e115a068c41f0d29028606880a08003000430d43f580020fd2082c00102090026000800882bf00040af441580021052063c001018d0f7e00083de8c47000448642e780020b9a2bdc0010af5185e0008bd486ab00041aa460d800219222fec001152917ce0008a7c8b87000448443d980020f622d6c00114f5167e0008a088aff00042bf40bd800202f2017c001005d166e0008b5a8b1713143f8451581f62e1a032c3e9055a019428a43218a160ac4190456d95261e32237c15904460c6a235c787095e1e2a228c4c50132096a212c75f095e1d82204c9290ea10ca625f846a820f20243fe882680c30004525405f8002046408340018002017c186805f00c2114202fc6170aee0004185805f08a107ae0f584c314fd0c4e181854511c1060e2a2818280c310ac02fc00100c2017c0db8154823714040b340b98876166a02ec949084a13d40b3400180ba0bec02e811b000217f405c8b890c19046e182840881731dfc49d40b78132131412e406588de0fea031c11b06261404165405d80ba018c0ce83330c19018e30b806100be15dc0aa405d8b3e02e405b83290002017403280630c46162c2b68b2680bb0194031805d000218b429d8b2705b214342b6c95d0c4d017602e80010c4e111e2518b2680bb0194031805c818b170c2b68447018a0ad421385ad08a228222d6c4470852) (ReplayFast.packedGroup 6 0x3dc1958129062606dc14980f906de0d4e32f835486570c0407b825306560d4c16880f906df033c1b7435381ee094c195842d03ce18cc0e0432b860203dc29f88e7115a0be433884f70592076c1a0827b10360d4c44841658c662cda0a9c16502a50a46200886883830c0459b40af86060d6416884db027602bc0a0800f0a260a4459b87ff0a8a0c4c0e0832a86b30c0c00785130422162c31b42af89820dc426840f7819e03da0e0c3590381035628882ae815f02c405780d506561862149c2cb052605321a0c21f093e0d021bcc3b312b10dce3c982290dbd03de1b9812901ee132c41940f7899606dc18983030b1604a4358886b01ee0fa420e88f686ef08a437241298606162c2a281ab08561204108812886e70dcc265889486e70c0c205853f06060dcc27b82cb027e17fc1a243738a7e0c0c16c436f970e21a21aac831083a21a2129c81b083a215207bc2d101ee094c0bb435389ae12c42558896853b0dac147c48308e901662868058812b044404a417391ba05cc07e40f3853a027414740bd81e602f2197c3050b3102560d78445031a025433d8569084e2464197429d897e02c414e85e104ad02de2e880b6867709bc100433989762d8a192c37513610b7617786888033009400c42cf83ba15fa166c43d0bad077623181dc85270b742ec427987de0dba00cc019082908be31f86ee818b0c0423480c484332d0452083991679085e12e825b051a08ea0f5c305071624c20ccc50b07c627fc290416382c61da20cbc12f042d042e085859f05a1018618285f300c1033e0078516813f033c225809e819f0c2c0d6833a813f06b4539814d013e1ba40da8531019d0186306802900c1058e43386e30c761e5a094c305036e0c4c00281990b2d049614a85ee81cb055c072815482331e4c3b2885d0c761b7a009c2a10442087c009827706a503de3048197017b16fc16540738f3a063202fc07303ca076c02f407385920b4408c85f280bf017c2f982ca801f144c0078073017a0334092800f017a01cc28980cd079602f409484a9059a02f407b800f105e0a4c31d83248253003c07b80bd06e6144c06680730d9a04a43fd81e711621a6c1d48363101e2d8c4ee82cf0a6e13f4073412981ee02f400780730a2603340f389b106ea0f7a092c30503d503de25a80bd095a003c039803f111a174c3168862817b01cc05e803f01ed02f605e84d881a30b7c0f08299045e0c1410c40bd817a03442a58072817b034403980bd007e12ec0b183390be60d52068c073007e034407bc1e7155213fc1aa40d181a212b4259800f10b6210421182e281a30f5c25e80bd00e600fc1bb894f04f20ad41aa407380e603dc220800f0b4a0344094829306f212a4092882e86f301cc07b84410b4a003c06881290526231c1f6880e81ef169400780d1103212a440e40d181a21694039800f0e3a129438d8339007e12ec4a7859b02c603dc06885a50e31049615488fd07ce231a068c3f100e6049422080d1118e13f423f81d3155104962d280d1055201cc28c82c1083603e433240d180e60fc425d8163007e0ce44a7859b01ee01442d28756817b003c1c94073801e0144289812507f201cc0328129017a078c0688373057a09ec14a83790952151c4174379801e0cc43e242bd89860de2068c00f066a0a4a039c3f900e60144289800301a101ce09280730579101625f85f480e7150425f8072857b049425f83f9001e20642528299057a205a1fcc125001e12cc25a84ad07f2226443184c303c6108c1a6836316ee218a1fcc125001e10142e983f8880b12fc25684b30ba617d442d43f9897e12b4259885b0532078c1bcc0b704ba025408442bd880a078c2f841f986ce181a092c1f90a32049420f8714824b003c15e8293064a0de425482cd024a20ba1bcc829024a1b321b9c69109521a4a15ec0510a26034400182bd0d8a1e0c3a9863b10090af621881d3138e2aa41b1845901860fe415e84e4864b0c942548788852701443ad84a90ebd07e60078051095a1464211872905261e543b38861024b0aa40e740bd900612a4403400f801e06441f8400f8b4a003c028851300ca02f40fc81e7024907e60fc800f014a02f20fcc5a50a26014400780bd0892019423087190a32106c5ab88c702220fbc197837903f102f600780bd0a9602f42d2800f0a32106c08b8664824b00fc2e18972817b16942b6800f0ae6014428980650a32106c0928441017904962d2800f08820144289806512fa0d8c092800f0b4a0144289806506e60de423085768adb15cc2bd85a503a615b22bdc5a5001e0144289806508c225cc49e837906e614dc38c857783f2231a2b9c00f0b4a0144289806512fa1ae433f875101120efc34d83a906c61d5405c83ed08760e4407c815902f515b623f87188a9700fc31644d980a212be28980d0893713142a541f9807e13d40fc40a5884e0444052832e8797079c1e5446983ce1a02007c3f103220fc400781e70796003c2b985a507e211844ee81e7127a13043fb836308d21b12007c5730b4a01443a987150efe15cc2d286c50e2a01443a982a907e225cc49e83630982003c24d82c101f20292007c00f0a31126e3fb84698d361a2a21cc1e70c61003e28989a7001e1b2431d856c814b06bc24380a48863104423f867e884b10e408a43f180a2144c2d280648097)) (q (ReplayFast.packedGroup 6 0x13fc51b80090b8a13dc01e828b0012171403081330012007c262860f0b8a0acc0f0803d004605b40478323081a10d409f81410262048412d821d0336058200fc00903c200f42e282b30c1e04cc04384810a5e02cc11d80b10176012400f40878012078430785c5007a04cc0c981e100b214bc21a80b280c30acc30781e1028208da01ec00903c21a0428580af0b8a13ec01e84430266021c03082cd011e033c43b860f01f205f41de8881008a0dac32d4045899621aa01ec00903c2069c00481e10d02023c191837b02fa033c03a85510b8a0acc27b84fb0a020784099850b05761224022803d15bd011633680bd008a02a205ec0b1070500f611e828d152208ec53b8b0b007a06fc0eb8591085e2f0c2ab85c10a3a2bd41058a3a808b011411040b39542095a057c0090b8a02bc09982b30046033c43940af801207842e282b3026603cc1ee407583e6089442f4009801202f432580af017a00241eb808f001202cc08c837b02fa023c067813301460024059832303e62cf453b803f00c200b41a38239161601d40e987050dfe211c04486ae82171c140db4075819e01d419182bb05922b7c1538471007a090c0df810b0bd2075c2c884e507d6048a05ec133017a033c0a9867103ce0abc1648061054e19ac30a81cf0bd5054e004864b011e033c00481150166033c0be815303a6058c2d5886882c722cc1fb84b102c5054e16882c901f20a9c085836b07fe137c23a86330c72073c06240bd801202cc05e867103ce0b4416484f709fe033c2a8897302fe0d3c24b40bd8012192c05e8119819e045205ec009017a04642078129819e154208cc0bd0266028c00480b3011e1034067832302fa0dec0f98a770232074c08dc62708f504664e4850b05a20b2456f80f90a020a9c27b81cd02162c2c1ff824309be031423a40bd801202cc047841b085605f406781f3036e2454258863902a60312059c427022e046a004c0b3033219c400480bd086e2e0c25e841b09e213dc286851f0b6e0b2421e80f903a604a45c38118825306d440540bd833219c409481330332002433880bd081a07040e981db02c904ce0f2879a817b066433880bd025304cc09440bd8166066400480bd0ce207ac0e981db03ca0596011816483d706640598009017a0b44164819382820acc11b40bd8ce2143402c89a5017a076c0f2860d0046119c0c980ff090a156a0c9c46716e6125a05ec08f05a20504110821d04de0ae2004c199001206141ee4009833219c41298817011e066433883dd170613dc2db81410a1a13cc27a81eb03ca076c059837b06462a7c13480bd043200fc30680090325094e0cc83dd1706143420d81eb03a602cc129881b0ff206ec267880284a72e0c28684f70b6e03e40e981b480130eb400482b6836b27bc0da885306d611e211bc221067608720f5c199059213dc5c183dc83830b2427b828a836f291443441158f5e1ddc44f82ad022906660db81e503ce076c0e9808f016605f406781990382008e0c182cd004618320e0c88110ee0fdc42c4199836e076c11c80cf011e02cc0f3817d06460dec0cc87ff16762c4419581f3044a0dca0dbc1b705920acc27f82a705a2044c08180f9011e02cc19181eb155205f40678239021607040c18881022a124c11789a70c761ea20e0c37b0146089456f8a7716760704585422586ce0dac42141f386d20dac41c41eb85920acc15382d10226040c05980cf03d60f7421c855083d7023c0be815f02160f740c1888107a221da0e0c243045d06de16482a705a203e4059841b019e2e1c0854199816610b208ac7af039e1bda085c1990dc902ce0478323022e1a0416581db0a0213dc15a80cf036e02cc085811510e506de21483af0a620a2208ac2790876098c08a40b38166176a057c1e7015d036e1d680db04e105960b2845b10dd06d626f845b07fa214a0b2c16508ed069e14c84bf0cd9066643481cf0f3103d629280f48237046c165419384d2064c1b04183859a10f4045802e82cb0594438412d825a0cfa0b2c86f094621b20afc70111521eec0a9c63b0ef502a60548254825304a437a41338996221a094c775066e2272062c6f709621c02018c03107660cf41bc408f82520c4c1808129011e03140c1821101d5031604780c5021e0c04094808f0b5e0b441658211056a06b419f832702a104a604781330a7e04a2099c133011e03142a28128818b031421641338266023a09dc23703a1024e1ee825f07aa024c1f24133821e270a094c1ad021e04ea047c0c5011d03de2a384e281c712342458aee815f12ec53f408f815e0c0c04781290606150c108858b02be0d12047c303015e04cc057808f0606150c1638b8f14ce089452682a1036a076c0d3813f043e07cc2ac87ff01c60d0417081c1064206640078031103d038e18182a101c607aa047c3030a860b2c27b808f0276069c0db842d01ed04ee1818293068504a6168813b0af903de5c2815281b70f141da40af825203dc181831302ca0d4c2c5821105920b4415a80f902822cdc057863301b620c4195829082cb04a4189830301ee094c216835516e20b4409d816514fe14bc1a2820b015e17ec59b88a9106212ac4524165860603dc0948253062610b40b2435581ee04a418981e706b2227c43485ab10610cae4348367108d0c4e181840b11ce05042de41298602) (q (ReplayFast.packedGroup 6 0x5c21384f90976141c1ed844d0265005e25d8541005e00c4279851b005e150400d800b08ae005c220844502a60f5c04e80cf138e15940bf814f02ae0bec0b483270f561a7204ec1e9005d00c654e83b6805f12ec017838d07ae15040058457088211140a980010426055c0d084dc805f0f6c2a0800b08ae11141eb809d088212ec084852b02a613fc279846308ca118423e851b01b200c4017800105f6033c3b0880905d61a52017c0e502aa0b9c0178169021a173a0a9c3d7001612ec283854102a60edc4e384f909fe13cc023861f0aa5054e25d854104221372086cab9021a2b22071c4cf06fd002e25d85070a822d9400584dc80f7038c03d413b81a604ea091c44b0132048c228402d805a006c0f7413f82be214c09f815b02a61b720afc13f0a1a0c445c18857099621520adc85502b6132c42b415b82be1f340ad813f00270c340e1801282bf04fc37e88570a760004393815f0ec611fc19881d504f6104c428415f90aa04fc49487910452215c14080010e4e190c2648851130e214a0adc929027d054e266832910ad04fe067885881671254059413b87a60e0c2d14133804214e41f2853b085904be29d88ea825b091402c412388de062a08ec1dd02ce0b3a08cc0990986078c1e482168227110447840d581aa1ed2070c6eb03a60cc4274827b04461a0a06ac1130dd613a40e980d504f6088c11f86fb01c20954228808504ae2114261889b0232187443240d581aa0cc43f7411981aa1fbc0708449066606740454117866209ec16b40e18d5a03540b987ee81ab03542c7855081ab1bec06a8779114a18ec3da40d581aa14c43da80e1050e1d0415581ad10fe056418b40d5911e03840dc831d05ee035433381c710ca20b44df83d91089038607087b5000203f43a040e180021d0444781a301c1045613985af05da0d2c0e2824d04ea04b2089c0010e81043e067877a821b05d453a410b84ca09fc5da41058216041400788328217041428b8832820f10ac2d841058622041c0828b66820f14f440e410588562072009c0130816051c4e841038a1a2732080c50d127d02f618880bc81ff0c2c30540f58852160c27a828a81e713f40f6859a814319cc05088db044103b64b881dd020a100a075c50f05b214bc488893d0a4e118428281ff086617541a7816681c3219407d86ac81ab0c7c0d240d18bf624ba04bc1ad012d031e12f819f07a902f6214840c817710a431e406b802a009c1c0806a816722cc1bf40af9472016453a40a984121262046c44b011a06240808a98814f2ee41a140a389e20f3204bc10d012d027e14a806186160182045c0fd0ac62372043c45b1429017e188805e80ff0c2c04f406d8a4a0472031c3e900d901860d6834480b3029c28e40238a8203d2004c4b105390006000808f060a021c158851103fe035417880ed080e031c24c400180460c1c00080870b4224a4287891301f20a2c20d8b8700c1000601183070ce20004285808707560ac42878059022e0bc4081891d0516149c298814107c60b7400440598046056c0434023821e018c04382ef0176000407980f900b2076c0f283d70ffe008c045405981e603e40878063010e0eac15882ef0176000403f87ff0206044c045818303ee02cc27981d100b202f2045cb87109d01fe1eb800080c702ec2a84059974e0342004c52f01fe01ac02c400180020c1414380088097143c2ba4001860a0024025850f0ce202a4158850b01d604540ed81e5000214c448e400181160fd40578000809702ec054830500120eac17880a300c601fc1bd80e701e6040c08a81d303b62a6c02580e1084a0fd401f86030cd5038607387ff02160382068c12f05b5012e34f80d10095018e054830500120ac408b832f00c5012e42186ab0dee226c025882701120e2453540a9860a0024054892903560f72054c30500120eac05d811503ce041c43b80a90126129c35688450d361bea08ac305135a0022087c11701e5041e43b809306d22114267884681e70c14075cb850011039e03a810681c3210c35586f70492012e025889e80c70fb421d80630171034623c870508b6229205ec969027502ce15882e90d7e0ac4172808f0b0a153405940bb810e014602885168167065c17440af86be039a049c831099e20b2043c3050011018e13185e480bf10a421b401f80ea007c25681f880b3093c017404b8f5e08a437b403d82560532004c009007a012c004803d00b21fac02f4059807a002428580590ce214f403183f301ea021c30784c70762297a043c10f0011018e02c803d0012043c215819480b304a400485c7007a0024222810f01d606bc0c386e9029a081c2fd403d8012016402f80e1019e112c21f8651007a0f7202cc05900c6171416f843501a1018e047800900b200f4001817d019e018c1b1834f010e0454537890f015d018e0168239011e033c1918063067200f40be81150ffe10b459d8093162102be37d88a50c761de2049c36b012502a64858915114901661ee800900b202a443884cd10dd02a61d883f314bd024e43483770f310186291855480b30f7421c8009011e033c191805902fa021c030834f0abe018c3ff842d02be04542588b42810f24cc2e3405988ce112c2ad8059069e14bc049406181060d5c02f4049894e2c9a01ecb8309ee172200fc4ad0966216a004c0090b8a) (ReplayFast.packedGroup 6 0x39a043c9650486263a01fc00d0a12141c01f80130bc6179c48b85de801b142428385330a6a01ac055800c80cb1eec26587b8809f13ac27380dd15060a92018c8bb09222332009c0650b2a00c400980bb00c9004e405803100ca0bf40098819009e0194099840d0836145409f404f80620194099801310321a340ff840d087e03440048135011500c6032803103861f043ab8013009d017616a833104d6032c0b2404f82ba04ca018c81900270174009832900c9001e22d8007082e1622009c03100ba004c032853b17121372018c093011e00c4043871501b6013c047806505f21c0c1f48647055a1c1a06dc093011e00c403280870e2a172c20d801311de13cc4bc838c810f024c4b680648063019404985cb006210ac364403181b6004c0328087009e00c40b388ee810f053c04340db8026164a049c0650d7a024c02780010e1a021c0ea814f12521902049c06500f6017626681048027000402e801306fe133c38e405d82060192009c05d006214bc294853700ba013c2b8801301261af43e382a9039e1df2049c53700ca14a402e804f1306041403b803080bb017429b852900ca036c08289f501261b0c0ea847f08110176032809300ba1654364405d80ca036c082892903aa019416280f906ba1d743ab81bb00ba1d4a06dc0930a5e03dc03b80db0dfa1ae207bc09300261af4297806506ba24743a74093802614dc297852900ca08c408280930f8e01dc48e875c8127019429485370462024a06dc91d00c9004e06d80f7020a004c03240f789a601940e180f681b70be4032c0cf00c901de266807681430aac1608a970dd603e40ac81d30992035449e89730a6e13044e7409d89920352032c83100ca024e265810480cb205404e80650da2024c02781d50c91024e00180db0ec2028425d847f03a624f4049406388be018a06dc0a108da0aec169815481431a5403286d1009e24ac330880880cb0274050800300ca1e3437581d30ca6024a050c6950f1a0aac227880902e60bcc3e4407b8a76141c03d852502b614ec2dc810d041e0b64279892309ea12ec050807b12520a8c1508001001605d445a80db14be1ba40c782130299028629d8211042a153c554407b8a7616e40e484f31552084449484bb0142253c18882370b72002c050886f04d201ea0bac8b50af1036e06d858104e105be001840482db0c94216415d85520cc4199847f05aa032c0ae4101819e0352021c0430faa132c3e94043827e16543eb800b0f9e040402187d082d3295c4e541018202033c3eb416789e616ea076c00b027d01ee101807a80ef01dc076416580ee2ed20b1c077044d057603b815c82c301dc5cc415f82be090c122898482bf255c120895a82b710f40b741578d62132c357412381f2048a03cc7250cfa022435b4077819e055c2ca807700f20c640044157800217e4128861282ab00c439141538a860d6a058c0b107c9053e25184a7020904f6000810a82670004071411b86621bac13d81d30c5e095a076c331050a04ca05ac0b501d9042e067874680c311b408d402f861e00ba018c031009e0184085891d0a5e04f448880f6827b018405d891d0a5e18f420d8363027a24f407b413d83a61bac0de87828217018408280cf08d50186494800300b6033c3c6869502e61f22018c04f00c204140858a3709f200c2085c75d02161d22018c031019e1d82085c6b901870aac0e7406189961d7202fc0c306c625d4162404f82a6017c02787c3011e150c38d815705f21d6415482c1027a0a84030404f809e042c3ac404f829e05c40aa86cb0c421894027414f80be20043478335029d017e0a9805f02ad05560aa8157819e209a0aac32902a7054c3e181550eb2055c17c882682af0554028875882ab055440082d3095e209c0a987c3011e1c6c154844f0d1e0d9440b415582a61f0c0d1881682a7042c3ac81050c4a0cc41428001099a04cc38d410b8216205a0a7c0010e3504ce154847f02ba0b52085c0510356209a084c2f50ad500c629d840503c60d6c01840eb85fa03aa071c37f01c6132c39a40e381c61cc406781010e6d013e198810b06650126265837e805f14fc3f64009809204cc004802f000224a4384847f0e9500263d38009009d00be0848049005e04ce3d48a930a3100be01781d3021b2aa4279893e8213074c3d381090f4600bc067893d02061ea2084c4c90f49012602480e58f52039428c4049817a017c02440e581ca1ea420d8009030a0122072c4210f0900be3c2802f0b4a1ea2017c7850f4200bc07282ff12361e9c25880bd081a04fc20d829c81cb1e8401789290093013c3d3402f80121e8c188802f086e172c07287a6805f00bc19180490f09039619184468143143429d82d9097613542c3834f0b9900262868009127e1e9a004c98d083610a409f8785014200243d040a1931a10a409f8785062223ac297892c809f13343d14031880a0a6415e402f8852023c384830f05f222b43a587a3027e0fa4003845f0f49008646b801793b60e644eb400b8a0e12ec0118017001613c4010400b802e12ec017838d076e002c102814907ae109c018837d069e10ac0a98021036207d40ec800f091e21f2010c4bb0a0e0082005c01707ae12ec213802f02a6002c1c68b7500020edc2158003009e05340b481e30142002c06781770d3902760008722805f)))) (q (q (ReplayFast.packedGroup 6 0x1f7200cc79f00321db400b88831102163c31d86ec8033003400b8883097a003c22580190a8614e401886ed01320a6c5e0810880630034007844b0032005c44188810a8612f429c879f0452230c397811505da262200cc79f0fba003c008c0190dda045c008401980321e7a015c4b100250046000872e801f0044067800f0d3a00ac0b9879e80231654008402b8002004406785950e5d009e20e8012801f003c00880cf0b2a1f72012c36b0025001e003815c80230004071800f00121f640b98698801f00940088051001d009617c800e802321cc092801101aa007e267888080330004461872e8023004444186ed0f3e00043978019118621da00cc1690f3d004637680010e5e003c00888771102261c04e401183aa2a2a007c00f019e004400bc4cb110100460078011019e220a008c0cf002e004400788770b1e003c4af4017801e033c441800f001621ca008c001001e033c397400f8b9610ac4b6800101c61a643b58335027d003600885070a0a14240078019001a011c2428935041a007a006c00f0022141c27584e70a0a003400b80cc801b003c0088013001a13ac27389d7072a276c1348017841a1262007c013001a003c4dc839b1389003e009800d002e26dc1d089c4801b0034296853309ba003c00881370022141c27584e70a0a27840668499041a2702007c00f001a14cc29684dd002214d40a5814508ae0ee2007c02700220094006863502a20034299852d09ba004406b850709d6139c28289c5019a125c24c8207001e0f82013c01102822702012c1471381004600c80108037004c1eb80cf00e900660068a64802f1424283837b0a6a14cc02680c68023004400c8017001a004c10d80250056009c1e7801a80570e841d288d4804f232c1d389d4804b006400b800d0436004c1f080d3003714cc006825d0a0e141400d40118032005c00680130442086c01280110a0e1414009800d0a66050c185800f07c2034c12e801b815a033c01380c4801f141c28280cd03fe00ac009841b09d6139c277850909da00c41e3800f00da2a1452c80370cf60ff400d83fa806f003c00685070a0a02b4062832312c2268c11f898a806314d429980c6804b141c284837b079e0eec00c802b002e003411080130286067c0128031008222dc1cf894a806324141cf88ae804f00340af88e911be08fc4724019802e00c446b896b13c20064013403191ae00ac00b800d135e25ac4a88221027209940b089208057141428484530859009e009800d0a0e14241d1839d13a626a41bd83cf077604b447a4021808a21a200cc013033e01aa00bc01900a6297400b82050a0a139c275849d003f033c06a81cb045900660098021002e13ac27382050031006e1b58a78802f005c46289b700a6271452e89b9091626dc0298a5d13720e7c006899f0a0e142400d822b06a226f437985b50aba01ba00dc00d133e03244db83c3003e20444de4017918a271400ac3a5002500360068015041608244624015802e09a400b80150026141c282801b019a072c14c80d509661bc200dc0270036003400788d68037005c006850501aa09a4018401789d6139c24c89350a66003429a85070a0a1424105820311ae22e40078017018e0dec07388ca802f003c006825f11a2141c282804d0466232c45f8473096e227a006c4eb09ce005c13480a9002e14d42998039018e013412f80370abe142c14a800d052e2dbc01585090036047c14c85ff00ce049c19189b2806f005c29985350072031c5b780850a0e142c01680368073228c00985070a120dec03580150a0a0a6401c80cf05c61b9201cc0150026141c28285090da61b6436a89250dad007e4db83cf11d9005e00a80130a0e142400b837b0776007c1e7805911f5007e283850906f60eec00a8013073e0f3c02c88f4802f019c0088016802b004c28384eb09ce1424285823d002a00b41088939040625fc06c8020802b08f400a801f007e2dbc0cf8269003600dc45588cb0026141428488d7074223542168a89009e0c2c4624037807e2dbc00d8269033e037400985050a1200dc0358039085a114c03e83a511f601a44a8407d8a121414009806b007210b422980dd11e6251c034c09b151205c4034804e80d70e9c543403993aa0e944f04037807200dc4b2403f803e004c012848700430084008c03f0022233201fc397073e232a012c8fb11ea0e7c455401f8416085400f84e709d61274282806b1389007e10584eb09ce006624c8268802b005411e8025007e004c28384eb09ce1414284807d0032274c1d283a1119a2764105842d093a03341eb801e80fb09b449b8b6e807f009404285350a0e1414284853313b6031c1bd808f13ad00960098025073e0e6400c89d6804b009446b8027842a2712012c01307360e5c1c380850a6a141c27584e70a0a14242858019119625944ea820b085a0504229849d12ee240c0c68947091e05e42d9401984da142400c8234802b021400985350a0e13ac27385050a1214cc013837b018e0054012839f007e082c24e806b801e072c06a403f917e090c45c4027810a004c29a8533010e009c0638015072e0092013c5070a0a1424073800f004b25ac121899a802b259c1218992801b141c284850b004a020400a802700fa0e0400681ef007e01ac04388f280d7142428385330a6a01ac282808f819e) (q (ReplayFast.packedGroup 6 0x7c004803b0035007e00d8001004e028c00f809d01c201f200fc0270002028c005803f0006007a013c00307d2009a00dc0cd001600fc00080a901a2000c2748223021a002c01f81d303aa186c04b40038002000c05480d10036034c07e401b8006006c04b804300b2018c063401b80060004054836301a200d437540038002000c03e80a301c2027403e80ed020d000e00d8025000600fa031c36d02de00fa02cc11901e900d60e981d5138e00fa00dc03500b2006c1b1800101c602e404c892b082200fc0e989c680b304fc00dc00b003500d6000800d006a01f40b9806c80770004070800c806b000400684bf0236002400580f480671bac03a82c4805b00ac14740178b52184432c8b77007e0d8c4b9804100c6040200ac3630225004e17f81ab01762474297853b002a28e400b8b3100262cb41ee83bb079e17fc58c803315ba00b458c803315ba087c0f180af03f615bc3db402d879e000449c802d04b2087a019ca75048a02ba00bc91d0a7614c429781ab002d005648e853b0a6214bc31e841b035602ec17f82f90076005c51983dd002a2ca41e78a71018200cc1dd858d0bfe2b1458a8163006a016413e84010085005e00b83dc807706ac48e853b07ba0eec17f863d014202ac51883cf078627ac51a8419124e280c0b58131026a159c4f9803b1425048e0ea8098823f2c840098b22822b2454020410f930e04a2086c705008104160008104821303e40d78445030e05640408907021e2374143810a820f230c01f409180ce0242013c02707f5037e06f80c280eb01d407d807c820b27dc0854103850200ac26b40ff800202a207bc0810002032c08b810a81eb009401f40e9809201a40ea80e880c3180403040eb804a2dda074c04100d2091c03240d988ba11e448a802b01b1039e2f6808080a7022c029406f80e61a6c037400782b2001a06fc69b0131036e024800d01c6002c01f80db00f2032400c83c081b701241eb80e280270e6400940ab873e004a050c3970025027e1c48012800f0e44003409384e2001a045c43b000d01fe2928006809f013c080400d80fe042c25f8007001a038a03fc4d3009101ae2658040807300e4026405d80ba0cca02fc2ab055201fa026c0e3009a12fc066811b00110106020806b014200041bf805f013e0384045405f80020dfc04980ab09a601ac02f80a0812701ac050817301150106049808b00d60284198800100820dfa067c0cf14c500fe067803e80cb033c0324079819e01e206cc0cf148d035e067845481ab033c31c40d3819e092a068c0cf0f01033606787e28197033c3fa40c9819e1c92063c0cf0f95031606788488187033c41f40b9819e1a9205bc0cf0d6102b606786748157033c35740a9819e1c42051c0cf0e55028606787f2813f033c454409d819e1b9204dc0cf0e01026606786ee812f033c3604093819e1bfa047c0cf1129023606787728117033c3dc4087819e1e3a042c0cf0d75020606787ba80ff033c3a6407d819e1e6203ac0cf0d0901ce06786b680df033c33e406d819e1a5a035c0cf112601860d18021804217ba02fc0cf0f7222a437e83330dfe067408d85370115008606780010542012414a806900be00fc0ea802100260dac0304069819e1c0426586fe80bf033c150802100d21544230800100be0122034c0cf054215444c3800100920a5414f80f901f6055c0d6806903d2084403f4069927a25cc29b84c100e50126024810a80cf0fb400340558172001a026c04d02a5014e1c7800680a3037c003404f910a01ec446404d8a4e027a01fc007111601343f481a310be000439d803f008b169c009403f808a00fa026c7af008a1aac00081730e75011602287e902e219741998331019609940b240459116013437b832d008a1ddc000873b0552227c0e787ae809b222c023c545036603fa022c7e90352000437b873b113e030c3d7404195561baa01fc6ab01f203ec46c885e80471bac07e81d30245003600680228073003402a4037801a0d22018c00d01d100be0068502802f2654063401180161952007c331047e0c52003c00f000e00442ca87d8801f003c008801712da04fa00bc017137e004a007c011020e003a00bc011001e041c41d8011001e23bc225853f014606b4017809702760232003c001000e005c024872c802f004400380010ac2038a003c031000e005a018c011006224a40188037002e004c00880bb0b56213201bc017005600c400b803709ae0a0424a81d3002600e448a8b79109500e6007836906d620d405b86da806f004417f80f5001d005e01c8017006e004403d807710e100e6436803780220d940074017802e00c600885950ed5005e00881ab0062005c008887106521b9a018c01710da1b9c007811909a60f7200bc6fd002e21d4327801101d6060200bc9290023033c0188013006e005c43b88830962004441e8369007100de008883d002e21dc1b481d3006e12fc14c89a104b900e648a88808063004441e801710ee0004018872e806f00043978011107a005c43b86ed03aa00c615f84e1003211e200fc1d5070900661b48012802f005c00c816f1105006600b81910a91005e00786ed002e220c3cf88810002028439740178dda003c3cf801f01aa272c0e988810c761db437582870e5d0046007801711060044001887680231e7c00780190022) (ReplayFast.packedGroup 5 0x5400180670116030c04c802701720d8c0448055077e03e41d4800702f500560018111000601540048003128a003a008c01f0013004400c800900021bac0714011807e005401580190022023c00080170246038a008c019002202e400080e302e6039200bc003000201fc01c40158032005401f80170185006600c85410006110400884270cd100660008035002200fc0198019005a00840b980ac8067004401f80730206042a016c0350065006600a803f010a021c06a801900ad005e00c8114802300440688001005a02a200ac01502660054004801702b2237200ac001002a0f5c01ac00d00d6000c0738090802b000401a80db00820f5c01d803f03aa000c06c8015058900ee0398011012e00d40568173010900d601d803500020f5c024403b826600d600880350576000c020803b009a132c07b403b807e000c03381f106c6258c04c40358006029404a800280670294001402d8022000c03380230199009603580b6804717dc00140218006008400880030dfa022c03389f701fd008604580670209005e0288002802b03e400a40118006068c0118011004200040018017004a0104024805f005a0d8c1ba80d9007d00b6001805501f20b0c0e984a1007e075403440178042005c008802d01860064047802b022900b603f80030936000400680110046017c00180670116010422e894303a60a543438223097201941d480070635009e06f80b8804b00441ee402380220f740108987002200940008295001a00fc01181d30242088c2748064804b00fc04c80110002038c0ea802381661bac06a4011802212f42c94011948600042c78011007e008c0618019021a075403740238b1e0262010c101099e010200fc0b50005003e03380528007000c000806101c6003c00482ab0582007c0018061019d007e010801f0006011c004401f8042008c010801f09a6000c02383dc8043000c0108009003e134c02080250132043c31d808c804b009400f803f00561252012c03f00060aec00f84d3004a17bc13d80e8804b048c01f401f803e0c2c001401f804a007c01381d30065007e0018a43003d009e001801f0002299c07140258006007c5338003003e016c01f8001004a028c2c7809d03aa1ffc2168ada804b007c001805b007e009401387ff16ed009e00f8a670005007e047800f80c2000e001800f00d616a409e80d70089006e012802c802f064401f400f80d6000c09e80030196020400780c501fa1bac0e98109002d003e04082ab022e0c543758aad0135000e000801f01c6006c00f8035004e000c15586eb0076003c04e403b8dd60aac5bb800f045d00d600f8008804f))) (q (ReplayFast.packedGroup 4 0x222200ac0050032005426980130002013c04f826900422c8a00cc013005604fa00ac41b01d5002e06e80188003001420d80130076002c09f801f0002038c00a802c803f1dc400d876e802b04fc07d82a9002a006c03b801e802b195c02e8014805b00040718261000900ae0088004803b047c5174013804e001600e802d005618141dc8005005600b42c640038026000a01ec07b000500ee09780028073012c001403591d6000a019cb83000500b621b8002803b18f4001400d801a0072015c40f0005009e2158002804b143c00140238a1a000a010c00d0645007e00687de80330034152401785b2000a00ac00d0fc100462148002801f0c44001400d80060c34030800d027e0114030800f00220034196813f01f60c22007c1ad0006290c3008605000614fc00780a68023000c000860101c5003e17c8002801b25b4001400b817a000a004c0030a1a23ac0a48678800f18142c6803c800700040018009001601940038003001a002400584c314ae24f4094400380060044041800e8023001c004816f07ba001c004800303be03cc4fc81e302d9001e0008011000e000c03380150192008c0434015803e0044003800300ce005400b8089003201e200fc009000e002c00a80248033008c0424017800e000c033808b07820d8c31440078022) (q (ReplayFast.packedGroup 3 0xf400a4001800200140138605050602c400386e9003e087c06e86230125001e000800704ee0032003c005000204c4013801f000e000400280090046005c2938011003e03bc0788037005e118405f801c801300140008027001204ac01480b10401002600280270c09000600d8001007a004c0058023006a118400485270031002e005801f80e20004009803d07c9002e000801b03c600f400980b10015006e002800100360d34009801106c6001420d8b77027d006e0008013007a1912005c00b04cd00660fe820707ba18144d2811d0062185c0a640018026005400c8001000a106c00f888d0036221200fc0eb099a) (ReplayFast.packedGroup 0 0xf000200e4000802500660ee400180018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20347 : (runProg 6 (evenMask 217) (s20347,get4 s20347 0) p20347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h54 h58 h61 h63 h64 h76 h84 h93 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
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
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u39 := (R u55 (R u47 (R u7 Z1997 7) 47) 55)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u63 (R u47 (R u43 Z2407 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2413 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2420 43) 47) 63)
  have u119 := (R u55 Z2825 55)
  have good : Claims4 f s20347 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5666 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z6751,Z969,Z969⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4344 u48 48)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5833 u45 45) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R Z7032 u116 116),Z1197,Z1197⟩,(R Z2608 u116 116),(R Z4959 u48 48)⟩,⟨⟨(R u76 Z467 76),(R Z6136 u31 31),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1431 84),(R Z7634 u31 31),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2963 121),Z5310⟩,⟨⟨Z683,(R Z6442 u116 116),Z683,Z683⟩,(R Z1762 u100 100),Z3428,(R Z5519 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5693 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6811,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u43 Z2250 43),(R Z4489 u100 100)⟩,⟨⟨Z297,Z5860,Z297,Z297⟩,⟨(R u84 Z1226 84),(R (R Z7255 u28 28) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2665 u119 119),(R Z5037 u48 48)⟩,⟨⟨Z493,(R Z6226 u116 116),Z493,Z493⟩,⟨(R Z1600 u93 93),(R (R Z7733 u28 28) u31 31),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z3121 u116 116),(R Z5360 u100 100)⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R Z6496 u28 28),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,Z1832,Z3517,(R (R Z5566 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z6854 u31 31) u116 116),Z1079,Z1079⟩,(R u126 Z2386 126),(R (R Z4622 u45 45) u48 48)⟩,⟨⟨(R u7 Z335 7),Z5984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7416,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2815 126),Z5245⟩,⟨⟨(R u76 Z587 76),Z6308,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1654 u94 94),(R (R Z7780 u31 31) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u126 Z3304 126),Z5410⟩,⟨⟨(R u1 Z823 1),(R Z6554 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3821,(R (R Z5591 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5779 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z6939,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2535 121),Z4688⟩,⟨⟨(R u1 Z392 1),Z6048,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R Z7532 u31 31),Z1385,Z1385⟩,(R u57 Z2946 57),Z5272⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z6366 u31 31),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,Z1706,Z3373,(R Z5452 u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z6694 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z4224 u45 45),(R Z5635 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5670 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1001 84),Z6757,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2180,(R Z4404 u93 93)⟩,⟨⟨Z267,(R Z5840 u48 48),Z267,Z267⟩,⟨(R Z1205 u20 20),(R Z7072 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2613,Z4989⟩,⟨⟨Z473,Z6172,Z473,Z473⟩,⟨(R u76 Z1436 76),(R (R Z7650 u28 28) u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5333 u48 48) u93 93)⟩,⟨⟨(R Z702 u94 94),(R Z6456 u28 28),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u43 Z1773 43),Z3469,(R (R Z5527 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5698 u100 100) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z6820 u31 31),Z1032,Z1032⟩,(R u76 Z2284 76),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u39 39),(R Z5869 u117 117),(R (R (R u7 Z317 7) u15 15) u39 39),(R (R (R u7 Z317 7) u15 15) u39 39)⟩,⟨(R u57 Z1239 57),Z7274,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2671,Z5044⟩,⟨⟨Z531,Z6248,Z531,Z531⟩,⟨(R Z1604 u127 127),(R Z7741 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u126 Z3197 126),Z5377⟩,⟨⟨(R u76 Z791 76),Z6506,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1871,Z3550,(R (R Z5570 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5750,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6863,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u126 Z2393 126),(R (R Z4633 u45 45) u117 117)⟩,⟨⟨(R u7 Z340 7),(R Z5996 u31 31),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1336 u94 94),(R (R Z7451 u28 28) u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u55 Z2826 55),(R (R Z5251 u48 48) u100 100)⟩,⟨⟨(R u76 Z591 76),Z6320,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1672 1),(R Z7801 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3318,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z6572 u31 31),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1957,Z3866,(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5784 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z6973 u31 31),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,(R u121 Z2548 121),(R Z4712 u117 117)⟩,⟨⟨(R u65 Z421 65),Z6058,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z7568 u28 28),Z1391,Z1391⟩,(R u121 Z2950 121),(R Z5287 u45 45)⟩,⟨⟨Z647,Z6380,Z647,Z647⟩,Z1724,Z3382,Z5470⟩,⟨⟨(R u84 Z906 84),Z6720,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 (R u43 Z2086 43) 57),Z4245,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5683 u45 45) u100 100) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z6770 u31 31),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2188,(R Z4412 u93 93)⟩,⟨⟨Z287,(R (R Z5847 u48 48) u117 117),Z287,Z287⟩,⟨(R u84 Z1213 84),Z7148,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u55 Z2632 55),(R Z4997 u100 100)⟩,⟨⟨(R u76 Z479 76),Z6188,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7656 u31 31),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u121 Z3059 121),Z5350⟩,⟨⟨(R u71 Z736 71),Z6464,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1816 u100 100) u103 103) u107 107),Z3488,(R (R Z5544 u48 48) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z5703 u100 100) u117 117),Z35,Z35⟩,⟨Z1049,(R Z6840 u28 28),Z1049,Z1049⟩,(R Z2344 u111 111),(R Z4508 u100 100)⟩,⟨⟨(R u71 Z321 71),Z5962,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R Z7298 u31 31),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2678,Z5054⟩,⟨⟨(R u76 Z576 76),Z6264,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z7752 u28 28) u116 116),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R u126 Z3202 126),(R Z5398 u48 48)⟩,⟨⟨Z798,(R Z6528 u116 116),Z798,Z798⟩,Z1902,Z3645,(R (R Z5577 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5768 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z6891 u28 28),Z1108,Z1108⟩,(R u104 Z2497 104),(R Z4644 u45 45)⟩,⟨⟨(R u71 Z363 71),Z6006,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1340 u94 94),(R Z7484 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u55 (R Z2848 u39 39) 55),(R Z5256 u100 100)⟩,⟨⟨(R u76 Z595 76),(R Z6342 u116 116),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1692 65),(R Z7821 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3324,(R Z5443 u100 100)⟩,⟨⟨Z859,(R (R Z6596 u31 31) u116 116),Z859,Z859⟩,(R u104 Z1965 104),(R Z4092 u45 45),Z5612⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5820 u45 45) u48 48),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u71 Z1163 71),(R Z6994 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2564,(R Z4930 u48 48)⟩,⟨⟨(R u65 Z428 65),(R Z6068 u31 31),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1423 76),(R Z7593 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u121 Z2954 121),Z5298⟩,⟨⟨Z652,Z6408,Z652,Z652⟩,Z1744,Z3388,(R Z5491 u48 48)⟩,⟨⟨(R Z938 u20 20),Z6731,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u121 Z2119 121),(R Z4284 u45 45),(R Z5647 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5688 u48 48) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6795,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u47 (R u43 Z2207 43) 47),Z4452⟩,⟨⟨Z293,Z5854,Z293,Z293⟩,⟨(R u84 Z1221 84),(R Z7168 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R Z2661 u116 116) u119 119),(R (R Z5029 u45 45) u48 48)⟩,⟨⟨Z483,Z6204,Z483,Z483⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R Z7695 u28 28) u116 116),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z5356 u48 48) u100 100)⟩,⟨⟨(R u71 Z748 71),Z6480,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1822,Z3501,(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z6846 u28 28) u116 116),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u126 Z2377 126),(R Z4564 u48 48)⟩,⟨⟨(R u71 Z328 71),Z5974,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R Z7360 u28 28) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5210 u100 100)⟩,⟨⟨(R u76 Z582 76),(R Z6288 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1640,(R Z7769 u31 31),Z1640,Z1640⟩,(R u126 (R Z3210 u94 94) 126),(R Z5404 u117 117)⟩,⟨⟨Z808,(R Z6542 u28 28),Z808,Z808⟩,(R (R Z1923 u103 103) u117 117),Z3665,(R (R Z5582 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5772 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),(R Z6923 u31 31),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2507,(R Z4666 u48 48)⟩,⟨⟨(R u71 Z368 71),(R Z6024 u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R Z7513 u31 31),Z1372,Z1372⟩,(R u104 Z2920 104),Z5266⟩,⟨⟨Z599,Z6356,Z599,Z599⟩,(R u65 Z1700 65),Z3353,(R Z5448 u100 100)⟩,⟨⟨(R u84 Z891 84),Z6638,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u104 Z2071 104),Z4104,(R (R Z5625 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5828 u45 45) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1177 u119 119),Z7009,(R Z1177 u119 119),(R Z1177 u119 119)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4945 u48 48)⟩,⟨⟨Z440,Z6080,Z440,Z440⟩,⟨Z1427,Z7614,Z1427,Z1427⟩,(R u121 Z2958 121),(R Z5303 u117 117)⟩,⟨⟨Z663,Z6420,Z663,Z663⟩,Z1758,Z3415,Z5501⟩,⟨⟨(R u84 Z947 84),Z6744,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2140,Z4307,(R (R Z5656 u48 48) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5667 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),(R Z6754 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2164,Z4364⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5835 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1198,(R Z7051 u116 116),Z1198,Z1198⟩,(R Z2610 u116 116),(R (R Z4972 u48 48) u93 93)⟩,⟨⟨(R u76 Z469 76),Z6138,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u76 Z1432 76),(R (R Z7643 u28 28) u31 31),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u121 Z2964 121),(R Z5315 u100 100)⟩,⟨⟨Z689,(R Z6444 u116 116),Z689,Z689⟩,Z1763,Z3443,(R (R Z5522 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5694 u100 100) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z6812,Z1023,Z1023⟩,Z2256,(R Z4490 u100 100)⟩,⟨⟨Z298,(R Z5863 u117 117),Z298,Z298⟩,⟨(R u84 Z1227 84),Z7265,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2667,(R Z5039 u48 48)⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z6236,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7734 u28 28) u31 31),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z3123 u116 116),(R Z5361 u100 100)⟩,⟨⟨(R u76 Z785 76),(R Z6498 u31 31),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1833,Z3519,(R (R Z5567 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z6856,Z1082,Z1082⟩,(R u126 Z2388 126),(R (R Z4624 u45 45) u48 48)⟩,⟨⟨(R u7 Z336 7),Z5988,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7437,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u126 Z2816 126),(R Z5247 u100 100)⟩,⟨⟨(R u76 Z588 76),(R Z6312 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1655 u94 94),(R (R Z7792 u31 31) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u126 Z3305 126),(R Z5412 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z6556 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 Z1951 104),Z3823,(R Z5592 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6950 u31 31),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2541 121),(R Z4696 u117 117)⟩,⟨⟨(R u1 Z398 1),Z6052,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z7548,Z1388,Z1388⟩,(R u57 Z2947 57),Z5274⟩,⟨⟨Z626,(R Z6368 u31 31),Z626,Z626⟩,Z1712,Z3375,(R Z5466 u48 48)⟩,⟨⟨(R u84 Z903 84),Z6714,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u104 (R Z2080 u103 103) 104),Z4232,(R Z5636 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5680 u45 45) u48 48) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),Z6758,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2183,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z268,(R Z5841 u48 48),Z268,Z268⟩,⟨(R Z1207 u20 20),(R Z7073 u31 31),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u55 Z2619 55),(R Z4992 u100 100)⟩,⟨⟨Z476,Z6176,Z476,Z476⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7652 u31 31),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5336 u93 93) u117 117)⟩,⟨⟨(R Z703 u94 94),(R Z6458 u31 31),(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1788 u39 39),Z3470,(R (R Z5529 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5699 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,Z6822,Z1038,Z1038⟩,(R u76 Z2287 76),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R u71 Z318 71),Z5954,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z7276 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2672,Z5045⟩,⟨⟨(R Z545 u107 107),Z6252,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7744 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u126 Z3198 126),Z5380⟩,⟨⟨(R u76 Z795 76),Z6508,(R u76 Z795 76),(R u76 Z795 76)⟩,(R (R Z1893 u39 39) u45 45),Z3613,(R (R Z5573 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5764 u45 45) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6865,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u126 Z2394 126),(R (R Z4634 u45 45) u117 117)⟩,⟨⟨(R u7 Z342 7),Z5998,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1337 u94 94),Z7461,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u63 (R u55 Z2827 55) 63),(R Z5252 u100 100)⟩,⟨⟨(R u76 Z592 76),Z6322,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1677 1),(R Z7806 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z3319,(R (R Z5424 u48 48) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z6576 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 Z1961 104),Z3868,Z5606⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5786,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z6975,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,(R Z2556 u117 117),(R Z4716 u117 117)⟩,⟨⟨(R u65 Z422 65),Z6060,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z7571,Z1392,Z1392⟩,(R u121 Z2951 121),(R (R Z5288 u45 45) u117 117)⟩,⟨⟨(R Z649 u93 93),(R Z6394 u116 116),(R Z649 u93 93),(R Z649 u93 93)⟩,Z1726,Z3384,(R (R Z5481 u45 45) u48 48)⟩,⟨⟨Z908,(R Z6721 u28 28),Z908,Z908⟩,(R u57 Z2093 57),Z4248,(R Z5643 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5684 u45 45) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),(R Z6783 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u47 (R u43 Z2194 43) 47),(R Z4415 u93 93)⟩,⟨⟨Z288,(R (R Z5848 u48 48) u117 117),Z288,Z288⟩,⟨(R u84 Z1215 84),(R Z7150 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2655,(R Z4999 u100 100)⟩,⟨⟨(R u76 Z480 76),Z6192,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1464,(R Z7665 u116 116),Z1464,Z1464⟩,Z3071,(R Z5352 u100 100)⟩,⟨⟨(R u71 Z739 71),Z6466,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1817 u103 103) u107 107),Z3489,(R Z5545 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5705 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),(R Z6841 u28 28),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R Z2345 u111 111),Z4542⟩,⟨⟨(R u71 Z324 71),Z5964,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z7300,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2680,(R Z5196 u100 100)⟩,⟨⟨(R u76 Z577 76),Z6266,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7755 u28 28),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R u126 Z3204 126),(R (R Z5399 u48 48) u117 117)⟩,⟨⟨Z800,(R (R Z6534 u28 28) u31 31),Z800,Z800⟩,(R Z1919 u103 103),Z3649,(R Z5578 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5769 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z6892 u31 31),Z1114,Z1114⟩,(R u104 Z2498 104),(R Z4650 u48 48)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6008,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1341,(R Z7492 u31 31),Z1341,Z1341⟩,Z2878,Z5258⟩,⟨⟨(R u76 Z596 76),(R Z6344 u116 116),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1694 65),(R Z7828 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3326,(R Z5444 u100 100)⟩,⟨⟨Z864,Z6602,Z864,Z864⟩,(R u104 Z1966 104),Z4098,(R Z5613 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z5821 u45 45) u48 48),Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z6997 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2576,Z4932⟩,⟨⟨(R u65 Z430 65),Z6070,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1424,(R (R Z7595 u28 28) u116 116),Z1424,Z1424⟩,(R u121 Z2955 121),(R Z5299 u117 117)⟩,⟨⟨Z653,(R Z6412 u28 28),Z653,Z653⟩,Z1746,Z3390,(R Z5492 u48 48)⟩,⟨⟨(R Z940 u20 20),(R Z6738 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2126 121),(R Z4288 u48 48),(R Z5648 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5689 u48 48) u100 100) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6797 u31 31),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2242,Z4464⟩,⟨⟨Z294,Z5855,Z294,Z294⟩,⟨Z1223,Z7195,Z1223,Z1223⟩,(R (R Z2662 u116 116) u119 119),(R Z5031 u45 45)⟩,⟨⟨Z485,Z6206,Z485,Z485⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7714,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z3118 u116 116),(R Z5357 u100 100)⟩,⟨⟨(R Z754 u111 111),(R Z6486 u116 116),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1826,Z3503,(R (R Z5561 u45 45) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5725 u45 45) u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6848 u31 31),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u126 Z2380 126),(R Z4576 u117 117)⟩,⟨⟨(R u71 Z330 71),Z5978,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,Z7370,Z1288,Z1288⟩,(R u126 Z2809 126),(R Z5233 u93 93)⟩,⟨⟨(R u76 Z583 76),Z6296,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1649,(R Z7772 u31 31),Z1649,Z1649⟩,(R u126 Z3301 126),Z5406⟩,⟨⟨Z811,(R Z6544 u28 28),Z811,Z811⟩,Z1924,Z3666,(R Z5584 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5774,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),Z6925,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2509 57),Z4682⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6036,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1373,(R Z7527 u28 28),Z1373,Z1373⟩,(R u104 Z2924 104),(R Z5269 u45 45)⟩,⟨⟨Z605,Z6358,Z605,Z605⟩,(R u65 Z1701 65),Z3357,(R Z5449 u100 100)⟩,⟨⟨(R u84 Z892 84),(R Z6646 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u104 Z2076 104),Z4116,(R (R Z5628 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5829 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z7016,Z1182,Z1182⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4947⟩,⟨⟨Z459,(R Z6094 u116 116),Z459,Z459⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7616 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u121 Z2960 121),Z5305⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6422,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R Z1759 u100 100),Z3422,Z5506⟩,⟨⟨(R u84 Z948 84),(R Z6746 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z4308,(R Z5658 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5668 u100 100) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z998 84),(R Z6755 u31 31),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2173,(R (R Z4392 u45 45) u93 93)⟩,⟨⟨Z247,(R Z5838 u48 48),Z247,Z247⟩,⟨Z1202,(R Z7058 u28 28),Z1202,Z1202⟩,Z2611,(R Z4977 u93 93)⟩,⟨⟨(R u76 Z470 76),Z6142,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7645 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5323 u117 117)⟩,⟨⟨(R Z699 u94 94),Z6450,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1764 u100 100),Z3445,(R (R (R Z5525 u48 48) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5695 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z6818,Z1025,Z1025⟩,Z2280,(R Z4491 u100 100)⟩,⟨⟨(R u7 Z302 7),(R Z5864 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1232,Z7268,Z1232,Z1232⟩,Z2668,(R Z5040 u48 48)⟩,⟨⟨(R u76 Z522 76),Z6240,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z7735 u28 28) u31 31),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u126 (R u121 Z3156 121) 126),Z5371⟩,⟨⟨Z787,(R Z6500 u31 31),Z787,Z787⟩,Z1834,Z3521,(R (R (R Z5568 u48 48) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z6859,Z1088,Z1088⟩,(R u126 Z2390 126),(R Z4630 u45 45)⟩,⟨⟨(R u7 Z337 7),(R Z5990 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7446 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2818 126),(R Z5248 u100 100)⟩,⟨⟨(R u76 Z589 76),(R Z6316 u31 31),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1658 u94 94),Z7797,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z3306 126),(R Z5413 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z6562 u28 28) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 Z1952 104),Z3825,(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5781,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),Z6964,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,(R u121 Z2542 121),Z4700⟩,⟨⟨(R u65 Z415 65),Z6054,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z7550 u116 116),Z1389,Z1389⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5275⟩,⟨⟨Z632,Z6370,Z632,Z632⟩,Z1713,Z3376,Z5467⟩,⟨⟨(R u84 Z904 84),Z6717,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u104 (R (R Z2081 u100 100) u103 103) 104),Z4236,Z5638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5681 u45 45) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1004 84),Z6760,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2185,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z269,(R Z5844 u48 48),Z269,Z269⟩,⟨(R u84 Z1209 84),(R Z7133 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u55 Z2620 55),(R (R Z4995 u48 48) u100 100)⟩,⟨⟨(R u76 Z477 76),Z6180,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1438 84),(R Z7653 u31 31),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z3046 121),(R Z5340 u100 100)⟩,⟨⟨(R Z704 u94 94),(R Z6460 u31 31),(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3471,(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5700 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,(R Z6830 u31 31),Z1041,Z1041⟩,(R (R Z2289 u100 100) u107 107),(R Z4502 u100 100)⟩,⟨⟨(R u71 Z319 71),Z5956,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z7288 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2674,Z5049⟩,⟨⟨(R u76 Z573 76),(R Z6256 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1606,(R (R Z7746 u28 28) u116 116),Z1606,Z1606⟩,(R u126 Z3200 126),(R Z5394 u45 45)⟩,⟨⟨(R u76 Z796 76),Z6512,(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R Z1895 u39 39) u45 45),Z3642,(R Z5574 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5765 u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z6867 u116 116),Z1103,Z1103⟩,(R u104 Z2491 104),(R (R Z4636 u45 45) u117 117)⟩,⟨⟨(R u71 Z361 71),Z6002,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1338,Z7470,Z1338,Z1338⟩,(R u63 (R u55 Z2830 55) 63),(R Z5253 u100 100)⟩,⟨⟨(R u76 Z593 76),Z6324,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1678 1),(R Z7813 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z3320,(R Z5429 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z6580 u31 31),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u104 Z1962 104),Z3966,(R Z5610 u48 48)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5817 u45 45) u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1158 71),(R Z6983 u31 31),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2560,Z4722⟩,⟨⟨(R u65 Z424 65),(R Z6062 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1421,(R (R Z7588 u28 28) u31 31),Z1421,Z1421⟩,(R u121 Z2952 121),(R Z5290 u45 45)⟩,⟨⟨(R Z650 u93 93),(R Z6396 u116 116),(R Z650 u93 93),(R Z650 u93 93)⟩,Z1729,Z3385,(R Z5486 u45 45)⟩,⟨⟨Z909,(R Z6722 u31 31),Z909,Z909⟩,(R u121 Z2115 121),(R Z4266 u100 100),Z5644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5685 u45 45) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),Z6786,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u47 (R u43 Z2196 43) 47),(R Z4416 u93 93)⟩,⟨⟨Z290,(R Z5850 u48 48),Z290,Z290⟩,⟨(R u84 Z1219 84),Z7154,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2659,(R Z5000 u100 100)⟩,⟨⟨(R u76 Z481 76),(R Z6196 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z7690 u28 28),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z5353 u100 100)⟩,⟨⟨(R u71 Z742 71),Z6468,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1820,Z3498,(R Z5546 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5709 u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R Z6842 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2346,Z4548⟩,⟨⟨(R u71 Z325 71),Z5968,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R Z7355 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2683,(R Z5204 u117 117)⟩,⟨⟨(R u76 Z579 76),Z6268,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1637,(R (R Z7757 u28 28) u116 116),Z1637,Z1637⟩,(R u126 Z3205 126),(R Z5400 u48 48)⟩,⟨⟨(R u76 Z801 76),(R (R Z6536 u28 28) u31 31),(R u76 Z801 76),(R u76 Z801 76)⟩,(R (R Z1920 u103 103) u117 117),Z3651,(R Z5579 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z5770 u48 48) u117 117),Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z6915 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u104 Z2500 104),(R (R Z4660 u48 48) u117 117)⟩,⟨⟨(R u71 Z366 71),Z6014,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R Z7502 u28 28),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155)⟩,(R u55 Z2885 55),Z5262⟩,⟨⟨(R u76 Z597 76),Z6352,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1695 65),(R Z7838 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3351,(R (R Z5446 u45 45) u100 100)⟩,⟨⟨Z882,Z6614,Z882,Z882⟩,Z1975,Z4100,Z5614⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5825 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z6999 u28 28) u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4935⟩,⟨⟨(R u65 Z431 65),Z6074,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1425 84),(R Z7597 u31 31),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2956 121),Z5300⟩,⟨⟨Z654,(R Z6416 u31 31),Z654,Z654⟩,Z1755,Z3412,Z5496⟩,⟨⟨(R Z942 u20 20),Z6740,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u121 Z2128 121),Z4296,Z5650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5690 u48 48) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6806,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u43 Z2244 43),(R (R Z4484 u45 45) u100 100)⟩,⟨⟨Z295,(R Z5857 u117 117),Z295,Z295⟩,⟨Z1224,(R Z7200 u116 116),Z1224,Z1224⟩,(R Z2663 u116 116),(R Z5034 u45 45)⟩,⟨⟨Z486,Z6208,Z486,Z486⟩,⟨Z1584,(R Z7716 u116 116),Z1584,Z1584⟩,(R Z3119 u116 116),(R Z5358 u100 100)⟩,⟨⟨Z758,(R Z6488 u116 116),Z758,Z758⟩,Z1827,Z3505,(R (R (R Z5562 u45 45) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5730 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z6849 u31 31),Z1076,Z1076⟩,(R u126 Z2382 126),Z4582⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5980,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1296,Z7379,Z1296,Z1296⟩,(R u126 Z2812 126),(R Z5235 u100 100)⟩,⟨⟨(R u76 Z584 76),Z6300,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1650,(R (R Z7774 u31 31) u116 116),Z1650,Z1650⟩,(R u126 Z3302 126),(R Z5408 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z6546 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1931,Z3670,(R Z5588 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5775 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z6936 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2512 57),Z4685⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6044,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1379,(R (R Z7529 u28 28) u116 116),Z1379,Z1379⟩,(R (R Z2926 u116 116) u119 119),(R Z5270 u48 48)⟩,⟨⟨(R Z620 u15 15),Z6360,(R Z620 u15 15),(R Z620 u15 15)⟩,(R u65 Z1703 65),Z3359,(R (R Z5450 u100 100) u117 117)⟩,⟨⟨(R u84 Z894 84),(R Z6648 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z4208 u100 100),(R Z5630 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5830 u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1184,Z7018,Z1184,Z1184⟩,Z2596,Z4950⟩,⟨⟨(R Z461 u12 12),Z6104,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1429 84),(R Z7628 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2961 121),(R Z5307 u117 117)⟩,⟨⟨Z679,Z6424,Z679,Z679⟩,(R Z1760 u100 100),Z3425,(R (R Z5509 u93 93) u100 100)⟩,⟨⟨(R u84 Z950 84),Z6748,(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4322 u100 100),(R Z5661 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5669 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z999 84),Z6756,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2177,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨Z265,(R (R Z5839 u48 48) u117 117),Z265,Z265⟩,⟨(R Z1203 u20 20),(R Z7059 u31 31),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2612 u116 116),(R Z4984 u48 48)⟩,⟨⟨Z472,Z6148,Z472,Z472⟩,⟨(R u84 Z1435 84),(R Z7648 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5328 u93 93) u100 100)⟩,⟨⟨(R Z701 u94 94),Z6452,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1765,Z3446,(R (R Z5526 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5696 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z6819 u28 28),Z1027,Z1027⟩,(R u76 Z2281 76),(R Z4494 u100 100)⟩,⟨⟨(R u7 Z309 7),Z5866,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z7270 u116 116),Z1235,Z1235⟩,Z2669,Z5042⟩,⟨⟨(R u76 Z525 76),Z6244,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z7739 u28 28) u31 31) u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u126 Z3195 126),(R Z5375 u48 48)⟩,⟨⟨(R u76 Z790 76),Z6504,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1838,Z3545,(R (R Z5569 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5748 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6861 u116 116),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u126 Z2391 126),(R Z4632 u45 45)⟩,⟨⟨(R u7 Z339 7),(R Z5992 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,(R Z7449 u28 28),Z1322,Z1322⟩,(R Z2821 u117 117),(R (R Z5250 u45 45) u100 100)⟩,⟨⟨(R u76 Z590 76),Z6318,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1659,Z7799,Z1659,Z1659⟩,Z3317,Z5415⟩,⟨⟨(R u65 Z845 65),(R (R Z6564 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 Z1954 104),Z3854,(R (R Z5594 u100 100) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5783 u117 117),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z6972 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2547 121),Z4704⟩,⟨⟨(R u65 Z418 65),Z6056,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R Z7562 u116 116),Z1390,Z1390⟩,(R u121 Z2949 121),(R (R Z5285 u45 45) u48 48)⟩,⟨⟨(R Z646 u93 93),Z6374,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1723,Z3380,Z5468⟩,⟨⟨(R u84 Z905 84),Z6719,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2083,(R Z4240 u117 117),(R Z5639 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5682 u45 45) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),(R Z6762 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2187,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z270,(R Z5845 u48 48),Z270,Z270⟩,⟨Z1212,Z7145,Z1212,Z1212⟩,Z2623,(R Z4996 u100 100)⟩,⟨⟨(R u76 Z478 76),Z6184,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1439 76),(R Z7654 u31 31),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z3048 121),(R Z5348 u117 117)⟩,⟨⟨(R u71 Z733 71),Z6462,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1814 u100 100) u103 103),Z3472,(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5702 u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z6839 u28 28) u31 31),Z1046,Z1046⟩,(R Z2342 u111 111),(R Z4506 u100 100)⟩,⟨⟨(R u71 Z320 71),Z5958,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1254 57),(R Z7297 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2677,(R Z5052 u117 117)⟩,⟨⟨(R u76 Z574 76),(R Z6260 u31 31),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R Z7750 u28 28),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160)⟩,(R u126 Z3201 126),(R Z5395 u45 45)⟩,⟨⟨(R u76 Z797 76),(R Z6526 u116 116),(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R Z1897 u39 39) u45 45),Z3644,(R Z5575 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5766 u45 45),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z6879 u116 116),Z1105,Z1105⟩,(R u104 Z2495 104),(R Z4640 u45 45)⟩,⟨⟨(R u71 Z362 71),Z6004,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1339 u94 94),(R Z7472 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u63 (R u55 Z2836 55) 63),(R Z5255 u100 100)⟩,⟨⟨(R u76 Z594 76),Z6328,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1689 65),Z7819,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3322,(R Z5431 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z6588 u31 31),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z1963 104),(R Z4076 u100 100),Z5611⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5818 u45 45) u48 48),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),Z6985,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2563,Z4724⟩,⟨⟨(R u65 Z427 65),(R Z6064 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1422 84),(R Z7590 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2953 121),(R Z5296 u48 48)⟩,⟨⟨(R Z651 u93 93),Z6404,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1743,Z3386,(R Z5488 u48 48)⟩,⟨⟨Z915,Z6724,Z915,Z915⟩,(R u121 Z2117 121),(R Z4268 u100 100),Z5645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5687 u48 48) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z6794,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u47 (R u43 Z2202 43) 47),(R Z4422 u100 100)⟩,⟨⟨Z291,(R Z5853 u117 117),Z291,Z291⟩,⟨(R u84 Z1220 84),(R Z7156 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2660 u116 116) u119 119),Z5019⟩,⟨⟨(R u76 Z482 76),(R Z6200 u31 31),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z7693 u28 28),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z5355 u45 45) u100 100)⟩,⟨⟨(R u71 Z745 71),Z6472,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1821,Z3500,(R Z5548 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z6844 u28 28),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R Z2347 u111 111),(R Z4562 u48 48)⟩,⟨⟨(R u71 Z327 71),Z5970,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z7358 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u55 Z2735 55),Z5206⟩,⟨⟨(R u76 Z581 76),Z6272,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1638,(R (R Z7764 u28 28) u116 116),Z1638,Z1638⟩,(R u126 Z3207 126),(R Z5401 u48 48)⟩,⟨⟨(R u76 Z803 76),(R Z6538 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z1921 u103 103) u117 117),Z3663,(R (R Z5581 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5771 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z6922 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2503 u111 111),(R Z4661 u48 48)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z6022 u116 116),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R Z7503 u31 31),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z5264 u117 117)⟩,⟨⟨(R u76 Z598 76),Z6354,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u65 Z1698 65),Z3352,(R (R Z5447 u48 48) u100 100)⟩,⟨⟨(R Z885 u20 20),(R Z6622 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u104 Z2070 104),Z4102,Z5615⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5826 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z7001 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4940 u100 100)⟩,⟨⟨Z436,Z6076,Z436,Z436⟩,⟨(R u76 Z1426 76),Z7605,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2957 121),Z5301⟩,⟨⟨Z657,Z6418,Z657,Z657⟩,Z1757,Z3413,Z5497⟩,⟨⟨(R u84 Z945 84),Z6741,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2136,Z4304,(R Z5653 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5691 u48 48) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6809 u31 31),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u43 Z2245 43),(R (R Z4486 u48 48) u100 100)⟩,⟨⟨Z296,(R Z5858 u117 117),Z296,Z296⟩,⟨(R u84 Z1225 84),(R Z7225 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2664 u116 116) u119 119),(R Z5036 u48 48)⟩,⟨⟨Z491,Z6212,Z491,Z491⟩,⟨Z1585,(R Z7728 u116 116),Z1585,Z1585⟩,Z3120,(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z6494 u28 28),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,Z1828,Z3506,(R (R Z5564 u45 45) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5736 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z6850 u31 31),Z1077,Z1077⟩,(R u126 Z2384 126),Z4584⟩,⟨⟨Z334,Z5982,Z334,Z334⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7404,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u126 Z2813 126),(R Z5243 u117 117)⟩,⟨⟨(R u76 Z585 76),Z6304,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1653 u94 94),(R Z7778 u31 31),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u126 Z3303 126),Z5409⟩,⟨⟨(R u1 Z817 1),(R Z6548 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3756,(R (R Z5590 u45 45) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5777,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z6937 u31 31),Z1129,Z1129⟩,(R u57 Z2518 57),Z4686⟩,⟨⟨(R u1 Z389 1),Z6046,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z7531 u31 31),Z1384,Z1384⟩,(R u57 Z2945 57),Z5271⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z6364 u28 28),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,(R u65 Z1704 65),Z3372,(R Z5451 u100 100)⟩,⟨⟨Z897,(R Z6668 u116 116),Z897,Z897⟩,(R u104 (R (R Z2078 u100 100) u103 103) 104),Z4216,(R Z5632 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5832 u45 45) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1196,(R Z7020 u116 116),Z1196,Z1196⟩,(R Z2607 u116 116),(R Z4954 u100 100)⟩,⟨⟨(R Z462 u12 12),Z6116,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),(R Z7633 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u121 Z2962 121),(R Z5308 u117 117)⟩,⟨⟨Z680,Z6428,Z680,Z680⟩,(R Z1761 u100 100),Z3427,(R (R Z5517 u93 93) u117 117)⟩,⟨⟨(R u84 Z952 84),Z6749,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4340 u45 45),(R (R Z5665 u48 48) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20347 ok20347)
