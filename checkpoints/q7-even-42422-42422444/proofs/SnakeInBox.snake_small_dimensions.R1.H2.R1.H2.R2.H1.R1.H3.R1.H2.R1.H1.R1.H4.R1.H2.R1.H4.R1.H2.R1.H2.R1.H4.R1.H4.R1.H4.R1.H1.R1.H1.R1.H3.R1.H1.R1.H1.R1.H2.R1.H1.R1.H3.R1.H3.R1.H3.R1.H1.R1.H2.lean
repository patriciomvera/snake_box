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
private def s37413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98959939239947) (lf 101166210678822) (lf 90117)) (node (lf 53330676293661) (lf 8486457131592242069548) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 9150666044325327929434) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 7231790284410349322248) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187977) (lf 136348770959418) (lf 999907975907491910) (lf 1187977)) (node (lf 127005875298467) (lf 1080963973643714614) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1130514566540247052) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 8191264170624869285896) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1026940570868416602) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 954875276826345530) (lf 11879702699) (lf 11879702699)) (node (lf 51682952757318) (lf 134702523744288) (lf 51682952757318) (lf 51682952757318)) (node (lf 3293453) (lf 7305793435686459179020) (lf 3293453) (lf 3293453))) (node (node (lf 14564139145) (lf 85766739279900) (lf 14564139145) (lf 14564139145)) (node (lf 101717107859607) (lf 1035940071326974024) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332622901280) (lf 134701986414640) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342667) (lf 972859989864153110) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597573) (lf 1080962875944468532) (lf 972878685991010346) (lf 1597573)) (node (lf 123708011454621) (lf 8264961099116549947444) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 1103458883646619656) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 7305604282303086018568) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 105560230330379) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166882275464) (lf 1035927976699035702) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480269) (lf 134702523645972) (lf 15906480269) (lf 15906480269)) (node (lf 8121024600) (lf 7305577262904345001996) (lf 8121024600) (lf 8121024600))) (node (node (lf 46731190509587) (lf 1035951066443415563) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124835161333678096) (lf 1026943867054456890) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711885013) (lf 1103489671851704356) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 5682272796012252938260) (lf 3277079) (lf 3277079))) (node (node (lf 87421711769747) (lf 1035913683047874588) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515703) (lf 1080987063388209224) (lf 1515703) (lf 1515703)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 810733704162213916) (lf 891813891624452122) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630585349) (lf 1008906378532012043) (lf 8781650074967428808752) (lf 4630585349)) (node (lf 15235113123) (lf 1026919677798449204) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1130500272620437512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 6494001586253917896712) (lf 7449960527) (lf 7449960527))) (node (node (lf 385035) (lf 126450682888203) (lf 385035) (lf 385035)) (node (lf 95668988559498) (lf 9150566945342316298294) (lf 95668988559498) (lf 95668988559498)) (node (lf 16107962512) (lf 134702523662358) (lf 16107962512) (lf 16107962512)) (node (lf 2105565) (lf 7305604284502109274124) (lf 2105565) (lf 2105565))) (node (node (lf 14295670933) (lf 1117018060974129252) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 1008911876090298432) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 1103490771497566246) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 7453277320681902964756) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362559543) (lf 9150593979034708475980) (lf 4362559543) (lf 4362559543)) (node (lf 1099008066820260036) (lf 134703462809670) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1026906483658555403) (lf 747685506053357600) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 13221798021) (lf 119855827861562) (lf 1071978769453793374) (lf 13221798021)) (node (lf 125906229502117) (lf 9150611980239078457396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 909828288926007304) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 954868679756480570) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734747664404) (lf 1130500273828397082) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195139) (lf 8191102043237306908684) (lf 3195139) (lf 3195139))) (node (node (lf 14563860629) (lf 1117024658312331376) (lf 14563860629) (lf 14563860629)) (node (lf 3557179412) (lf 8855419045659984740416) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 1130512369530224682) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 720658410730946582) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 1026915279751823404) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 8855473099850629562452) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526567) (lf 5460866824533992112136) (lf 131407143526567) (lf 131407143526567)) (node (lf 94562832187399) (lf 972878685588357156) (lf 94562832187399) (lf 94562832187399))))) (node (node (node (node (lf 155655) (lf 98965106786356) (lf 7453376409769309945894) (lf 155655)) (node (lf 87046201075363972919820304) (lf 9150593961442522431532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336097181763) (lf 8855473106447699329120) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500738633) (lf 666607518621007880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 352267) (lf 954868679756480523) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 7822284278442500816950) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 134699570495500) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 999873891047030792) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 1035947767908483083) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 112157300195386) (lf 16040452267) (lf 16040452267)) (node (lf 5973385289) (lf 1103490771094913056) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 7453376395475658784780) (lf 3244303) (lf 3244303))) (node (node (lf 972878684649324680) (lf 1026906483658801180) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1107986675685277862) (lf 1026937269984591944) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101321433) (lf 138001864130628) (lf 15101321433) (lf 15101321433)) (node (lf 3211631) (lf 6272613645666841002010) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1597575) (lf 100059450884107) (lf 7969876238833885413418) (lf 1597575)) (node (lf 2617548835) (lf 98960878813236) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1103464381204840456) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 828750301493461000) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 1080969473014235200) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827026571307) (lf 7822338321638029361206) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1130514567077117972) (lf 6375989323) (lf 6375989323)) (node (lf 141303956054201) (lf 666609717644263436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182836931262867980292) (lf 1080987063388209163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686383) (lf 1117015860944044090) (lf 16174686383) (lf 16174686383)) (node (lf 52232909905995) (lf 1103500666968145956) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 828747003763834900) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 9150503880653881835548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1080989262411497544) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603)) (node (lf 864776894657298443) (lf 1071957876719599642) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 2483200005) (lf 1035927976698888203) (lf 909835988728627270) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1116991671688036404) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457193447558) (lf 1130511267736879112) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957436235950) (lf 7453232278088559411208) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81605370723245044590002182) (lf 136348502523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 9150593966940080570422) (lf 24741897609229) (lf 24741897609229)) (node (lf 745555) (lf 1103490770423824406) (lf 745555) (lf 745555)) (node (lf 1153058959936815324) (lf 8781343810401557757964) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 117110136283269) (lf 126453166194790) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 1080969471201968192) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 1130522264866586662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 7969876226739257507860) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682645) (lf 9150666010240467468316) (lf 121506840682645) (lf 121506840682645)) (node (lf 532535) (lf 9150621000632472748108) (lf 532535) (lf 532535)) (node (lf 1099008066820014244) (lf 1130522267282505802) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1035913685531148316) (lf 909828290536620064) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 319495) (lf 125353654517818) (lf 891820485338775620) (lf 319495)) (node (lf 1368103) (lf 1080962874132480052) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1130488178260787212) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 1026937269984591883) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 1035933474257109050) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 1103490770692259866) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 7305676342096147333132) (lf 3293443) (lf 3293443))) (node (node (lf 12416376969) (lf 9150359765465805717532) (lf 12416376969) (lf 12416376969)) (node (lf 101716973625493) (lf 8486529200181396406336) (lf 101716973625493) (lf 101716973625493)) (node (lf 794719) (lf 138000118644778) (lf 794719) (lf 794719)) (node (lf 3260741) (lf 6494019608349008805910) (lf 3260741) (lf 3260741))) (node (node (lf 6375596055) (lf 8043645201829859950636) (lf 6375596055) (lf 6375596055)) (node (lf 1153027619828400288) (lf 9150666041026793046100) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407143297191) (lf 6124949611188743929864) (lf 131407143297191) (lf 131407143297191)) (node (lf 1008900880973791243) (lf 7969903257133114802212) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 286739) (lf 1008905281906409524) (lf 8781559997477323096102) (lf 286739)) (node (lf 106113677910173) (lf 1035922479409578028) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 8855473108646722584676) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801067) (lf 6272568599774962565128) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1400971) (lf 1008911876090232843) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 8486367065097252634678) (lf 12416589989) (lf 12416589989)) (node (lf 15906480331) (lf 1130488178797658132) (lf 15906480331) (lf 15906480331)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 1080983764853276683) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 1035944469373550650) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901705) (lf 1130525562998865952) (lf 8120901705) (lf 8120901705)) (node (lf 3178773) (lf 8781541968785162420236) (lf 3178773) (lf 3178773))) (node (node (lf 50029725442067) (lf 7822284264148849655836) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986125593821334) (lf 1117009263874179144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305049) (lf 138002266783818) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 7453205266386399789082) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 100060390408199) (lf 8191327239711350259754) (lf 1335443)) (node (lf 3422904355) (lf 864790089333997620) (lf 3422904355) (lf 3422904355)) (node (lf 1026932878448541828) (lf 1130491476527284232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211051) (lf 8191075019440519381000) (lf 7584211051) (lf 7584211051))) (node (node (lf 7526974222789667537028) (lf 116557561364552) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 8412670160794827784246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 137998642249748) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 7305586270103599759372) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408787) (lf 1035953267681312868) (lf 14295408787) (lf 14295408787)) (node (lf 16174686381) (lf 1080990361923141690) (lf 16174686381) (lf 16174686381)) (node (lf 51683154083914) (lf 137999715991588) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211553) (lf 6272613642368306118676) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 1117019159478976584) (lf 1581241) (lf 1581241)) (node (lf 1876069) (lf 134703328591940) (lf 1876069) (lf 1876069)) (node (lf 954848888546885643) (lf 8781541976481743814682) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 10000343173) (lf 1116992772475125814) (lf 1071965575314260038) (lf 10000343173)) (node (lf 125905692565667) (lf 8855419039062914973748) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 1130514566271811592) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040902830) (lf 828755799051681800) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433745) (lf 1008918476045942860) (lf 1433745) (lf 1433745)) (node (lf 24741830492172) (lf 9150611981338590085174) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698569923) (lf 1130525562327777302) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 7305631306099873546252) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 1117019159478976523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 8265096213702441074752) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 1103512761730449446) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 891794097059708948) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489084556) (lf 7084369473998944649260) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 483383) (lf 8855419056655101018196) (lf 483383) (lf 483383)) (node (lf 61029942616103) (lf 1130525566756962392) (lf 61029942616103) (lf 61029942616103)) (node (lf 1116978478823964700) (lf 7969885240535582031904) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1368199) (lf 9060565050) (lf 8191327254005001420868) (lf 1368199)) (node (lf 10847144912192639614982) (lf 100060390441014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 1130494775330652172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 8191237149027105013768) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 116557561544788) (lf 11879456909) (lf 11879456909)) (node (lf 401455) (lf 116553870278714) (lf 401455) (lf 401455)) (node (lf 9003002018649834406036) (lf 134700510019610) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 8781415867995595816972) (lf 3227913) (lf 3227913))) (node (node (lf 12416458901) (lf 9150395794262824747036) (lf 12416458901) (lf 12416458901)) (node (lf 1098977826827436180) (lf 1035933474525855808) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034212570) (lf 1103489672657010736) (lf 15034212570) (lf 15034212570)) (node (lf 3227975) (lf 1071957876451164182) (lf 3227975) (lf 3227975))) (node (node (lf 14966595743) (lf 1008900880974020652) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 9150593986731289870426) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 7231754255613330292744) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1035922479140667403) (lf 7453250308979743342630) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 1106053) (lf 1035926879670681652) (lf 7453277332776530870314) (lf 1106053)) (node (lf 10805813393) (lf 1116987273641803820) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021381) (lf 9150666049822886068324) (lf 55531042021381) (lf 55531042021381)) (node (lf 60480320978986) (lf 7453160220494521352200) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 42334217707533) (lf 1035933476472012864) (lf 42334217707533) (lf 42334217707533)) (node (lf 828759099600830600) (lf 954863182198407222) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14832738501) (lf 1130494775867523092) (lf 14832738501) (lf 14832738501)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1026943869403299936) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 1035947767908483130) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326229) (lf 8781559983183671934988) (lf 3326229) (lf 3326229))) (node (node (lf 85231410240267290920763402) (lf 9150449837458353291292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 1117012562409111624) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821409) (lf 16443179112) (lf 17248821409) (lf 17248821409)) (node (lf 126452897726475) (lf 6494019610548032061466) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1089541) (lf 918834388870463542) (lf 101166881767472) (lf 1089541)) (node (lf 12013838499) (lf 9150449850652492824628) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 6493992579054663139336) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253969) (lf 123154362794056) (lf 253969) (lf 253969)) (node (lf 783720904639398026) (lf 8265123229802647207990) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16107962572) (lf 1130493676490096662) (lf 16107962572) (lf 16107962572)) (node (lf 2056429) (lf 6125012663782550487052) (lf 2056429) (lf 2056429))) (node (node (lf 12147990677) (lf 125353654567012) (lf 12147990677) (lf 12147990677)) (node (lf 16174817457) (lf 1117024657037197370) (lf 16174817457) (lf 16174817457)) (node (lf 423388398255423514) (lf 134702523793446) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3195173) (lf 8781370836397368541204) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 8855446047466539712540) (lf 18143888187405) (lf 18143888187405)) (node (lf 3959840811) (lf 8043735291414593568844) (lf 3959840811) (lf 3959840811)) (node (lf 55531914428452) (lf 1130514570432561222) (lf 55531914428452) (lf 55531914428452)) (node (lf 981870490002604060) (lf 7305649331493499338784) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 11074117765) (lf 9060286522) (lf 999917876880851032) (lf 11074117765)) (node (lf 12148056197) (lf 1008905279691817012) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 1130525561388253192) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129789796400) (lf 7231916385199915925512) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1433735) (lf 112159515033676) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 1116992771199942710) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 1130491477735243802) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248821441) (lf 7969732107153134878732) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488019) (lf 136347495776267) (lf 100615985488019) (lf 100615985488019)) (node (lf 819754100241744018) (lf 8855392024062220468288) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101304989) (lf 138001058709546) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 6272586621870053474326) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 864785690750566444) (lf 2214846491) (lf 2214846491)) (node (lf 4362469408) (lf 9150593983432754987092) (lf 4362469408) (lf 4362469408)) (node (lf 61029808136231) (lf 138003608305758) (lf 61029808136231) (lf 61029808136231)) (node (lf 94561892663307) (lf 828755800930730020) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 9740205138888510980100) (lf 131950724382778) (lf 909835983359918150) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 1008906378532044854) (lf 15503515811) (lf 15503515811)) (node (lf 112163810721930) (lf 138001058463756) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 7969885227341442498568) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 1117009265149542484) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 126450682888250) (lf 7449468971) (lf 7449468971)) (node (lf 6376071239) (lf 1130493677161185312) (lf 6376071239) (lf 6376071239)) (node (lf 3178765) (lf 891813890684928012) (lf 3178765) (lf 3178765))) (node (node (lf 14564139157) (lf 8264961085922410414108) (lf 14564139157) (lf 14564139157)) (node (lf 3691405335) (lf 1116998268758081600) (lf 3691405335) (lf 3691405335)) (node (lf 14967062686) (lf 1103500667773452336) (lf 14967062686) (lf 14967062686)) (node (lf 3195211) (lf 7969885235038023893014) (lf 3195211) (lf 3195211))) (node (node (lf 999887088878043286) (lf 8412634126500250615852) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15235326147) (lf 8855473103149164445786) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243941) (lf 630578721601978376) (lf 62129454243941) (lf 62129454243941)) (node (lf 1080958477897957420) (lf 891813892429758502) (lf 1080958477897957420) (lf 1080958477897957420)))))) (node (node (node (node (node (lf 155653) (lf 98965375107124) (lf 1071957877524906022) (lf 155653)) (node (lf 53330676293649) (lf 9150539918246993887276) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 8486529217773582450784) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 105562176553024) (lf 1071965570348154950) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1116992771199549494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167988804) (lf 1130522263121756172) (lf 5167988804) (lf 5167988804)) (node (lf 2056419) (lf 909801898499457032) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 981896874993221690) (lf 11879702695) (lf 11879702695)) (node (lf 51682952757270) (lf 138001058627616) (lf 51682952757270) (lf 51682952757270)) (node (lf 3326221) (lf 7969876222341210996748) (lf 3326221) (lf 3326221))) (node (node (lf 828750302433935496) (lf 918820090991296540) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802102669463) (lf 1117004865827602504) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510329888) (lf 138000521297968) (lf 6510329888) (lf 6510329888)) (node (lf 3277145) (lf 999881587628425238) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1138823) (lf 1116991672695062580) (lf 999900283755282474) (lf 1138823)) (node (lf 15101075617) (lf 819754095341912116) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 1130480481410842632) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 8191047997842755108872) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 105562445267008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882259080) (lf 100062672257078) (lf 101166882259080) (lf 101166882259080)) (node (lf 130305886822541) (lf 138001058529300) (lf 130305886822541) (lf 130305886822541)) (node (lf 991336) (lf 7453151215494289850380) (lf 991336) (lf 991336))) (node (node (lf 46732801122323) (lf 1035951068926492768) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 1035951066443415610) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 1103490771363348516) (lf 16711950553) (lf 16711950553)) (node (lf 3293463) (lf 675621314945531924) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 85769021095964) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622839) (lf 1117015860944044104) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 1130512371275055172) (lf 7181492323) (lf 7181492323)) (node (lf 819740897712504843) (lf 909828290133966874) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 1409392645) (lf 1008906381418037302) (lf 891820490707484740) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1035926877187407924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356253318) (lf 134702523547656) (lf 13356253318) (lf 13356253318)) (node (lf 110620845065368920025317422) (lf 828753600028393480) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647179) (lf 126453166161992) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 8412724203990356328502) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 7453178237092054122508) (lf 2007277) (lf 2007277))) (node (node (lf 99516339626117) (lf 1117018059967332363) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 1026926274868215872) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 1130512369261789222) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 8781442893991406600212) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 8855473069064303984668) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362559535) (lf 8486529206778466173004) (lf 4362559535) (lf 4362559535)) (node (lf 1099008066820260004) (lf 138001997692998) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1026906486276390940) (lf 7305703374689027883040) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1105927) (lf 119852807700491) (lf 130854232637544) (lf 1105927)) (node (lf 125905692565637) (lf 1035926877456089140) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 1103463281961631756) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177905) (lf 972878683709308936) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731789) (lf 981901276328181844) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 981890277923356730) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216432660) (lf 138001058578458) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227907) (lf 747674510937079820) (lf 3227907) (lf 3227907))) (node (node (lf 10805764233) (lf 774704902646890524) (lf 10805764233) (lf 10805764233)) (node (lf 29140413874196) (lf 9150566950839874437184) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338139) (lf 1130514568553513002) (lf 6510338139) (lf 6510338139)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821))) (node (node (lf 253979) (lf 94565114003500) (lf 253979) (lf 253979)) (node (lf 140750441873584) (lf 9150621005030519259220) (lf 140750441873584) (lf 140750441873584)) (node (lf 127008828350631) (lf 5534653800828964536328) (lf 127008828350631) (lf 127008828350631)) (node (lf 94567328710700) (lf 101166076461092) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 155659) (lf 98965375221812) (lf 7969885243834116915238) (lf 155659)) (node (lf 10625756967207516225552) (lf 8486529189186280128556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412128323) (lf 9150621011627589025888) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642313) (lf 5682272789415183171592) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 614411) (lf 954868683447631936) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 8043645207327418089526) (lf 12416589991) (lf 12416589991)) (node (lf 5167939596) (lf 137998105378828) (lf 5167939596) (lf 5167939596)) (node (lf 1859763) (lf 8781650052977196253192) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1035947770391609434) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1117004865827602490) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 1130512368859136032) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 7969885229540465754124) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320429704) (lf 85769020981276) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1107986675685277846) (lf 1035944469373550664) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025179297) (lf 134703463465030) (lf 123710025179297) (lf 123710025179297)) (node (lf 3285391) (lf 828750302701420570) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 100064886734902) (lf 882798992432857130) (lf 1204363)) (node (lf 2885984291) (lf 1008905279020417076) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1130485978969063432) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080994217999302828) (lf 7231844327605877866504) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95118293049477) (lf 1116998270033264704) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438613270563) (lf 9150503894947532996662) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 1103500665894404116) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284696) (lf 8781316788803793485836) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981046450943836164) (lf 1080987065200279648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607919) (lf 125351439925306) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909905947) (lf 1103503965503078436) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 7453178241490100633620) (lf 3277083) (lf 3277083))) (node (node (lf 981871590655615114) (lf 8265096193911231774748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515701) (lf 1117018059967332424) (lf 1515701) (lf 1515701)) (node (lf 15504007363) (lf 1130522266879852612) (lf 15504007363) (lf 15504007363)) (node (lf 864776899690758172) (lf 7305793443383040573466) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 4630683653) (lf 1035927979182309430) (lf 972886383511928902) (lf 4630683653)) (node (lf 11611185315) (lf 9150503893848021368884) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1103490769484300296) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436235950) (lf 747672311913824264) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187979) (lf 136348770959432) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 8486529194683838267446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1130512368188047382) (lf 14698586323) (lf 14698586323)) (node (lf 909407) (lf 6272613637970259607564) (lf 909407) (lf 909407))) (node (node (lf 7822230220957683957892) (lf 1080990361923141643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 1116998268757803072) (lf 3959840803) (lf 3959840803)) (node (lf 9224371956382669815962) (lf 1130525563401519142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 882786897804951572) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 810742495758942252) (lf 121506572181645) (lf 121506572181645)) (node (lf 532527) (lf 1117004865827848268) (lf 532527) (lf 532527)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 85769020735499) (lf 101165808025632) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 581639) (lf 126450682773515) (lf 8781541999571487998020) (lf 581639)) (node (lf 30239724199971) (lf 1116991671688314932) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 1130491476795719692) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 7305793433487435923464) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1026937272601968724) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 105560230330426) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 1130512368456482842) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 14563860617) (lf 810733699665920028) (lf 14563860617) (lf 14563860617)) (node (lf 1098979476296319140) (lf 1026926275271098432) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087631) (lf 1130534359763107882) (lf 6376087631) (lf 6376087631)) (node (lf 3342661) (lf 7453250300183650320406) (lf 3342661) (lf 3342661))) (node (node (lf 778271) (lf 864785693569187884) (lf 778271) (lf 778271)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 6272523563778688778248) (lf 135805189808295) (lf 135805189808295)) (node (lf 1008900883859898412) (lf 972867686445547556) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 548883) (lf 1026919677798285323) (lf 8191327237512327004198) (lf 548883)) (node (lf 12953329823) (lf 8855473077860397006892) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 9150621013826612281444) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1008911878976176192) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 864791191127326774) (lf 11879620745) (lf 11879620745)) (node (lf 13758980237) (lf 1130491477332590612) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 5903624713299868942348) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1080983766665396314) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 1117009263874179130) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 134700912672800) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 7969903243938975268876) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 8043645193033766928412) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 1008926169741606984) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304993) (lf 134704671424600) (lf 15101304993) (lf 15101304993)) (node (lf 100064886702087) (lf 7969714100451206758426) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 1597587) (lf 100064618414134) (lf 891813893100847152) (lf 1597587)) (node (lf 6644129827) (lf 8043645206227906461748) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276495052932) (lf 1103472077786349576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929871) (lf 720650714149552136) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046280383705464964) (lf 119852807815179) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 8486457137089800208438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079629) (lf 1130534358286712852) (lf 16175079629) (lf 16175079629)) (node (lf 1153058410180837560) (lf 7453160222693544607756) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 99516339626131) (lf 1035953265466703883) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 1117019159478976570) (lf 132504104607917) (lf 132504104607917)) (node (lf 51683154083866) (lf 1130534359360454692) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 9150566931048665137180) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 131948912394312) (lf 16711688377) (lf 16711688377)) (node (lf 57731139018789) (lf 138001863475268) (lf 57731139018789) (lf 57731139018789)) (node (lf 954848892238331932) (lf 8781559990880253329434) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 11074084997) (lf 105557411708935) (lf 972888582535184458) (lf 11074084997)) (node (lf 12148121765) (lf 9150566944242804670516) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 1103500665089097736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 1026932871938015243) (lf 1302667) (lf 1302667)) (node (lf 26391299260428) (lf 1035927976967716918) (lf 26391299260428) (lf 26391299260428)) (node (lf 14698569875) (lf 134700241584150) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 7453205258689818394636) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671546515) (lf 1117019160754192486) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 8412670166292385923136) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 972858890352525332) (lf 3211569) (lf 3211569))) (node (node (lf 990878240020267148) (lf 819749695013699628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417493144888000542) (lf 9150566961834990714964) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 57731273252903) (lf 134704670769240) (lf 57731273252903) (lf 57731273252903)) (node (lf 810742500255236140) (lf 891800694129475616) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1630343) (lf 7114014731) (lf 972885278631592004) (lf 1630343)) (node (lf 10847144912193109417990) (lf 918834384642457654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385788735498) (lf 1130496974353940492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 882780300735184904) (lf 2056437) (lf 2056437))) (node (node (lf 1187981) (lf 1080980466318344203) (lf 1187981) (lf 1187981)) (node (lf 7449485359) (lf 119852807815226) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 137999044902938) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 7305703363693911605260) (lf 3260681) (lf 3260681))) (node (node (lf 14563942549) (lf 819740897981153308) (lf 14563942549) (lf 14563942549)) (node (lf 1098979476296204436) (lf 8855473088855513284672) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123160269373598) (lf 1103490772168654896) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 1035922479140896812) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 8855464095949909688410) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 7305541231908302716936) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1035922481624170540) (lf 8781415882289246978086) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1138821) (lf 98963160465419) (lf 7969786166841337839658) (lf 1138821)) (node (lf 12953329821) (lf 9150666019036560490540) (lf 12953329821) (lf 12953329821)) (node (lf 97926090784102505085681668) (lf 1117019159479009382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 60480320782378) (lf 7969669054559328321544) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 24740957888517) (lf 1035933474257109003) (lf 24740957888517) (lf 24740957888517)) (node (lf 101166882275492) (lf 981884780365283382) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906480325) (lf 1130496974890811412) (lf 15906480325) (lf 15906480325)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1026943867054456843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 119853881704506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691900407449987481672) (lf 1130496975964553252) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162391) (lf 972854492306014220) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 954848888547246108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 1026943867054456904) (lf 12953526455) (lf 12953526455)) (node (lf 9445746397716005191840) (lf 16845832296) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 774704900767711243) (lf 828755800259641370) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 882802290967740464) (lf 872488965)) (node (lf 15235063971) (lf 918833285130944564) (lf 15235063971) (lf 15235063971)) (node (lf 4899528771) (lf 1103475376321282056) (lf 4899528771) (lf 4899528771)) (node (lf 7584211023) (lf 7231862342004387381256) (lf 7584211023) (lf 7584211023))) (node (node (lf 385041) (lf 123154631229512) (lf 385041) (lf 385041)) (node (lf 783720904639398026) (lf 8412697182392592056374) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15034056848) (lf 1130494776001740822) (lf 15034056848) (lf 15034056848)) (node (lf 2056413) (lf 6272586616372495335436) (lf 2056413) (lf 2056413))) (node (node (lf 14295474325) (lf 1080989263955099748) (lf 14295474325) (lf 14295474325)) (node (lf 16174686353) (lf 918839882200711232) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350171) (lf 138001058676774) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227941) (lf 828753600833699860) (lf 3227941) (lf 3227941))) (node (node (lf 17594132414476) (lf 9150593952646429409308) (lf 17594132414476) (lf 17594132414476)) (node (lf 3959840795) (lf 8486457149184428113996) (lf 3959840795) (lf 3959840795)) (node (lf 57181383196708) (lf 1103500669249847366) (lf 57181383196708) (lf 57181383196708)) (node (lf 1008892084880637963) (lf 738678306798600224) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 13221601413) (lf 9328721978) (lf 118759604682840) (lf 13221601413)) (node (lf 15369412773) (lf 8855446060660679245876) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 134699302060040) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584202800) (lf 792708308187611144) (lf 7584202800) (lf 7584202800))) (node (node (lf 1433759) (lf 1080976069815566412) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 9150666024534118629430) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (node (lf 1157561459784024256) (lf 828753600296828940) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 819742003734659206) (lf 136348770959466) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1482805) (lf 9150539929242110165056) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 1103489672254357546) (lf 14832804045) (lf 14832804045)) (node (lf 3211583) (lf 828747003898052630) (lf 3211583) (lf 3211583))) (node (node (lf 2214846487) (lf 94562832302124) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 8486529211176512684116) (lf 106115288670369) (lf 106115288670369)) (node (lf 495453140528414790) (lf 1130534363252768862) (lf 495453140528414790) (lf 495453140528414790)) (node (lf 94567328596012) (lf 7969759141945038684196) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 9740205138888510980100) (lf 136347495383047) (lf 8781560015069509140550) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 1026920777309962294) (lf 12282355879) (lf 12282355879)) (node (lf 119860459298954) (lf 1103489670241091596) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056439) (lf 8191246156226359771144) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 1008926172358901850) (lf 1319057) (lf 1319057)) (node (lf 385063) (lf 7114129466) (lf 385063) (lf 385063)) (node (lf 6376071191) (lf 1130494776672829472) (lf 6376071191) (lf 6376071191)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149))) (node (node (lf 12416458889) (lf 8486322014807327686684) (lf 12416458889) (lf 12416458889)) (node (lf 3691307031) (lf 9150666030031676768320) (lf 3691307031) (lf 3691307031)) (node (lf 1843297) (lf 1130522265537675312) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 8191246163922941165590) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 918828889097732140) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 9150621008329054142554) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 5534689829625983565832) (lf 66527500755045) (lf 66527500755045)) (node (lf 1116987274648551468) (lf 909828290939273254) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 286725) (lf 864790088797028363) (lf 7305793449980110340134) (lf 286725)) (node (lf 10625612834976808796176) (lf 8265123224305089069100) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 8855464099248444571744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 7969660047360073564168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 106507) (lf 105562444988480) (lf 999917871512141912) (lf 106507)) (node (lf 11879637157) (lf 864791188845625398) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 1103503963892465676) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056403) (lf 8191327221019652587528) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1026940571136852058) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1008918473160097850) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1103489671583268896) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 8191237151226128269324) (lf 3162383) (lf 3162383))) (node (node (lf 972865490509791368) (lf 981870486714007580) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617327796375) (lf 981901273039798344) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510280736) (lf 1130534360165761072) (lf 6510280736) (lf 6510280736)) (node (lf 3318163) (lf 1071939182069088278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 1116991671687872523) (lf 101166479114282) (lf 1204359)) (node (lf 8265006124671624773776) (lf 9150404814656219037748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377247941) (lf 1103463281693196296) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 6125039683181291503624) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743109) (lf 1080969471201902599) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 1080963973643829302) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1103489670777962516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991320) (lf 7969660049559096819724) (lf 991320) (lf 991320))) (node (node (lf 46731190509573) (lf 123152416636939) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849709) (lf 123152416636986) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007636) (lf 1130512369127571492) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 6125012668180596998164) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 1080949679992668188) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 1035953265466703944) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 1103492972534120516) (lf 15504023779) (lf 15504023779)) (node (lf 819740903416971292) (lf 999900282681540634) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 2483134469) (lf 1026920779927552054) (lf 972885284000301124) (lf 2483134469)) (node (lf 1351717) (lf 98963160629300) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 138001058430984) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192058031) (lf 7231871349203642138632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 9329000520) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 8486511180285328752694) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 1103489670912180246) (lf 696403) (lf 696403)) (node (lf 2007261) (lf 7969687071156861091852) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 1117018061242564708) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 1035933474257174592) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675162) (lf 1130514568285077542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 972878684514615316) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 9150620974244193681436) (lf 86322065875085) (lf 86322065875085)) (node (lf 532539) (lf 9150611993433217990732) (lf 532539) (lf 532539)) (node (lf 1099004218327990436) (lf 1103512763877933126) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1035913685262712860) (lf 792721502327144480) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 73735) (lf 119856096297018) (lf 7453376426261984362564) (lf 73735)) (node (lf 125906229436549) (lf 8855473082258443518004) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829174317131) (lf 1130484879725854732) (lf 58829174317131) (lf 58829174317131)) (node (lf 17248952497) (lf 999900281473581064) (lf 17248952497) (lf 17248952497))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 1008911876090232890) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1103489671180615706) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 6494019602851450667020) (lf 3252619) (lf 3252619))) (node (node (lf 12416458903) (lf 8264916049926136627228) (lf 12416458903) (lf 12416458903)) (node (lf 3557064724) (lf 8412724209487914467392) (lf 3557064724) (lf 3557064724)) (node (lf 6510338139) (lf 1130525563669954602) (lf 6510338139) (lf 6510338139)) (node (lf 3195205) (lf 7305658333195195957270) (lf 3195205) (lf 3195205))) (node (node (lf 6375596059) (lf 1116987273641410604) (lf 6375596059) (lf 6375596059)) (node (lf 140750441873568) (lf 1080980466318524500) (lf 140750441873568) (lf 140750441873568)) (node (lf 135805726941383) (lf 5903588682303826657288) (lf 135805726941383) (lf 135805726941383)) (node (lf 954857688331354156) (lf 7969885242734605287460) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 286731) (lf 954862086377865268) (lf 891803992664358950) (lf 286731)) (node (lf 10625756967207516209168) (lf 1026915280154820652) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042021443) (lf 1117015860944126048) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282196226605860028488) (lf 5903633718300100444168) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1155211) (lf 981890277923356683) (lf 1155211) (lf 1155211)) (node (lf 11879637129) (lf 8265006136212335362102) (lf 11879637129) (lf 11879637129)) (node (lf 13758980293) (lf 1130534357749841932) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 1071931485487693832) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 119853881704459) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082866342) (lf 1008922871206674490) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 6510288969) (lf 1130514567882424352) (lf 6510288969) (lf 6510288969)) (node (lf 3293455) (lf 8191246158425383026700) (lf 3293455) (lf 3293455))) (node (node (lf 972878685320413320) (lf 1116978477548388380) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076626847213796245654) (lf 116555346772040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821471) (lf 138001998348358) (lf 17248821471) (lf 17248821471)) (node (lf 3252619) (lf 7231844337501482516506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 864791188308672523) (lf 8781541985277836836906) (lf 1335435)) (node (lf 2886000675) (lf 98963160514612) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 1130488177992351752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 112159514787912) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 8043735279319965663286) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1130525562193559572) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 5682272791614206427148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 1117015861950873696) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 1117018059967332410) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 1130525563267301412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 7969687075554907602964) (lf 3293467) (lf 3293467))) (node (node (lf 981870491076804746) (lf 8486457122796149047324) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16711622837) (lf 126450951569480) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 1103503967650562116) (lf 15504007331) (lf 15504007331)) (node (lf 85771235688476) (lf 7969885237237047148570) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 4630814725) (lf 100064887128118) (lf 999907981276201030) (lf 4630814725)) (node (lf 12148056227) (lf 8265096207105371308084) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 1130512367248523272) (lf 57729259987013) (lf 57729259987013)) (node (lf 16108085422) (lf 8781397851398063046664) (lf 16108085422) (lf 16108085422))) (node (node (lf 1187975) (lf 954875280517398604) (lf 1187975) (lf 1187975)) (node (lf 26391299309604) (lf 1026920777712959542) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916739) (lf 1130514567211335702) (lf 14295916739) (lf 14295916739)) (node (lf 901214) (lf 828750301761896460) (lf 901214) (lf 901214))) (node (node (lf 1237015) (lf 1080990363735162982) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 7822338327135587500096) (lf 3959840787) (lf 3959840787)) (node (lf 15101305051) (lf 134701315325990) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 7969885233938512265236) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 8264952087519248678956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532511) (lf 9150666036628746534988) (lf 532511) (lf 532511)) (node (lf 57731273482279) (lf 138002266128458) (lf 57731273482279) (lf 57731273482279)) (node (lf 1080949679992307723) (lf 7305793446681575456800) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1122439) (lf 126453166161978) (lf 7969903274725300846660) (lf 1122439)) (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1103472078054785036) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 7453367386077380771848) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 1035944469373550603) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1080969471201902650) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1130514567479771162) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 7969759128750899150860) (lf 3178761) (lf 3178761))) (node (node (lf 14564139159) (lf 8264952078723155656732) (lf 14564139159) (lf 14564139159)) (node (lf 1098979476296319124) (lf 8855464081656258527296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778331) (lf 134702523875376) (lf 778331) (lf 778331)) (node (lf 3162439) (lf 999900282413105174) (lf 3162439) (lf 3162439))) (node (node (lf 10805829787) (lf 9150449846254446313516) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 6493884492663606050824) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1026915279751708683) (lf 828755801064947750) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 548899) (lf 1026919680415924276) (lf 999890383721447462) (lf 548899)) (node (lf 15100813471) (lf 9150620983040286703660) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 1080989262411546724) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 7231799291609604079624) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 1026926274868150283) (lf 1155085) (lf 1155085)) (node (lf 12416491657) (lf 9150449851752004452406) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1103472078591655956) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 1117012563415990362) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 1008926169741606970) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 137999447556128) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 8191264172823892541452) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 8265006121918684200988) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 1026940568519524424) (lf 12416639157) (lf 12416639157)) (node (lf 17248821465) (lf 134705074077790) (lf 17248821465) (lf 17248821465)) (node (lf 112159246352395) (lf 828753601236353050) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1597603) (lf 100060390408203) (lf 909828291610361904) (lf 1597603)) (node (lf 11208532131) (lf 8265006135112823734324) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1130493675550572552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929839) (lf 8781370829800298774536) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046286980976582794) (lf 119856096297032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 954863183674900534) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174915729) (lf 1130488178931875862) (lf 16174915729) (lf 16174915729)) (node (lf 2056411) (lf 675616916899020812) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670547) (lf 1035953267949748324) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 131948912394298) (lf 132503030833297) (lf 132503030833297)) (node (lf 51683154018330) (lf 1130496976098770982) (lf 51683154018330) (lf 51683154018330)) (node (lf 3277089) (lf 7453205263087864905748) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 8412724189696705167388) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 136347495776328) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442500) (lf 1103512763743715396) (lf 57181383442500) (lf 57181383442500)) (node (lf 981870489734168604) (lf 8191327230915257237530) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 13221568645) (lf 105557411708939) (lf 111063023288394) (lf 13221568645)) (node (lf 11611185285) (lf 8412724202890844700724) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 1130522262853320712) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856913457) (lf 8191120055436793167880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433739) (lf 1035940071326973963) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 8855473083357955145782) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 137998776467478) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17248952545) (lf 7969714092754625363980) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159251) (lf 131948912394251) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 8486457142587358347328) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1130500274902138922) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 999880488116797460) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489035404) (lf 819749697295401004) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 8486511196778003169364) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 1130534362850115672) (lf 61029808365607) (lf 61029808365607)) (node (lf 819749699509993516) (lf 972865487422292000) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1122313) (lf 9329000506) (lf 999906876395864132) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 954863182198292534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1130500272888872972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 8781532959386884407304) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 1080980468130512980) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 123151745351738) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1130534358689366042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449))) (node (node (lf 12416360585) (lf 819740898920677404) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 9150620994035402981440) (lf 1499191) (lf 1499191)) (node (lf 123160269373598) (lf 1130512369932877872) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342663) (lf 7969876227838769135638) (lf 3342663) (lf 3342663))) (node (node (lf 14966579355) (lf 1116987273641525292) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 9150612001129799385178) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 7453115184498247565320) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 94565113888779) (lf 828759099599880230) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1204357) (lf 98965375500340) (lf 891813892698193962) (lf 1204357)) (node (lf 15100813469) (lf 819754093060210740) (lf 15100813469) (lf 15100813469)) (node (lf 97926681115943860034904068) (lf 9150666050922397696102) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 58830449360938) (lf 8191029983444245594120) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42334217805837) (lf 1035933476740448320) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768164659336) (lf 1008906378532159542) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758931085) (lf 1103478675661520916) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 828743704692031500) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1026943869671735392) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 1080983764853276730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930389) (lf 1130500274499485732) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211543) (lf 999876090070286348) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 1008892084880998428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 1035951066443415624) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 134706147819630) (lf 1859683) (lf 1859683)) (node (lf 774704907143184412) (lf 8781415875692177211418) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1409359877) (lf 954863185889493046) (lf 7969885249331675054128) (lf 1409359877)) (node (lf 11476983971) (lf 954862082686779444) (lf 11476983971) (lf 11476983971)) (node (lf 5302198343) (lf 1130496974085505032) (lf 5302198343) (lf 5302198343)) (node (lf 7449960551) (lf 738665112659066888) (lf 7449960551) (lf 7449960551))) (node (node (lf 647185) (lf 125353654517832) (lf 647185) (lf 647185)) (node (lf 95669055742090) (lf 8486484158687564480566) (lf 95669055742090) (lf 95669055742090)) (node (lf 16107798672) (lf 1130496975025029142) (lf 16107798672) (lf 16107798672)) (node (lf 2105589) (lf 828747003226963980) (lf 2105589) (lf 2105589))) (node (node (lf 12147925125) (lf 1080989262411497483) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 954868679756546112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 1103489671985922086) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 6494019607249497178132) (lf 3162407) (lf 3162407))) (node (node (lf 15944663597068) (lf 8486529180390187106332) (lf 15944663597068) (lf 15944663597068)) (node (lf 3959775259) (lf 9150539935839179931724) (lf 3959775259) (lf 3959775259)) (node (lf 125909316706469) (lf 1103503967784779846) (lf 125909316706469) (lf 125909316706469)) (node (lf 1008892087766876188) (lf 828753601639006240) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 11074183301) (lf 112159514787898) (lf 1071975470918910040) (lf 11074183301)) (node (lf 15369281669) (lf 9150593965840568942644) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 137997836943368) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584153648) (lf 882806691161735176) (lf 7584153648) (lf 7584153648))) (node (node (lf 783713206245867654) (lf 1080976068271767563) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 97318390243469) (lf 105557948629050) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547396) (lf 1130494776270176282) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162371) (lf 7305658327697637818380) (lf 3162371) (lf 3162371))) (node (node (lf 10805764245) (lf 1117024658043895920) (lf 10805764245) (lf 10805764245)) (node (lf 29140480991253) (lf 8265123235300205346880) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832803997) (lf 1130511270018580522) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 8191048005539336503318) (lf 3244351) (lf 3244351))) (node (node (lf 270367) (lf 981879282807029804) (lf 270367) (lf 270367)) (node (lf 141300197695665) (lf 9150611997831264501844) (lf 141300197695665) (lf 141300197695665)) (node (lf 495453140528414758) (lf 134706147213416) (lf 495453140528414758) (lf 495453140528414758)) (node (lf 864785690750451723) (lf 8781415881189735350308) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1188989884648439812) (lf 136348502523962) (lf 8191327255104513048646) (lf 1188989884648439812)) (node (lf 15503581351) (lf 1035927976698921014) (lf 15503581351) (lf 15503581351)) (node (lf 119860392116362) (lf 1103490769752735756) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023651) (lf 891787499989942280) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 1008926169741606923) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 131948912115770) (lf 7449468967) (lf 7449468967)) (node (lf 5973270551) (lf 1130496975696117792) (lf 5973270551) (lf 5973270551)) (node (lf 3244301) (lf 972878683977744396) (lf 3244301) (lf 3244301))) (node (node (lf 14563942537) (lf 9150404801462079504412) (lf 14563942537) (lf 14563942537)) (node (lf 101717107957927) (lf 954875276826345544) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690018337) (lf 1103503966308384816) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260747) (lf 891795196571336726) (lf 3260747) (lf 3260747))) (node (node (lf 35736342732817) (lf 9150503889449974857772) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 1080983764853407834) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 5903624711100845686792) (lf 57731273498697) (lf 57731273498697)) (node (lf 1116987274916986924) (lf 972878685722574886) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 548869) (lf 864790093830291508) (lf 882796793409601574) (lf 548869)) (node (lf 10625756950164884652048) (lf 9150566939844758159404) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 8191020976244990836744) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 221195) (lf 918839886428602432) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 7527136373262611120182) (lf 12416508069) (lf 12416508069)) (node (lf 5167988748) (lf 1130525561656688652) (lf 5167988748) (lf 5167988748)) (node (lf 2056371) (lf 972852293282758664) (lf 2056371) (lf 2056371))) (node (node (lf 3422773267) (lf 1035947770123173978) (lf 3422773267) (lf 3422773267)) (node (lf 11745452199) (lf 1026932871938015290) (lf 11745452199) (lf 11745452199)) (node (lf 6510288981) (lf 1130511269347491872) (lf 6510288981) (lf 6510288981)) (node (lf 3211535) (lf 882782499758440460) (lf 3211535) (lf 3211535))) (node (node (lf 972878685320429716) (lf 1008892084880883740) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 828762948696850582) (lf 1008922871206674504) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321437) (lf 134703329247300) (lf 15101321437) (lf 15101321437)) (node (lf 3228009) (lf 6125039693076896153626) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1335431) (lf 1116991672963498036) (lf 1071957877793341482) (lf 1335431)) (node (lf 1335331) (lf 864790088797077556) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1130484879457419272) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 6493974564656153624584) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 1080969471201902603) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438747504683) (lf 1116992771199664182) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 1130512368053829652) (lf 5302214727) (lf 5302214727)) (node (lf 8121024600) (lf 8191020978444014092300) (lf 8121024600) (lf 8121024600))) (node (node (lf 46732801187861) (lf 123154631311456) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 1080987063388209210) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 1130514568150859812) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 6272586620770541846548) (lf 3195163) (lf 3195163))) (node (node (lf 711654513434574986) (lf 1116978477548503068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526453) (lf 125351439925320) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 1130514570298343492) (lf 15369789635) (lf 15369789635)) (node (lf 85771235573788) (lf 101165405372442) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 4630618117) (lf 1035927978913873974) (lf 107764488405060) (lf 4630618117)) (node (lf 55528894341157) (lf 1080962874132201524) (lf 55528894341157) (lf 55528894341157)) (node (lf 15436669062) (lf 1103489669972656136) (lf 15436669062) (lf 15436669062)) (node (lf 16108085478) (lf 7305658325498614562824) (lf 16108085478) (lf 16108085478))) (node (node (lf 647215) (lf 131950724382792) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 1008906379203444790) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1130511268676403222) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 8191048000041778364428) (lf 1941725) (lf 1941725))) (node (node (lf 117110136348821) (lf 126450951569419) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 105560230395968) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029609626) (lf 1103500667102363686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 1116978477548781596) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362526767) (lf 8855473095452583051340) (lf 4362526767) (lf 4362526767)) (node (lf 9003074083391570215076) (lf 1130534361642156102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1035913683047514123) (lf 891813892027105312) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 188423) (lf 123154631229498) (lf 7969885260326791331908) (lf 188423)) (node (lf 8412526040113556504708) (lf 9150620987438333214772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 1130485979237498892) (lf 50032947060803) (lf 50032947060803)) (node (lf 1153054011731837104) (lf 101164197412872) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731785) (lf 1008922874092453972) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 1026926274868150330) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 828755799320117260) (lf 3260675) (lf 3260675))) (node (node (lf 14563942551) (lf 8486276978811053899804) (lf 14563942551) (lf 14563942551)) (node (lf 99517816152213) (lf 9150593972437638709312) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338127) (lf 134701583761450) (lf 6510338127) (lf 6510338127)) (node (lf 3227973) (lf 747680008495218710) (lf 3227973) (lf 3227973))) (node (node (lf 253975) (lf 864785691287486508) (lf 253975) (lf 253975)) (node (lf 140750441808032) (lf 1117009263874359380) (lf 140750441808032) (lf 140750441808032)) (node (lf 135805726941351) (lf 6051162634893771505672) (lf 135805726941351) (lf 135805726941351)) (node (lf 981879286095626284) (lf 891802893152731172) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 548875) (lf 981883684142137396) (lf 909818391173873702) (lf 548875)) (node (lf 10805829789) (lf 9150611975841031946284) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 9150666047623862812768) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1269899) (lf 981890281211904064) (lf 1269899) (lf 1269899)) (node (lf 12416508041) (lf 8412580088802280210486) (lf 12416508041) (lf 12416508041)) (node (lf 14832738507) (lf 1130485979774369812) (lf 14832738507) (lf 14832738507)) (node (lf 9224480056518695862450) (lf 5534689831825006821388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 119856096428122) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1026937269984591930) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 1103500666699710496) (lf 8120967257) (lf 8120967257)) (node (lf 3326223) (lf 891789699013197836) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 864776895194464284) (lf 1269787) (lf 1269787)) (node (lf 1107986675685179542) (lf 1080980466318344264) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101321377) (lf 134703731900490) (lf 15101321377) (lf 15101321377)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 864791193341919286) (lf 7969903260431649685546) (lf 1597579)) (node (lf 3422871587) (lf 1116991671687921716) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 1103469878763061256) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 7453205256490795139080) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 116553870278663) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 8265096208204882935862) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 134700107366420) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 6272568601973985820684) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147925139) (lf 1117015862219309152) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 126450951569466) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 134701181108260) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 8781343814799604269076) (lf 3178785) (lf 3178785))) (node (node (lf 981871590588432522) (lf 9150539909450900865052) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 1080990361923141704) (lf 16711622837) (lf 16711622837)) (node (lf 1035953273856082082) (lf 1130525565414785092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 918820090991050763) (lf 8191246166121964421146) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 9463472261) (lf 1080963975456096310) (lf 108864000032838) (lf 9463472261)) (node (lf 15369281699) (lf 9150539922645040398388) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1103492968507588616) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436235950) (lf 6494019600652427411464) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302673) (lf 981896878281670732) (lf 1302673) (lf 1302673)) (node (lf 26391299309580) (lf 8855464076158700388406) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295916691) (lf 1103500666028621846) (lf 14295916691) (lf 14295916691)) (node (lf 17249018097) (lf 7231844329804901122060) (lf 17249018097) (lf 17249018097))) (node (node (lf 3691175955) (lf 1117019160485757030) (lf 3691175955) (lf 3691175955)) (node (lf 12282405043) (lf 9150503900445091135552) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 137999850209318) (lf 14832853205) (lf 14832853205)) (node (lf 3309867) (lf 8191246162823429537812) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084564) (lf 9150395803058917769260) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3959873583) (lf 981901274113589332) (lf 3959873583) (lf 3959873583)) (node (lf 61029942616135) (lf 1130534361910591562) (lf 61029942616135) (lf 61029942616135)) (node (lf 1080949681804935196) (lf 882793494874718240) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 1237127) (lf 7114014727) (lf 909834883848290372) (lf 1237127)) (node (lf 10847144907794593103878) (lf 864791188308705334) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 1130493675819008012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6577340466) (lf 7969876220142187741192) (lf 6577340466) (lf 6577340466))) (node (node (lf 10805715085) (lf 1035944471856726100) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 1116998268757737530) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 1130525562596212762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 8191120057635816423436) (lf 3211529) (lf 3211529))) (node (node (lf 10805747849) (lf 8486313007608072929308) (lf 10805747849) (lf 10805747849)) (node (lf 9002839869819446395028) (lf 9150611986836148224064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087631) (lf 138001058758704) (lf 6376087631) (lf 6376087631)) (node (lf 3211591) (lf 101165136936982) (lf 3211591) (lf 3211591))) (node (node (lf 10805829783) (lf 954857684640268332) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8855446081551400173658) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 828739306377019400) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1026915282369413164) (lf 7305676356389798494246) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926877187244043) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1080958476085968940) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412128261) (lf 1117018059967381604) (lf 46734412128261) (lf 46734412128261)) (node (lf 60480320979018) (lf 7305586267904576503816) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 24740957921293) (lf 1026926277485690944) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416589961) (lf 918834384642572342) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871693) (lf 1130493676355878932) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007221) (lf 6124985642184786214924) (lf 2007221) (lf 2007221))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 1026940568519524410) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426865737) (lf 1130534359092019232) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 909804097522712588) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 864776897476165660) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639157) (lf 1035947767908483144) (lf 12416639157) (lf 12416639157)) (node (lf 15101272225) (lf 138003608961118) (lf 15101272225) (lf 15101272225)) (node (lf 116557292929035) (lf 8191102050933888303130) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 7158066364012550996100) (lf 100064886849590) (lf 972878686393663536) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 864790091615698996) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839556) (lf 1103473177297993736) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584211047) (lf 6272631650169745866760) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046286980775231620) (lf 123151745351687) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 9150539923744552026166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079569) (lf 1130491477466808342) (lf 16175079569) (lf 16175079569)) (node (lf 2105595) (lf 8781325796003048243212) (lf 2105595) (lf 2105595))) (node (node (lf 117110136283283) (lf 125351439925259) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 136347495776314) (lf 12953460881) (lf 12953460881)) (node (lf 50033282596890) (lf 1130500274633703462) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178789) (lf 7969714097152671875092) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 8486511165991677591580) (lf 15944730714125) (lf 15944730714125)) (node (lf 2039993) (lf 1117024657037197384) (lf 2039993) (lf 2039993)) (node (lf 57181383442468) (lf 1130534361507938372) (lf 57181383442468) (lf 57181383442468)) (node (lf 981870486713761803) (lf 8781650062872800903194) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 10000375941) (lf 105562444922938) (lf 1071967774337515594) (lf 10000375941)) (node (lf 15369347237) (lf 8486511179185817124916) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 1103503963624030216) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584202856) (lf 8781415865796572561416) (lf 7584202856) (lf 7584202856))) (node (node (lf 1302663) (lf 112157300195339) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 9150620988537844842550) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1130534358420930582) (lf 1744981) (lf 1744981)) (node (lf 17248952513) (lf 720652913172807692) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282224791) (lf 131950724382826) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 954868681233039424) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 134702523826218) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 5903651740395191353366) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 9150404810258172526636) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 1008922871877861460) (lf 4362477601) (lf 4362477601)) (node (lf 56631493189671) (lf 134705073422430) (lf 56631493189671) (lf 56631493189671)) (node (lf 94561892663303) (lf 828753601907441700) (lf 94561892663303) (lf 94561892663303)))) (node (node (node (lf 1188959098322862084) (lf 131948912001035) (lf 1071964470836527172) (lf 1188959098322862084)) (node (lf 12282290339) (lf 981884780365168694) (lf 12282290339) (lf 12282290339)) (node (lf 981896882577490058) (lf 134702523580428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 1117009264881107028) (lf 1187977) (lf 1187977)) (node (lf 385067) (lf 125351037042746) (lf 385067) (lf 385067)) (node (lf 9003002018649834291348) (lf 1103472079396962336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 14563844233) (lf 8043600157037493141532) (lf 14563844233) (lf 14563844233)) (node (lf 3691405351) (lf 1080969471202246720) (lf 3691405351) (lf 3691405351)) (node (lf 15034212510) (lf 1130514568956166192) (lf 15034212510) (lf 15034212510)) (node (lf 3162443) (lf 882787997316579350) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 7822338316140471222316) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1035947768177016922) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 8190984947447971807240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 94567328989228) (lf 882806693175001126) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 1335429) (lf 1080962874132037643) (lf 909828291207708714) (lf 1335429)) (node (lf 106113677893777) (lf 8043600170231632674868) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 1117024657037197418) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 675614717875765256) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 105560230330375) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 1026920777310076982) (lf 101166211170440) (lf 101166211170440)) (node (lf 14832738445) (lf 1130500273425743892) (lf 14832738445) (lf 14832738445)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 1035951068658057312) (lf 29139004465171) (lf 29139004465171)) (node (lf 91882494649641645491191824) (lf 1117012562409111610) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101272277) (lf 138001058660388) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 8781650055176219508748) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 1026906483658915868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 123152416637000) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 138004682702958) (lf 6913040483) (lf 6913040483)) (node (lf 810733698323546123) (lf 828759098794573850) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 891809490222497840) (lf 2483101701)) (node (lf 12013887651) (lf 1008905279020531764) (lf 12013887651) (lf 12013887651)) (node (lf 6912811079) (lf 1103478674856214536) (lf 6912811079) (lf 6912811079)) (node (lf 61030076833871) (lf 6272640657369000624136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253963) (lf 126452897726536) (lf 253963) (lf 253963)) (node (lf 94569476931722) (lf 981884781439172662) (lf 94569476931722) (lf 94569476931722)) (node (lf 131956429389968) (lf 1130500273559961622) (lf 131956429389968) (lf 131956429389968)) (node (lf 2105581) (lf 7231817308207136849932) (lf 2105581) (lf 2105581))) (node (node (lf 14295408773) (lf 1080989264223535204) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 981890277923422272) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 1130511269750145062) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 828759098391920660) (lf 3211559) (lf 3211559))) (node (node (lf 17594132365324) (lf 8855464061865049227292) (lf 17594132365324) (lf 17594132365324)) (node (lf 32438948806682) (lf 9150566957436944203852) (lf 32438948806682) (lf 32438948806682)) (node (lf 130307497435301) (lf 1130525565549002822) (lf 130307497435301) (lf 130307497435301)) (node (lf 1026906486007955484) (lf 7305658338692754096160) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 13221666949) (lf 116557561364538) (lf 122058139566174) (lf 13221666949)) (node (lf 99517413499013) (lf 8486529193584326639668) (lf 99517413499013) (lf 99517413499013)) (node (lf 468422744657674248) (lf 1103512759717183496) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 17248952559) (lf 891813890416492552) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187857) (lf 1080976070084001868) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 918839882200645690) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547348) (lf 1130496975293464602) (lf 48384216547348) (lf 48384216547348)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 1117024657037197323) (lf 10134659209) (lf 10134659209)) (node (lf 3557179428) (lf 981890278997311552) (lf 3557179428) (lf 3557179428)) (node (lf 14832738461) (lf 1103490771766001706) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 7305631311597431685142) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 1008900880973905964) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 1035944469642133588) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526599) (lf 138004682096744) (lf 131407143526599) (lf 131407143526599)) (node (lf 864785695783780396) (lf 7969786163542802956324) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1188989885118226438) (lf 136347495383051) (lf 972886378143219782) (lf 1188989885118226438)) (node (lf 15503646887) (lf 100062672142390) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8781541966586139164680) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 909359) (lf 136347495497786) (lf 909359) (lf 909359)) (node (lf 6375923735) (lf 1130500274231050272) (lf 6375923735) (lf 6375923735)) (node (lf 3260685) (lf 101164465848332) (lf 3260685) (lf 3260685))) (node (node (lf 14564139169) (lf 864776894657544220) (lf 14564139169) (lf 14564139169)) (node (lf 101717107957911) (lf 1008918473160097864) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510329944) (lf 1130525564072607792) (lf 6510329944) (lf 6510329944)) (node (lf 3293515) (lf 8191327228716233981974) (lf 3293515) (lf 3293515))) (node (node (lf 53328528777233) (lf 8043735273822407524396) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 1117012562409242714) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 828743704423596040) (lf 66528037642343) (lf 66528037642343)) (node (lf 819754097556504628) (lf 999900283486847014) (lf 819754097556504628) (lf 819754097556504628)))))))
set_option maxRecDepth 524288 in
private def p37413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3441758301061211f466d8cdd19c233d467682cb00d209b404584ab18d21d14059878508fe1dfc23883ef093a339a0d5c2c3054e06ac1e883c5159a338c9078287052230b466e8cf319c201940749115058e1d146348785011a016437a80f3016612746738d3188b6010403d4acd99b6338c33986830d72170c6988a93159a091c9054d3187360e5451b824716d52b1e1d08ce283570f440d54abf848e18146984ab5854a0f6c8a791cb18ea0b2468e41aba2221a1c33d83c5156a06ac1438391242d06ae888808f0d6a1a1c33d86b707162a4c1f281ed043606aa55ad111011e1aec33986b50d0e19ec35b868524260e2c55f8a9307ca07ec0f681af035604341108ac70aca14cc2c084c70a0a13c455a5213a222484c90bc3b1152548560f6914ea42719cc34386830cf61ae41c8839b074609fc5bc85c316e22dac908c5fb0d45483e14b829519c20b1466d511183e64442906c08f0d6a04340e281aca4170e6c1d38a22a2c703bc8b15209893a02ca389c7130f221bba903ccdf0c2633b2855d0ab185948160b182a0a4071a0c33d92018be619428ffc2ed05de34d28fec30f054147ee0338c3d1ad2358422a807ea3b312b425491d8a3f303b44b75103819e034c88151f7a3ee47e463281b318d147e60dc81b5192147de6498cd9036e31aa8fac0eb18d547ce1a1835ea3cb054408281011921472e8f291cb18e547c68e991ef807601da8f6c6b51ac643346b051eb80d2445413985d91ac147a63c68740a3cf03a40728c22a3cb0b2c1638d1aa3c71ccc8f0c78d0de1477e0d98204a3bb01a48e451db8d6a12ac25791d99a8a43346a151d78d6a13fc2bc8d4aa3ab13fc6b251d38d6a024c866847b092631fa8e8c0eb01d230c28e7cb710c6e45da8e6c74b22fa0c728e5c2c518dd472601e8076a38f35142ec8db8a38b1e4437d510ba2160c728e1cd430b9e353a8e0c5d90ba2370a8dfc6b519ba33b42ec90cd19d546f635a80eb214a33ea8ddc0f32373016405751b7a35a25ba8dac7910e9545ce8b98740a36701a48cd51b183b206d406480a1137b1c143c786f892df023402780ae92cf259c4b78247137946be3188b2ea35b1aec0b1815f039d46ae35d804f00a2074a375c4ab095e36e236fc73d0e8a1b7c37586ed0ee645a2372c6e523531c2406451a781921c1438486df0dca1bb43b89169a2d201ea8d2c0c908821c248d1c78d0ee146863a287850ee5467e034806b1a85467611382c0a33708b41375125811a1ad48925199820a45be8b78742a32f453c67f51958af235fa8c9c6b5095612bc8c8cd77219a35d28c7d0a519fd44460479110a31b03ec06e518ba19a36fa8c4c71f02a1461e67590cd19d9461603b800302a145b68b680c8a307184c6c85181813e0c6c8bfc6fb22fb1e443a9517b812603728bad175019145c68b880c8a2f31e3438f517796ee18f45b951758e3e45ce3c68708a2e31c2c8b7d0c502a145b6386831f22d71bac3ac5169800e11028b3c61319994596043808919bd45868b08d1ea2c702340e39102a2c30b146ac515f8f1e1c6a64bc08d036206cc0578057192d4576033803f01ce456e03b91598192441e88386ec8e571e2c3955157847a0b028aac22b011212742498db71b9e01341f78016a2a7432418d51198d6a44348809118a2a307840a8514f838644f28a6c077007a32ca8a5c78f0e7945263c88726a28f0ba48a2c2370581450e35a85788edb1e3c3b651418e5e081a89fc2050192441c397513d8d6a44ee04781aaa20b44140da808d191944e636f86ed00ed44de13691358e421e2c3a1513382a201dc898c71b0f1e1bb2897c731225b1e4438951299b9e4334894512b88fe11ba894c4ff1b8d449e1d0838ca24b124c23d51238e4608b413691218dd61d1288fc5a10c2d44763a2911b81921bac38651118d6a444288cd0a51bb5445e0479110a22b08b413651138af2376a888c113035d443e24e85c0a21b0c6c885c0c922131d44883c78f0e0944160d881b3036a32cc646910380ae02ba880c6b5095a12a487fcdc7219a373a87ec25b219543ee35a90f9811e06ba87bc6830cf617ba87ac6510ccd43b634b90eca1e7143c35250f1898a137a877c43f0a0143b61a7836ca1d71a6c34886d3073e1aba874c6910d9e1ab2355c6910d9e1aaa873c691074a1ac2872c239006d438e0fd813b039d43862a886c8a1bf1a441d986aea1bb1a4435550db8d0619d485050d9860e0aea86bc6930b821b1c27750d58a12434e26284dca1a30074019842ea19f0fec23b50cd81260fec23e50cb8d2e0e9c1b546b38da21aca864c73d218f1e3c3a850c58f161c8211cc23904761a3a861c073088543060f88572a17f1b4c35950bd8d321ac21b3c03307ee0fe40a583670d1d42ee2b28582a173149c85290aaa16f033406b8224a16b1a4435950b38b1e130223bc09308ed42c62cc85930d9142be2c685870d9142b626080cf0ae942ae628852d18b142a634b825b0b91428e04983f52145429e03983f3088942960f8858f0ae9428e2468476a143157c364509f88d214c284ec30905790ae611e82b8a13711a430d50998aae1b2284bc68d0cfe07cc1c550958bd2423a849c1190351424626684cf006d18ce31986350191423e11e8307050542362b184c90a61422e28785111681422628785111539421e5b3850d1695) (ReplayFast.packedGroup 6 0x1d048cec0db01a64454136919d197909a6888916f05f607b465b80e724b21a1c33d82690722019435b83e7197e0f5c4169106a2df07b403a916f24de49c607391d119fd49be92c81d724db0bec932526b81b6034c88a826d233a33f2932c065230a1e143a2826d00220014899516fa4b207d40eb80db01a6019417d916f24ca46143c28745222a09b48ce8d64a30b019437a8723230945be17d925903da075c06d806501ce0384635920d2486324c67e810122de4452932c2fb24b2075c06d806524ca1e2c385874304da09cc00685cb01921944934c4b12201499692c926524ba49a28b9d17304e549a60f680db0d96499e50b8d16a4cb1cd4390925922221a1c33d8269072207b406d86b524c61b2c54592510672193468b52638d6a49861e28a76a4bf34348668d0aa4bb1cd439081d701a6019435a815101fe158c0d681b1040d49460eb80d300ca1ad40a8820501fe494292cc37b03da444403286b7196e039c17d925907ce493c1eb910707a22152883d11103da32dc1eb81f519a2494c0eb80db01921c143c787510642194c883525b942e335a92cd11124b2319c01d81f519a2494c17d81ed196e039c0eb806501b6495c8ad5139a2721c1292cd11103ea334492982fb03da32dc07381d700ca036c92b80c90e0a1e3c376920d2392323a92bc089010a32f492ad24318cd494e35a84a9095a33348668ccaa4a306c40d6524f86f632fa926c10503c202241de837b033248bc8bc8728a4971c34158874f8f0a1d3a924cd1d1aaa02448a25247a48e33d216ac23705a9491e1de8d6aa48b11f46bb47678f1a1d9a3bac7610ee9490e04682d705791cb63c2872c937b26f406452418e0e032290ac0e701c233ec90a8c70a47f040c0808cdd222232ea8f2c6b523ca054404780ff035948f61de8d54a477024490e42d581220b5415f5239a3c6081291bc3d115a948d61de8198a4670194070809f00f248c68f086fca45f04140a8522d877a0ac2915c4c90ac614ca914c0890561489e87d810d03a9489618082c0a447019407381db040a05448bc8732a4431e14380521f811a03c416e91b8a43b08f418382c0a41f1d3c00b91578f0a1ba2883d11103ea193466890c78d96335a5b8c0c9220e01e255ac01d009e07540d64a178cc219324eac70d019119261a18360835706ac3248a1722221adc4ea8b71156a1a1c33d86b907220e2c13d9157050e0e6c17189ea93ab2ad4343867b0d720f544f58b6b07220e2c13d915713a9285e50b921d16d70f545b5920e8e931d24863831aa43b1adc3248a1716e32b345634a17942e1a1c33d8abf84f628424f5c9e3078a27aa50bc64903562afc50b8cdc957f2ad435b9157157e2dc44f183c513d6482e1cd83e296e31ae45b84abf8d722afc5b8c2e3050e338a563cb6b15d52afe90e89e2942f192435b8269159a285a55ac6b90122023417287f6942f285c57583c9158e29fa50bc6870cf62dac508c3a107112836034911504da467466f49d5850e0b8a324c1ab156a0f1455a8b7113aa0cb45b5832306621a1c33d864904fe0e2455f8cf28c9319248e78cf493ab2dc455a86730d0e1a0c33d86b9078a0f444f589d506720e6c50b8389050a09fc67985c3142217e45064b71956a1a1c33d911124160a2c1c8921f16d70f441e28a92957f1a0c33982910d72170c910828b0cf627ac5b5833106462ddc2fc8abf16e1488619683b30672285c50686051431482e8888ab50d0e19ec1c5920b243f0cb490ec3d113a9482e343867b07162ad490583d11525482e1e28ab58d0e19ec4f18331065a2cd45758ab52222482c1c5920ea4171a1c33d828b0722483a55fc64d0bdd2ad633986830d720f2453f8ce305220e8c67985c3166e181459541ab956a06ac33986870d061ae455f8ce30522336c2e18b2b048e28b4865839524352afe343867b22222afc1c58a7f24160f24575520b90e221d435b83e5064e0cdc87ac1ed01b92afe88886730d0e1a0c33d86b905160a441c885c314fe2cac1e48aeb07660e9c19c8b37145a2afc59a4ab5835619cc34386830cf61ae49059111243a43d455a8aeb079229fc1c88395050e28b468e85c3048e2caa55ac2c3144635548888cbf243a1adc1cd83e714fe07b455a837b050e34da87ad21d21ea0ec457550f5a2221a1c33d86b70d720c5459a83c914fe0e4413f827b21e9487688886870cf61adc1f1838b24372bac907c3c914fd482e6718ce1035621d416186b50d6e483c06880db2416336c16282cb19be31a415f8309003e33d405980af0d9633bc2ba84b3166a0c54575921984420f9a905c1ab19c2483c43a82c3050e0a5461680e92416337467082f110e621bc66f830d045a485e15b874d0e961e343c887410ea644548cd83c90b96484e19086530c8d483e17881ab10e621d443782c3057a337c162920f19b630b414380e919ba33cc11682b70e9a1d2c3c687910e821d4c88a919b0792172c2e8832119ea194c3244a23811e288a905c237057d2b361d883e294470afc15e803101b643ea0d5c6870cf606ac1df834b06920d0c5669111078a484c511828724160e445494a23a222023c33986b50d0e19ec35b838b1526288c1f2836d03da04340d752138d0e19ec909920b21960e2c51152138ce61a1c51b8a93072a0daa566c2c30d6a337c04882bf057a007c01a8237047a)) (q (ReplayFast.packedGroup 6 0x7c4513c6cb1a950da603291ee829f075c1b4814f01ce49b20a7c36903f6053406181f9029e039c0eb80db00ca3374082922f242a488c38f8c71036206cc3c68c990eba440c9248d3505ee0f3e1de83d286d307ec0a680c303f2053c07381d701b601941bd8cdd010e0de469d921518e20f3c0d881b31932440c16192491a6a0bdc1de8369243e34640bc803f04563524158874d0e961e343c886f10e6201e4286820a86d3030c66e8d35077a326469d86b70d720f9c171836906c2289a924c2c300ca490c16c8d371a320bc401f831b00ee48fe8f08754879f485463880c319ba053c07381d701b6034c10291ff0e6a0f3c1de878b1a6a1d5c15e924305860c6c69b521581863374043814f01ce075c06d80d3036a08148ff8735077a1e2c69a86ff057a0b0c01d809ea3ff041404382690331476e24e80b0a18f0fcc221471b80ca01fa134c6b50e4e1e4439882070af615c20a7c3c901ce053406181d700ca053c1348cdd010e48bc38d87210f1e1e2c376870b218e03248ed8d1923df00fc03b51db81ce033c069806500ee00e401d8c71243e02bc69b82d923fd45d601d9214a18f036c35a86870d0619ec8ed8d530ca20e449318b6b08d6351486685f284d3039c06181d7249209a4670917519b60b548638cdea2eb039c06181d701b601941149265230a0bf43c28cf50e8a48fa134c1d7249209a40738065245e1c6c3c786ed22ea47bc63a524981ce0bbc932517580ca075c91787210f161d0c38d878f0dda039c06d917524ca01dc17e8005007e462491fc2710b96194290ac1b5013d46266b582d51a6545d60eb80e7218f0bd493242a98ca236120a7c14f0d7607ec06181d104d301940eb8269245e1c6c3c786ed0e421e2c3a180e703ae036c032926500ee0bbc17a82fd000a00fc92482712486172c3288d6a84d3039c06181d701b6499417782f519c2490c66f414f8d7607ec06181d10362039c0a681d700ca33740438105245e1c8438f878b0f1a1c2c39481990336053c8928d44829f021c0eb86870cf60e445b583c308d60322061c1d701b6034c35a86870cf644440fa81ed04d2431c061814f072248546a58cfb24ea49f469a8a2305820b0c0188035035a11f40d88d4501160aa41eb92631a6e4974921878b18e21bfc04f42a9a4ea485410292230e6a48fc3c58c990dfe483404f8c70829f07b406d80d30d6a1adc35c923b029e45d415484a9096212b488091ed0ca219342f48dc31a1636e4330847b23a6449424683e705ca35d46d183d7058e116c4f35175811202140458c730dbb44946b142a9a476030c86381ed03ae01941548cfd01ce45d406487090dba1e340019188a2eb48ec06d82ff05e235ac899ca171aa91b760f6923b19fa039c89c42a98dba030c86381d700ca0aa4001815105ee45d2154c6dd0186431c0eb80d300ca1ad415481ad01fe44ca36ec1ed00ea039c8e880e10dba33fa154c1ed00ea0aa493882f703ae499e032915a8553075c03282a90dba49ea89cc06522714946635920d19251b760c781ab03da036c0738c6b224a499c68642a98362063c0d581d700ca038436e82a922b51b7607081d700ca027c37d87910e0e0bdc064414fa476030c86381ed03ea075c0328d111aca039c04482f7029e032438287090f1e1e34397871f24a20f5c6cb828b1afd053e91d81f51aca022406d80d30d6a4a146e590cd08fa36fc01983f5095e06b46d78ddb0362010422791250c9a321c3309233058e35fa061d0c704d207b40fa81d701a6019435a80c31a96344491d80e71aca365c04482f7050e34b401f822b22ba01dc376878f0dba4a146e5847d07d6053c00b528581b6129c2558dbf1bb64a0e2f48650a503376c93fc6131b95030e13481ed03ae036c06980650d6a030c90a8cfb23b249d493e8d3514460b041618031006a06b423e81b11a8a022c93f87910df6027c63892431a6e0f5c178910ca4ff1c1c39880c9078e081293ec26924ea476490a81d700ca022493dc2f722b549d601d803d18e2483464c525780ca34c28ecc6b523b1030e06d80d30d6a48ec92b80c3095212c4256910123da194432685e91b72370c23d847d23a6123433080330076368c6ba81ad08b60b1c0d89232a4af49d492b527785fe35aa933c61324cd495e92b87710f1a1c240f681d700ca49f4143927719f2022417b927aa4fb495c3b8878d0e1248ec0f681d71ab2022403282f71a0649ee07380c8a4f30f5c190525786ea431c06d80d701a6019435a925724ea49e411a8287050636442e590cd08fa366c6c683eb08aa110293cc6b51a4e433427f8d24a4ef48ec6ac82871a3549d68639257247649d427f91eca4eb022492b90c703da075c35a82f722ba343486684ff1a15495e91d90c7031e06ac0f681d70116495c3098cfd05fe35641439273a2ba346a92bc375218e495c92c84ff24de17a469282871b1949be69982871b3d496606d80d70506194411a8d32a4af022c91d90c703da075c06d92590ca2022c91d84ff0bd2342c92b8d60a4b3345c6b5925785ee45728b7c44f0881431e88881f519a2494c1348cbb247632f417b81ed196e039c0eb806501120324384878d0ee21c143c786ed218e036c03286510bd2172c6658cd508aa45a2134c1ed03ea44440eb80db00ca49648b78cb719a2039c17d925304d2495c06487090f1a) (q (ReplayFast.packedGroup 6 0x476404380e701921c143c78751249249e469b524981b6285c222517581b611140a781ef0422034c03291751a22039c9448d7f07ae49c4113822d058235928bac73701b6111432885cb029e07bc06181d701a6019435a917519b2039c8c391f1058200d4113847d0eba022c67651f1a2ca337c8f7c22d0eb9461e35a84a9095a461a8bac73701b6111432885cb0c9a053c0f781d700ca1ad40439175231646743ae84a9095a497a8cec0e90cc233fa8c5c0db01a6089c116925ca2eb021c39b80db088a19442e5864d03ae034c03286b50d0619ec07385f3087243348ba8227000a08b416091ed0952456a8bac6530eba09bc254873d0f1e19843a892791aed442606483d722120c8239bc2fb01b6111432680d305ee0bc469a8d3706620af2222c4450c670bfc17d8d52888b18cc0a781ef0422030c0eb80db01a601942228d5319ea345c6ed9101010e0324382878f0dda1cdc8ba8d6b05820af41138237058634cc01f875d00f609242fe8ddea2eb030c67a808703ae019488080c90e0e1e443a58727019e034c35a83bd045a0ac4161910503320674001852d1b9e11ec23f91b1223b449464644458c66084406186b50d96352c67784451aca0ef488e84ab095e45be8c58dcaa23b11146b2822d018633bc04381d701a6019435a80c90e0e1c243c8878d0e961dc415b86131b96433423e8dbf07d60fd42ec9119a2de36ba222c0c319de021c0eb80db01ae034c03286b5058200d4113847d1b9612ac3ae85cb0bb211146df4d498a5a35da1bbc3770cdd0f4e35a83d2941b184c58d4633829e07bc10880c301b61ad407380e901c233646888d1719fe31ac921912519fa0f4e68683bd0c2614b458d414f8422053c06181d701b6034c0328cb519763344043863324a60f4c65e82c1006a283466b82fd1a921d7407480e124aa32fa6a4c0d70b9617642248cca941b053c0618cb50422334406980db07a632f465d82bd24a618cc04381d700ca194432685cb0c7e1d741778331197d1d7688e826e87a7053c1088cd124a632ec31980c3196a021c0eb80db00ca0bd41e98cd70ca219342e5826f0e8a1e1438680c90c7f03a43308cbe87a7053c10886cb19a108460a781f7197607c465b86870cf60e4406d821107ae2dac64c8cbf24b618cc0618cb5010e0bec07381d700ca0f4c3a287850e1a1bd4064846b095e47c466643d385f609bc2e88cd48423053c0fb8cbb0c66030c65a808705f607c465b80e70d0e19ec1c881d701b6019435a821104de172c31f8651197e335c2ec8ccb219a333425580c90e0a1c1c3c787910df21d2c1e98cbd077a184c15b463f8c66030c65a8087196e039c0eb80650d6e0c3c1f38ac724e2335c31f927a8c67036c0698227045a0b0465e421180ca053c0fb80c3196a32ec0f88cb701ce084404382fb0d0e19ec1c881d701b61adc3a2873d0f0a1e3c38687510eba493c1f38321158e194c319864d19ad1d760fb814f03e232dc07380c3196a021c65d82fb03ae01943a287850e1a03243a0878d0e9a1c0406d83d3197a08b41de82b70c82496a1e9c0c303ee32d404381f1196e039c06d80d3057a490c161917518cd084604382fb03ae036c06986b5233a1d1439e87410f0a1e3c3c6870d0ea21d7406483d3077a32f416082bd006a0b0c23e831b199a32fc255925a829f1a1c33d814d029e08446a4837b0722283488c924906f6053406181f923de0dec936c6b50ad215b454582171571498e1bd926ca4431ad425584af24bd47be06181f91b2e35fc1ed8a8b244229ba88cc14f042235241bd814d0d0e19ec1c88a0d05f6019407490c9223249248f78ddaa4930dec9248a0ca3df021c17d86b523de35941de8a7724c629fa8f7c1d701b6034c35a82c1057a00d4161847d221a12ac6e5511980ca0bec1bd80e92192283404380c303ae036c06991ef250e1b2c88c924725170b0c15e50c981b6194432685cb0ca643241394a0d85f6030c06d80d32372283439e878f0ea21b2c67a864d0ca64a2467080e906414a2606d8a16a50f1ad493ec56d14ed49ee17e806501d2032438287090f1e1e343a88741064209bc329862f0b96473a938c2ef01b6194432685cb0ca609bc864d0c9064149761608cfca3df01940eb91ee9a9308440a7814d01861a1c33d839116d635248dc924924b9498e0eb80db0d6a498c13987450f0a1c34064846b0c82372c6ed90cd2405498e06d9262a4bb0dec17d81d701b6019492e87850e8a09cc931c5cb0c7a19446ed525d80ca1c8c9175221810e0bec06d80d300ca0ef40c98d6505820af492182270586321c13680e10076027c9108744a4930dec17d81d700ca07c48f7d1ef245d485616182b0a3df1c843c5874324d546e667781f119b135261bd856d24c508460a7814d01861ad4343867b19ba33ec0f883911a96084464c852d1a8a433427f8d4299330f249314211829e33ec0f88d4b23b2036c0a686870cf60e440618cdd010e075c06980650d6a32646a9864d0ca6084469a82c1057a00d4161847d1a8a14b454583331a6e03a4178916c95171ad454583d115c508460a78cfb03e2352c0618cdd0d6a0ef4108856d15c5084606d814f19f60bdc64c8d530c9a194c0f88d4b23b208446a48d3707b634ea6a4c0c319ba021c0eb80cf01a60194074916d05860b1c1628c712372346264cc14f19f6) (ReplayFast.packedGroup 6 0x53c91d80c324ab06ac9038cf4a4a7075c92981b123b649540da83d31a2d49566408c8d0a5a11ce3098472a3b7033c06991daa4a70ef40ce92498a5a49163658dcea4431a0c21c8cc70d0a101401080c3029e48ec8b2898103ae01943a9911901921c243c6871f0e0a1e3c39780cf01a635ac3758cfd234e127405881b1241345d411951fb877619ba8bac0c3029e48ec66f81d700ca45d28d3c14f247633f40618cdf03ae019463981b50d9635948bac1f7197a48bc8ff91298782081288cc2f724ed331e4c087530186053c91d916503ae034c03286b508f61234892847f198e35ac6ae82ff22320322663c9810ea6030c0a7923b22ca075c03282f70192331c88c86cb1b6d4466382878f0dda019466a4cc78186053c91d91651302075c03282f701921c143c786ed198e07c466a8dae998f030c0a7923b22ca26040eb806505ee0324382878f0dda331c66a8d06998f0bdc4c080c3029e48ec8b28065198e07dc6778daf2252321a663c2f71302030c0a7923b22ca01940fc9119198e319c65a9129808246c288cc0c3029e48ec8b2898103ae019417b80c90e0a1e3c376807f13a244066738cd580822dde227807893a30ef48ff81b5051631e24c0c7530872053c91d80c303ae12bc256831f19ea35ac6ed912503e207dc64683bd1a2e335c0da91fe8ea74a2403f423188fa358a03fc14f247601fc6aa80c319c2036c35d83bd0462464c6c292831b0635d422a84ad094e35fc6bb81f1224a33fc0e88c75036a2602118c14f247601fc6aa82f7018633841de916503ae036c03286b501921c1c3c8874b046235d48668d7725063614154c6131636065e15b852f032d004e17b83bd002600540cf846d056d08c6061814f2476459403f8d5505ee075c03280c90e121e343b880d30d6a360c22a823108820fac1f892448463036c2e585cf055101fe061814f247645940eb80db00fe08c4328864d0b9617a432982f113a207bc0f8875316ee34546ec84ff19a9345622a86f096ef030c0a7923b22ca0bc40eb806501921c1c3c8872719d636fc6b08ccb077a04140cf910b0a5a0b1c8e98db88ea71ae40a7923b01861ad43a98ceb1b7e35846e184a9077a36e48e9912521460b1c1728da308b6276a3a9c6b9029e48ec06184ad094e46e46b28dd91b960ef422a9125190e0b943a949d185e2036c11886b9029e19442f485cb00fe030c91d916503ae336467e8d151a160ef422a86f1094e343489282e518d61d4e16389da8de301948d342318462053c91d82f100fe030c8b281d700ca1adc4e8863b01921bc43848cd919fa0f9c3c683bd15d61dc430987528c7712ac31d46f183e201fc0a7923b05e208c44e880c322ca075c03280c90e0a1e3c3a886cb1aca365c14386f11a592746061814f247645940eb80651a2e35ac0f88ddb22020324382878f0ea249bc378c2c5063508c60a7923b05e201fc061916503ae019435a823119ea345c92381ef03e2335c6ed81052202032438387910e4e067c296912884630194061814f00fe48ec178916503ae08c437886130c760324384878d0ee21d4e31d80d300ca1ad4365863d0ea607c468690cd08fa342c1f583f50882113c683475381a6019435a8dcb219a11f46df83eb07ea446231dc6b5244212c431d437986f219ba118d165035608c4378ccfd0dd707c4119c6cb1ac908c60eb86b5077a1b2c11882330e961e4438380c9244218ee25781f122dd11168668dca84671adc35c82b5062a199c59a42318d6a2c6c255852f01921c1c3c8874b056e065e11982310cdd01fe1eb807f029e036c32686b703f60f9c0cb844524760bc4061916503ae019435a86b90c7633d46b592470e6e2b8c57582e5221a11ac8928dce8c77030c0a7923b22ca075c032863b2219111618a80db0c9a053c91d80c3088a2bac563924704fe473a222c0db0c9a053c91d86311ad60b1493741978d6e07ec0a780db00fe19341f3923b01861ad422283d716c22bb45bb82ad1ad6337c365819703260f446b281f7244632f2222c14f2476036c03f864d05e21adc0fd83e70186075c03283d722ca45b45768b770c82491a03fc6b70d7201fc333431f8dd6371c2538dce84231c14064407f863e111416382c3029e036c32885e90ca6030c91d916503ae0194378807f1b86084464584a7224a3732378c44505da194c378878d0eaa49e203fc0cf01a6019403f925700ee11546d18039241231fa222c14f01b619442f484450ca648ec03a8d6503ee0bc465e9279247e47ea18fc6b9029e036c32885e90ca6030c91d916503ae01944e882e5224a0c7c6b08d63094e0bc4885431f8d72053c91d89d105ca449406d86510bd2194c061916503ae0194176831f07ae33ac67684a722d90c7e17686b70d72053c91d89d105ca449406d86510bd2194c0fd80c322ca075c03286b507ce0f5c1de916d063e2b8c57587550ea611ac3c687911b9a36e4378874b08aa0ac4002807a93a3053c06d865103f61adc1f383d713b20f4413f89d08e6f0f5c1de89d8888b07ec0a7923b0186036c35d86b50d72111425884a9095a461c88091ed0ca217a46dc8dc3224a428c8e981d105ca368c0da82c708b6258a222c6530186053c91d916503ae01941789108842348ec6b482ed2211053e06181d701b60194108814f03de111432686530e6e45d466e8cfb1a96)))) (q (q (ReplayFast.packedGroup 6 0x1c9c3c88707019211c41de8b1b23fe190468b463b877a0672308c0db029e0aa466380c3247645940eb80650c2218ec06446eb8ea644140fb82b50552030c0a7923b22ca075c03286b50362366c375870f219a11c408283bd1636067c32087291a2e31bc3c681b508ca1b8c6468b0322aa49ba387cd0b063e06d48e946eb8362366c3a980db029e0aa48828cc703ee0ad403f80c3247645940eb80cf00ca1ad406487070f221c9c3a587790e1e1bac866915da2ba459e08283bd033d4576666801308e51bae1de86ea9b371d4c06d814f0552441466381f7247618446cd5105829e441406d82a9198d44163a9814f00fe0aa468d82b5018648ec8b281d700ca032438387910e961c9c8b281d7220a06741de8232a20b075c06782330e1e1ad41de86eb16364334881c6cb24fd1c3e68b9105077a0b0c0cf80110561118e38780c8856b0aa403f80c3029e48ec8b281d701b6019435a82b503e2331c5bb8d1b01921c1c3c8874b0ea6118c8668c971a4a43fe3658dca9a4b0ef40cbc613032d329e668852d1999325e6ed852d18dd118e1458d8c856b0aa40a781d701b61ad464b81f7056a331c6538d2504d2433494183bd08e247fc231447199ae12ac666426983ee0aa4061814f247645940eb8d0b04d211c2692d23b1ac24a0c3084cc785ee48ec6b092832231329e15a8c9703ee0aa4061814f247645940eb80db00ca1ad406487070f221c9c3a58471219a4a0c31d8ca70332004408282b722ce335a653cc97056a0ef431dc7090f1a1c7c382878f0e5e053c91d917519f911c66658d61020a48d215ac4710ea60ad4231c63b1a2d0ad60a7923b055218440638191032606c403f80c322ca033c06b8065036606d415a84ab23a632a46408db9243e440c69382c3007e08ac158874d0f1a1b8c00b83eb08850ad60da80c70322064c6379105191a11ac23182c305ba2c2415a8d3322aa1d344c0c78d0dc518468f684ab1ad511c664b81f7029e48ec6639119192e07dc663819303620aa403f80c3029e48ec8b281d7019e034c03286b501921c1438387090f1e1e443c6872f0e4e1d2c3bc871f1b361bac86686111a2e3434009861308e20ad423f809d058602d46354611832606c40fb82a900fe030c0a7923b22ca075c03286b5036606d44c0922f09920dd42b8857b0416329c5b5861106f1329e1ba8c6f16d618541bc4981991e319c90f89808dd706c468581b3036a329c63f921f22061bac6924d9b8186053c91d916503ae019406487090f1a1c7c382878f0e5e01fc67e8cbd1ad6469c90f9272998f06c4154807f0186053c91d916503ae036c9418d0b199635840da82f718fe487c8ae8d24992f053c03f82a91a3648ec5bb80c322ca075c03286b5077a0bdc0648cc70e0e1e44393874b0ea6066400882b7192e36fc6ed90cd24fd325e1548c969a37036c35a8a1724d236fc9428444998f06c40a7923b05522ddc17b83bd018645940eb80650d6a032438387910e961d4c64b8dbf1bb6344486681b3036a372c6568c870c26440c16182b4992f14b43658c6f8d6a43fa5bbd1ed0a5a3592119c2331ad5274623f847a930332f46338cb922061bae11592148553030c0a7923b22ca26040eb80650ea6446406487090f1a1c7c382878f0e5e331c92d82a91ad61bac67e91a724121c143c786ed00fe053c91d8065036206cc90f8c9b1a36015c01f91db16ee3572154c753198e496c061814f247645944c081d700ca446406487070f221d2c1de89d105620b0c15449d18ea6030c0a7923b22ca26040eb806522320324382878f0dda01fc0028c6f08aa01ea154c2a90ea6331c92d83bd029e01fc4e8845518df0a2c6cd49d18186053c91d91651302075c03287532232032438387910e4e1c143c786ed00fe033c142807b000600ec01f819919f2325c63742a98ea6331c92d83bd0186053c91d91651302075c032911901921c1c3c887790e961c9c06780d303de07c4154925f1b5e33446ed8dcb07de04143098199056a11c40d882c308fe027405a8c86855307c40f78753198e496c1de80c3029e48ec8b2898103ae019488c80c90e0e1e4439386e1055200e402f806100b627443658dcf19ae34cc1f881050456005a4e8ccd1195a321c08281b703310aa60f88753198e496c1de80c3029e48ec8b2898103ae019488c80c90e0e1e443bc874b0e4e0aa411382b72502494c1f89244855307c43a98cc724b60ef415480c3029e48ec8b2898103ae019488c80c90e0e1e4439380d701a600dc07f819f24921d4c663925b077a075c061814f247645944c080652232032438387910e4e035c15480d3006e03fc0cc81b123b61de43a592771b96321c1f8927a85531d4c663925b0186053c91d91651302075c032911901921c1c3c887790e961c9c21c86830d0a00841f5840524420ef49299277055207bc0f88cd11b9604143098197033d0aa61de80c3029e48ec8b281d700ca032438387910e961ad44e881f70552372a4e8c3bd0186053c91d916503ae019406487070f221d2c35a81f913a20aa466649d1877a030c0a7923b22ca075c03280c90e0e1e443bc874b0e4e04140cc81b123b627446358d0d24f7184c15a809d08e1274603f814f03ae274293bc3bd00fe053c0eb8ddb03e207dc68b8cd713a247fc0d891daa4a7494c0f7925f8d96497627f8cd6a4b7) (ReplayFast.packedGroup 6 0x1e3c37687090f1a1dc466a8ddb1b7e12bc0328d4b0bb245a22e6c0230ada376c35a8191219a36fc2578093010e359490e8d4b05fa17642e681e31a6117362b68d65032203a42e683011afd34c643886b5219a1bc46df48718d6a43346df844f214636ba0c8c0230ada376c043807f1b96064406f80e901c235fc643808d06ee359430983bd10e234c469fc30301b92cbe2e78b2e9a6303a46bf80e1190e0ddc6b280bb1bb6352c11682b70e9a1e343a08d310ba23762698c0bb00ca466a692cd4b1bb61a0c33d8dbf0bee341e2ec8b2e86ef0c0492141918ada372c011856d1bb612ac043806503c60bfc06487070f221d2c0c8923b1a4a35920c8c0230ada376c255808703c6019417f80c90e0e1e443a58d4b0322359430983bd045a0ada0c8c56d1a96008c6ed84ab010e078c03282ff019214bc0c88d7f06ee19546ec45d58c1e19ba1bbc09105fe0324384878d0e82442c16182bf044e1d7413685d506ed064604887070f221b84382878f0df215b404380650602490c15e82c1190e0b0c113803b056a027c2338191002d274616389d099ab01fc181823093a3274415a423181261ad407e823108f92dde2e98dde962b01946e38cd51b6d1736049807f01be038430882c1004e037215ac03b0145008e043807f00ca1ad401182b50b9a024c866826908fa36fc6b283f51b5e01042279125190e038437282eb060a0c2c6bf8d4b058e08b4158807b23c21d32372c0930d6a11f4014847188e219322e6c2b50046021c0328dcb0b9a0bac182830b061235fc6a58d6501d208b40f186e51b7e2c542359216962b0194064875d0e0a172c3c790a70dda36bc6988dd88dcb129c3ae85d31bb1173615a8dcb0046021c03f864d0cc235fc1548dd91aca078c17680e90ca2172c032856f1b7e4a0c6a5822d23361d743a0846b0f1a1d3415b456f81d2129c68a42b5856a0c24185830505d60354295852d03ca008c04386b50b9a433423d9125091a11f41f58b771a3615bc2598b150dca368c22d8dc28dcb11542278db28adf019432385cb0dca15bc6a146e580ca12b43728d069a3703a40708c749a0f01943b887410882113c8cd8d3e96ef14b40f2808700ca18448f68d5d01c200ec2568b768b9b0c24185830505d601946b18d771a8a03a4116856f0c8a37346638db9214e369c020845b00f61bb43c7873d233609b42e68376998f03a425685d31a2915be11686470b9615bc3ae4b77889e2dc258ac56515e90ad6296802300fe1ad432686510cc2172c15482b51612024c23e802908e12c2603f864d0cc20aa45848b1501ba01c40399202962b35dc35c8b14856b14b40f2808723da184415a8d69095a03841788d1485530244160802705512c560468c8105ca0b1c3ed4b099aee358c35b86b901f603cc68683e715f732041728753858e1cda238c6b501261d4c23d42a98d72024415e82c101ba08dc154414f800601e2011c14f004603642384023877a11c46b2802700460b02118c02901b9053e29686b5077a053c013802300520364160823088e301fc35c83bd08e235923a9c4b501b9053e03f86b9077a053c5bb847181220c2415e82c1046e193406e8661055303cc174426981220c2416080350d6a11f20cac5cb0eb9053e1de852d03260654043807f00ca1ad421c84ad029e03ec0618d630c22024c23d80e10076037423f80a105d626f20a7c4ad087214b404380650d6a030c6b18cfd0c22024c23d80e7007611fc8d882eb05e244ca061c6830cf6024490e8309240101fe06d80c300fe03a4070814f19c231a48928a1724b5053e03f80e101d2053c06d86b504d207c415491d308e21b743a98afb1b96376c1de8a0c95f71b2c23886b515f6036c0a7807f01d20aa436e826903de335c27d85691baa165c58a4afb877a1d4e06d814f00fe03a415486dd04d207c4387d23b04651b7632692830cc235d2238c07f01c20aa48e9826903e203a406d8471192e43fc154826903e2036c0a7807f01d203842388c9724762ddc1de81ef0d0e19ec29686130dba3744109821515d62c945b5850f07160e9459b46dd80fe07c40708c87019e165c57d84bb093a36bc22d8dd888e30f4c32642a984d207c40f7807f01c2053c91d86b508e20aa411983bd16361bac30986dd0c751bae92e8dda855311c413481f100fe038407486dd0c7614b41548d7e8dbb4474365863fa24a321a31dd0ff1b9d0aa60a7923b00fe038413481f10c220ef40f7863b020a11c405d80c322ca0fc42968ddb0c260aa41428d2c8c77329c8928c668c233594639852d0db911c613481f103de01fc07480db0c9a18fc33084ff1afd0f4e3308c751afe44946a442b58cc23552134c07f01ce038463591251a1a053c91d8cfd04d2345c30986b5056a0ef41f78b1b1a0e119c24e8b08856b01fc07380e118d64494686814f247633f41348d170c2603a467f80bb018645941e983bd1a2207dc65b810505520a1467c42a980ca00fc115920f056d09a603f80e701b64674326407f829e030c06d86b5055201fc67590cd2506496a03fc2a900fe030c0a7923b22ca075c06d8065056a09a40f781f1198e346c06487070f221c9c3a5877908e24a0c35a8471219a08cc8ae916719ad11c666591671ac109a615a82a90186053c91d916503ae036c03286b5220a07dc66387530dd609a486686110c76)) (q (ReplayFast.packedGroup 6 0x78c04386b5077a21940cf819d0022040c0d882b105860b1c1628c8b0d9645d2239cc7f0c7e078c0438065029e030c91d82f101921c1c3c887790e961c9c011807f0d6a0ef4432819f033a004408181b105620b0c16382c519161b2c2394c8b99663234699805d22cd31fe061863f00fe48ec5fbc6b50af208ca31fc1e3010e01940a780c305e2032438387910e961c9c31f830b00e2008c043807f0d6a0ef4432819f00220ac416386e50ca2037458485cb01e6322c6ba856f18fd18fe185923b0ca235d42e58d611a2a35a2061c1e3010e0194061863301921c14383878f0f221bb4393863f03c6021c01183bd033e000c58ac06500ed1b7687b84468c7f030c5fb86dd03c6021c03280c30c660324382878f0ea2053c0118cd50c7e2c5406c85cb23121ad431e8637242a2c6a8c4c4471b8d335636e80c3004635ac0c88cd4962b024406487050f1e1d44222875d06ea089c64c82bf05860c6a31fc0910c7e053a36ec1e3010e0194061863301921c1c3c8874b0e4e1c143c786ed029e10e436e83bd0cf61a0c2fb8023010e1ad458d8865033e067458c8011020606c431e82b119662c5416182c700be32348b3c0f3015d44ce15f82c322151b7606186dd17ef354c0c88a268dbb008c061867b0d0610e42fb81e3010e019431980c90e121e343a087050f1e1d440a786dd01222fdc329910b06420b0c64c82bf06ea089c1364bf78cf61a0c21c85f700461ad489985d917ee4622899c087029e06446ed8cc71bbd1b7621c86b51ad647ac2ec83d1163118fe160863f0579030e0f186dd0185360e03280c90e121e343a087050f1e1d4488a81950792484a061c1e30186053c0098023010e0194343867b05e20324382878f0ea248248f68d351b06194c1909279193233f4895d1670721360e043806501921c1c3c887790046193432380d1032a12f400a912a8187030c36ec2f7029e008c04380650d6a032438387910e4e1d2c36e83bd10ca067c0ce801103620ac416182c7058a31c48dd8d188dbb1c243c687410e0a1e3c3a88065222a466c1ba85cb0c8e194c64c8320818710e40a780c32266078c8f784551ad118fe11382c3241d053e009814f032247fa0a7c01303c618fc91d830b0dba35540a784551b0518fe00981e30046021c03f80650d6a173406487070f221c9c31f91910552355491e91b08c7f004c0f18023010e10e40618d55247a053c0cf84530206041431f5217877a0dec53b51918d6a464290ac3c50641483e043806501921c243c687410046443413683751931482603f82a897ef18c45fb52018dda1c6a8ffcd850d9635fa0a7c08700ca004c17b80c90e0e1e4439387050f1e1bb41528023247a053a8f7c08700ca0324384878d0e821c1c3c887270e0a1e3c3a886ed004634d48c7807b0b96000c0028647033e09b432983c10641474e6bf84ff197d462635a8bfd0c7a2fe231fccbf1af6058464f401380fe0c3c009923b060618fc8e986dd24d246228e9c303087208c450b831e8c7f078c31f8013060648ec038830f004601fc36e91d323fe1ad48f751ff8d9635aa66ac6cb141918fe009923b010e019450b9119019218fc0438065002648ec1818a1722320324038802300fe1ad466a91ef877a21948b951db877617528e9d23b2313008c03f91758d6a15e4506c6b51b7e35946ed90cd077a28346e5463f8e0e1e443bc8013247601fc35a84738af2008c0438ddb1aca18fc6e583f108e533563658cd4a2e703f406e4c6f86721932222d1730191004e03f86b5002615e435a8a1724d2376c25784ab088a45a2009c1910025041e19982bc8027285c8ba81e3010e019450b86330192008c35a8107087243340098c6f077a440c58d4c6f80e601fc2ebc6cb1aca042607e919c8027078c043806501921c1c3c887790e961c9c01186b519aa31bc07e83bd045a004c2378865033a0ac423f809d03620b0c05a8c8c820f008c03f86b50d0619ec2fb9169020e17644838bf716320ef436586311aca46245fc41078e0e1e4439381e30046021c35a8cd5077a067c58c8109020e175c3374a17860a285a8d8cb1b033e185408481070cdd469e3c88778a33b024418080dc88f7024c23d414f829e067a8c4c3012311463e03280c90e0a1e3c376807b000a1d728c4c091057a0cd406e51759a961b2c6a951699b7e1b2c6e3516782ca0e228aecd3506ee31c28aacb771aa544ce341867b05d64802892c0f11a7d447635a9105812611f26eac6530c6e37368d78b309b87184c53f4d3f80e234fa6dbc6b5231d36ce35a90a519fa0ddc6354daf9ad60ddc6464d9b8d0619ec6cd41978e96065a6bac30b2505342e35a86b71aea429468583e71b4f0f5c575419580ca06520cbc3bd05ee021c0cb4da3a38e47ba6cdc3052401357604986b508fa0fd403f8461031e1aec35b91ed1aba12bc2278d6b224a1b948528c7303a20c1467e83e7036a35544c7c3d7131d008e0c880229a93089c3ae4d318b1215d266ac7050f1e1bb41b4918893a30dec93248718ee2030c6b047718872129c0618d628b9b0bc417d8d3685530c2415441918d6a01fc2bc4023804615b40c885cd0c7f18fc04381e30ee118fe070863e8ee3376c17c86b5219a36fc257809300ca0324382878f0df21dc46bf912513a2321a3b8c6b5219a21c46ed8dbf095e0be403280c90e0a) (q (ReplayFast.packedGroup 6 0x357435a808f00fe06bc08680f91a36446403282a91952358c01e808922720324934863f8af2372a154c195032248ec6ae86b5011e01fc0d7810d01f2346c88c806501160aa406484a90956444a154c013035648ec03287050f1e1bb415486132392326a154c7050f1e1bb4032914c8323004c03f86b5225603e40ca81910c660aa468d91112312065431980f903220aa488886870cf60e4400981ab120e0a94506863f095212ac2358770941b288c04586b5011e01fc0d780ff1a36444403280c90e0a1c243c7878d0dda1c7c6598a0d191e49d403b4c8f8116019406487090f1a1d04382878f0ea21be4161801303560c74886862f19321d741398469000a08a41bd80a319720b646334a0d80ca32fc5068d36920f1ad4047807f035e03fc8888db322050aa6009807f19ea35746708ced19d6337404584ab22d203a404880130356019406487050e121e3c3c686ed0e820aa465a837b088a09b4317822722650aa607480130552042c8ee8c90855301cc048801300ca0da403b8cdb0072010411b803707e6339a0c8c195055248ec0c8890696130f5c10249079aba444400981ab120e1c3c8ea86130dd51c3e5848cd68dcb35dc6aa86131b090aa68b786b500fe15e40ca863301f20aa4888807f22ce065407c8633055244446478d1b08720c7c37291d314460b0c3874c8f8116241e66684ff1b951c3e21c867b0d0617dc0328daf221a442c2ec91af07821112372c2a91a3610e418f8065191e08cc48380891b450aa621c831f00261ad467a8ced19ba448c2ec808b002633840748d1519e50656009807f0d6a1b940ca8071061635d4675808f227a06bc06e810d1b0506568b7807f0d6a15e407c82a9011e01fc89e8d1b0d6a06bc012810d232e0c242e68065032a34d493a8d4b011247648ad419581f21b94154808f222201fc89e8d1b0d6a06bc012810d232e0c2401985cd0e1e464c2249175045a022403285cb032a466c254874519a21e141bd9184a32f01fc6c180dca32727446654d838d76464a387c9d119790aa62e6801300fe1ad46768cdd0af2004c03f82a919be08b40458ce101d2008c67791871b0514a6294866e8dcb01fc35d86b50e1e023c89e81af004a0434372830b01ba464e07d80f303a91b96387911122de03e468d85cd0dca0c2464791899a8a45d64e88ccca2df004c03f91698d6a44ae2bc80229a3701fc07380e9232e346a647c3f1094e022c2e6807f2222019406487050e0e1c243c787910f1a1bb437087412256323c8b3d1d71975323e35a808f00fe06bc08680ff222201941168017007a323c1bd9114a2571ad4047807f035e043464d91dd1a691c3e07c80130d6a338467682f101161c3c18586510b9633cc2b7912383ba008c8528cd88e1f03e40098ce100fe1ad42bc801319ba022c178802319de331c67946e58872480a118c2f705e2355207cca1700fe1b9491d830301f208c2372c01300fe1ad4372870f012643346dbc47d19d600cc0d7470f8dca285c319807f0d6a1c3c07c85791b6d440e0328cd71ad6354c0f3837b224632ca87bc743222936de18080130046241c3bc8db38d6a023c03f81af01fe444400981ab00ca022c25586131a6a32f41bd81510e421e2c38580c901ce038467e914f18e5241e00980230d6a023c03f81af01fe44440328d6b1bb632cc04492690e421e2c385890701911c3e009807f19d6357403981088dcb01fc35a8579142e004c03f86b50e1e024c23e803321f61b92387ca17002606ac03f870f01f20c0411991031b5f4444375490781ce038448340f98d761ad407c4d5d80264952118c013035601fc67a8231240d1de6365877899ab0dec8b84cb380ca335c5068d5296ef079c66b8ccd1613184c65e4a0d86f60542483cd17229e3232430cd6b0bb234d2387c0130dcb33d43658cee8baf1a1c33d828305160e2a239c2fb1a69053e2e98cf281f3023c89e81af004a043406e80f101f20752061c76d0dd9008e0f381eb19a244446774013802603a407380c308e601fc01180130bae053c06f86b5077a219469f45d7829e0a9401180130186039c35a83bd1636175c21c90cd0dca1b2c3098a0d214a3432372c6b500fe004c06f8023029e0ef4432886101d20374194865b1639175e35a8023029e0ef40618b1b0d0619ec2fb8b190c7a354c5bb8dc6829f004c07480c301ce053c239cdb723fd053e00980e10186039c6d9870f002603848ae80e71b66030c6d7807f0046053c8b480730bad053e35a86830cf610e42ec85f7120e175a061ca1700461adc66a807f142e004c074814f077a008c35a80df1a36023443080dd0616039c67f86870cf644aa009c0c30026008c35a86b708e61b94934863f077a2c6c3208ddb214a0f9c68b8b0387ae2b8a372c473018632cc038830b0c9a01fc37280230d6a0ef45848b1b10ca119406e84b5160532ce01180130d6e32cc66acacd151532ce343867b1421322e16389dc9517326454544738186004c011807f08e649a431f8771095e12ac8a1877898ff0f5c54547798d6a45ba3b8c6b50d0e19ec35b8d6b1bb6024490e90a507ce345c1eb8a11151518fe8c98d8488e7030c009807f055211cc8f684a903223592239c4ad0ee235746b2414f85523552061c14f0046021c03f806503c6030c91d82f101921c1c3c887270e9618fc63f847305e2) (ReplayFast.packedGroup 6 0x3ac0d8924d196d21be2e681e31a6e32fc92780692332466a429c013187231046188c2b07ae0dec537475383ee214a238c6b701f20f9c343867b00fe036c328861103ee0e4454585cb0b9a078c04386bb0d720b940e88853077a11c44378cfb0ea631c2437c069233608b403487450e821e143c6870d0e9a0adc158846b058e47d406444718d0e19ec1c88d3719fe493c2388c7490a717346aa8d3519fa32f403483d701d60dec86447d78d720b940098c3d165e3102308c6b701f20f9c4de86111a9614b453f407f81f201fc3eb801318a205ec6c847d79ac60ef46bb86b50d6e0f9c68683d70af21d6e35a8ae30ada372a393cd631aee1ae457d407f81f21ad442990a512f62ddc3eb886f120e0ef407d86b5214a17340f1852d1a9601a403f87910e7e1d6c39383c922291c9e35a90a503c60f3c0b185d480ff021c393874b130201fa437c6b5214a03e40098191215605940a747d7877a03e42e681e3010e1ad435c82e517ee21bc16380e513ba1f5c4f1852d08d6352c064822d24952fde00986b52156322c6114b778d6a42940098c4112e635fa4bdc6b5214a004c4bd8c3c90a703e42e681e3010e1ad435b83e716ee34d469b8cfb077a0f5c075885315d62b8c235852d0192352c38285750f1e15ec397820a96ef1ad42bc8610965f004c61887531845184603486b701f20f9c2e681e3010e26f45068611077a2c0c53f852d1a220f5c0758aeb08d6032438387910e4e1d2c03f82c51a5a0a546cb4a7f8d6e0f9c343867b14fd2c0e343867b1afe2af62968a7f829e29fc5454611812a1adc1f386870cf6355467e861118fe053c53fc1690721283635d86b905ca074450683bd14fe2af42968d110ea6321a55ec6b515c627741eb82c718d529fe35a8cff18ea35fc0da852d1309283635a8d5518e633f46b281b507ae14b44c949bd80261ad461e8c41186242ac1de8b0293030b0c4b79163036232b4081819892f735944b9c52d120f05ec0a7486f8d720b9435a8c75190e14b44ee91cb052a053e343867b0d6e0e241f18a8a81f3053c06980db019e075c07c8ced19ba022c03482fb142e495467a82d506ee0af42558cdb18d20b0c022886f0776038c36591b890df11fc375c33109791b76309921a8a5301a49264471836a25ca07cca1701f2053c06b86dc87730dec35a83bd24f9041e35a8a7f14ee11a453940f98cf6053c6cd86830bee036c069868701f235146e791c7020e366c6e781f721fd03e60a78d9b0c6619ec34185f7063e467c04381d701b6034c35d868701f20e4423881f10dd60ee415282d506ee0af416081d10586089c43789071a8632ec67d915d1a320fc408281b5008a038c00b8529013d241e1bd8ccb196e319c2ec80e30eb921be23991c3238211ce35a8a7d157a064c4bd43b98cf61a0c2fb83b908e6350c69a8d4f077a184c59746eb8cf61a0c2fb86bb0d6a354c66b8dc706f6377c2e98a7d157a491c0c9837703a225ea238c6870cf603e41c8814f1b36036c069847104661bac15e40f98cf6053c6cd86870d6e07bc0fb8779052e0e241f280f91515041e1c88ccd06f629f456983bd078a18c46b18a91020e2b52239c37b08e60ef465e43b9877221861de8dc28e2f132484f46eb8dd6175438b46eb8cf61a0c2fb86b50dd6354c6a18d4b1a9e14b42e78abc8dd71ad44308abd23821bac6e348618a5a14bc6ed91c115a6476c53e414f829e024418082c1004e45ca3bcc01318c21dc63658c588e2f0cb4545452993021bf21ddc9bd0145053e0a781e322d1053e0a78a1724aa0eec35a85290c7f373c365863e8a530ef4343867b07221ad4294871716361c3c309837b1aa51c5e29486b50af217562968ca706f6352a294c3bd0d6a29dc53f852d0c26444a239c37b1996335c3878d068777285c5fb43b99ad61ad4341867b1ac217dc4308a7d157a2b4c154c3bb0a5e17520cac3b90a510646343867b0722004c35a8c39185642ac90b414f832a285c92a82a902c6065450b925508e60aa40a79143087249548b287170ef20ef48a180f500de1ad4255861310de2c6c43a852d032e037468887910e0e03240718191190d1c5e1de9143087203d403786b51a2e325c43280dd235a06444c281b5191911ce154867b0d0617dc07a806f077a11cc6a28db91b9e17646e6886d08fb0ca406e44738d6a15e4238c3bd08e2184c3658d2488e319ec34185f71b8e376c29686b5077a1b2c8aa8b188553004c35a8c5118c20ef43098b1b228642aa0cac013187a0a5c6ac419181ea46b4191896e829f0bdc23940f98a5a365a03fc2b1002208b40cf8d450a5a352a03dc78b0e2d004e07c801300fe1ad40c8807b247608c40ca912b0d6a4334049801300fe36dc35a809300fe0aa40a7801300fe1ad465a84ff0af233ba154c01300ca4444670916519ea03a425780c90e0a1e3c376911d07ea44020cac071061611c203dc6b5002601fc89580f90b9a1ad40c890cd08c2004c03d919119d6350c0749111232501ee07c81910d6a024c03f807b029f06bc019847c80f7173403d84610026019467a8ce119ba46fc25780e9223a0fd4673844f231e1b7c006826e80f71ad4866801300fe0194134911d00660fd487d8ce719c233ac66e8cdf0082113c074807b0dda1e3c39e814f2335064600981ab032a064491d8d5d22222ddc0ca81912476))))) (q (q (q (ReplayFast.packedGroup 6 0x338a07cc0f900fe48ec35a86b9029e065c0c8828f05120b8c6c890a5077a1ad46b78d970a5a27741628d1e8323065c1de814f01f201fc91d8013055206441438c448323004c62086b50d7230d417181908553004c85c419780fe48ec0098c3d051e35620a7c07f051a004c1458c4481f31adc0a783e700fe48ec00986b901f231446bb8d0d1ac61c9c1eb83bd15d61d6c0cb8dcf0c62199c5764197809e48ec35c830b0c9a14bc14482e281f31adc0a783e700fe48ec343867b0d72065c15880f707a603e414782890cce0b8c25e831f12de46b41c585d50552345c3078d32863f48ec35d86b908e61294154827f214d03e603f814f247608c435b83e7032e0ac41e9831f079e03dc35c828905c625bc14780f90d0619ec2f686b50d0e46b41c585790baa0aa492c8d170c1f0b1439b45d782aa046a1e7c3bd03c648ec8b286830cf60a3c14485ed0bae0f3c239c6b905ca361468b91cb0e6d0f4e0f186b707ce48ec11891650d7235546b58cfd095603ac1eb86671ad219544529108879f375423942b180fe053c35b83e7032e078c91d823122ca1ae41858d750c9a194432982b1079e0ef41e9827f051e0a2454582e30bae183c297847388e6184467f80e518d5184607580e318e9183e253846b1a15175e0358d8c8a5f03dc35a808d016612cc2b8447381921c143c786f908e633fc68e8c75036a0114164809e88e7472c88543d38d761ad435c8051009e46ac02a91f7094a26144c5846913050f3e6aa8cfd10e23584075806b22110ac6185864d0ca6194407b8d7503c61adc1f3923b046245940388a0d012a023406e81f904fe2a2c29683d31a2236fc94283d701d601ac8b682c3236d065e91d80130d6a30f46208c310fae0ef415883d71aea2bac5718c4d08d22b7c62e849d15ba1134624414f80fe004c1e78a17029e01fc146923b22320c0c03880130ce61ad434186b918c230f42558613077a21d458d81970f221e248b981f7185611cc626852f0ca6190c62e85cb0bae429c11a8c490b8230d42d98b2a8a5f004c91d8c3d077a184c35b8b351baa0a2c13f83e5055111ce255801308e6194c32185cf18b911ce00986b509fa42b42c48c54879f0a34628414f80fe285c146877881f3365c3658d9e80ff03e403f8013185a05ec67140f980fe33740348ced011603e42e68ce103561adc1f38cd903ba0f5c07583cf029e495467a809109560324382878f0ea2443493c82c30c5e352415f414f81d60f5c66e80690356053c2358c7f06ea43248a1414f8116053c07581dd00d24422238c09121390f3e07c807f19ba17346708cd901d633b404581dd00d233bc8c380c90e0a1e3c3a892790ca60f3c67a865519e50f3e034864d0c8e0c242e591f087730c24328414f8d6a194c32680db0af101fe35a814f214a01fa083c3c5020d0aa61de86dc80ff01fc31d82a9029e01fc07c83b923fe1b2c6a586830cf61adc35c86670bde376432a85d122ee0f146e643b9802631844b98dda85531adc07c83e3029e01fc1548a27055247fc341867b0d6e1ae41cd86670bde1b2c6ec86550ba248dc6e642a9802605ec6304191858a27720a7c07f01f217340f180870d0e19ec35b83e708e2034c06d814f1a8a35dc6e78d0d00d20f5c07592451b9607dc1c88ccd158e0dec53783bd0c8218c46b1928b22d9053e23880db01a61adc07c83e700fe1a1c33d86b9029e15840fb839105520af41608443032233ec68b8cb706f60ee45b583c50cce18c4540419185861a1c33d8391151614bc2e681e3010e06441eb80eb158e11ac239860f079e32ec1bc83b888e7354c1e7c06922190646343867b07222a2c2978d371b0a493c1dc8b6b213e0f1453980ad0c7a064423943b9951614bc1dc8ac685531a1c33d83910d6e0f9c2e685d5055233ec67e8d17196e0dec43042a9951614bc0f1808707ae03ac563846b0e1e019c064870b0f161d7c1e786130c1e34d41bd82a8879f078c6a98d6b06f60f3a2eac6e5247a486a0a7c6b701f20f9c009814f16063102238c07f0d6a18fc07c86b508e215e40a743b98c1e0aa68fd8a6e829f1adc07c83e700fe0aa43bc85d5029e0ee46a5414f81da1adc1f3814f03c6021c07580690b9a12ac06487050f1e1d4439783d7041649e42bd86530981053e07580690b9a078c0438ddb24d214b4064814f18fe1c241ba878d0e820a5413682291a650aa635b83e70d7607443bc82a90bab345c3658d1085531ad41eb85d507720aa464345d58d6a376c646852d036a264a238c6b707ce004c35a8c4107724652137c06904dd110e04886b9228e0af21dcc6870cf62af2154c1b5132625fc15489968563004c6308c3d1862184c1de8da680ff01fc0488309058219440c8c035004e1a0c33d84430be501fe07c86870cf601fc0c88d451ac60ac40f781f1072233341dc8dca8563358c11680691aee34341eb80eb24e1064603f80db0c9a1a1c33d82b103de07c41c88471077a06440be86ab04260854545852d0baa37448448a8288e307c40f78d351aca32f4296837b193249b2158c07f01b6193432986510b96033c07c85cd03c6021c343867b0d6e0f9c30881f707222a2c2388753077a214c43782b119f646f465d83d724f2019c575875908d6446a158c3bd03c6021c034822d23361d143a087850f1a1c343a682b7056211ac16180c912de) (ReplayFast.packedGroup 6 0x24486c46858d221aca339c6912179190e34890be8c8303dc260463f81f642ca05bc08d016d02ce04680b28b871a4c2e1436f8d2e0dba1b8c69706e118ee038909488f3024c23c428380e20a0a160c09105810aee04882ba857b024415e42b981220ae215fc091057d13c634a84f08a8b1ad42a245478d6a151a2a4c6b50a91150e35a854282b701bc0ad40b1811a02c2057c08d015d02d604680b48b831a4c2e045c98d2617222e2c6930b89171e34985c689ef1a5427b44f38d2a13ca277c69509dd13d634a84f486db1a5c1b643738d2e0dca1b5c69706d518ce34886ac8c231a44358460f8d221aba2eac08f212506a604781a8834f023c0d341ad811e06b22a5c6b50a95111e03984468b9b1184011452f8d321aaa235c3fb21851126038908e8887004c62a43d3802631421e7c01318990dde0098c2a863f1d2415942b18c4a1b2203bd23900ed08ce043810303660662118c0e923b906be31482e2835706ac0da81b31d4506ae76981b71e69065e17880eb07ae0c6a0cad17d0e9506460f1806906f648ba0a7c073089103e62c581f10aed03d607d84bc81931cb43a2407f8ec21e02028c78f0e49008e0ca80231b21012688a82ad22a5008e028807f03da44f40e0914f0116063c343867b222206541c581ab0d6e03d41f1831f151611ac2348023247608c4661806703ce032414491cb1a3e328c63c804901ca0eea064c0f5032a35ba011c07f031e1a1c33d9111032a0e2c0d586b701ea0f8c545846b00a20c7c35a808f03da06bc07f914f0116053c0c885cd214a05f40118cc302a21c843c5870b019203e40728c7881f335fc27d8d7a80a301fc07a81950552022c0c786870cf644441c581ab0d6e0f8c545846b00a248ec144823101f208c46b78d0303ce019c07583d722c2443207cc08b222232dc65f837707ae0ac2028c07f031e1a1c33d9111032a0e2c0d586b701ea0f8c545846b0552022c047814f032217340cb80f900a2036c0eb83cf1ade08cc681914501d60f5c88680c914de1c24156878d19361c7c083423380da01fc0ca80f50d761ae49068443094a08cc8639202879f444465b8cbf01d6441a028d111031e06ac0cb8051011e1aec33986b50d0e1a0c35c913d035e00c408681d506da02b48878266832b03d403f9111002606546288d77199a0a3c14a85cd00ce3514693837b045209b43a287850e020f3c0f6914f227a32040d8808501ca0b2c022809e879f01fc07a8195002631441478d45052a349c11485cd22223334033837b04da1cf43c787510d0e19ec1c88d77031e06ac35b83e71a1a03ac1eb8a6f06360ab41618a231ac506560ca828f052a05ec07cc6b707ce44440a786870cf60e440ca808b031e06ac2e68a8b08d611b4234837703ce0f4c06d80cf079e33fc67d8cf906f6462c93587450f0a1c3437480c901ca494408080f8879f079c2e69111029e14bc90683cf01d60f5c064910d0e0a0b0c3c7896f0e5e06c4102452f8c22110c29783d723964432297cc751a3a3554164804507750f4e888814f0b9a0ddc04786b5035e03fc08683d319f633e4649837b045201241368473802e455c3a243d38d6a023c0d7810d227a06c40f385cd2222053c1e780eb07ae44fa1e7c14f1a6e327c68e924f045244dc0834377a22232dc65f8cb903ba03ac1eb910d05860b145118cbc832b022c0c781ab2222023c00986870cf61adc6208c2b063e0bc403381e707ce4744618819507ae288c90e82c3072244342358c7e863f022c0f6913d038206c48a7911100261ad46208c2b23ce308c61382f100ce079c021831f013e1bec3c88707019212a48528c58863f004c16182c7144630f2158d23b00d6227c6658d750e1d06560459111002631048e88c2b1862019c0f383d7032a309c08082b103ea316425480c90e0a1c243c7878d0e5e1c7c105815106ea158c54542b180264444615806701161ad489e81b1040a1cd43c5870b019212a42bc8c58832b004c61e8c410d6a1ae4906810d18460b9487d82c713d627a40fa89d90c2a065462c41078202054207ac01301ea0a2c1468c4481f3012400b40f580fe4444343867b072203d404786b503da06bc0189225227a07048a7818f0356444435d86730d061ae434280f905520a4c2e182b1142e42940be84f1063e1294083863a863f00cc00e8432856307b410d913c81f30a5c07c41918322330a154c013188903e60098c51187a184c50b8c6081eb01fc04786bb0d6a1adc07c80f50552288c1bb830105820cc401890fb035a07d40ea81770b3613020cbc19715150aa633986b700fe4444343867b072203e414b86ad142e0f9431982a90466061c6c89111031e06ac35d86730d0a1c3c08381911a7612cc18f81d5093a13d42924233831e06ac08690fb03ea08cc8c18d9e855303e4149829701ea444415481871b2203d41549111029e063c0d5808f0d761ad4387810703ce064469d831f03aa02b419e80db035e130407f85890562054218fc1e72222053c89e91e503ea0ac6390878b21ee08ca154c6b9241a043417390fb01b60cf2028c051011e1aec35a8ab4820f2a2c3878469020e0dec69a86131aa5065e2348cc3020e06461bd8d3a820f041c543414f80ce01a465d40f9831e06ac047801318a2285c6308613187a0c04160803121f607d43b8407f802601fc07c8c2d051e)) (q (ReplayFast.packedGroup 6 0x19743e3830f015a0ba2641c485102e1fc43148407086e04744608c8316062482641cc911092254434886d1189a242435a86c8902f230421b8407090a205c86a88ec965f1b3c3644b038a26138a40bc84912a210944998947102e051c3e38b030da21b4c5978920960721244a883ad2169251e0428089048e0b4246ac66b0b71121646a8407011602142444437991e12144a38b0318f218a4216c42d004210da581c9471182323c4768b031242144c648884912a21a440428c971936320c36486cf091a12e264bc9471182323c4768b031242144c648884912a21a440458dc9195a1b2436784b8928f230464788ed1606248424285131922022c04489470826103c49988d518f2327c8178c971315327e4608c8f11da324458189210a26251c209893318f2103c46a884912a21a44042849319061b2436986cf1136130407d81d51daa08043e34c9785b217224a3c8c1191e23b45818921090a144c648884912a21a440458085011236ac8368f0320520b6c36486cf092612e2242c8c1191e23b458189210a26324442489510d22022c04287f1128e24cc2098c971b5641b478184850d921b4c367889b12960c54303865c890b022c0428497090a235264bcca9128e24cc4608c8f11da2c0c49087f10a2621244a88c97048e205c1d68372992f022c0428ed91fd2016c24a8436928f230464788ed160624842898c79192e251c64f8ca90b81251e04580890b3a18744a34ca99182323c4768b031242144c0308ca9091a32b60458085093a3c4a654c8c1191e23b458189210a26022c042842f07ea3c4c653c0f30165327e04580851db23fa42e48c9b80b6125464cc3f5085d325e4248951011602241228c93128e186c36786311295324e86e867d0b852c0e42489510da2230464788ed19221a4404580871516242435a8b030d9130b634585c69607230464788ed011602145818c2c9923021c0458085151624242a88c2d985a2352647c087011632344848c8f0aaa14d4490484990922ddc47686a50aaa143c490484990922ddc47686a50a0a323e61884f0991b153c26584f08a7315b429c4c8b899613d2643c0850112308a640c25b06dd31fe36b83390ccd31e63128afb11a931d628a86a498e3096c1b94c6b8daa1b22634c5610d99319e34485c30b8201841fb842e98c30d3c1b7486b884a171a424d0f3124204740438085037a1f1c424886a98bb142c26f4c598c62186a424c08701120efc1e8834310920f1440b889b0726315636c822107c931462d480368a6b159429a4c31810e022c26184cb18613136043808b1515312636b833907d131160a284f4988316a42d38036987b07ec2c24c398996150a61ac3b107c130c629b8908985b103c2424c2b8a0a1a92613c13b09e1308e18a82ce97ef049c0de4b778a161a925b5c25b06d52cd630286a0965f2b1c44d4b2b86860efa58dc23705752c0e312894715da24ca57dc08b010a121a576c08b01122ad2575c3a706e52b7e19683e2958f021c042820103752af60fd83e4956b168430e4a8b898e14da3b9c0690ee6468c8908a87a35200341374a81811612ac1084a7f8aa21522539c05b016129be0f381e303d63d723c8c0fb0f21289e1f88455018528360dc809e93d70104074845b00f127a62ac81d493c7010422780c38882030c03c49d9809e02c24dec6610c95265e0f98113034d262e31484a4930703443264981813e1e1c10342398d1e08e401b85a704cd25fe1eb81dd00ed25ee1d0815a92e7079c1bd81508eb30b1411587588bcb149c2b945df8bbe1794347496f8aba1b221ffc3ff07fa1a3a0c8c37b032244d41364907a26a0542452c73b085d0f7e1ef86c88eb70b7c3ad489f8ac6081a438c67d0c6521be1a7836a90c301e4429d23101411f5e33286630d911de607087788f23163c112478f8ab61b223c6c62305cd1cb611582b30e5a09223c5c10b02b51e2610380a10f0f471439847858e7610ca3c1c6e90df91e068f182068e834784374874100f11de601d8b148eef431435947718dda08c23b5c3f321851d961f9842e8ec300d4218475f842245023aec4db02551d6e25080b28eb30bb48e682b28ea7027c3a6c6fd0e97478458a474981e61274059474587e610ca18fc089058a08ac18f47418a1204aa39ec55704491cee1fc83f70d1d1ce658a91310d591cde1a0835e8e6b1b3c85a472d8df61d32390c0e5008a0b2c390472781f612ea1c7c40f09b90e1e1c38681071d1c968d08440809301a4024431f85da0c7a390c08523010eee04283ba8e3f01a43ae444580d211121b3c05f06cd15be045856e8e2b0bbc66346df80d61b7a387c08924591c3617892788e1702149194709a116421a083c1db020d1c1e0399172856b021415a407d80ca01f203cc06500f10666043819884db01a413640a3810a028a159c0890565066e043819a833f021c0cf444180d6110204fc085013d0676043819c84e301a4138427580d209d2139c06904e50546033815088df022c23740a1810a028215bc089056d1ac63c686b08e0b1e343c346fb8f1a1cea374c78d0e2908463c782108dcf1e3c3bb46e58ec21daa371c78b0f051b863c587348d5f1e4435746dd8f221d9235cc7910e71005e37480168d671b9c00b46b18dc6005a357c6e1002d01de073806500ed1ab6082806722a108ce0ec82328d57) (q (ReplayFast.packedGroup 6 0x211e06684c10c4212ea41dc3b70a42141475c8ed5113220ec42348999daa035c2bb8ed3123e226421f83c9110522661e488989dab036403980710d3218cc2fa86cf0c99247e06b85771da6141409286991daa10fc2bf891e9dab14142bf88b89da701cc8264eb980e201bc1c34ddf8aa61b22616c62704c230b41b5483b9066377c41d4ead8b4a17ca6efc4c521dd1b7e36f826e9bb708a46ecc2fd04dd37560108029005e00d484884f29ba3184c43a4dcf81a2194229ec53d21f13736296819e9b97100c3474dc986060b5c15c4dc7822e056a6e1c40308f114ce0c985329b7f13342184db98746183a6dbc4131b6716842da4daf872e43b2298c5310cd2185a6d5c6c703a2073c02b80b29b4f16942e04da38bfa367e2cf85b49933170c2e080611931366e1a9813706e114c62b285309b2f18a405682e49b23147c6464d779c863fdc2278ff89ad73fb47fd8613200534b634c81249a2f026c1d8808d0122203619682e50fab1afc1f142e185c2026a3c9c08d0122189c13082e685c30234048832d04a60b8230ac25306e514ae36985210c1d0de6046808f0436073204dc09b0f260ec44158d1910f203540498091011e21d432686311ee2409c82b8fa90d9a18541bc85610a56130c2a588648f4b146435247938762026c19c8d1707c51dde8128eff058e40e231ac523186111b62d1866e88cf0b2c773434d8126023c2a9854686971a64319409b87a2026a155c56d0ad223fa0ddc3b1024b1b4c319409b8762024c047809b1086049441f8d4f107a06ec6478561023a151c2a585530d1a1e941b681270ffd06ee046808f0a0e13142c081fb09be04740e687a5036634b2092c08d011e04943d28d77024a1e94421808d011e20f40dd81d3023a323a0ddc8430ac620f4263855f1072427c4264125832648ac421409b813621441d881251a221e940c98d910fa9049636983b10126023c41f854d0a9219fc090c5230c1d026e1d88d190126023c6b590f3101a0f443d288431b2e20f404d883f0a9a151c2a48561098619fc344850b0a021b3435084390b9e18b42f6884a813720f43c9808d010602440478193098e2a2c299809b107202742338ebb1d5a06f40dd82ab024a04843bb8106813712a40c98793011a020c048808f0966213c42682ad08da3aec7ac83bf012e026c0f4866b069a0d2c30c86af0c6a49026cbcd4f107e064c6c8c091011e3e6c156884c9b1b144445a4d8591e21a9428b88c49af72ddc3d9480d9a22210c6bd880c9b07105426e4d7f8c3e1b22406c349011a023c10d81d1039a154c08e813906c220326bdc08d011e35de2ae821b03a135d60c9922a9adf3ccc79481b51d3935ae35285110fc5352e6a283bd1a9535a612b82e09acb023404883331a91358e1a083609a2302340478d109ac3091c8f94d4b811a023c6a54d5d8b4216da6a2c0911a8a35740da81b71e6135766a2808d01223a640d98eca9aab024c0114d118ab208840e8480d90222034688880e9a9f024c047854f1a9d354e15684691ed60dec7f84d4f899615226a5cd4b06f63c847ab81b91d59352e046808f1f0e3c940dc8eb89a93188c1724d45811a02440478ebb1f1206e47934d43878220e269bc03b144f129c5134d3584a60b9a699c565213d34b6046808f1f163af40dc8f289a4f00ec03c92310569349628a84de9a3f238c28a88fe9a3b086c1f24d1b811a023c2ac821d03a1346601580d302b5345e06a80d30126023c36086d70db221e42bb864d10ce151c43288750aca18c48304d15861e196a688c5151a1b131c26f4d0b836e3b52683c05b0165340e11f82410d1d33fe07e84be99fb022c254821099f70bec0f591a899f303940758de499e704f41b94cef81e20b5c0594ce78c1218145d74ce38bfe180c2fd8ba899c318dc5db4cdb8b4216e266ccf411e86184c79e4cd78a5a11ba668c5e90505333639586ff0141332e0f0810503311d76025875c998f154c0e9471388b2136c3898078998704040828e908e271c4c0954cbf8d5e1bba65ec061006d32ee11582c9245132e62d58cb78d3a1a3a0cac2ed063606549144cb5895e173c2204cb3a2fe0c72656c1f30226056a654c09d09150b7e16f80f10165327e2af80ad03a9325e29186849923088c1f24c8f898a141c26f4c838b3e19ba63cc59f0b6d313629185590b3530c61d9864296070ebc4a8c13906d924ce129836a924305041d4836c9213155436448ed8aaa13ba424c10d034d10de21b850510921fc449048c1875e0db244dc6890b812126424852312a1205e043808b0a69121626584ee886f21244a884370da2248424288ed1182144c3f8c5690afd121621b86c1090910de460808701161fc44908437192223b42a7853512111216242889a886f121421b889b11d910de3f88921086e0474460884912a21a44626890916061ad420986c918f224ca3f8c8c10fe2121440b8933113623b44a5c41321a9226e61884ee902f21244a890dd11821fc442489510d2219ec63c86c88fe3155464888ec8f8f131428484de890b10dc42489510d22121440b87f10c52320c47684ed0f8e1b443648849113625423e3c485190623b421b84ed102e1fc4314884912a21a443e386c9113719ec86e47c79242121464188ed084a24cc40b87f1080e230442489510da61b3c44d894b0c0e18a42dd8245158e) (ReplayFast.packedGroup 6 0x1b42fa84ed00de13fc6fd84551e453c9e0bf81d4922b08a4136490182f20f7247dc6370bb517d61ee85f50b2201cc03683cf1eb23cc42cc45f589d20f742768561019a12ec24c848d0bea13942a189010ada23ea480c3dd09da158427480cd097612342fa849909ca150c29084250a0a159448089151c0b182435345f5876e1492274cf5907ba0334038806d055213a479885f511ef3d0c26045f580da0aa42ccc5950d9113a61ee8029003213a424c842e87bb0334014801907ba16642fa88f7093210bc2aa84ba91ef01cc03688f71cbe116482148f788a6112c72e45f58b320f74039806d1e8a398c8258f41089e41122ccc3dd0052009400c85990aae15642aa842f11ee17d470248f7804a0064793814b075e23da793c07300da3c9c70184591e8d3c9e229844b1c0116661ee80cd00de01b425d84990ab6157c2cc8e0511ee06141da90b69c0b01cc0368e051e9a113c7a4459987ba1aec36380cd09761b0436288991e4e127c2af855b093211fc276806f00da009400c817102960ebc47b859909fe386c2278f749e1708042c2459980e601b473c8fd11e163eb40738fa887bb01bc2cc83dd08aa114c7c084ed09fe0f762cc807300e20f74805845d20190f762cc807300de0f747b5cf7908ba3df21eec3dd0b3201cc7b58fd5a07a117481f4f6b85de166407484ed03d227427a9cf311cdd3c6e3768b149dcf0edc496459989da01cc03685991cf201bc7f8459989da3fa4039806f00da3f9a2b9c45108ae39aa1eec07300da0f742b98e031c0a1144704457387ba15cc22a84531ea515ce0398f4d08ba3d421eec5cd019a01cc037806d07ba3dac72f8e631886112c3eb8e5d09823cc4858818a87bb13b42b983dd0d7a173406c80cd0fae130425e8291067a166423f82c31fca40bc2c6845508a612747ea8feb1dce3c6a817c4ed00de01b47f48ff189fe386a7f4c4f909d93f9606684bd00e601bc0368fe51cf23f9e27d8e169fcb11fc0398e6f093a3f9c22e8fe51fa23b9c7854fe780e63f4c7f38f0f1dcf039c01f83692462028a737ce6f20ce11748344e6f88b23fa22b9c0730ae63d64817891f8b1a36ec22c8da08b1b113c22a845320e515ce2e685610d9205c42cd884689db247c2b98ee71cde3fc422784530b1a13b42c39070a0ff08b438f458d8ae63b9c7378ff1089e114c840858d20fd42067ac8da8a0ff114c22a844f00261b2479890729fe315cc7738e6f1fe2163400980730b0e421c6dd907f08b64204833508b85ea46ca843ce6f08ba11642b98ee71fe2161c2c6801300e641a46e090818d923cc6066849b1e6212f247bc5110a1223da7f8c073210116360398ff10b1a420683e845d21013fc622a84530b1a42127c3c1e713a113b6014801909da3a262ab842e9cdf15cc7738e891f0e0334039806d1fe212f4737908708a2115c625908b1cd5421e73790871f0e3d6406684bd21173cc4857508780e601b4743ce7d089639ca737c0cd097a3e1c2c3858d00da314c0398e790d923a1c798844d1cdd41b600c8ca72053188c3644ff19dce01cc0368ff12052415e73c8e6f089a3a1a814cff100e601b48148e6b08ae39f2814c06d205140be039806d18a6312c2258c46a053112c2288e729fe315cc7738e891f0e126c7ac90ae9f0f035c8a14f598052006434a869308653a26039806d1d0a39ec2288e889e8300a400c849909da10ba773c573123e01b4773858902f239922e6c06d005244742e683d29dcf15cc773844f08b601cc2c490809dcf15cc48f858900e63b9c0bc904c9dcf11542c885951dce13ac83a4ee7a0ea004c0148019086610bc34982b08ae7247c2b98ee71eb220ec0368f4102f23dc6733844d1cb93d6641d807302f23d62773c5731dce11547c34ee781ae15dc77345739d1a20ec496807300da3dc42b988e50a2e3cd473c90671fd3116c83f45739fd2247c2b98f7100e605e47ab4fe9923e15cc039806d02f2397a2b9cf7101ae03340398f5520fa12ec2ad857309dd3dc6746883b125a3fa447285170a4a3dc27f4ce8d123e20ec4968f4f00e613ac21289190c1241fc7aace8d107614444964f4f819a12ea48fc91f00da01cc7018f4f01ae3d4422e8f4d1bfb16242bb491f9bfa11542298f531eaa162448f4fa9836a1d326fec06d00de37ec6ff8fa91bfa05fc27e8e049f5301b4703806f03f606142c4806d123e381a4a7c5d31262253a746c50d0afd39d6746844d1ce93e6e2d285c29263180c30489309f1f1a5c8504f8995021bb27c3c453123e42127b8c0d700e615dc83e45f58756052a2f8c5f50cfa17c27b5c0731ebb3d7422e8453209d3d76825845520b53d6629284eb1eaf3d5c22d844f209d3d5e8218455208d3d0e3eb82a09e8313ac292474d80761d34050478383721e0a760cec11f1e06dc7684ec1837206cc76048db8d261b24312861f11b53cf629f85748ae7132c2b94f3590761492798c0290032188430f84309e530fc42374f2781ae009485081a89e4b131c26e48238296060a3fdc7fb1046091c4a0478381421e0c09540c3802a00140614f218c3e1702789c1fb0b010e7e34d839f02493c0e31386c893c70fb44f14ee780e601bc0368e851c3a13f473d4ed38c9a17d241dc3b71076247c7694ed58c6e1b32769c06f00e6416482684fd1ed9247e06b857691331ad406684bb21c2)))) (q (q (ReplayFast.packedGroup 6 0x115422783dd08121d2c2048589079e01c427f90148e97039c01e85050202033403884bb08fe1d2c3da848d1dc6403c3c1c95d0f06129c1f886f90dce3c9423747b580e2401a3a5c0cd097601c424e90068463076c073823105de1bb48f0914b087e10f45434741810a08a41b4843b197d10261ee806d023a01bc204818489d306e40d98ec4881313a42c783cf081213fc1e7845508a64212274c3cf09fe0f3c27487410812114c1ee811d00de01b478981848e8324b427f883a89d30f3c204845308aa1a9a204c40909fa0f3a204c3dd023a01bc036818500da0f3c06b840909d215dc74244e989fe0f3a204c06d0b1e13fc74240a380da028c1e78f7100da028c0388c43055203342748499081223da135c043010a04040ed895d01c61bf437c91790d620844135815088131d041ee811d00de01b420444e987ba0474066806f00da12ec3a084098b2e06221edcf31019a127425d84bd0daa236c36440a3879e03340398455014603840738f571eba3bfc7e5849d0b2e12ea051c3dd007a2c541e7845507ba00f406c80cd00e601c40378063004e1bbc8e28f571eba40047b787410b2e040425d847f091a127482a8eff07e2028c70b82c3057640921e7c07309d20f3c7ab83db09d20f7403983cf081200f406b80cd004a165c25d847f093a3be40708b150dde471405081b1036e069c7d043db89d201cc7ae83cf881213a41ee8073079e1d2c7ea874b07ba13a43da810100e601c41ed845d0f7e403244cc48d2146323421747b580e601bc7b5474b82fe102239ec2cb013d0f6e074807300e201bc7bc900b05de3e1a1e7c3db0e960f3a1edcf4300e63d4a1e7c073023a03340148019079e05fc73784bb085e10c42c984f10d120a442e143cf87b61cf4039806d079e033485887d709811cf606b80cd0abe1cf23a5c0731eb23704354c45b1b41102627483dd00e61aa47e388991f8610243a58fd300e6342403683cf019a11747e88e0909751d2e03987b51fa51026039806f1ebe04040388fbf007a018c01480191da202140708cc90e961bf4050847f05223ee41b482290dde1abc896840902563f3426b842e8e9701cc76880e10e95332603981b119923b02674c1e724c5332601280d7034d22661ee84e90d5201cc0378f5f020201c47df87bf84621bb48af89728f6b116c24e8fcc8e830f7408e806f00da060a354c6a903b601bc03981df1ef613a41ee806d023a1d043b8c58903091d06037807301ce00f406684bb08fe3df422d8f73162a12743778eb1238a2572354c4e907ba039c01e80cd00e633a425d8847098211fc35487410ee21ed424c87bf08b6226437e895d1e1d2266073874b807a1d2a3dfc07300de3c047b9895d02021bf48bc89728f6b11fc073803d00e601b41e780630d921f5c32f87b508b62c5437686ef238a25747798f111e020bbc2468a811e111ed601e8f0f207e257491882308ee30474039806f0d261b147ac8cc91b4231f40ea810103721e0c20987be8e8303342608847097601cc24e8493093e1d0434a86911b4211642928dba8e83039c01e807300da0f3c03186c90fae197c71682fd0e82116c8328f8916291d0617e80e700e6018c83c903f15021dc2354c0cd097613a403983dd00e23fe43548edd093a401422d900c8d5301bc03980711eca04046a080cd097611fc42380e7007a01b41e781b912ba1e0c37e86ff09ae1d04370900b040e149441d86a90ac61b2444c855f0f6938b6835845b210533a627483dd01ce00f47168ce89c1316447044e2d8e961cca674c57b09d2039c10380d70362009403983dd09d233a476081a90a9a06e408e8e2d1e623c0422d8f0e9c5b01bc0398c7d00da0f3c3648595030933a60d981b100e601b41e7811d01ae03340378025003202c42ab849d19d206a473e8da11c5939f606680190162124c2ab807300da0f3c22c8e7d0cee36ec2c485429cfb033400c80b10aae0474037806d1c5b38240c24ce980e601b41e78ce91f56382422c8fac92bb06e44ae4e17811208b43574df38086257607180a09283070c0c2493b808606dc09549198dd21ca246dc02900321554744478983721e22274c4e90af601b4039806f1c2e312c1e783dd023a00a400c89191c5a076c7a085910b2a147c29188db096610bc8368e6b1be6012c0dc80e3040e1cc423c91c51cee120405048db80e601b473e83cf019a12f423f89410c12182c46d893a928301cc0368e7d18960f3c4ae8607056225027a0c91900da01bc0c24ee7808639e60718782923301b4039806f1c2e163c2cb8e7b09f639e2274c91909d1380e34484f49233035c039806d120315dc2b48e7a89d30f7403680731cbe047427489191cfa182477344e9908e033425d807300da01bc70b84e91cf20edc292889b8ab610942fac89b09e913a627d8f5487bb17d4274807300da0f747b88e5e87bb17d41ee807300da24040bc8e029c13165436486bf019a128483684bc920313a42fa890107b93806037806d1bf738542268e1e92032404036844d02f23802480c06d02f238223c0c781162917d67a0845b0bea37ec48080731ea137ee2748dfa9e8b0b2c0514f438b2e211a7a0c07309d217d482183dd02f23d1a791c61f1b4d37ee0398f568beb13a40398f5707ba13a4227845502f23d2a276c029003210bc066851f097513a627483dd02f2) (q (ReplayFast.packedGroup 6 0x7c43c8475b874e31c22fbc0f30eb5041e0338106856b038415a4269810e1ad40458ced219a33ac0448cdf247633741348cf50d0619ec2fb48e58d6a06b40199105004504660fa811891a704e46d742db892e0b6c46988db0165237623d847909960fd427a48db804211e246bc08701122caa469c0d1057600d423c48478612037240fc5a30c3917de2ec85f7086d1f1609d84f48f7f1f143df481b8446166a3e2cafb011602243e2861f0c4a204e46b8c5911b91f163e288d30c4224f449b87f58116022462c47c5928e1fd431487c48ff70edc85a47f595da1fd23e2caed11ad1efe3df881f0c3e206c57688128f7f022c0448c5910351ed61db86328f331a640dd47978d1617ca3cac35f0cda13723c5c78b03191e2607980b48dbf0b140cb40c381861b7a3c1c05d029513a62748d0b1f251e062aa84f08ea715b438b473d8c0e18043058c128df718dc3188bac8d5729045c48127133d19962fc86070c0a2ec229ecbab19c62e921eec03b07b9046608c853c8bcb03b44ec44ed8996151221ec1f5109110ee347873b081316b401b423d847a1aaa1eec0e10ea50f6e68182c0875f0ebc31943d38ab21b5481443cf846a0a0a1bbc50b0a1e2392118c3410cdd028e2ec8dd8802701bc1e78013014608c422984551f0108c6037806d1c36114470f40a380de01b400980a3079e08c41bb817f1c190dde22a806f02fe3d82118c23100260f3c1ee811d03f61024227845507a63d3c1ed843b087a01bc0368377019a01cc038884709821b2432f8eb51ece3e142f881b90bb21f1221ec06f09323dda1edc44f08aa01bc036837707b63dda204c231019a12ec1ee801300de01b42048de3037207ec11883cf023a033421d8847098210f424c8dfa887b01b403780711c1e30a41bb80730d92197c70f85f10ba61f1221dc55f03a9102600983cf00da01bc1bb83db1bf509ae0dc873c8463004c1e783dd04d608c21e9c06f1eb23312135c4550b12165c037826b07a6077c7c143d380de3d82135c4550b2e01bc7b08455089e01bc1358f7700de01b41bb83db1d6909ae073803d0af606e43c0423180de01b40098377079e30a42cc8f311c01035e37e86fb0491018e2ad84f48053010c3c440198e7e09ba009c3cf07ba028c204801304620f4c011817f087600a400c84330a3e148413584ed086211fc06b806d00c60f6c6fa8de50116129c1f8866503b637b407582ef087a13fc8d38df70bca11ba276c07100da0f6c6f4426b803200a4218847f0866135c080807100da010c1358e791c4909ae04a8019005210c423f80d7019a01b4031826b1c5e130425384ed0f06389c67c879703d215dc718478380e601c403686611c6617c44a744ed85de0bf471386611c6910ee3ca80231eb2101c0bf84ed08fe1264212843b00861414080807100da1e647128e4901c61e0a3ccc09500da018c1358e271c5e33e417784a70f2e07a471885891e691e5e031808502023352135c043010a076c071826b12b91e56011817f01ae01c4036806307b613b46fa8de51bd211fc04584a707e2076c3328ded01d60bbc21e84ff234e37dc23785890bc9199627684991eb210ee3eb866487a710241e9823084d7471421e80c7087609aa239c53f03510f4e24684ec8463004c20480a302fe0f741e780cd00e201b4031847307a61e5411881db0f2e12ec23f84930f32391472c8df105de03ac0dc8df3238a10f23ccc0cd0976124c23f81db00da018c1f6804b089a1e6406380bd087a47144ae8df88f33033425d849300da37e406684bb08fe01c4036806304d6392a3cbc17f046215ec2c4879707da012c3da81db00da11fc2498799017a12b43c48df68f3301c403680630f3239041358dec8f33076c03680eb0f121e623cbc06d0f2d1ed601484788b3316442cc4795879e102400983d308e6028c0bf83dd020201c403680630f2a129c3da8e451c56396417781db01d633523dac06d089a38cc226806d1cb61134038806d1c9603ac0ed810100c60bbc66a479580da1e523ccc4ff1bed1e5e27f8e708e971a543a0c6910a490f4e036802901161d0488e83d28e831d04045806d0e96124c3cace6d089a3a0a3a5c0cd00da12ec3ca851f1c121e5c2078c468e8302140368df1089a37e221ec43d248111ce009840901460f3c1ee806d0e9619943308e7500e201cc2f88663076e01b4080807100c60cc414883ab0b921d047258e731c7a17641f6804b04521e642398dda8e8301b422689310ff638ea332c0cd097a13043a085910b2a18a4332474b98b61134623474181b203341d8833c8ccb1734364423180da38ac2268e3280271024051817f079e004c2278455046219941ed8fce8ccb08c41e784550812028c0bf80711f8208c41e783dd007a102405181010cca11540bf80631dae03843a082911f751996118840901460f3c1ee817f0cca1d2a3a6c58909811d2e22a8fc48ccb04043df4231879e115422783dd081203341188591097611fc24c849f0e9908c61e78455089e0f740098409019a018c3a582310f6a211c26088db07b624b43328db10d9124b61ed903a8e9b039c78381b90e99236e06684bb08fe018c22a80d709fe10ec21e826b0aee3c723dac1db01ce00f401480190af6162428f88db0f6a10bc23f878909fe3c7246dc01307b61ed627f907487b73d641ed474b879e) (ReplayFast.packedGroup 6 0x39c03c514d882a4532707c62f1c1d453e50d824714d9360e6c18bcaa25b181c89648fb8c0e10fc2cf88faa29b104c5c151478bf218bc89651458b4618628a1c4070905450610d9130a27f1a24266900e881316ac20450c7848e16da2d6c5ad218d44f67e68036a273107c27a4f718dae3dc289bc24722330d941af811d0cd6446427a5133849a096401b513187623122897c6e70df144b66ae8659058a444288dc399223544ae2ae852b0cfe3b02891c55f22293d5e3678f56a237051c1b65119880e16e2760c13b1d8141063188315208144563108b2ea227181c32b51118b421862887c07301b944362fe8c78a2130ffc0a75107880e3c82881c3ab12a1440620390ff84b6171287dc3b3189143de2b286cca1df03bc02d81d2a1cf1afc3da50e38ad23e0a870c5691075436618a865889130b2424450c9862a18c432d4d33898e34cc53550c784f217ca85fc61f1f3542f63168c68a173187c2e440ef839e074c07780b2a16f18c432b50b3803e00d421750b180aa0a7265bc6930b4a32da856cb870d4942ae12e85c897ab14645ea509f9592144c5534cd1a13e2d42526ca4d149229742898a4e949b293466885191479293651f85171499427e28c8b3ca12b2abc28b8a9ca127032c2604b87970e141c2879092970f2e1c2859094970f2f642888b86a13b430c2f850958a122e8a849c50d1721423e04a848aa10f168c3178618a10717cc2f6827d0c9942063058a42a0f329a43058a44a0eb1afc2e15073811e02340e95071a20a1292836c0f3098141ae18082baa0d304ac8978206a0cf10947d5453188d214c27eac55d1fa9419614386328b0315742b1922b0b02063c8715055876e19ca822c50d0b0140fe2b48e8ca07b18c47bb503b82763e1a817c69d04fe16942f74f5188d23d427aac69d1ea940a62348482a02b04746ed500fa18617ca806c625084a369a7eac5211fa9402e20390d29bf337e415d4f6f862a3dba803c5070fe1401618a865a9fe316942e24feb884a12e27f4c5050fe1305621286251f852e9e60a86050c162e9a60acc150c122eca7f3c057015d3f9631285c09fab04ec27b4fd38a4230c27e8c32905313f3e1238fa89f9b1a742d6868e9f8b15942bf47c58aba1f127e1c5a90b8117d609d85f48d4314143504fa986c63ea42dc4fc1823a06f27dfc54f099613bc64683f500be10c27ddc5a9049e170a7a9c61f1ea53ee62d482510b853eb62038cda9f570fd423c4fa9880e047427a4f939ac61a9408e850509e13e2636787b49ef7187c7bd4f878436075246ac8d506bd3e1603084329f0718f43664f81881e144c7924f7d806a0aea7bdce2f22093de633886750bd93dde2b486cc9eeb358c5684f738b4618f47074c518b92170c2148c509ee30ce41f14f6f84020f627b5c51513393d9e6d3840721a93d962d28f398d3a3ce27b0c2471a153d7e3678f5888fb0cec23e4f578d3a3d5a7aec6091b6d3d6634d8f57874618ca7aac27f1421372e1238736880310046e54f539c5e11e27a8c5a30c7a185a785c5151e153d3e04e848699f333e415d4f4d813a0b427a5c09d09113d2602c80b09e5f0d047974f3984fe17ca2d7c3311e81100e20185ae9e5f09141af466d9e5e3ce40da8eaa89c319b42704f47824e13142704f458a0e301a70dc2011c35360e2628d829e870fec23c4f4184ae0b8a79ec3411e6b13243374f3187922ab2763cec90d963b1a78ecbf70f7533ae3698cea99eb1b5c67a4f138ab6123427784cd09964412787c3b105353c061d0829a9de718143048a469dc71a6c8734edd8c0a18244d24ed78c623b462b686cc9d8b18143038bb4988b156c2138c449d8314842784eb58a3e13ba758c51f0b35232600988c89107004c4414e898066441272dc0db1cb53a0e08e86489cfb1a4436886c89cf30cc41744e75841e0372739c5170d4939be09386489cdb0c2472d4e2f880638ba67cc30119f137e61208df89cb70b0401a91049cb3182c3514e4b97d22e3c722c5110d4939062ff86a29c7b145428b8b9e9c77145428b8ba09c6b07cc08981a89c6703ec2604e2f87ea1702716c5a51c552f9609384c709c12f7e5ef8be49c571a642f64bdf8c6e2f7a713ca3107922872712c6310c7a2eba70fc6310c7a2f8270dc5070b0937d62628df4965f1a445974c5d898a317270bc51509c51e2e3c5818a804f009c06c82c09c1f10fc2ed4e0d8c621b32704c5690b0138061e28b2c9bf71bec5d94df9846e170a6fac12718b937ce0938d6289bf049c26f4df184c6171a6f4c66b06c119a633484dc9bcb27240938be89173004c45c4ddb848a0d926ecc12706c1300e3018c029b9b167430e4da38ad23b52685c12706c9202600988089a13095c2e44cfb8a0a061a67cc3090ccd33d61998acc99db049c6474ceb865a2b32673c10d0295338e09384e299bf07b4112437786ee1a9266ec4df0cdb19b41b04cd586121932668c5130a2a29224c0c0e3130109ae075826a8053038c0144cc98822368a65fc06919f531c6073820683230bec0c8493b820624ea626c0451e892a1e0348e168b1b163473745318c6214c2506c1e51b99276610e8c4c92bb17ec673494f8086283229cc4c90a711c3e17b870e8e1b03ac386470b80761c2a4a3c1f51e7911ce0fa8472926f010c4ae452b876a14aa498c5f918f124b61858cd08f23))) (q (ReplayFast.packedGroup 6 0x436c36485c1093a086c2e640738c3e1a4c03982570662170c1748683014e31ac25d4efd8b4a202634e827f201d0f7607680b28553169c21185c0847317242e185a7085d03661e28a2880e703642ae8abf00e61b541544219904e47cc44040738c3e08e47cd824501b23c8c21185a5157e3eec10c91fb230201c403991c91011086611c82191e4508e611c86d501b2157455f82a9a37a458a11cc61f1f761a4c30f80d90aba0aa41ee91fb1106475435b8abf21223bf42e485c109ea1a2c33e813504713bf6349861f01b2157415483dd23f6220c55f842304324602441c0131105086606c855d157e329c2758218957f187c21590aa87bb1b5c90c91da8553187c1ee8f9b05260a4415480d90aba47c21eec33b0c3e0f7477e8d0701b2157455f4efd8b921704142829123ed220e44183c510b10e4614583909d731a2c33e838a87bb0cec06c855d07ba09740598abfa3a21b548b14833913a180c44243dd86520cec06c861f0b92170c68386890b520a0c2ae813b09e23c9c0ea817d053d036630f869318ce0f747e190ab1e4617242e0868b0cfa169c81080d910661b543338abf0ca120ce5c3861f07ba3c8c81091d50d26319c7e190ab0b9217042d380d90d0619f434582bf07423ae4419812d006e023477e483387423ae43609073047205541c540d98d06414c33e868b048a3f7c36a8667237a194406a80d9047208740968833039a1414089901ba2aa061a419c8330d4a470480d50538dae31ac8ea504ba2921bba810c61f07ba172414882850b8219f434583890c3e0f7485585c9067217042d38683048a3f0c633869318d63f7e84a88091fbe46dc8d980371ddb034c2bb4d338bce1a3a110c22113d10f761ee861f1a65398e0bc8177054134ce34991e690671a9486991ae87bb434430f8c6710663d4c1ee80cf0e921c9c0e890f9230a3bb21eecd3307ba341c731824f23da0e845c38efc9fb709ec3284efd9ea6187c6338525230a3f6c82c86a5231d398e30f876523aa1adc34985c30d1619f4452805507420a8a1eecd330676341c8ee83dc8ecb187c7cd85a504fe472412e876487bb187c1ee825d0b7a0a4c1428291085e32641f98525170e416c82590211dfa398c8298ffd094e11542e980e105ea030a1eec61f03621a4c2e186830d1619f4452805507b934ce419861f18ce481c12285bd19322e1c8c28eed1a65481e349861f0b861a0c345867d114a016c02f821983aa086425d51db8dae12ec067821f01e6476a7efc6a51fbd20ce30f8c670d821aec41991d10976475406580cd1f36169465b827f239209741f99186a3a30cec25d51c98d3a17ca1eec52507422e1c77e83dd20420b247f048338c3e154c360883323aa47247cd48338c3e154c419842f0b4e170c8e4c245212a34ce35291c91a654256526873719a120ce194861f04ba3e6c32886c123a1202640480130e6e20ca668d09519a1366e2158d9aa3ff132c26790f8a3f7157409d9072a3ef1a2c33e8388a3eb191416051f18d261f5a8f7c35721f147b616091eb81a212ea8f3cc6b0d6a474e23d8022a2d31c243f851638276087428f859b039a04642785037869e32e219fc33f06d940c62859162a04b3f8c77f82c92049406e5ad8b4b081e2d3a80bc423099a13d27efd169078a40c27ecc61f0b85119e80b84671fb13f6e8109037058e3bf277ac09323a53bb630f8c671ea645ba76cced920363bd41648fde9db33b6416282cb1dd93b6676c82c71fb5479633f900ea2cf06948b351dd86020af28edc6c9244e07428ecc5770a8d475e06784baa3ab12ec8becdcf0ccd40c68be8b12a027373c25d4fb580c217027bfc237057d14a67bf90131f6a14a481842cd855a0b328e5c2ad165517362e681d103aa023c8e5810d00be008c8e9c3f5006d466e8cd8af50a2e2c328cdc515233547462af861f0cce473607e84baa32b46544e742b38c260aca8e5c035223b447401151c986be47cc1a08a82a38f15b42b48bf0a36347cc58f5095a12a14648d851c3819e15e28e0d199078a45f6262917d09b946fe1c4816d072146f62598ca6a3770ab416851b78aa646da8dcd0590d9641728dbc4d3034a11e42a451b388f245ba8d8ca99153a145455351af962647cc52751ad8d3a461c3474a9582222a528d5c3030bdd46861e28a70a33f15a4594519b8a322bc28cccb5b078a2c4a8cbc38d022e1a3a8caca2f055a29aa8c9c5c30d160daa099c133006d46464f8851513dd463e2b48a08a3170d441a980369b37108c6cd518786aa461a3a4c05b0e9146264fa8a090a26280a8c3c357006d46162b885530a92068c2bb4d9b828e366a54acaef07a22a528c1c1a50a91366e6cd837106a200da107cb370c7a2cca0d0c1a1025a083c0e651818aba424401b813509e131ae2ac8c6a9a67292c52e8a4f1a66294a8b4d16916cd45fe0ea81d3041e43e28becb131616103c57f43dd9cc60f7477e509f82720dca668d09f156d2b865708b4b16b6144c5b34ae199a2145c28a8b4095132b841e88a8882230f241e28a82821f043c088868e9e4f157479384f09ceb086473a517783a205cc0e951758abe262a8b7c5530a8545b61d28388a2d32d3c5b18b5b1f022d2a8b3c4d30a89459612b82e6a2c7144459e51618a1614445c2515d94da181c52451578bfa30728aac2950309454e1d38c48a2a3) (q (ReplayFast.packedGroup 6 0x21aa1a3c25305c5047e1a3811f06c10ad691882b4a497359404d50c18a7e4302117c229045e0d7a924c66b06bd491e22c8db0a48b471449b5243893a10b2539c0f3093a29ca91fc6930d221a5c5308127138148f61119130a4731af43618666a46f26ec0938bd8a3131a4434a8b869e8b1a5c3488695149a1a4c8c482471e8a2f7291ac6930d2a1d12917c6930d221a549175233971218145c7522f97ba2fa43038b90a45b09148f95229865209ec150496f8d2a25ba3b0c01f0ec1489e1308f9aa44b095c31382e8a443095c90fc6270b8548762ad842509dd383e3008e0e96e300ec5b84345868a0d828f8d1f106d1486e34a86b50a9e1b22834c10103b641a2907c54d0ab206a21eec04f07b93e2e02c8ca68b9b189c2e64ebda41e3e2c75e52198c4a172290bc55d09e948561ca886ea4270244184918ca41f06e475e4ae985f609ca548cae907a22a4283dc0e100f1404618482c0a0130e6c7c6c27f05353cde2ad84f69e5b1b4428e90dc9d9f3b3c80485cf20213b3e2e985d120f53afe75f81b703663b3a75fcebf03723e32766cea51e5a06d479b4ebd9d9a06cc75e4f8b836e3e2a906c9450ffa091c4134787918e3b54461420d81c606e449b87870419035e02282cb01ae3132104c2090dc21d5a904c4a70421481e2468faa9cf739ec2968e76a40b0f5403b51f1a47e0c6a8f6c0fd0979479e1f884a70881476e06784bca3ab1b642aa851f031a166c0c284f1073a371e0fb8dc6a36f00748db51d183ea069a8e0c089010e3aea8dcc5bd20e9065611582c50329006617a8018863f3a6c74a831f1d3146de0198430a36700d401983590e7546be24e85e498ff1b640fd83b107c91dce1fd814e801f1dcc220800f002a1c7a543c61f18fd00665438018a31f0ec419683e3230b1afc171511b82820dca83ac06104cd40de35f8da6a04b0eb412d836b13731a0434590750c650fe61d583f8936f462c01b812f06d90fe630f825b1f7642a42e1836f07f2017c0978036936b1ad42a98b2e932b1a5c81b4979869e446a4b2c99512ca26ec1cf897907a2261a4b2d025136e25944da8e41137126d630f9211136940964b289950f3226ec812861f136a26748d786a2a04b26544b289b90f3240944da90cb8c4a12e2812c9bb0c0a1a8c4dd421384260f824b2c965132925b612d916692cb46144b2918f204a26e44b689bb0d46390430289b71f3626d24b6c799076604944db86810cfa432c2e1896d136a091c2fc8fe2a04b463c78789b506724614812899d235f17f430489b70f3226ea812c9650d4626ec1d98449054647e48124f0f86721b5c85f86670ca20c2c787518f848a463c4db91b313721b5c19c91af137648444da825b12da0d7c1a083e3073625e28d7c339235d46ce8c789b7048a39044dd91b3126226d28d9c24504b625b41cf873712f1463e3cc89bb0d46463c4dc860b1339463e19c898707a225e41cd827f070e48141f04acd86721b5c5665185865a46144da91af231e26ea8d7c3b30da60f8a8c7c6a30c1226728c2c32d04ae0b8c22489bb0d46170c2d289b70c062672224c79907660e7c224829aa3030e748bac21b07c145c61c990eca2cf0e4c437516380c23bd28aac52d1f2943862ec85d1209d1ace1f7804d0d652dc60328b70a1b71a1485a86cf0981412e01e81030366039c0cd904b00f142ae08181d90335218622c848110c142562be81df18e142160898472a0fb236c0584713807a1c4a82cc0f70b1212ea276c54f09d9415e133829c987b30f40c15053848a0a72810c3a1070d1c9625782290e49309e2ae8c26a037406c87988b8907720ec2b488b8a03722e487088c89fbf3fe47e1c4ff1ffd09ae021826a9f7302b48ba4ec18aba3b027bdc6271a1121ae312886a989b039462649d98da227624a7c0e3129d3c9e2a991669d0b189c7dc44858a9e1212090c69b0da20e940904e3d80ce45c2648c6d91921012615780488e4b176439280a2993712cc23c481b80a643922fad18b1605173612b8f9a8aeb017c21745298a3e1e021bbc51f10350d3671e8b8d0a322f5a053c0db0c9901ce30f807304b60eac8c940738c3e01cc05380ad04ae39e2053c0730966029a186c08d0126129210cc58d20ad054e842907d08aa3a12053c0730abe187c05384250be9029e05383771191029e03984290c3e3eec10c85c10d121a2c2d380a702a600dc06985770699029e30f82190b82169c34586891f7601cc05384290abe41c40468037025a2e1c2e6812d0c3e17042d3855f20e2172408981c30a4a406a10cc0730852187c7dd842104321a24345830d02a63bd401b808f14fd054e2af812d22ce069408d81530aed0c3610c85a50c3e3eec0d8830d01a6035432885750a4a2e1c29483a1237114a6069857501aa023c15f8d1905060aac294430d970e187c03982190b7a1084628867d0d16029c24e84b50342037418683a104f625060aa838c8b9b046c0aa830d8d4a2a5210cc61f0b860c341228219048a1a9452691f323350c3603984290c3e3eec2108037025a157c18684d3034a29fc64d81d2861b01cc214861f1f76108401b85c3057e1a4c2928f7b025a157c01186c9061a12740e9430d825a044c2e68189030e0a2414981c3061917361488287052a2504186c55f03aa197c1868e748853187c21490aa814f157c30f86930dae) (ReplayFast.packedGroup 6 0xaac1d6869902e218cc13f86bf0da21b3c2bb8e770c9a094c142882f10ea0f14451482f8efe215c43388790fb615a4820477f8efe20ba465c09700ea118c4658881072a0d3c13f893305420a7c3fe830f048a0b344ad4463812e01d406a8463120235244558d4b1bee09fc5b88c6f0be137de04b84631a961ff44808d49115622041cd8075003600b44a98df706720a8c1338a8712b618b4705c5a31bc537de04b846312a6352c3fe888112c2256c6f3c5a30c5e378e15686189a97240404b84631a9222ac1cd8075011a0cb46b29225054225844a2827f0bf2254a6a4c09708c6381a5b8c01b005a1a7413f8ead20ad29be13f869d0f2e2842480c09708c6232a44ec08d01223522231c46305562404231877f878a1dfa231c463055603540698093011e1a6c7ac83a31ebe38dc36086d10c9a15dc2a3889d1bee29bc1e2886c94df1804049808d0106024404786371f3a3ec47648fb305ee0f3425380e116e1227604788a9113a224c44786370aca3eda231c2ab076e118c480869b1ebe38dc454889d0c022212480c82f10ad118e2318823878a200a231c0750196118c7af81210981118e06a82ab076e02440168d1910461a641418651053e09144808a6f08c5240639b884a9047034c065808d0056006c04786110c66148c29086c122ee089441142ab873e345a0b8c69921d205c204bc2ab1c16025a422c865055a243a231cde30ba2173c7f74097812e352c3878463055602444ad89530ffa240444082ad07422112480c0971a961c3c3fe895b11020ab44808de7050e3942480c08d01220a3c4804e238c3e3c3a70ec3e11bdb058c1c34de39bc640b26a5c463055603540488d4b073e0ce4196895b12a6220432589610ffa0ab43178e57205a0a346f1c5d31fe5352e23182ab012e02446a5895b12a6378c19887fd11020ab46f6828d052e21126f6c0d50122394c2e786511cad378e06a80cb011a024470e833c9a970354065808d01223d647af86bf22ca0cf2422cfed0ba64072231c2ab1eca025a155c0970556169423192210135118e6f188448557025c6a58ded01aa194423182ab24a137b604680911bda387631391649bdb0a4c14b80d50196026c19e861f0b8619f487488449bd71a048414de7811a02446f58e1d1bce0b146f64e1d858e0b2471c4e119e5e170a6a5cd4b012d118e06a8651005a0a0c2318e469bc70354716864d0c3e1b3c6b444638ba6118a6b4c5a50d3217cc8328f9a9a97352c1e2877f1a97352c42b8d4b105f0f444174d4b811a02446b4809a9197345c422c8ab10a20f04440470f811a02446b44097812e378c38789451196181c4b088512496393a3cbc6810f2d1c3e70886cf01aa00b41db8633216a05f434c816b02ee0a0c92588450e1e17f441b885b07822212422c08d011e073442287c31a9621a270cce950b663a7a70ac54d0a91384670883b70d0a424a708c5232125378e6f18e0b9ebe3d6436890929bc725146f189610bf2254c34e827f02e1378e6f18e07878a22026f1c95b01aa006c048802d11560ce46b288810ffa0ab46f1920d04ce40244a986510c7a3f726f1c8ab012e454c0b7917092030a2423340979202025c6f1895310da0e7c1e2889c9bc724046f185f91c0e2584705839b1ee1382e44083c51155381e1cf8f5f115237de1e288789bc72514434839f078a225a480c09705562402665c0d50ca1118e06a865108c529be1de880d90ae1dfe1e4882a88c7035401682830126392404884631c9a173c4a442ab855621341e888748557346406a802d0506024432882ab08c6174c387c84b07a221b2231ce3f0c263932155c0d5005a0a0c0498e191c923b3c1bd884a833b0354326417181aa3b4a0a9c1b5040d025e480806b01260234041802f00360244047880d1cd6346473d8a6f02a6382c6f18e111c3a386429684ad07e2025c237847f090210c470a409785ee14b41de877f0efa01fc3a7872b08c628340ce809700221c3a0a9c2ab03ce172c0358093011a020c048808f09fe3a046fb8e231caa129c1de82f702a61dbc8d191492352332c07181b71c6205c4703415381263a041f884a7005e006c22084fd089a054c7388521086539ee34c8eed0da2162486e42ab8d3203540698093011e18cc36086d10d9e19342bb85471ca2024c04782ab1d02388c74583bd1ba139460488e509cef0354065808d01220a8c173833c9cd71a641d18e36901b20341d0880d10a20ec4727c3c911552036406869d1c6d203642883c911560234048880d013538de13f85f30d160e22710c7f912ae0ab443c4deb9bd638dc1658e4e9203494c710895b0122394c0498e770c2639fc4a280d51202193425988e124b2232c2088e6a9c43023c71080911ca6024c73b80d501a61a641db8e7aa4a7494c92d83b724a9496e4a285fd11954966017801b11c210d42348d4f122d24060698901125d49560478e210122394c0498e7701aa034c92a8e7b8c661b0436886cf0c9a15dc2a38e7f1cf6184c487525581aa00b434d86510506391e73f85d11c8d494e4a983b71cbd49460488e53012639dc73f861312b638b44a44c518c4a3142780c27f06623c02927c623165d380e2ad84251c0621aa926c2e705d2009e013919ca3a300cc2688a7f23a2150a4c5c41f08ea262a6f8c627085637c2078c2e701e202c2918c5a904a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186433583bf032646043d645ed812e182c4564467812e182c11281ab0bfe0354065833d110a0c54233885b059a0f0412284e90fa620e2274c6251f36230a0d5c1ab012d119e04b82d108ce2ddc4664467812e02644a283d903f617fc30582d1011a023c233855f03a1119e06a80930056006c048814b08ce192c47787c9024e3362233c5a50f5a3f94458840717c90f0e3f987c9103221b40c991ca85a7025c4ab85ff12910b464a980cb0979089604b8225118e17fc2e688c2844b025c301860b0b9a25320d5c60b0fc5034e4ab860b1189026606a80cb0356034c6a7814110ca228c447822509d2240448987930fa6243c3f3833d1a320262112c0d31a9e025c3d080d30356096c33640d383560f0c4b080d2839304e483940d38bda034c16887de81a717b404b81ab0392119c069830f0f2208941d580970f0e352c04e82d28f0f233446c885d059a0f0412288390f0e3182169c3ab0126023c16782d30a9a15241e4867f0d1a1e741c4827f16d6208a169c2d3048a0b3c90a879d07b20f0410088668f3b2134156882a8f23025c0d581c908ce034c18788cf0f72027442282ce88cf04e468d88e711d5034e2f68097044a0b4406983c50f4d0b461e287da844b2ddc44540d381a617b40e48093011e08942a685470ac2119c04e82d10d9a0f146e8848685a302340488ee507ae0b42233c3c510b90b4604680910f223b2a112c1c9119e02740d58865011a024442283c105a220fc122822481a7025c0698d4b0f71034e3ce8245035617b404680910f7a034c449892710ce0ab41e08843044b0e5c23340d383560f0c2f680970f3a09143de80d3019608940468091107a080444587ab0a2a3b640bc817705451ef604b87e50f861f7a3cec5ed012e1ef43f287df0f3a1f0e78587ea8f7b06ac0e483c30bda034c0658225012e1ef442787c3107b20f42c2484f98de1ee23dec8d1124e219c3de809d23751f0e100888710ae3d322f6c1ab07860ea436b83e306720f0e0e481ab012e035406585ed0f261f0c19e87d31a32203c30588c510b622143f18099812602340418091011e0c546a182ad20323e647b48ee508ca0784082809907860f0471e480f915221e41e0884e8fa70e5c1a78b6a8f87232c2f6c0971a6a17b44518787823a31722f6c869078a225a0e4c09703921a92274c1ab1202189412d880e83930724274808f012615442a385610bd913a604b88e30a2e22d20e4c0970fa612cc68f41ab811a00ac00d808f03560724274814b0f86154c0e845ed811e024c2a486890cfe025c06a802f218619342f687870c06182c4a6482f9bee025a411c097105e22f43018934901f025c48089131f3617fc48547c3901e06ac08e87c289d3025c6a787a11a9e06ac08e880f09d2376c336cd4f012e42fc336890a89d3353c27441c98356025c411821d039204ec3bf88eb9a3e1a92411c1ab023a00ac00d814b1a9e203c3e1c64910c906ae0d587c3012e353c411883d0d49239e046808f198d20f6285850f11cd208e049808f0a9a163c2a34815812e1824305893e900f025c463860511791f4e2a884b30efd1f0e04b8d8d0d4913a63e180968357025c0d584e90f87244c30588b489d306ac04b84e90f43241430488b489d306ac40780970f423634046808f039a1ee4274851f21e623fa3d0c08d011e07343dc890f102a238a336c603116906ae046808f039a06ac33687c30f4220746a28823100e35943e982ad10052056093896c8f871f0c40a470f86621c3a40ac0971a9e2dc4477860311611f0e04b90bf048a1f0c04b8d4f1b091f0e046808f039a353c6a5896d024e3af41d08737107919b6046808f039a353c04b8d7b1a9e06ac04b87c3102a049c3364815a262208c40347c39a9e025c62e866d91d6182445841ab9a9e023404781cd012e03543368d351a92181440a87c3035624e26a4c08d011e073406a882112ae06ac3e7466d9a9e023404781cd01aa19b441089570f9e23d40d5cd450356049c3098e068cdb353c046808f039a025c06a85ff1a92192c3e4894911de20646a281ab0c26049c3364d49812e182c6a4885a9c0f19343364df796ee1f926a5cd4f1af5352604b860b011a023c0e687ad0b4a35146a483431a8a353c9108d4b055a37644784d4b9a9e37643f24d49903a488415687d2923b1fe4710891d11bd254e31289529a6b025c47a860511d531be6a787b316e32ddc04b47ab91461eac42b8d44914745c4170485790ae25845b882ad11452dc68a987de92c3023404886231a69248e04680911a692476049808d0122023c04e8eeb1d7611a40c9887489d313a476648bb812e22ec30186091246247412d90be8357024c046808f035625847c881b91d851e36122878c92db25846a280d5011a023c309866d06ca091485f865092c3024c046808f03563caa4a9c55b084a0c324a2c0971042182c4054901812e244c3028904901b006c016880c912f025c44b8605115121a604b88690c0a21e2465c96d05c120be04b86090bf6230a406c33104cd1dfe0698093011e4762231c2ad2221025e04b802f21850aae198866682e318a4850409788c605c4155877f08c605c41ca809712a622ac4b689450bf23dc44b0477f88c605c470382ab869e0e5434d8ee307160584876417188c60b84406846305c21dfa04bc463012e01d406a80d31196) (ReplayFast.packedGroup 6 0x431400291210de621942e58ae8818f1984260400f818e0ae474b81d7044e3a842e9845505f6003a113c46b1d46089c75380c7063612c692b884c8637022c15c8e9723c232fa063c0cf017a089c75384ad09523a8475183fb018e116c74f848d23ae326c25e40c7817a089c75384ad1d42031c900422785723a5c0eb84b0818f452c06382b91d2e0c6c2e5908b04de3a6411380db05810c6e05e82b91d2e075c18d8ea7096307dc9318e8e863712a43b98ea28573217c15c82c581d603a4749881d1bc10ae606d8e9d051e0a1c6f08e9510d21bd48b582c51d1e07bc74986df032e3a6416182b8858b3a7414782f11bc221a437a916b0e763a9c8f080650e720a1c74a886700a2457c258885b1d563a4c2b5831b09fe0b14750863b1d3115ae0eb81ef03da21747478e9119860f1c1e08087033e15ac8d448678dda21a4433484f85e6213a434cea910be03a44f5871b1d3e11543b58ea08e731fcc39c486580fa116c22a8e9f214e3a8239cce950e72217a42ec1ef03da217239cc8451bc200fc1ba80e91d3a0e04747873910c9217642e8e8e8e7707c439d4867908a3782258c8450962021c432ce9103da1cee42d8e928963378417f885b1d2607b40f88e911d4e12c4432803f1d2a0a1439d80e91d3521960f88ea709620bfc03381d722b603a442fc8571d35216e42b885a90bb1ab4748485b81b63a6c6f083d705e2039c3f98e9523e20b0c16282b91d31215e1458e9c909f1954190473b810e075c39d9266909b1dac74f471f8e3e08440028f1a909703f474d473b807e20e226ac071070a1a3c39d811721221352422c28f1d39210e22d814f07e63a7a124c2490d7303dc6f04249845609142f48ea11d52172c06f803f08aa01e451386ef1d4603f435c8e9b058a09249038e18907f3a8c3b98ea0907b115475448399d3a0a1c74a48378362069a419c1dd05e208421ffc2f507fe1f7e0b28e9c85eb05b474e410985de0bd474d81091d310ffe0aa815707fe03dc06943ff82ae01bc1ba8ea518ca318c3ef8de1031a0e041c1837f1d2e20cc75083ff218520ce05e80c708a6129c2578ea31d56024c06e83091d3208b4401826c905f3a741c08e9690571cec65e48238ba63aa2410c01104d920760bd8e9c90333a6c40ac2971d39203e162831c901b0e0474e444588d63a82139c08920fd028e13984452296000478d40158bb212bc8d191e9088200540514807852a3a72401d14b24011ffe2c785768ff71c6c6f047f993a23a3a3f9c2871d391fae74e87e782d205b46f084531d491f8e0518ea08fbf05a474e47db832e08261eb81dd04111f3e3108daa8f93188c19883468f873af46b747bd9c022dba3dcc7b9151e0f4457347b987920f1453d47b395220f241e28a7c8f570f3c15147a7951a0f4457247a181ce08123cecb5b1332049c51c47938f263af4799479387ae3af479f479187da32d23c3cddd1b8217646a6443580c210d2387c0e11a4d19b602b814a8bcf017c0a5453b901a0b9a274c1e10e561b8444f819a89cf139c2e885d31b89139e6a885cf1a81131e02d923488cf07d429d913a878703cc24f84ba86f310446544359878a0f2453c42e18b662e22169c3c923410b4636787fa844b44cc1b741ab820a1bf437c86ff22f2014437086ad225206620b7c5230ae1026e64c842c813300d4219409782de026c04b869f00e606ac30f80990036089412d83ab215242fc2e1840705a61a2c1b7811d028208e425988bb2176385c10087b2844b089404b816f01361a7c4a984b32159089604b81ab05c2089416983c9106e180c425422585c2026404b816f0136006c0178f23085e42fc1228d550c3e032c015802d1a320d6486183790cfe089484e862d07860d9435282d1023a14143c043c38ffe0f444014225850a179c11243798b4a1a4c756868f050e0a2427384e503110b860b7802f1dfa025c0d5816f01361a7c039870f01320b4c170860307862522170c3c510b50b4e4198096844b199c36a84ba8357026c0b7861f0d26035436b8a871aaa48f489886c90ca23c8c24c872682df025c0d58609044a1f8c0d582d3012e1824442801b005a08940b7835b04ce06ac12380970c12026c19c882320121cdc41b416f85a6025c0d586090136208c442880b11460b841d49153067209fc0b782a085a7025c11281ab0c1200bc41187e310b623141569111078218b441b827f21390896112809a85a347cc87b8866844b0cc444e41ab812e391445e409b8136205440340d3831a25ec0c2409b8132025c06a80cb0126023404882d1044a034c23f809b11ea255c3fc84c708d2247471087cf1dd60b4c41081ab0596406419e83791a220474692892a85a704e44698379101d06ae04d91f310f1026e04c8097044a034c0d584690bfe0b4416984e908ce0c3c04d82ad059a1874122859d2286171204dc09b0fe5119e04b860b08ce0ab43f145ed84fe0a82274c09705a2089406981ab05a60354065833d08ce0ab44174467813211a404980912136195480c42d396ee217a04dc0d50136193481741ab85a6026416888f1012e06ac203850b1e4906ae2d290ff1fe2207412291f310e9034e04b80d30356237c46382d111ea026404b86030a2e253479285a5080e3f920d5c225012e182c0d584670bda216c04b860b0bfe13a41228099055a026c166830f0caa)) (q (ReplayFast.packedGroup 6 0x452c00a87f31d2d028e00180df00922c546f04071800615ac0248de1010e3a440458ea30002001c74781e70006037c00783d712fe0da40d886f308e61b847538569041500962c590c0800b000c4258025010e3a440058375000e3a3c00180491bc2003c00280fb1d260f5c41b9222804b0dd40038e8f03ce000c06f80491bc2019410891a90e5e45e40038e8f03ce000c0248de1001e001407d80fd1d263a6c35683d71d2220dc3d04007801e00140ad882f000e3a8441180251d360bbc0248de1000e3a84007800502b60ffc00180df0fd6030a012c0fd0005001e17a800f000a056c1ff83750006037c0248de118ca318c07d80fd1d26063474d838107060dfc74b910905de07742e580a28007031405e8ea30116000c0128ea10b96111a001c0710006001c74b82ef0092378416280650e3d031600281eb03ba3a9c3ff8e92817b009422240718006001c74b82ef058a01246f080bd001e001408a4025801e001403880c5004a04561ff815a80e301246f08003058a001c74b82ef1046065475440258006001c74b82ef0092378416280051d1e00942e58ea9032a12b475387ff022d009600180071d2e0bbc0248de1058a01940128eab0bb212bc21b871e804b3a3c00180071d2e01246f082c5000a3aa42e98455086e1c547538117004a3a64401908a804b22fc9094007804a0c1c74c830b1d56000c16280491bc23aa432a87f31d2a1d6400386130eaa3a8c8f0920713d63a7a012c0711d52001404b80dc800f0bb440740039d363aa40128003012e00142e885d31d563a84182910e8007000c0248de100e23a5c037800705f602f2001c115012e01246f080050322089c74b85f1233a037474c80032116452c37684b0844f025c0028d3e8323009408a8eab012e01246f0800505fa467406e8e990006422c8a586ed03223a842578194832301246f088430321065622a80c2822b025c08a419180921fea064c2f32351012640c88071d520124755809700da03dc00280dd1d2a0324754865505d6207474985d1045209bc8f4819080933aa404b806d01ee001406e82c5061e2074749830b06123a5c74c83d7100e3a5414d831f032a01241bd8226817b3a3c0f387f8800f025c1628e9b000a01d400187071d42039c7498e8f09fa3a940bf8e9c800737841628e9b017a0c1418183011d563a5c74c85d12116000c7508455000d000e6f080e71d261f7c74782c51d360c0c74b837b060a3aac2e883011d32422c8a586ed0e86431405c8151000601f422d884c84db115465a424983be33f20cfd2631d2d045e0028577029a1dc208ac00500d30c148b9400f801e3a3c03482b91d4103264228e9680d300cc861402590ae3a5a00ac37b04d9003e01980c90642003c00a8eab06163a5c1848e99045a0924012882304dd009600780151d560c2c74b806902263a441848e99077a0c1474d82c5004a021c12480ff00661cfc8f491490dbe46a2064c00f002a3aac1858e9706123a6411683051d360b140898e91022e04541248c6518c6172c2ef8ea104e603241374015801e005474d830106063a6474b819f0e7e0adc2e5908a856f067c39f800f002a3a6c1818e9706023a6411687e30066053a0cfc1131d22003c00a8e9b06023a641de83031d2e08b4012824901fe00cc8da9149056e067c30986b8802b0c6c75080151d2e003c019827d029d0c6e2558de100ca044c74882c5004a021c12484af13aa45ac2f083d706351786162884f1d5112ae0898e91001e005474b83071d320ef440e8e9307ae0b140ca82891d29005601985e3058a009403481131d22021c12491a90066430c75087eb0029009608981e31d21003e012872b001e12ac0898e910bc23a5c08b81150062319463185eb0b96177c750863b04e7078c12480ff00660ef413986df833e129c35cc527220a3a8a2f5c651001d0c860a78ea0804b003c12485e11d2e12ac0158025000a03743ab8743006203ec8b98e931d360f5c19086530c9e172c845863a8957009401580050955003e012802b000a003c255c0df01b9003e75585eb095600cc0a78ea11d3a178474b85d900d2044c74880870492078c8d491e1234605a43f3800f1bc112ae25784ab107d17ae2e58eab02263a440f185e11d2e092401882c11d3209cc01985e3895e430c75045e1901a045c08a803118ca318c14185e11d42178c2f5868e8c770b0474c45e1804a00ac00280dd0d7200ac012800501ba037c6318c65022e045401882830bc23aac25785cb02263a4404382490c7620f4378463b8056009400280dd03b215ae07d8e928573001427f8ea709fa0ae2124c56b04923aac179885e849315ac1758025005600c400280dd05823a641768e9b0c76092441c463b8676192a2f0c5e11a6515ae74b802502130014084431b8fbe3a4a003c74722961dd43768441000e01f2159c2f905650ae66fe8ea4844f05a4747400f80f2001c2204005801e3a6c00288151bc1003e0028de11d52033c11384c10af6003c32a8eab06360ae474b82ef1d3a0ae474b80db052a3a54114826f0b96193a18dc81d1d2603ac0eb87430dc20f5c10542278ca6003e15c8e97000a378475488071d2a08a440e8e93001e06463aa870c801f0ae474b82ef23d209bc2e585d3088e3a82002cea905723a5c00780e71d2607bc0f68e8f1d220dec42e81910e46) (q (ReplayFast.packedGroup 6 0x1a340a08aeb0752097c00984f5242e018c2a781ad0c2a096c12c80b7017a2cb457f8b0b131a2c7c4f284110ac602747828001214a3afa05ec14115d6096c490868d002613d42a784f30a0a097c7e28af31c0a2c5a009c3a9028218540a08aeb00c20ea48768d1712420d4c44980bd0b7600dc00983828b7705045758061080e248434687f908462c1c07789e11952262205ec14115d60184203825f075243b468b89210d0214ac1a9868d112602f44f2887d006e1fe40778b0b1952263205ec50f01790e0e42c8036817b0ea40a08aeb017a2cd47b88afc81df05041d490ed0aba03bc10d81d504cb32b41c140bd880e091405e425f875205048768d1712421a042958aeb048a0d4c44988b91652097c0308af5006e108c5908609080e16ea12fc3a912421a340a08353117243b468b8aeb0d0214ac5948af504be00dc3fc8b05048a09946168b21082202f2132c3a91172050457589210d1a43b4340852b1652345c57a825f10d60d4c90b89870d8e00dc3fc8b0513be02dc04e826505522c82132c60908223c1a12fc10904ca097c0308059160a2c844ef92170822261c04e8ef691270d44490488f8c4a226a38fc69b0e3d222e2ae84f6910f18bc32b48859672181c57f4879974e305c7628c1e90eb023c87a486f8d2a2e1c6e944d58d7a0fa21c2c3850d1e1352436c08501163b0a435d09109e921a603584af2349219e40784f28eab48ec172468f8d6a1a3c269c4d309a200da3a3c37b032e0bc43a3875490cb033c2bb48478122211a42fcb811776104c5e1485d819e13023c7c6950f1d216e83b902b0c2641ba42bd06321c24002427c03d01ce2c52426c08905da46a2425c0fd0981211604480851dd110f608c843d08ce13c2421c6810d1617ba41fc51f1d061e0241ec18f11ba152241cc2451e0120de12b8331217220be53982e8904700cc010814a904343442f3481d9de645722c2c40f0a26138c2c281b909150bee8db881485ef0bec17b8fec90373b744df48198d161a04343868d1a0648ec80885ee902b069c2a44501899215b4280480f826204fc01b415383b2054a2dbc54f0b6d20360ec904a85fb010417e48078a9e262a401c47523a11c6e074871a8ff7088c8ea47718d121dc236cc4a71e51031e07e80c686ef1b641bb456f8da615ba15bc6d7056d0f0e2c383c2801f03f400747f98ab644e23f9c08d224908ee11d91b88fd700ec83d47e7836642aa109c39d04251f8e2a78c388fbf02148e047cf83e6445a3d5c67b0d06191c2f986b5219a008a3d0c06d10351e461ab91968f0b1a642f7477189a247922d7c6270b5d0d561aa8fcc8ecb0fcc1fe84f48eb315a45c947578f560a8202ec05d21c9054e07181528e8f45e48f4882112e50fde02a91af093a1d2412b8431085a0fdc613474386122c6a39ec0e51966027a39dc44d0f211ce628590d28c730fcc2184313862618e432c4715861e197229ec53d14b215a438a857e8e47188c4b7471f8a4236e238ac53d14b21434522421f866e087c1f446f58d2635fa378c23720211b7e34c8f9b050e3ab235cc6d10c651ab628f8c268ccb0e6c62a463b8b4a21aa29ec53d0db228dc1e28a2c8bc71a642d28f9b20ca403a2efc6370cad14f62f1853d14d2195c31b8a630bbe29ac29185eb8d3243722f1c53d0bc241e453545e18a460edc34245df8a7a29a472c8a448b6f12149038c388adf1a6486f456b8d263c0a29ec53d14d63914522453d8a460b421c7c4c5071d12c63b28f2286ef15541bb41958d2a0652104c0eb041112ae313832d1e81032636b80c8892b018404cc09904cd11ce2398c1d0c7a307a239c6310c6e306a222c55b09dd0ffe2cb872687330ef47f6422d873221ba00cc22d00310f8e1b586810c1d0e5e142866687070f740c14381a49216da1bfc41309c50da68fb85ee84130824386432183b6081a155c6cf05550c7e2868fc4834f069c0d681f50a8500c6018803521663144219431b80be1e12183c39d1a390bf622c909523c6454217ac1030e250b162548cd6844b0eac2aa814109e21a3426684cf04490ae61a7899522790ade311921a84e704340d4426f80ae02c212ac39921d90016002873d04aa18243018c1084ab1cf460c85b10e7a455a11ac04701c606d4666819a8453188c3e742278756427a0cfc6210daa42620cac6d51211064631182551cf1045e2668808822b171434583708213109c0314107869e0e5c09e836e81f7094c90a40f3892611ea06fc56917d903362b48bee81930ccc1f140c58c4618a425e40c3880e11847dc40bd8c1216ea051c6c10d7e1294038c0f3015d012607580c880730dec083913515d1005636081d4801f0c14330833c800f124c46d8ca6800b14f44ae8665176d000e24a8d06800300040018e9705e2217a001c001000603340844001800603ec00080051d46003c2224005800e3a3c02484a90009003e0038e8f0006012425680fb000b045c7534001800e3a3c00180df009237840f3819f10be000c06f80491bc2001c74781e7033e00140038e8f03ce01246f080650006037c00082110dda005474f8071007200fc74a82350006034406680cb0092378400782830b9600dc77a83f31d463a842b78ea880e3001c74781e700923784032800301be00048ad40158092378402080a28003001c7478001001a01c474a80a30dda) (ReplayFast.packedGroup 6 0xe143018517135911f62e0868b0cfa28421c6c13f04ba187c08d8097050a0a4c148847d071a3c844108156871b1a2c33e88c902b20e321b7c13f00da0df425986d50c3e172411c805506de199c7ed829c86df04fc30f832906761724036869f00e612cc11c80550236208404b80dd0742055e0ab836e86fb1a7479185a504fe12c4210900e86df08540c1418994560f1451a411b9f76025c1ca834f04b642a42e1836f0b4e04dc2ba406d827e187c7dd837d00da1a7c03980970742219c4b782a9157e22c440788b9006e055408d8c2b030e06240408cde92df1a7c856496d973a31d45c549618a2e2f52433d013150d20ae7a482e48baf0aa404b85c10d1216a44334443812e110a25ac693012e23244158f20888700dc46484211e410df609f869f0c3e42b41b3c0970552109444785c10b52203a15cc4b501b901b634f813f00e6187c79190bf057201842d2869d012e01b4154900f11720a040a480371162203c47285d680db01842d2869d0d26025c859842f18ce14945c383f31d5a0a242218cb706ce01b41be8188857304fc79185a50842202209fc96d027e0ae44b0896f0c0625023c4c4470f123be24b7ce451749046636a811892db0ae409f86090bf62d141e28af892c32da43018b4292bb2ddc5c549578c12300a4a6c2010ad2160a490c3f5101d084e2a686c8827f248409f833904260e741f0894d24520c2c6f6494d812e231c1f049498ada2faa49cc15d070d24861cd813f0672232e36b87d50ccd22b6265854f112f2054086854882931a5445888ca826f052409b481d8ab6207427884ef083e203a40ec55b099a22c4407842709ed206e2bb81f50a91017602e84f48ee3018485842b9857204fa1b4c4610fc50ae61d0827f0d3a025c50883871086055c32280dd08fa02042f6413f8d3e001409f82b90d3e09fc34e881d069e28420d6c10d035904fe3b882b90c0a0da4304827f0d3a025c1d083571bea2e3c28f81170a5223b409f840910120fcc8e4477186d20ae43048771129224823b8c2b90c0a206a1b4c2b90bf618141b490f318110da615c86050c122e8413f83a106d114ce07e833c826f04dc01b42b992ae25744b0860b129a1a7c4cf889705722e541bbc4c90ada14ca15cc94d127209fc04b86b50ee20ddc15c88ad246525863058b4312830f1457b42b98d3a09fc1d083570d2e041c15c435786ae25024a6c94d12bb1a7c002494d929a255e7228ba8929b24e43058b771712252608b86ac86d31a747bb862d06d124e68798938928b055401b493f84ee093414f410784b2041a49ccb9b0c16301249ac6c709dd24ae1d88c54924f0ec4648492196ee48ca48ecdf31491243e6ec8b909217088c61a488391062b3416949099ed6266a0cfc21d13d20f4c0cf8f8a8eb315b43ac443d87a22a9a1bbc54f09960ddc28f843d0a923c4c7df48839106241655383d115fd220e351889707a2220c54f49018ab208740e787cf030d0e161c2899a85a70b4c54282d307a22b7247fcd03057d23d6265854f226d23c652185379b9627ca0c9c4690992064c29b48efa3e62bfa475c7371509239e8798a3e91c743cc5ce42258a3e0892009c141002504260848036865f0c8c19780dc85bf075402d82de91bf43cc5d0450f8a1e28fa46cc8b104f2403a44bc89715fd045e344811682331574356813b0a3e08742cd8119039d234663a8b9a870b142c4d3406d80da0e12435c06d10d5211e036884690eb01b443a468f80da1a3a269c06d09a5219e036886680bb01b402e480f80da203a23ec06d08f908960368224806301b4018440980da102215cc06d0571233e036917a905701b441548cd80da458a034c06d00d1232e03691ac919301b462048c780da46321fcc06d07f117d603685f4918b01b44db48c380da39d245fc06d1de922f6036918a917701b46cd48b980da461a45ac06d18a110ee036843a81bb01b406e403780da00da458c06d212122b63558c5c915343cc4f848a3824e43c244fd19b15fd22760c782a51655226e1238380912f2bdc3028afc912718a405682e691072a943028aa68557188c155483b972245345d5444592d6091c4cf433589062e02192c41f088904ce0368143026501be03680ad0b760c9419a855f193e21d40e9406d910601b41d9806d00de20ea43ec5a31c1d21661f6841a80db23246158883076201b480d426184c2189c8c947f987523242037c52300db220c037806d0446062a3d0c63d222117562a78c8a8b7702b431482e88707077c1034147828e485c346836c86f3147c47640ef89961752009c3b10d2a248457583830b761a34343868106a6141428f801322661e840378c3d1171004e00983b121da0de456680ef0ff2181430583d1153d1fe63fc83d1159d1fe630483d1154903be1bc83b121da0e0c2908acd002603bc3fc860707a22b6a3fcc3830a42216455346a19746181c60740ef80260ec430a83830a422bac12c89210d1a1fe4077851f10f90de61d8861515d60964490868d0ff203bc1c185210a3e004c350837910fb301c5e28a0f138232a420384f50a9e35d45fa437992421a343fc8aeb04b20ec430a80ef07061484876885913ae2aac4be8379154d21661e880128d431a841c145bb8282228a1c1c14112421a34278855b0a52097e25c80bd8e4e44c2009c3a919222484340852b06a6)))) (q (q (ReplayFast.packedGroup 6 0x17ec5208abf012e187c7dd88b10552046c1be8e4511cd0df6722806d0d3e20541be446d868211b42618f9286fb0df441585ec86fb17b41a684890aaa0df47c986890e6e09147ec44899c8a12248798b9e89133914285837d06820d3427a86a506c211b4282811d09861cdc64684f3080e175c45487a50912207a3d2c46921e62e4a2ebd0f316fd0df61a685ed0c3e0aa404b8abf1f7622c408d806d1c8a0df2285c50b0bd913d6722834d04ca01b45508bad13e626841a084f50c3e1e945c086a50a0a0d8408e8c8d172e175c417c469080e3d2a3d2c06d04ca391428584f480bb109402e46fb84ca1e944ab45b78aaa3e4a285c61f06ce0d36132806d0d3e0d3437d850b11060de428788bb04ae20bc26c85b7065a217c2ff889f87922d2242fc2650a1e20de1e48b448b6f189c2db482f84ca37cc287450b8df6142c036869f102b01cc441450b869a1bec132850b171617ec4158b888a170d3440a850a9057188c41b48158daa188c13283310966199c6e783b910560b8a285c34d0c461bec132896d0bf60cc428588d08df70d3413286090c16180c37d8c1117c2189c12b85170b92101c8698be08df70d3413288151ce61bea40ac6230c061824739883717b51bee31186030c122f6c19882570b6f16ec17480ab0471142e6848257105d13d655088f117490d76207885e869b0d3427a86a506ba142c51e435d84ca0d742878515068222ec6ec84d9125616dc2ff83c1169116de1e08b4489b326842ff89a486bb01b434f888300e60d7457883d115310d7637d824521723f64203859d09c213641ae866e8a2b16dc2ff8af88a1f01b455085ff154913d61a6826500da182c30186a50a2e115c27a8b1115662f842598bbb195226b41e0914116a90d36132806d0d3e143c44186a52322334444f834d102a0f045709141117638ec28a85ff17392056156869f149a01b46688341121225b46ec85ff0b460f045c78619102a2b8245dcb8b0bfe2e3a40ac62d150d143e132860312c21a92132c2650b9a17b21bed0f315390996722896b00da1a7c441826506fa096c287437d86fa25ac3ad826486fb391434f806d12d609942ae88830b4a239c352850521123e4c09d84cd111610ac40a426592d60df44bd82651c8a1a7c4b5806d110640344c186a507921c22287c09711763fc2132c96b0a1e3914036869f110640341d882648a1f25ac722806d0d3e220c09b837d9c8a143c4b5898700da1a7c44186a50a0a0df42aa813e86fb39144b5855500da1a7c441900d080e0df44b58e4500da1a7c4418423085616944c4450f930e1a942878e45048a25fa287ce4512d601b434f88830b4a3fc47cd842b08461b1c2878989902a3e4a4c3c96b1c8a01b434f8883201a260e55189d312ea2a5c04e848719521184234840715361754265854f0a9204740c781bc915b22b4646497f8e6e239a4bdc097044925ce03688d98d3e220a3c7c6290f1d205604b867f11b11d6e28f813b102a222a113c25b044d04de04b83570eb643f42118351026d25be12d911a84cb157409d821b03aa09940e7496b8bda17342f6896b04b6089c4b58b771c8a17b42d290ff04b63e6c3128b7d080e25cc4f7496b96ee39140368a99147a3cbc5bb8e4513de28f40368a99068217b47f88f9b080e1b1c312896f12d625ec1b0811d102925ae4b586a492df101c51e89ef12de24ac4bdcb7d12e732a44cd496f96fa1a941b08ca90916242408e80951f0d25ae34f8cd115c20f0444f4815843a1d244f446fb9a161cdc4ba46878a9a20522f6c06d0d3e3914441419f8d2e440c09c82270d0e067a2e2c6d50ccd0f960b9817907c916de598860315f905262d28097055217048078281029113d64f786031401133e18282a088fb10847f2438d8b4a3ab41f9900e8293108c0a4437986f217fc8404379948e180c532435784b60e3209fc09708fa0de4277406d86ae25ac09f806d08463bf42ff860b175a1bec7068f771da215845ce8b970a3e16da036c13f00da25ac1ab85ff0c16025c26786fb1eee13d45ce825d049e155428f88b109dd133e34980970b4a09fc81781171012435c2e087ab1306029c1aa80210d8e0374435830502f205dc2f64135831e472a02ec55d0c4a223c90c813500b90de626684cf0f250d5e03683570c8e25ac09f8097074217143018bb30c7a0de42158423214e3ddc8288ba10ba6400c13b84b086f301b42e28603176618f44b5813f012e13d412e824f11623ddc1bc8ba08b8b01b41ab8e45175d13d604b85c50b921a242d385a90d8e203c27a496b96ee25ac30585ff06ae2e2a4b5c06d06ae2ddc5f08603171d24d68b7899686af01b409f8097205e260c05380dd060a1a7413f8ead0b4a025c1d0835705361e4c1f98fe509791e4e12e824f006d1e067cd8fbb04ba00da258c8b1023511f62e285c90d1224d21c6c0970b8a04542d385a9026d05262d2842b02910e164c184c08237203c294406d827e01b408d861f05522afc04b8fbb11620e146158780870b025c407437d939628ec654896a80bb0aa434980970b821a24341867d00b9046e34f813f00e6187c41b811a86df19f41ab88c8823704fc036869f00e60df4259836f04ba1b5430f80b7071a199c316811b247a194406d827b08fa4344410902112f60a840b1816b0d4a40c41c28793241e31a42cd43858d3e) (q (ReplayFast.packedGroup 6 0xb9e3408b0284a7206c8b741ad9996046a0cec7db204a06b4078830312a21a343458ec1085a10140ce85f483f3034432741af860a0cf20d6c0f112a21a040d690e91b8637ac32341ad81e204e40d684bb0e4e02040c641ad81e2024c08d83f5028e149209bc6030c122f6a078c13712661a2c910813712661a041ab8611026e24cc1bf8303026e03c4314861512660d4412983570a8a20540d68673098605cc0bb816102de06bc173829f03f21fca078c13704a60d5c49983510c2a0c0c2c683e30d7e03c416080d101b609bc926458d826e094c30a893306ae0c0c419825300e21afc26180f08a8b148c39c437f86a218541298177050503c607882e286af04dc00982532236185408e88830f7206441ab837e86e71fe44018bdc86d7336c40c4137826e325c3ed4357952a145c0c8ca89078a0f2453a4137802615143ed902503221cd487485050d021a64460836b023a09141ab90f1026d0d5e38a82d28323004c3ed90250f72004c16980130fb60644339882f048a217a181c25919e506463ed902506060d5c2828373049a096440a858d032215fa181c5450fb6004c1ab830306e60914169885fa21a1eca1b9c7db0a8a0d5c181837306d620ce0bb835105050c0e812869900e2424c181824d04b2231440a85ab0a66028c3a283851c5514ce2d590cd21050c0e009837302ee0a8c14f83030a650d5e3ed84b921d21a64812854500260d5a141c2a305060a7a1abc35705a520be1b586810c2120666c18be6902b1744244802b1189200e207841317891fe6208841317791f6e00987a585522a522a2c01302820db4346868105522a5429084f10d82183a1d3c545074e152a3d0c56918151bee309887884271ad410943578f721ecc37d859f0b6a3324209835715520f045a647398da20f8a38ac7b318f21bee3d985fd0f71033e06d80cf0679174624485510efe00da066c5d1019907a60f48fa48bff24e41f045fb8aee15122e8c56901be17e44a4458d95860f44590457381fa1f5c25e4219843216342b986fa84870af412140a9897211ac25280a9098104962ae855f0859004e009812488f338946fd43e587ca17442e9905087cb3fe42e79002824b2b3409243a99fae3b6c1648fec874f123c23c41258ff20e9c1d485fb024a0f941b9811d055217fa1f2c3a90bf60494292825b10f21c52092c3a70da6190c092868107ca230238ac3a720b50ea615483a88417039c10546fb8b1a3a1a359c68b08091a7e55085f9153d0ea63fc83a88cf3001483143a9875219e434f8525170e0e14318905c8d3f2edc81f8c0e8cf30ea433c8642819b15b406646798da60ea433c868106da05cc42583e88cf31b4c1d486328cd306d47d045ffa1e22f9a2fdc5fb171a141c5cf45fb8a1214345eb43af882619a42da40718d320eba02cce0312a610942ad8625202e41c402c886b246201c2055c13b01550f6e2dd889306020f6a2f6c4070915175e2928ffc8a77380c212923104c621aa172c6230122023429d82e48b6f0eac64045ad820600622c2c0cb01aa0cf228ac4250ba902ae10e855903aa02ac64f86ad0a3e36fc445450f9a36156410e86ad0276147c0ea81cf111632b42158425030a22c474283dc8a1724a456387cc89eb1c542dd44f3855a1e82141c303050513a621292188063038401844d9872a24fa261c6791031007e016801e894711f445a44898aa2200a23ec5a708f911b6043886c820b041427441ab83c606aa018c04710c1007e00f8030888703ac41943f981d61f6a1bec08b0d65004e1d3896f00250de617482e706460b021b3d0110be10d5e209841116010d368ee829a866b128c4f442a9822a1a8a132c22303190986196890a844f0634085818a844b025c33f85ad116106462b48948827f02ac0c840a5814a064209bcb0f15620f045a940df8ada037a099c33905460a841e7830b1195046e0998259049a046a099c36b06e6050c45e411b826622f41b641158d3e099408d813f000a0984132813f02361a7c0028227022a17fc09f822504ca143c09b8b490782145209bc2250236099434f813f000a43f409b868b1176440439c411584ca089409f84d90d3e001408d8bad13e60aa45c0825b1e9e32a42308469080e2e5c85490ff022a1b1c34488968553089409f826502361a7c002825b243210944ae422584ca04fc34f800502360894130c3ab04c10896132813f02361a7c00282270c1604fc301826514261a7c002811b012e270c1548c091ce608945f042a98c16180c1548bc70b0a32a45f0840706ad0aa6305860304b648642128e7317c104fe08d813f012e0cd209fc973055204fc4bd811a855304fc08d86fb012e187c1548abf117a0fe209fc11b012e04fc19ac25b1fb21a2c1fc413f827e180c304826517b62f0c28b838e827f12cc31086fb0236025c2148fbb08860d4c1fc411b84ca046c1bc834d1c8a01b434f8883027e189c12b85c9084a101c91086890a1e0cd42ff90f30b6e2e8219acbad17023e4c2a7833508d22e5a09fc34d027e1d6c1be413f869a0df42aa82651c8a046c1bc850f027e17fc2368bb2827f0d341be855506ce3914132811b09b20de4287806d0d3e220c5d689f317021a947c98505099604fc4178b9686fb3914132811b11c617fc46f43679c8a01b434f8883069a18941b3411b86fa39141a682651486) (ReplayFast.packedGroup 6 0x190c2828523072a2e822dbcce1176103261d980c88b5704cc321817d21f5163634c90e68b171a647c44367876e0d9a131cb4b078a2bfa06cc0d9146109461318251006d0e4633e868b07223ae22a2c06b0116129c8d442ef85de2452038c06100e108de11b801504cd14ce12285b88a2b04ec10e89e889df1484760867f0c210d367bf834c89b31a246f888b0899f0a9484344cd8aaa147c25888b1084613ba261cd151215125e23a84968853187c7dd842908fa00da24bc339150e194413d811b2451101660a840488eb1a74791827f0719101623e880f111d10062d2847d10110c9e8178401064e1932200c27f0b4a1a74349902f0f561e448e48f8d0f260fcc3ea85c087f718042ef43e98d3618cc35f8da71f361adc2d2869104fe3ab43c883f30f250f8e5f1812713890eb684b91fe8757280c0938968818736cc0618616872b2af4704438b8a421c7c36086b70d22132c2428c8d184e0d544908896870f1afc1f4436d88d61dac25241f983f206ba1acc54f06b10dae29090ea86cf1484339431f97620c7c6054359899617ea18fc31f17f50d3e2908ee285031a7445c91bf07160a044a2406f848a04740374347a4760e22186c01b005e10cc186433581b61942084c6b50d2a132c2448355101e0422192cd5d0a790a66171923b05310c6e73381071dfd0c0e14585ee83d30c0c0f48f5a860707840f28f6c814f029c03442b5865a06461d8819084ef147c78988ac84b71d8483a4259813a11a478b42538b3e431a126c0f7097904e61db81388487133419242358d2221ba116c1d90469084e410818483930e740c8c21b07d1050e31e8e0a82830e6c064413d8aba40ea097d23b23ee487a08dc39d1c39041e15a877881f70b4c21f87b281e31b5410940d59652141c58940598a2a0162066c8b10a51028e30383ae802b005419a834f1ea901c602d8378802b00541d6902500e2028c2af833512f23d7c34d8daf045a04740a1824d0126072408d86110c8e141407880cd21e202a2066c57120c6033483040a3802a0eb481280710d2e0cd407d834f0d3603540a08107025e3d6430886b70d8205dc18d84d90145035600a82550669005600a80d481e3157c269847504a50356267825b066a0e541b38071092e047409e824d04b212cc5c3881501aa03c40c8413d892e0474267825b066a03ec1a7839506ce01c41818b8701aa0644097813d01e2174413b836d0cfa0d1c12140f1a1e203c2181c4b300e1096e1b38013066a03ec299824504b60c0c1e28b33165a24c459c4191935e323c4dd40f197a635d45ec40d59626323c59440a38d7e028c18680f080e301c400ac3ab11a60052049c69b0d7101c61d5801501261a6c8128071069e1a5c2028533049a096409080d50d823d6206ac77f09a60d64347409386ce01c41d5801501f6041c05b81910fa610b42018497025e14cc122824d1efe024c1b5868709a6035404b895b0ca2216a1b5c403170e0dac1fd434782be0e1a049c77307c6024a0c8c071075600541a781410b6e0642049cbc51382283c60980931756027421f8ee880e30eac00a80711ebe048425c40718756005407d83670a66096c261834700e210042fe89c5179232a450a45338756485400a44cf8282125a261c347080210445e48bcb0bfa3dca200c33f0801125e1d58405a1da0052201c373107510067688b9887f72f144e08a0f1e9a024e0498c168323132c2a781910ba90f8e2dc8cdb0b3e306a1c2c3c113c90c0e5bd8b6f06062dd2121cfd104850dfe259852486db0d3c1c44367866a0d7603686a286b3100c44b43578c6e43621a9c3590f4d0d1e60b8bc518263d445fa433f976a18f45d8433587560052181cb79228e27b217dd23b06cd0b9e13c829c833f13c40cec67f227d064646e82fa828f14244d741398a421cd209bc373026e180c1ae40f1880200da049cb2d055a283a00ac0f1002a067c07880150126346c08d40938126005407886970fb64094368814709a2084c22381390c2a0db4315868108ea183c8b782e70b160cd209cc13901e1051e3ed801501e204e42918900812703c44a8801501e2156434683530272427c10e81cf195a060c0c3828910861e5c04980a721f216248b7401581e2005408d81c90552157c2a991fb028e0c0c25c4147922e238449788f91f02241200ac01301e2005418187a480e3367c6d98c1a802b004c25c801508fa051c20387b30f7201c42fe82d2828f03c40a384b908fa005400982a9152a1ecc3dc81910b3e067426290f1067e19ba054ce1f17bd01c63dc8d9f0f65005600a84b901e2004c1548a950b56157c715807107e61afc054433f823a0cfa173c68d0d6506b635a8dde833b14141738610802b03c40ce809300460dfc078819d0126005408d802d0122346449681c90d8e1b042a98923055206b4038895b122e23843fe88811aa6214200ac19d006a24b400a87db0e6a43a4340869906da19440bb84ce802b067401a892d01e21f6c3238cd50c9a01c4339830505421afc1a3813907ba05f400a409381260fec08d419d81e206741ab802306ff0e14310865f1f1d0d5e0788093023600d4808819d06ae1f2423a80330abe04e4003917e86af03c4049811b08ea00cc326864706160d5c1bf86990a650dfe00986db0f563e3a1abc55f092e04e48bf419d81e21f6c0ce8303a1d2))) (q (ReplayFast.packedGroup 6 0x3fdc225804709a609bc76d82431ff612040e58f6302be390c01887eb0dda13e4373815d1ffe1b647de81f70d45090e269804704de3b6c0868ffd0e4a07060868ffd04163fdc023815f1c8613e47ff90850381072e08681ca841704347fe8047025a15ec3b58ff914e63b6c10582431c861fac37984f909fa1b847ff8f630b1e07dc7de815310923e52105c76b1ff2043439c8ffc838f005441141b594e63b6a086c12d038e0bf40868ff700be13ac1f987450aea155c312836c821b043409681771c860bf476d803b01c215ec2cb85910b123ef47ff81df0c9e3fec25483ef090206d47ca8727041609cc321877a84e70f547fd80471a7234ec237852704e60f5c7fa87d7019d1c9e3998643a3c21de20dac1b50c85193e23581c6821b0b0c096804702ee390c17e8edb0076071c2bd85970b2216247de8fff03be26040da8f9508d6430c086859587fa069a17ec12d09a6011c1378fe70c5234e469d8598838f3fe409685890f263ffa02bc4ff1ec5011e2ca8ff7008e3b6c0e38fbd038a3e540ec812d036215ec02b8e4301ce0bf202bc0471db6015c09684d31a7234ec0bb8ffd02be3d8c32780b307a612f2327cd391a76128485787268b2b011c3278eda82e717dc2cc404782e63ef43d08e43008e3fdc096855909a634e469d87811ffa13ac2ca8599093610b437a84bc8f0303840d8857b0ed63fe422987eb0f021bca3d3c4ff1ff105ce09681730b1e165c7ff84fb1ff91e860238ff70487090c1f6c76b1ff1090e0af8f6302ee072e27e8ffc808f04b402380e30cd9011e09680471ffa072c7b18177036215ec72185971f7a090c19041cb808e072a17ec20704871eac399404787da3d8c02387a103833e54096857b08b21fac37986e102a605747de404787da3d8c0d881c11f7a090c7fc844b008e11fc2408ffb02be390c17e8fff0a7e11ea023c04704521e860af8e42848707047de8047036204b42bd824308fe1e82121c1c11f7a011c0d8812d0af6090c3d0c0a10dfe1e0637081dd040d0fb627e8ff9025a011c0d8857b07da028437f86e1064219b610e8fbc87db12043d0424389023d0c7fd42298fd6038442941cb82c23ff2085c10b002a19b20b9c15d1ec505be1378eda825b05bc09681731f7904b60b781771c8604b47fb81cb04861a1c1144243825a3fdc269847f04de1e0476d4229825a3fdc11483ed0f4d08a60b781771c8604b47fb804101ce01e437786dd0a0a0474878841a839707ec121816f09a634ec0bb8e4301ce1ee43d981cb098208a459747b3825a3fdc0b781771c8601040d887b28f7304b47fb816f02ee390c02081b1038a1ece76d878101421bf43d5d1e124ae40023c0c4d308fe12048eb91eb119e3fea121c16f04861492378c46f08fe12ea096c12d02df090c7fe8b8709a60b44260412d8486134c29285e7091a04b426086cf0c6619fc0b7412d82c23d8c0968fde82df05bc2bb81f514fd179e26984ba8baf11e43239002825b017c1218d391a761d1409685e7214e16940878699170e175a2f3c0150bcd04b6378812d0486017c3a283f3085e18943c0814e8f4f3fe41f787a188d63fea121c4d3048612ea3c9c4ff02c23d8a3c8c4f91ff91d0e3928ff88e3f0b2c083424388fe090c0b9871f1f791c9e27d8ffe8e4b13f47b142438486156c392815f21861c9a39cc45120011c9e7b18ffd09fa3fe2392c4d31a7234ec47b471f89ae05dc2758e431fee1a1c073804100f21bbc36e885908363fe41f590c28e2b0b0c16382cb1fda3dfc7eb46f1812e400235ccff51f7a0f844c746b3901a3e52351c1b50a4e09cc7ca468f83b61a360b58f628d131154800468788b640022ffc70f189a0b0c1638fd70b771d0c7f644d381ee03f415044a3996232bc36440c38b42030a193c39b064d125e323906283a722740e9446389a6460c01b43e38d3645b2053c0a70b761bc46cb43ad88fa1e4c251432b815a189c12b8e8506f10c7e365858284ef2ccc13b83c516e90c1e8e986c884ef09dc56b83d1166509de183831f142a1b04599827711a6299c1a1821b06c204740e7818f2396306a18fc277065a4602183c30704ef09dc59980150c92299a13bcb3304ee0054533832b142a0c7c111839d138a04741f187fb0a5247e41d6431f97920d0c4e28361195204741f184070baa0c7a1d6c3ad1d790cae0a0839d04ee324425c42779666306c00a8a67065617fc2318c13142a0ab413b839b204e125c323446388c6285224bc39b092d1a0632390268bff00545338b3304ee47cc122918e865711cc195814114290cae3168b3323e6091c5438c1284ef09dc60e86d70bfe0cac90545ff84ee30740a082bc84ef0b5413b8a6685ab48ec8b8839322ce0b542ff4277983618c459989c5068637645f1837717f609dc3d086cc8cdf37a430c465181ce1d7a327c05b011a12745398749025a04ec21688c92441193629f84768c870fbc24082c5225e0282315c4bb07a6476a30ac615148617e452046158c0e180452f433787620cdc19c8c550981184621c8611051a0a4c1f28fe320021c9483146119cd2173c733460f85522b6a301c5270ae117ee0da8efe87570eac4e745d18bf6174408a8bb68bf717443518bb68beb0ecc62a45d18ba217d45a480130da60c1c1b58a47134a2e3c093864915f917d61e28afc8ba32a9444f86d3076e) (q (ReplayFast.packedGroup 6 0x3fda050c11908c202847ff858f128d04662358ffd02c61d0a089cffd09f2071a050ce4301c202847fd40cd80623cec0f781f30d663ef2050cffd1c86028404c80311e7600f42698d391a7611fc249848f091a124476d8ff708b201e411486ef036206e40db91c51f7a3e5466f83df1fea17fc365900281433ff40188f3b1c8600f42bd809908fe124c2468f3709663b6c7fb845909b601e42e8870f0dde1bcc13286dd0dc62cf420e851b062a181432e40999ffa13e47a18ff8804f40040138e4301420a7a013d001012e0b0c04a803109a6015401383a905360c0404c833d044631fc7de4099860212cc3318df9085a1d840664027804e325c02a900105860a4c7fa82c71fda08dc2df85c5200619542bd8115041219b44e440278586009c14980991fe9009e2bd82c3012a00c479d84d307520a6c0138661001e476c10a83d508fe08347de40a1808e027e22a83ec8137027c04d9000813f3f5c1658ff5012a0ea4801803109a60c0404f86630966028414f811900aa08e4216409f86020b0c2e8833d044218c44d1409b80623cec02180471fae400c04d8ff5012a027c1d4830105860af2050c2c3002a37e4222409f80623cec02180471fae400c04d8ff501420cc4194809f05f20af47f640a180623cec02180471fae400c04d884b1fe9027e7eb80311e76010c198832912c60af47f6809f0b621cb49038d6a813f34e469d81250fad026e16582f30caa1cf2023c0311e76010c10b8e4305263fd4023900305e6195438a873c808f085c72182931fea03940188f3b0086011c37c809f0586026616385ba808f085c72182931fea039404b808509a6011c04c82570136130425d8429091a10840898ffb1ec6019c8618ff905e2079c904409b831e3fd407280311e76010c269857b0136037443a81f31f7a0f8435c8f6303b20f5c0d1906915162cfa04dc57b06123fb4163896307f219b204cc06109a634e469d80a1013210b43a2849b1ff2026c32f810d098242bc7ff409980620262050c49909761554216409b9a7234ec36440998ed63fe40868fff03ea15dc6c88578808f014410b8e4305263fd4072824500623cec02180470586092c04f8701025245ac329831d05da3fb48fa83b8808f00c479d8f9500a2085c72182931fea039400a8061048a010c04a809b08fe028437e86e90e0a24ec26b8129008e0262094c0311e76010c7ca81030dfa1ba409486ff0dc2134c260857b02a63ef431f816323e607a40cc40478b62194c023409b802a08ec1498061012e00c4269824d04b612ec30f824f099a319c217809b07e638547fc810d1ffe42940e686b8842f025c0188f3b0086134c03a80e104521fac385847f0dda1bcc161876d0dc247f47fa826d00d219840d78cff03ae0f5410b82051f7909b680192071ff609b47fc83f3213a429a136c3f104d906ae0188f3b008606ac050427382c63d8a116c48d025a0ffc7de41e380623cec0db81030dda01440f1819a83b700c479d8f95036e390c081846b1aee1fac376805103c6066c293847a83b300c479d81b900863d8c08081db03b21ba409584d7045a11fc49b80290df215ec28386e71ffa149491586d91ff2190422382438d9e0d2a116cf6303b600c479d81fb045a3fdc24080290af6179a116cf6300621dac0c38ff920b23f0a0ecc0311e7606e407184d30dfa1ccc49b832108fe090a0b7c47f08c2123424982731fee3b6c37f86e103b23e54235816e83b300c479d810302a64234116416f82de07d429f8d3082df3fe40868ffe825b3fe42698d391a7604b40ec8e4320b212f425d8fff02de3b6c02780b307a617920ecc12d1ff200c479d84d301ce076437686f30eda1b8415381b1037241f476d42a789a60a9c7fb82fd097e400439d90030cc2077413742fd8af6162410381df1ffd0a9e26983f50c9a12ec7ff857b07050766018884f1e7504b67fc81fb00623cec7ca8103036607640968e43007a039c15387330e6247848a48079033607946bb42a783f63fe40968e4301ce00c479d8f9503b206cc2698207048715ec25d412d9f2a00c4269905909763ffc2c8812d1db6013c0e780b0841700c479d81b302063ff4105875d1c86090c7fb427380623cec23f8493046724dc76d404989a600c479d8729046601247fa8027073101260188f3b02060764394819b0a4e134c4678273200601248668ff880930764043806b095e0122139c30504df07047fa424387ea015444c420b80623cec07382f51fee1dac8518ff90a4e114c40641e58a4e428a0e5c1fb006233ea0e3c46b1ff107060758b0882df15ec0b78fbd0b2e1e420b7c085095a01ac0188f3b09a6077c07181b90ebe0bac46781f300ad04b60188f3b00860214256806b0af6040c0f281b709f23ff42cb8fbd01c6054c4c0875f0e620b0c1759149033608cc29382a708ee3df47f6410d89f213fc3468ffc808f0454306403180623fe486180311ff2082c0868047025a0ff447681c682bf3ff40aec4572001042e0209150806304347fe8725025a00c4105810d090a135c7fb8ffd0896011c2bd84d302ba38d47de8f9502be390c02080e700f21bbc37986dd0dc221640a9847f02dd00c602380311db6072c0858f62806304347fe8725006204b410584b3021a3ff47fb844b02be07047218ffb01c2129c4f185cb0bad00c60868ffd0416) (ReplayFast.packedGroup 6 0x24d48f74051820606cc296875d009324643f34027801e3fdc0048561004a3fec0188f3b09a60bac0138e43008e3fe48618447005e0ff406e80491ffa02e46ea867309b607cc7ca854b0a5a45845e94049804e390c0238ff9218600840128ffb1a7234ec0b5804903b23b6c17882ff1fea400c0b980c68093009c721800902d63d8c05d80251ff6003c7fb83ef00623cec0d9852d020a1f9c3be8051058a1cbc23f82fd0bcd011e0868008804f003c7fb8687001e01d417580311fee00240fd84d3008e3fe4861802f01ba009c0c1404781760bac0128ffb095210e44f185cb05e23fd44de83e52001009e0128ffb03e64554066400f8012009c00780471c86027c800404787da05ac7fe8739001f003c7fe80471f2a023c02481f301e600947fd800900623cec2698065007a039c03c86ed04920bac06e4049804e0022023c00f1ffa00240128ffb00623cec296880d1c8605ac013cf6309fe0fb2007c00f0012077c0188f3b09a634e469d85050afa01247218027040e038c76d8a73093a0fdc3a4862b008d009e69d8731238a009c53984d31a7212740188f3b0012077c007857d0092390c3a4862b0a0a0fdc023c08d065e0a6a013c1fb0062141479d8009001e15f40c38edb129e009c0e6808f03e6011c0188f3b129e003c7eb809b04d601a47fa4027804e2672024c03d22a2478c638400f80623cec0d881b9036900267ff8049004a3fec00484a71ff2003c7fe80311e761dac7fb84db017207dc22390c30ce600cc6ea9001172201b40ad40b9806207ec0c3401182323b6a007cffd0ed605747fb400980923ff4004800f024a3fda007c0491ffa0574004c009200607740248ffd1ffe00947fd808b00623cec26980111c8600f4073915101721bbc37982f105ee47143708ff5108e003c0fa8edb1f2a0b5c0d982f50e923fda008c009200601247ff81fb0062134c096815100220bdc094884682a301240358ff91ffa00c479d876b21863fdc6ea84db115d04b67ff804903f600c407180eb1db63fd40468069025307dc0c340119ffe002480181dd004a3fec04580311e76134c92089d5042247148b5872f001e3b6c046804f002206c40d980af1f2a0b0c0fa80dd060a065c7fa401183ba00947fd808b04221cbc3af81c10af6031c7fa400f83ba00c479d81b9129e070410282c31fea0f54007400983ba00947fd808b00623cec31682ff00123fdc0088edb0086038c0dc812901721dac7fc806b07e221a454086110e5e09ba05cc065017104a60048ff700923ff4092c76b0e723fe205cd15922a100460048ff71ffe134c69c8d3b0e92127406290af0975002617f81dd00923ff40128ffb011600c479d840709b602e4721801100ce00247b181191db60494094847f0bca222c4574129804a3fec1f780311e76012c20d87630ed21b9c03d846f0256149c0d881b31c6a3e52092c04902bd04662408ee6802301247fe815d0021042e9229240802300947fd808b00923ff40ee82ff0172390c0188f3b09b6101c7ff801101c603ac76d8ff5009e17dc800829307863f5c2e484f705c100460128ffb0116077417f80b91c860fbc0188f3b09b6012c8d4924115021ba43b391b50e5e106c23f84811db6013c2f283dd03620b0c0e0875d1fea004467782b31fd902e6032845901ce45640854047808e4002050c70d08861d42024c0b91ffe01247fc811901423fda08ccfff0b12134c25d847f017200947fd80491ff200c479d849d1db6038c0dc811902d604947b141198d12390a05ccfff00623cec26980b90232390c01e80e700f21bbc8e28589097611fc24e82328233134c05c816b1ec600947fd80311e76162425d847f093a3b6c0718128817300947fd80491ff20fc425381190882162405c80e701d63fd40638610817300947fd80491ff2129c1f88ff70b1202e4398871d0dde00c479d804b00d6022c26980791c861a3c92082eb02d63d8c0808151025a023406e81f51f2a0f1c8ef412d89a600c479d8ff7009600947fd80491ff2129c1f8858901721bbc03c8e4302d63d8c25d847f1db604a60dc81258356076208cc0251ff601247fc83f1094e1dbc2c480b9a34e00947fd84d3097611fc301846e809300c426980488133206c2b840498b1212ec26090c3088e15c42a8876504861492012c46b01723b6c0128fbd00623cec0dc80991fee012c024812d08fe05bc7218d77045102e624980b88227019c0328f6301e705ac72140b9804a3ef4024846b0259009602480251db6124c1ff4025813201240be802508d635da012c0310092026479d80251f2a06dc0be8e431fee012c114847f03b5009602481671ec600947ff846b0f4d0286226900081330124235822c809301240898ffe8093028476d849311b63eac7fb80311e7602647ca810301423b6c7fe84d3016206c43ae871100a201247de847b0a4e066c05c81e10e2603ca024c0311e763ff404c8f9502061d74374804903ee072a079cf6302c6390a04cc0a11db603cc7ff8493013103ce29f80f281433ff40188f3b012a010c0508fbd01c606e40898fff02323e5429f90a31fee136c0928f6320d215ec4a34125a10a27a44a3411981423ef40898fff00623cec0dc8ffd039607dc02486e904150126399804881433ff40188f3b0232390c070846b1ff2114c3f580a11f2a06dc17a81e303ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2c62888af480fb2bd403e8e45165101f657a8b2100fa02c41d28f57164e181c1b38673004a14141d740b196422bd403e8f5f164e23ec591407d80fa30c41a9407d80fa0d4a051c07d1861027e34c86cf0c66187c79186df07e6178a04dc69901363e24593409ba0aa1414290802515ea026c0518b2081374154290802515ea0edc1a586bf1ecd023e57a83fb164501f6290801314560ed41cf8d2d14f22c8c01284c50462168c592407b878a2dea03cc9d7070a27b2036cc5b00cf37042278db080af1a64796402b8d26187c078802a80233d64008402b80ce00aa028c015149100ae30f86d500da01e433e90dd00da015c36a802100a2166c2aa802b096601ec15490b90aea06341d883a1152901ee12e806c80f33ed42e1406d8c3e01b42e084b30daa015c028859b0aaa1564015801505a248f4410818d07421e92036c057096e1b54028859b0ab212cc05885550c3e08e435d802b0d1619f42d385a90b4a16f486e814f043201b400a83a105522a9c5c8891d134d01b6113818b096a00dc71a806d0f5900ae02b84b300a2187c34986d50056170c85c86830d1619f402a88a500a71554758402b8c3e1b547dd825719f212cc1ee8295192e11ec028807300ce00ac0c38e350f860aa471a89c7136626a42348fa3203e0ef44c6402b80a61b5400a8295192e015c02880670b361554039825709660f74144878310462084673802b1e463c840a7859d06de0aa413b807b00f2002203dc97113663cf44be407980da174c3c486691f8d01b67d385fb1f95019e36a861f09661a4c2c8830680af162430f86d50af2015c0398735192614bc148806680af12cc23d857900ae187c36a84b30d260cd401186670b0e15ca02bd1c3096620ac05a861f1f76162400a847b00a242fc791852f0552015c2bc81f7004601b40ca8821030d01b612e8015052a13341094067866a199a031c63d0a79015e04b87fd0fa2256c4708259122d0146349861f01e21b542598593060d01264f283c513d9011e1f28856807b18c406140358abe02b40e98892806300d40108266804b00945a883c516190096012839f155e0f44586402787661e642d5402585522f62008c3cf06160e5a007c381064900260048fbd001e0094008400f808e3fdc00786871c8500960188f3b001e390c01e807d004a3fec2548049004e430c01980471fee0fbc0048fbd0dda1b9c23782c50a4e3e540f681a9043a1d62024c027218600840238ff7004a3fec2698d391a7611fc240809b1db5011e3b58026801f00247de817d004e1dac0048fbd04e6011c0188f3b1ffa3fdc26d80251ff60fbc02580091f7a134c80090db08ae012476d848108361da403d84fb12763ffc7ca800f0c7e188423384a48093179479b81151721011e0188f3b1ffa3fdc26d80251ff60fbc02580091f7a134c0d88163043a3d8c25d810108fe04ac38c86e52002115c20d402780123ef401381ef1ff201247fe84f91ffe15dc7fc80491ffa13e40238ffe809300247de8167004d011e004858f1f79009e7b18ff909fe13f47ff8ffd001203e47de40119ffe07c43ff400f8b1e12ea004c00f1fee00240ef80251ff600c479d804900223b6c2b1808e8023003c00480111ff2018c01340118022135c0338050804f009c0188f3b001e3fdc025800903be00947fd80570a8a478402340498022135c0288027004a3fec0078ff707de00c479d804b001212a40ef806d1db6019c7fc80570a8a01248f091a708de103c023c079008e390a033c4d31a7234ec033406d87de120449b912f08dd019e861802100da026c24f8066813701b425d84bd18d602c2036c4a1018a329a033c5990d92130436785248093009c0128ffb001212a40ef808b00d6015c920401180623cec0078ff7009600240128ffb00223e5408181b30a5a0124095401180a2003c7fb800903be00947fd80311e7634e469d80110af6023c76d806701ce03ac7218ff5009e05ca033c01100a2019c7b1816b00d9023e240802880db01442c8857b004e00c479d800f1fee012c0128ffb001212a40ef85610116390c0328651235206c48f08e3500f2150c6bb84d12185019e02880110b2215ec0188f3b001e3fdc0258025001241a40d884ff1ff2430c01985948023134c00884c080c704346bb405780a2002407380571c8500460078ff7004a3fec0188f3b1a7234ec00881f323ae3d8c08081191db6127c03180eb0fae3fd2031c06708fe009c0128ffb001e3fdc1f780090952077c0459241234e15b42374011811e009c0078ff7004a3fec00484a903be022c03680110136027c0318e4300ca1eac8d4406380c63b6c3298051004e00947fd80090952077c04585e502d647e415c8f6305860c8c033910b1fe9027e07581fd03fe3fd419c8b50813701b400780111356026c07582031fea0ce44c8409b801e01440898027004a3fec7fb83ef00623cec02580090952077c04584d32352490437491a7025603fc0d485270de1018e0288027001e3fdc0128ffb001212a40ef808b00623cec07184810226042a008cff7004a3fec0188f3b09a6175407781a900c6007407f80b1002101b6007803100da47fc90b405782d6015a036c05109a634ec25d91230a4901460128ffb001e3fdc00480311e763ff40288f95017207cc2b080251a7234ec27c8cad1ff2430c22383fd1972) (ReplayFast.packedGroup 6 0x13fc75b400380160af415f8241032e154c0688f7f1446022c04482db038a000c59781950b8e062c55a81ca801b002c00384710016001c11e8087057e09043c284370ee60034041c569036900367db8f970bb23eba003c00b000e1f7a005c08b010602140d5800b1e3206dc0cd400b83560214045808308da057c3e78eb3036e3c5427f8f09088e0214045800d001602fc06085cb0bd23b7c1bd890704e9020e0db815f035607040e38085011231cc04181cd2246029a0e6c089010a1f7c3e78eaf1dde433c27f8844838f02140d580891de206dc3658eee8383057c7368197036e06ac04380851d8d06de0af857083371b2c78a415f802a066c0d586b50aa6493c041808b010a029c0e5815f038e3c620afc6b50aa6493c0cd81cb02be06ac0e08947036d072e043808910e62cac29e41b781061ad42a9924f014e02140db86310ad23c7a0e0c087010a022475d8cd51d9207040e3c631036f06dc45341c190e60f1445041b7878a21da0cdc6b50aa6493c0cd41b38aa6074427681f106b106ae0d58623136a06cc0dac1a9112106ce40b888d078a218a0d5c0ad03372bec0cd41a9878a01f20cdc08b0112204a0cccee11e3e176478641979cb63a2487c41959efe0afc1a883708317021404487ed112a308c49e417382e618d40c5419191ca09a20c5c95902e62bb44a1802b0fea257a0c4c08501120b3a0b9c18902e6205c81f88b2831305cc0c3c087011614e447e4173810e02140aa86910da630c400a8163018e148401287bf035a3c720b7c5530a9e1ec20b1cc310a0a1b4c1da839482bf031c46b807c82bb00543df4155802a05444124153802a20920a8c8d710fd05262b880df20bd04be11e834c825b2b1c3cf412b81de2922094c6d70e4504966508ca30d91046606884c0821b17e42fe85d08217005407f41098aba160c2bf81fb0a0a075444580950bd902a62bd8653015211fc25c40a9a07a0424054811882130424879903d06ee2ffa054d03d021202a434c852b078a0ddc5af41098152043487981b10ad215ec2a884890efe1b341e883c50c620494084879902162a4a084c4cb0d2a1ad456c8b7902120e741aa801d05022072092c5690d9a18c408cd0f30232401c5f341198ad21b3431883c50152401c3cc8b5681530f140548da321e609dc32985690d9a0f443188ad306d6473a054c6530ad21b3480380a882270054518410d821a0f1408c410d821a1e640894119a07e2cea089d0f30ad23a345c1410da07e368c5c0410b9a9e0e2a058c953016104164a9840481ff0aa453640f38d3a0522047c3b5011d03be02b80cd01d703ac2e880f31eb20e7c35f80ef1ef6369c2e48479048a47cc08240ef81d60d3c7ac86bf1f763b8c282839f07461a6c20380ff13723e6c2e1834708f2191c24b9027012e03bc1bc82e300b623240aa839081df174408280ef055a0f145a3410595ba40144ed40ff848a47cc3ca8af081e703cc1ae80eb15fe03fc4d3855915fe0d0c1b08105023a189c10e81cf13ea04d45da41058ba247cc1228f9b0b6e0f142618b4a81ff0d0c4878649023a364407cc377173103ce07585d105522ed4078c6311eee2e8a077c3c513cd03ae7af80eb048a47cc1ae8afe81d73d7c71182a904c502d61e28b4a80af033402b85d114e247cc1228e2305a5015e06680ef00ae2a8c31886cd0ac227647bb8a9c80af20d4418897501d62a5c08f8aa30c62015c54c81271bb23d1c33783450cd6101c20b840b0c2e1b347bd86b10cb611940f589d3062e213202bc0ef154618c40758a9700ae2a6c55180b50b460d9c55040579ea214c45508057153903be0778115154d03be85b8aa281d725d40758a99111e405427440eb824e342c2708245080e4862066c0cd01de25045a180130dae2904075839f153e0d041b086ab06720642077c0cd027203ae1548baa819b25045a180cd153e03ac1cf8baa81d703341ae8a9e819b03ac5c480cd0ac20dd446c8bab12822d0c0098a41068237644cf856913b22e6a066c9411686004c5208341019a267c0758dd9171103ae4a08b4306ea23645d585d1076a14842b78c91174a368c5cd40cd819a2e6c4a08b4306ea23642fa8baa819b25045a1837511b22eac2bf850722562e22064c39b15bd031674282ab202216ba061c1890186296c67a80c4818f06240618a5b01920312061c53d018a031c52a80cd14ba173406140cd818a031c52a8189065a12ac12b8448818f18c48898a3e818b14f40628a5b018e295431889cd225a28fa063c2a914ba204406380cd1442039e1d183e8819b0aa452e80c70f320f2451a40c7855229741db8a57018a296c29e862f0c8e418c3008a3e818b031452b82a90b162972062c53d139a050c03e40c39c82295a05dc12f230902d6366856106d2185a051c6310a79023e3698d1c80fb023c03e80c28137053c85385a71e4101f603e80b5002a3d7c515873714f101f659380bb016a01f404d89df04ae0edc7f1409b81462b9405d809b06ae2c8a05dcaf50c02026c59140b580fa2bd412280bb164e02d4305860116522c8c34c90e71f3502ee04780bb01872ca48cd86a4817701f412280b99fb219f47c440b5848a2c9c05a8b2300fa0aa47cd858d165102d64438b248163156c29d408f811e2ca405886a4811f0d9c09c808e816302c4594850501360b44047c08f164d)) (q (ReplayFast.packedGroup 6 0x28742628c83069228a207dc0830026027c02880c1147a30c42828027037619f407cd00b0b81030604180b99fa6014204fc051010630c4282809f0a461fc44f840b5821a177a04fc09f004e014405380cd01de03040dd40a7821a094a04fc05118620ecc2e58f5f067204cc0be83e0810701444f38083019a00545188253048e04347af88ea8107044c2d880ef06ea0b4a02cc59f0c6e176c2568ed4806b3d7c7134027804e1afc1698f5900a1009e02c801300a2020c3cc83b3004e174401a809f0c4a033434f8615021a14da04fc059004e01441d98c970971020e02c80830ba2009e01380508107194c02883b30f3211e424b4059873e01461548aff016a004c524809f134e01444fa80591722020c2d881271ac602e4553405980a227d40098a4915fe029c0098a4915fe027c4d38bb500b22e0c07c8193173103e65da801314922bfc1a1805113ea153c26583612396047441e40599d06016205cc013017101460288261174501465da8051207a1742078c34306c2472c8f9811d031e09146f382771f363fc4363862521dd027e5da80510ba2027c07840df8b9a12ac2678276813f1994482409b8402160a028caff087a027c4fa805101be269c04d826281bf03e457f409f802a292457f809f014f3584066409f920a0dd400a85b102550146028809f13ea029c066824711dd029e03980df154e029c04f8aff0c3e27d439b82451f3609dc0a18bb481bf029c2d8835b01730dd409540a7934e027c4fa80cd1ec223d45c8409f80a2027c0398883176a2bfc31191f3048a0cc478082e304ee0cfc1529144813f269c57f83431bb22e441e282b71695026e36b83330391011e28b80a680232cb41238a2e801b004404f86cf00561a4c023847d223a00342b840478d9e00ac30f84bb239a45f2008c6cf0d26011c35a800d0d9e004405c82910c6619f4790867f0c3e026c0238f5f06760ce400a802b02ba3d4c0ad916f195a337c410818281371b3c149829710e23f62023c6cf013e111c04d8011076e1ed433e8fd9052641347af861f013e3eec1db8283002200ac04f80df088e011a04dc01106723d7c04f80fa80231b3c015801101ee12ec3da867b0cfa3c8424c86f4802300443b58f230135004630f86cf1ad20edc36782a100220a8a038c5a71d0a189c128803700e217220aecf530fc5056e1d38e2f0a950556039882a82a713a4292405780ae28720a8c31f0cad04b6154827681c718dc2fc859f12620bbc2ee40d181a22d641548b5b16ae18c42f08f770049034607180d116aa3e0c5ab40e381c615a401240e38bc22d6c0158b5301a248445aa40dba45a42fa068c58b05522d6a060c67d1c2102fe2d28327005e2022053c5190049028686c8b5a808f0a1433080468007000c050408b8006499a044c0030d5d021e00189d4802f000c00b4085802a47cc529404383be06e402180770796000c0ef81b901c6213c37986e1040e010c2b39266806b1b4c56f400d8aa20ac2005c11d0069001e5258971013a273a001c2a9002a000c005817302aa04e41b388a7086e18dc0038ed11119001e001801500160554290800d010e02147e08c8c80070034003800301162b1c3f44003810a0224611808b002a000c053812d0185029e0aa83b70116003405f8929014e04e416890e91b960094282867d19c6441c48d40bf958e0032053c9291ebe2102045c5e102a9020e7b080cc801b000c04187a302e61ea4003879b02aa3d7c0064083800600543cf81730f52001c3cd80830e6e0c543e6808b0112091412387c11fb237343e540838006001c0c4879a801b321c3e6400b800605cc04380850f52002c4024007801a020c0038186810705543688007010e022c04480a718b2207c0418437005617ac488851d151623ca053c087011614e44864083810e022c0448aed103e240c21b8a8b0d323cb4474400d800e000c043808b001a14d43db400d958e001c0b98087011614d4446400b97ee2222003c15500060644003800d0016020c3fa89250a9a057473e408395f62b1c3d7400b801a0554001819101061f2c4aa924f0a9a002a041c08302aa029c0018191010e022c0428089017e493c311854d0a9e1eec0128bf7156a207c063891b244e10da05fc19101160224494854d156a15ac49e40a78d9e1b444944083800605540c88ac70f9a493c803816e801b0554001819102e622843fa88a70d9e493c311921b0a9a22248038890800f0554001819102e6022c0448551222a001c4508c59114d001e0aa8551000606443148e7d222a001c3fa87cb00172b1c49240078a16000e001815302a2000e0b985e1001a0e8c005800d0006021c04580851df63e8c0e28255000d002e006869b0006002c04580850112020c1d18efb203e070c11e8fc907120f5c11f906b2069020e043808b074a3e8a006c08301a20f14041400380060034041c0a710a9003600a800d078a2002006c00311ae0342001c00b002a001c001800c800f215446b88048007002c003823d0006251c0438f5f078a21dc18a83a507c63e7c11f906a800f000c4a380068007022400180830182215405f80d1879220a2060c0830112000c1e280a7017f0e8c81140a787a220b2006c7dd078a1f62001c00d00161a440428a23047a11c415e819701b606942a088ff0d361a640ad8773086e000c0cc86cb1e22) (q (ReplayFast.packedGroup 6 0x172c6298c3702da30a4731817f184a00e46174035805a311c01380911b520a1c0b68cc5003635c469e803381d233a2016c02d1886361c03080331b3248d46c580350b96173c6ce830b0c9500d66c38061246a362c22a801b1ada1a4c34a8035086a0fd46c791e70eea1bdc38d4035803635b40748d87091a01b469b8d8e8067006c150402d98863664010c45b004d007e02b802680371b1434986c30d2e006c00f830500660104861802d0e0e19848ed836d00420a7c16e8030804300840168027006a010400f876b188e115c62986c50d861984182801b0e0e476c1b680fd006630dc86183eb088e172c1488179076205b46198c25035e30a402682d70202006461d4041806600d400f86930cea19c434885f30cc20012019c021006500d60108082803f008400f8033851a0a2c621401f8066111c019801f004e1a4c3488035000a139c19882770c12282a01ac069006a008408a8c5a806b00cc010869104ee111c01a40338cea19c42f78f790d86008436286930d221a54146828518be316c619811500660db42168403188d00ce08a802108d6313c3498691098e37246238c3b0b66184c60b40218cea19c4033844700820c0c03386c50d86029c1b684c708d6027c7dc8697065a006c19790c300661a54010814b0662212c03a869102ae1e92020c027015e116c03386c308d61b14053836d098e430c0198677013e3ee416b81a705ba010434a80210d2e052c1f584470b961af42f48d4d094633c42d68d66815f019c361846b0d8a029c1b684c7218600cc33b809f1f720b5c0d382dd00821a54010869702960fac22385cb015e356c6528ce50bd2040c00c8d3c813f019c36186c5014e0db486180950d261a5c018809e815f019c36286c3014e0db4263846b1b4a025434986911b6a02bc1428dc91b62027c6ad83310df502be03384470cea19c42f740a7a3da009c3498695085a024400f86910662029c154838f1405029e00f80270d261a4434a89f713fa27e47ae89fa80db361c24e8c7680cf007c01386930d2a015c216847f00ce12740838c8880cf1a4c34a842d08fe007c0138455093a041c63e405780ea00be0438066803f009c34986750ce21a5434b82c3003e00c41498f85050a403c0a7806c803f0b0c00f802d005e430c3b584470042027c6108c47004e1a4434a8c5b08ae314c29291bd00ae0ec4621409f805e430c01084470ed603f401386910d2a0104048808d0a4a16242cb80a708b632246eb809f1a25029e34a8691004e024404685250b2e162407e8c7b1a0a36b404fc0af237a077c0d8920500ad024622e9246811b36a4044c45b1ba50106020803f1a4100be0168027005e1d24036c06d010f021c3548c4a810f113422a8c46805f322463e8455184100b61468297005a19c433a85f30d261a440438d98805b0a3433a8671088e285c2f7401f805a0b0c0178089004e1a4c33a86710d221a54046801f1b42116c22b8c4b1b760a3429285f3000a12cc09b408d86023df48614089805e025436286930d221a543618dc106da10b40448db0805f009c0178455089e007c6d8402f805e020e62d8069852e3662017c02708a2113421c80950d8a1a4c33a86710d221a5434b801f188e34846d4828d0a4a05dc2cb85f31a7a32940ea8d050ba606e44b3401f86021a5400f82ba805b025401386c50d2619d433886910d2a1b0c034842d06da00b4017845501060a342f98087800a045413b866109cd020e61d82c9186501a604a80270d8a1b0c043806906da00b4226802e80d31a4c348869508060454017cd2f0592359a016cd230592357a00dc6930d2a1a5c0168091003600bc046843300d2099c041809f010e31ea04fc6950d261b0c362830d0d2202261548402810f34841648d5a810701a434a8693012e009c3f787f71b6e1f92034c6950d261b0c362830d01961baa02ccb390c622cda02bc0cf0b0a19d433880fd00d246ac19e405180be1d1201acc371896176462f402780a2178402b8027069e0142013c057002a01440138059019a020c04388b7018e2e4c0128375006a01441d1827f0ce60024282822f1e4a34341388419081a048c044873e810f020c0138057200e2e142b28051074619cc282857e810700d40438b9c80b300d402c8057002a03ac521405980ae16c400a837500a2039c077880a804f015c02883a3006a009c04f8059173a2e2c70d8b4480b3009c04f805100b219cc28280831146009204fc027002a01446188505006a1e6452188a31715009e01a802700a21a4404f86d30f3206b44d0409f813e06a45a0409f806a020c043d0071715020e0288fe90ce5015e02880570f32015c0418b410ad2021c2e886cd0c622d1a043c0511fd214ba041c3c9153a015c0288367200e2a6202bc035154220dc05c80350026290c5ce8b8b00ae33b44d04057811e014201ac03500ae33ac028405785a6016402b85d106ea02d407740579ebe014201ac035010616c404380150792015a043c5b107aa0dd40778059802a036201ac0cd006a1f8404180510792274c7af85d1021a016431b865906260c6407183cd2242021a01ac0cd006a014412380a70e6e3d7c04f863d1545027e0288f5f0e6e1b342f08569153900d60418015139600d42e8810d06ad00d600a83d5006a0142041c0830026027c0608a3d01f603340098051073e) (ReplayFast.packedGroup 6 0x323c5ae403580663d7c0164033800600cc1548b62806700cc1548bf080670aa44d991c7013500be1e48a1e805b00b458e8003078a2d82016c003005e00b457180a9132500be016802f078a2612017c02f00660f148798b1e80673dbc10083c9078a29dc4ee8b1707b20c3c12b83a301763d62017c201004e181c0a8402d800601f41e28b5c803341140134003805a00641ae8002805b0e7c0014029962e003458e40198052098400c40298032000c4d98b1f17e202a40a08c008033006413b801b940e2c7c0a18bfe803300646008a07163e0054529801b1ac22fd200dc0db163d00665038653122e0054529800300322fd45ff832704ee379c58f4019848e46c2004c01514a6226c503400380060aa456083d1163d000e618852302c6000a002d03f004d000e7e98015018e26c455c8df30049000600080030d261a4434a801b0032001402a87451ef20a3c154803504ed001600d800100061a4c33a86710d22002401480048013006c00180270012000433a86711b62112c6e0844700530a3c2f7401b804e002400d8d8b08a2366200dc027001201846c384571b31002600080030d2619d43388691001200646e980050bde0a3c6c94019800200b2004c0090002000c00d86bd0d86199c07b874c80130024000801b0d861af433380030d8a06040bd859b0c810026001800900361354000801b0d861af433386930cea19c43488d99000a01142f7400982fa364a000c009076200a434886952332002400180190036000414782c302d2060401c80270a12343c6bc8ccf0e8e351a00cc2950005000600180090302009c01486930d221a54000802f141e280c2098509003236a2017c0390006002400083b1009e03b40598181004e00a431686910d2a00fc019802f008e1424259922f01422fa201fc0271a52014469784b30a1248ba000c003001205d40c08039004e00a436286910d2a075401f8001008233dc6368d290372051a020c003001205d401c86c503aa00a40338181007e009c34886950d2e091c1d88a4f1472142401740018036325464e82cb000100fe01386910d2a1a5c50183ab0a1232aa01cc039001100a6004800302f600a201cc17b000500be00d8d7907ae343a014d0bd0052462435240298012000c36286bd0302166a00cc6930d2a490a004cd9900121a4401386950052362c22880188053002434880270d2a01846c38457003314946c940098d2a1a4c36186c5000603dc01784bd061a11fc013857b0cea19c435e86911b3200140048d8700da015491a8d8b0be611441858d9301ba05dc02b81d7024a00a468040098d2200bc3498d99000a172c00180f7097a009c00d86c50d7a1b0c34b844d08ae362c6c985e902ee002414d812502d6012c861836d19820fac01882d9020200646ab402f8d261a4434a84b3004e36642168d87022a0dca016c01b2471000e001803f005e00b425980408007000c01c802e807f4624001402f80061414013802f188e00fc62d402f800600b434986910d2a10b42598b868007000c0358c52800700bc001806b0ed636a2001c027005a000c259874b0111000e001802f00ca1b1433b846b0b120262017c02f0083009c3498695085a010448f402f80d200bc013406b8d2a01060018691008101a623f801b0d261a5434b80691ae6127463e810705860b2c24a8d2280d300b42598695004e11543a08dd2800700b434986910d2a01a4013800300d6247c21684b3170e36ec22a823480cb1a4c34a842d00ca009a035c003004e01a43b5806581220232028d1891a51000e34a869300061a44016837f0859000e028806b00d200b4001874b0d2a1a4c348801f804e12cc154837280071a4434a837f003e000c2548f431b49000e0bf8d05003635c40328653000501ae0348dd7003635f401386930d2a115422d8dbd1b5a131c1f9842d190a3e1423f807680a301a401686930d2a009c028874b096610b40354051804e01d403486930d2a364c22c84531b0e362c028818c80eb01a403a81671b26009c22980391b1501de38f8d2a80eb3654660806909fe362c3b5802700d7361c22d8d9880d3315c0348c2900d613ec629406b8d221a54292806b0d2a00b4348852509661a4c2168c470806009c2828439022a117a035c02d0d261a542598027085a021c62d406998861b1435e86910d2a05b40b28c530b362e1a030c6950d2610b436286c300c1019e34986910d2a48fc5ee4061898e0db2019c6930d221a5c0198b6e807f115c22d8c52805b00fc016801b05460a741d880458d261a44002827f0d221e92020c5890a4900fe62d8045008200b400d82a302fe006c6c0803f0a0a1b1435e86910d2a1b0c34b83e71a2607741eb817900ee128c0d886a70f39015e34886950b2e1492022c02d1a5d0106020802d004e015c6e9802700361a4c34a8061187e312c178806b0896311c216848d093a11fc6278c21094e011407282cb077607740f58c2f0c7e315a030c02700361a4c34a845908a636846b9842d093a11fc38f8c7c80af30cc69184531a51011e0138695008e3d12020cc5b1ba600e6013876b012100ce1238a38805b00cc0309235005a0a1c34886710cea17cc15482770c8e00d62738786806700b4013803518b60244046828702da334c00d8d810066353201ac035005a009c00d86930d22116c0028457050e)))) (q (q (ReplayFast.packedGroup 6 0x21e5b9808716d9062607680cb031204e41a78feb010e2b3a0c4c0ed069e04e456a40ed819603b429081890bf23b8c5628f770c622b4a0c4c52101da194c0658041097210947718aca81db194c06584b9084a148401f804118620f245b440cb8bc204b40c3804100561094076802b008210ac04b8407099a3a143a480cb0a2a32a40734187825a021c009417f805a16d2057c083015d05f60618a4d1c11009e227802682f711540134179889a009a0bbc43f004d05d6286802682e7144c01340038a8e000a0b8c549000505be0d1800282db154c001416b8a9e000a0b4c6b500050596006807280bb017401e415f825a022443e80268293036480380c281e703cc09640fb81be03ec67a814881f703fc07d80c301be09840a4c3c501c504960ab80e281b7001406140af81be0f4406d81490112057c06f8089078a038c0a48125064e02ba0afc083228a04b20aed00d025904a60158475029604a4366415b80ae000202ec02700ba181c00940fba07a022206bc3c5013502be8888012815b0d0c1a080ae80df036c06f83c101c50186078824701f5011e74680268003035c0aa82e500c201bc3d28027015a15741e2807d0a1a3ddc094869d0b02000c35a84cb100e06cc0238001188a1f140d288cd08c501be03080e3021e47cc037864881af01843d28061017a035c0abc3c501bd035e03080bd01ae04261e280ba81af02240aa801300c202f42ae83c500fa052c7bb87170252000c2658839223102f607780e3021a043c2b48649023a0422044c0bd01120f1406b41518802004a0a7c2a9246d004e154801280530aa4014405985520162008c2a90021001e154800682970aa48cf407b855201ea03cc2a900f10126154804882930aa48ca41478552453a0a1c2a91bc9035615480d482830aa4350413785522212099c2a908e504ae154879c82530aa4107411185520442092c2a9104d048e154892e822b0aa447c4113855222aa087c2a915dd04361548b6682070aa45bd410185522aaa07dc2a913f903c61548a4a81df0aa45a740ed85522f32075c2a9178103a615489ba81cf0aa44e440e5855225a2071c2a91471037e1548a2e81b70aa451240d98552293a06bc2a916f1033e1548ab6819b0aa450140cb8552286a064c2a91411031e15489ec818b0aa460740c185522b2205ec2a9166d02ee1548b0a81730aa44f240b585522ce2057c2a91505029e1548b1281470aa444040a1855221ea04fc2a91331026e154898c81230aa44e7408f855225c2046c2a9135d02261548005124e3032043c5fd004d02161548a1b0c622862041c0a301fd01de793800280eb132c001406b8baa000a030c0610251019e2a1800280cb13b400140618d6e0ad2009ce010026019c5b740139382018400989c1165a01941bb800280cb270403a8a0f00ca147c24288ad080e1234035407580ca38041308b6e8027004c0018bdd099200e426f4013802601960028c06802738045b7801314c20194648839d1ee901b63e3802680d732a45e2406580ca1ef4033c06715a20e74034c21b066e0f82033c3d1165901964e0811d024e36445ee4061802a2982005d1f30c920914005400180020f6a02bc00107a5014600091b2809f00040b8404b8002043a023c00106a900be000843a8053030c4b88d75145d006e836836c801300ac05e40038006006c00480050bc22d72001c009011e000a00dc015005200bc00d8015079200a450f80091ebe294405180290792287c0048f5f14a20116889802680530f2400492611ebe49840228029004e00241a7894b17a10116014803f24c200a4022865d062a0e041228027008e36cc86a8bce808f000c2088413177213d44ff404580120e9427780028053000c02280091faa006c1e48029001a109428784b8808b0f2400d80090bc22ab48038ab88083180401340299576006e0048121004e00a400d903f00122fbc50280c517d500a600d80470052000c1958653097100a6013903f1409006e00d804100520114023c00517d501160138009008a025c30083c501ce2c62022c315058600241ea83a32072161407381f920c618dc0a4402980362fcc489800901ce2fe4014814317f90106090800880373d7c004c2a90082009c022801b17ea30043038009177e1044023404580122efc00d8bf50822091402286230662423c17440479b662ffa020c009177e006c5fa80150082294a022c01514a600245df801b17ea281c123804186be19ac2dc802d8822009a00dcbff003600b40aa8c00805b006c58f80df0059006e0018a070036300458f8bff002a03c4529401b80062c7c00d8277217e09141e88ac123e6234c529400980060024600804100e62fd2020cb1f00820f4456040418012300402086d7008a032450340458002000c2af8041001230045ff86d70c421b2458f82ad1ac2294c16a83931ab1010658f802d878a2d8a004c00300122fd4195862517fe281c58f802d1f3609140424009801200fe30380268013000c004803d17fd00b66f38276800700b41548003078a2c7a016c5e1005900e628480268007000c01682a90bc22d8a01ac413004d00ce06b81be805b005401c802d006a00ba016c02d00663d7c01c803f079225da01fc033007200b401f812702723cc201fcd630c9229da01cc033005a04e400180d10006264c00a8a33024e) (q (ReplayFast.packedGroup 6 0x47401d825d01f2086c1d886bf0d8e189402981d48077086c1d88f9b1fe21b1c31282df070d00d60af801e805300a400f8013007e0e02014c01300060d6c00f8653006a242c187803f0052196201ac013048e033480380c8803f007c1d88002803f00d400f803b048a010a00fc0032282007a01dc003003e005462481fb247a05f201ac003003e48f4001801f1c46004c00a803501b233d40668247170e14947f04035803e000c7118013006a00ec5c390d28077007c91e8002803f392c00b90070189005e4938003803e000c00b8e4b0216050c036401780c2005c00a8003025601b200bc00300c2005c00a8156802f022406b8631024e0d941e283cb014237647a3811f068a19bc335804d0c2e0fbc1be80170e561d3c65d8bf7141a1b32001c0030111002e2e680128007000c00980570c620112001c0570076000c0058109216e0f1404b80b904ae00f201dc0030016015c08980c701de043c00a80e323e609140448631007600f63138631243e172403884070d9a40a4028403b81c647cc0d8803b0025000e01e800b01de015c02f810f011218c4156909b0c32186c366866b08c2158400183be80934324044403d8112432402b400b802a00f4024800b01f50126044803d00ae012403387a500e616840a84073807a015c3188de280cf02246f3812c807b043c00f8057007a02e418a80590cb500f61958013003e015c04481370079015e00f80548073029c803807c803f015c043801f098a00e202bc0670f4a00ac009810f002a038c068801f1cde19248f9809f023a091c10e80c7193e0e8402b842d1b11019e0689007021901462b08076803f005400f80e3021e0144095864880a3007c03380c701a2014403f80ee80cf007c00a80e3080e043c03391f2803f021c00f803500e6004a03fc41502aa004a028c32b00a1019e12282472172004a00fc067003e01fc2039007011501fe03f801e8117005406180e901923d846858013048a42e200fc08d129a0094015801e80cf019c043c3c5014d019e00a80fb010e0f140338c8e810f0f1403e807f80560142010c02100f9010e8f9806706c900ee88886570cb60abc2d98721091500c60d38170804f358406440218402026a00dc3a502420d3c7ac86bf0d9e0084733801b209e009c82384b908fe1274425903900763f8c018903900763f8c1508257063609ec58d87768063127400a8f8500621d54150403b9dfe0b2c18d401b9eb21b3c36086bf0242006a010cf590d9e1b0435f8ee30a0a04841a783a5073e21742bb807f0036397c82684b90042410c24690490952127477c80e1007611fc719884b1f8e40cc0ef808b0086041c18884e301a1006e00d84b880ff04847ac86cf097211fc1d2885d0aee3b8c0bc817b1cba399424e848d1bde39842b684ff0db2384c03f816102ce1c0c6ff89371c51020e6d9808880c7022404880df00c6378a03dc39b0112048c064807d064e0ab40998680807300e426e407981da03aa037c09b014e33b403e40678136049c053405f8ab2157402f806700fa03542bf40678ab2017c03383c5021a141c2bf40678aba018605383c501a1017e2b6816c80b701d4356405580f602d2029c0b7043e02ca001c18f0005014601a80128053020c0428247005100be01a90d28053022404282cd00b100762d085b91b6600fc0a34009801200a4017801d084e015402f91db0a3e03d4069402f805e021c2118029012e014407e80f70962093c1734051801200bc21284bc805f004c01f80290012021c04b802f236e18e42048f390c1e01441e4826102050146004802f012e1d844588015005203fc00981470aaa4462017c41f0012005407f80290aaa021c04b84b10a3e09e40cf8e83016900a600484c10972109c2468feb00260504043876b044a05d47e28865006d008e76b80888013021c004876b00a209f402f8055005e025c01184b70daa0374294851f042a00a46e38184805308540294023801210ac00984270046475c25d8577014a0054203818900ea00dc230808f09060182004c029004629cc04384070ed6089400485550056004c8db8761117e02240d382fb00b605c2004c0870ed60894014802314e6101c8eb91eb0aee002400991b70ec222fc01b82c10112016e2d0801502721e342dc4009805e00243d2403782d6019a014c02f0046005404384250ab612342598013011216843b582250132019c01480ad1e6900be0438117006e00bc04b841f117209fc34e876b101217c4204864505720564893402f84fe1a7404b876b071a17c43cb91b70c8a480c017403784fe1dac0284023810e008c08b827f0301008e01180870ed600dc028c5f10cc21dc201bc023084e015404391410112025c09f805b028a007400a827d006e139428a88c323ae034a011c097002a021c0c5827f04f222c4011867b0112056c8a0803782ca004c2ae85a100de02b47e780788047021c0c5827904fe09f400a8097006e481c0118050806f05942188037093a068415c418b810e06740c0c76b02ca004c04384070be2022433085a1184e062c0c085330535062e0098089080e414c66d4189811204e62d085b920520182047c8d501e20244654808e8197063c0b84087800a021c09680cb080e01040c380c5084a01cc075815501d203b665480c8810f04e47e980ed01963fac04383c90311) (ReplayFast.packedGroup 5 0xc03580010006419c2bb8016803f000c004805a803b002400c800302d601d40b88fab0f89006601a80008023000c000804102b900260058001078a15b436687a502520162000c01100020f14002807c80030024000401380ea009a004c00300161e942aa8187022e002475a400180220f140008013011216840bf80ba8023002c087801501c60044014809e8023000c00880ab0016000c000801501790046009800b018e043c00a8d6101c5003e4a680c88003002c000800f002201f40a5810f00420062008c00b001e0f14016400f8966003c0058054801f004c01f801c8003007c005803900620d6c00180130112003c000805d00a9003e009835b001e000c1e280b9002201f40ba850100ea3eb43e2403980061d6c05580028063000c01880ab00621d6c00140318016043c00980311ac2031a018c00300161c241ad800f0a0205a402780010db500b68b4810c80530d0c005800306c20ddc08e816b00ea13c401385050fe20432013c83f0005007e00580150249007685b8088801f10e40058177025a29bc3d2400b924e003c00e800b007a15b4023401d801615b4023807c8017003c5668031002a000c005802704be022405780ad003e101c212801d0025007e001808900ea01ac08e83630262091400f863b08c2004c88f82470109009e00180750f8a101c00a800b159a00a42128027002500a6007800300ea1f1420380390916025409e400b8062002c0078acd008600e40168029007e020a021c16900061e3c00a80fb159a003c056800300ea05ac04485a11f5209141969185054a444430e805908c2032c595403b80f203a2013c01d0111003e01d800f004e02243148031159a02fc009803f1b6600b401b403b801e2b341cd86bf018a05d41ca4027959a005401880bf0026036c002802700f9003e0188acd21260c9c0188acd04fe0e6c01d8015065a03ec009800f048a046c14c403b802600ec00280c880772b3400a80db048e003e00791f3026d00e608083d1017500de00280ea806304b40448927006233d401b803b007200c449388668077249c0968089002618f436684f3029500e6018800319ea04140c380150026249c09680890b46018c6ae8247006f438c06440318762191c09980310cf200d608280028063249c25c4029800a031200fc16b0061005e03a80368007000c00a8927029200a400b806f0686007c1b080290006249c0a7401f8052401c00f80a9011900a60148003065a0ec48ba40298006249c014801f0ca6000c01c80350076045419383d1019d00ee0018039003e194c1d88029025e00ec03d803d87a2030201dc029006a1694001817319ba))) (q (ReplayFast.packedGroup 4 0x34000402381260002010c34b000100160028352803f43a4000401d8e6a000200ccee30001005e3428000802b148c00040138d360002008c6990001003e0028b648017001419e40098a420002003c3b70001001600083b3000a058c0004005924e0014012806d124e01a4003800507aa00940938964800f00046188505002a18d43f880c2800b3f4c000400380021a641a5838d206d000600a800501f6002c0008007005616c40018089001211fc19580b100aa0474008863106ca19bc32486590456043c04d83d700650026044800501f6001c0058003001203bc0878753002500260038003000200140158627078a02d402c8023022205a432b804101e5001e005800702260f140514007800a00040aa84b9000a0004001923109b2487412b8152800b0054000800b000a001c01a80ee800f002c0028001000e00ac01640078112001400580c70206000c0718e0d0ea615840328135021d001600c80050006002403a800701e2009c05d4007803e00640028003001201d400b800f013a0074003401f80020014015801701ca0124073401d804e02e2007c0050006002403a816b0916101c75a40058012006400b800300ea05ac01b800f000a00ec0748407013a01ac243811d08c2032c0de400f801e039200bc009003a05bc001801f0276) (q (ReplayFast.packedGroup 3 0xc009801f0c820004001c01b0006005c00a80048007000c00b814d0a0a13142b4850280070024007800d0032002c00880210b4a000c35b801c8017002c040800f00320034260400b801e002412b800d003204640054009802e003c01385c90032002420380170a0a434c3f88024804f003c00c800d2195002e0058756803b09f414484b910ba424c1d6804b118e060a007c01b002e0064282801d0fe200bc007401d802e006c013801b00320f248038ac28037006400d801d0049009e282802e801703f4005401d9fd2005a00dc009002d006600a80178032007400b885d0c821e2c00b801d1c65000600d8000801b) (ReplayFast.packedGroup 0 0x380030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37413 : (runProg 6 (evenMask 217) (s37413,get4 s37413 0) p37413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h54 h58 h61 h63 h64 h76 h84 h93 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4259 u93 93),(R (R Z7595 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z774,Z5272,Z774,Z774⟩,⟨(R u65 Z1703 65),Z5835,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6740,Z2672,Z2672⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4416 u93 93),(R Z7830 u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨Z958,(R Z5428 u93 93),Z958,Z958⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6871,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4626,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5532 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z6310 u28 28),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3378,Z7009,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4967 u93 93) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1375,(R Z5658 u100 100),Z1375,Z1375⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6526 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3670,(R Z7288 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4304,(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨Z800,Z5320,Z800,Z800⟩,⟨Z1744,Z5954,Z1744,Z1744⟩,⟨(R u126 Z2812 126),Z6772,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,(R Z4455 u117 117),Z269,Z269⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5449 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1966 104),(R Z6130 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z6894,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z447,Z4655,Z447,Z447⟩,⟨(R Z1207 u20 20),(R Z5566 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u76 Z2284 76),Z6370,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,Z7037,Z3427,Z3427⟩⟩,⟨⟨Z626,(R Z4997 u100 100),Z626,Z626⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5690 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4060,(R Z7355 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4343,Z7731,(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z5357 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z5988,Z1788,Z1788⟩,⟨(R u63 Z2839 63),Z6807,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4495 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5486,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6194 u28 28),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u126 Z3202 126),Z6925,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4686,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1239 57),(R Z5591 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,Z6422,Z2339,Z2339⟩,⟨Z3501,Z7122,Z3501,Z3501⟩⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨(R u31 Z1554 31),Z5736,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2607 u116 116),(R Z6646 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4099,(R Z7421 u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4390 u93 93),(R Z7767 u28 28),(R u65 Z71 65)⟩,⟨Z908,Z5406,Z908,Z908⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R u104 Z2914 104),(R Z6842 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5511 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6252,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z576 76),Z4724,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5629,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z6468,Z2401,Z2401⟩,⟨Z3613,(R Z7200 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R Z5229 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5780,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2652,Z6713,Z2652,Z2652⟩,⟨(R Z4205 u100 100),(R Z7527 u28 28),(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4266 u100 100),Z7612,(R u1 Z9 1)⟩,⟨Z782,Z5296,Z782,Z782⟩,⟨Z1713,Z5844,Z1713,Z1713⟩,⟨Z2680,(R Z6746 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4431,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z5433,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6094 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z6881 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4631,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2244 43),Z6322,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3385,Z7016,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z596 76),(R Z4973 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1389 u95 95),(R Z5666 u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u104 Z2485 104),(R Z6540 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3820,Z7295,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4315 u93 93),Z7663,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5328 u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5962,Z1757,Z1757⟩,⟨(R u126 Z2818 126),(R Z6783 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z4460,Z288,Z288⟩,⟨Z1027,Z5454,Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6148,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3116,(R Z6899 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z461 u12 12),Z4663,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1215 84),(R Z5570 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2306,Z6386,Z2306,Z2306⟩,⟨Z3445,(R Z7058 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z647,Z5010,Z647,Z647⟩,⟨(R u76 Z1432 76),(R Z5695 u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4071,(R Z7361 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4351,(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R Z5361 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6000,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6812,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4506 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5492,Z1082,Z1082⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6206,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6931,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z486,(R Z4696 u117 117),Z486,Z486⟩,⟨(R u57 Z1248 57),(R Z5595 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,Z6436,Z2346,Z2346⟩,⟨Z3517,Z7148,Z3517,Z3517⟩⟩,⟨⟨Z691,Z5054,Z691,Z691⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5745,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2612 u116 116),Z6660,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4104,(R Z7447 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4400 u93 93),(R Z7801 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z5412 u117 117),Z917,Z917⟩,⟨Z1879,Z6040,Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4567,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),(R Z5516 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z6266,Z2173,Z2173⟩,⟨Z3325,Z6975,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z580 76),Z4935,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1328,Z5638,Z1328,Z1328⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6488 u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3637,Z7227,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z723 7),Z5239,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u94 94),Z5786,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2658,Z6718,Z2658,Z2658⟩,⟨Z4227,Z7553,Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4288,Z7622,(R u1 Z15 1)⟩,⟨Z787,(R Z5303 u117 117),Z787,Z787⟩,⟨Z1724,Z5854,Z1724,Z1724⟩,⟨Z2732,Z6752,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4443,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),Z5438,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1953 104),Z6108,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6885,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4639,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R Z5546 u93 93),Z1184,Z1184⟩,⟨(R u43 Z2250 43),Z6340,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3412,Z7021,Z3412,Z3412⟩⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨(R Z1393 u95 95),(R Z5670 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u104 Z2491 104),(R Z6548 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3868,Z7301,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4321 u100 100),Z7682,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),(R Z5340 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1761 u100 100),Z5972,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2827 63),Z6790,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z295,(R Z4476 u100 100),Z295,Z295⟩,⟨Z1044,Z5467,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z6164 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u116 116),Z6910,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4674,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1221 84),(R Z5578 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6396 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3470,Z7070,Z3470,Z3470⟩⟩,⟨⟨Z652,Z5029,Z652,Z652⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5700 u100 100),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2560,(R Z6622 u116 116),Z2560,Z2560⟩,⟨Z4083,Z7382,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨Z897,Z5394,Z897,Z897⟩,⟨Z1826,Z6008,Z1826,Z1826⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6819 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4528,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5497,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),Z6224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z6939,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4703,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),Z5610,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z6446,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7156 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z702 u94 94),Z5209,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5765,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2620,Z6692,Z2620,Z2620⟩,⟨Z4116,Z7470,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4406 u93 93) u117 117),Z7812,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5419 u93 93) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,Z6052,Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6860,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4576 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5522 u93 93) u100 100),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2185,(R Z6286 u116 116),Z2185,Z2185⟩,⟨Z3353,Z6981,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z584 76),Z4950,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1339 u94 94),(R Z5643 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6502,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3645,(R Z7256 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z740 71),(R Z5251 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5821,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),Z6723,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4235,Z7572,Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4296,Z7637,(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R Z5308 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1732,Z5860,Z1732,Z1732⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6758,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z263,Z4450,Z263,Z263⟩,⟨(R u84 Z1017 84),(R Z5444 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1961 104),Z6120,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4650,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,(R Z5561 u93 93),Z1202,Z1202⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨Z3420,Z7026,Z3420,Z3420⟩⟩,⟨⟨Z620,Z4989,Z620,Z620⟩,⟨Z1424,(R Z5685 u100 100),Z1424,Z1424⟩,⟨(R u104 Z2500 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3955,Z7332,Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z35,Z4328,(R (R Z7695 u28 28) u116 116),Z35⟩,⟨(R u65 Z845 65),Z5350,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨Z2832,Z6795,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z304 7),(R Z4486 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u93 93),Z5481,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6180,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3197 126),Z6919,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4680 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1226 84),(R Z5584 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6410 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3489,Z7081,Z3489,Z3489⟩⟩,⟨⟨Z663,Z5039,Z663,Z663⟩,⟨(R u31 Z1458 31),Z5709,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6632,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4092,Z7404,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4374 u93 93) u100 100),(R Z7763 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),(R Z5399 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6831,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4540 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5504 u117 117),Z1108,Z1108⟩,⟨Z2140,Z6236,Z2140,Z2140⟩,⟨(R u126 Z3306 126),Z6955,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z531,(R Z4715 u117 117),Z531,Z531⟩,⟨(R Z1282 u93 93),Z5614,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2390 126),(R Z6456 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,Z7176,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R Z5222 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5772,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z6704 u116 116),Z2632,Z2632⟩,⟨(R Z4199 u93 93),(R Z7502 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4412 u93 93),(R Z7821 u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z947 84),(R Z5424 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6064 u28 28),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2953 121),Z6865,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4584,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2194 43),Z6296,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3372,(R Z6994 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z588 76),Z4959,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u31 Z1353 31),(R Z5648 u117 117),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6518,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3663,Z7274,Z3663,Z3663⟩⟩,⟨⟨(R Z754 u95 95),Z5262,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1695 65),Z5829,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2667,(R Z6729 u116 116),Z2667,Z2667⟩,⟨Z4244,(R Z7590 u28 28),Z4244,Z4244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4260 u93 93),(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨Z778,Z5275,Z778,Z778⟩,⟨(R u65 Z1704 65),Z5838,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6741,Z2674,Z2674⟩⟩,⟨⟨Z194,(R Z4422 u100 100),(R Z7832 u116 116),Z194⟩,⟨Z969,(R Z5429 u93 93),Z969,Z969⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6088,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z6872 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5534 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6312 u28 28),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3380,Z7012,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z593 76),(R Z4968 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1377,(R Z5661 u100 100),Z1377,Z1377⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6528 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3729,(R Z7290 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4306,(R Z7649 u28 28),(R u65 Z24 65)⟩,⟨(R u76 Z803 76),(R Z5323 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,Z5956,Z1746,Z1746⟩,⟨(R u126 Z2813 126),Z6776,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,(R Z4456 u117 117),Z270,Z270⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5450 u100 100) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1969,(R Z6132 u28 28),Z1969,Z1969⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z6895,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z450,Z4656,Z450,Z450⟩,⟨(R u84 Z1209 84),(R Z5567 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u76 Z2287 76),Z6374,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3428,(R Z7051 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z629,(R (R Z4998 u100 100) u117 117),Z629,Z629⟩,⟨(R u84 Z1429 84),(R Z5691 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),Z6604,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4063,(R Z7356 u28 28),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4344,(R Z7741 u28 28),(R u1 Z40 1)⟩,⟨Z859,(R Z5358 u100 100),Z859,Z859⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5990 u28 28),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2848,(R Z6808 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z310 7),(R Z4496 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,Z5488,Z1076,Z1076⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6926,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z483,Z4687,Z483,Z483⟩,⟨(R u57 Z1242 57),(R Z5592 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,Z6424,Z2342,Z2342⟩,⟨Z3503,Z7127,Z3503,Z3503⟩⟩,⟨⟨Z680,Z5048,Z680,Z680⟩,⟨(R u31 Z1555 31),Z5738,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2608 u116 116),(R Z6648 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4100,Z7437,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z88,(R Z4391 u93 93),(R (R Z7768 u28 28) u116 116),Z88⟩,⟨Z909,(R Z5408 u117 117),Z909,Z909⟩,⟨Z1873,Z6030,Z1873,Z1873⟩,⟨(R u104 Z2920 104),(R Z6844 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z336 7),Z4560,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),(R Z5513 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6256 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3321,(R Z6969 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z577 76),(R Z4925 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5630,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2402 43),Z6472,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5231 u93 93) u117 117),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5781,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2655,Z6714,Z2655,Z2655⟩,⟨(R Z4208 u100 100),(R (R Z7529 u28 28) u116 116),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4268 u100 100),Z7614,(R u1 Z12 1)⟩,⟨(R Z783 u12 12),Z5298,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1717,Z5845,Z1717,Z1717⟩,⟨Z2683,Z6748,Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4432,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5435,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6096 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),Z6882,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4632,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5540 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2245 43),Z6324,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3386,Z7018,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4975 u93 93) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1390 u95 95),(R Z5667 u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2487,(R Z6542 u28 28),Z2487,Z2487⟩,⟨Z3823,(R Z7297 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4316 u93 93),(R Z7665 u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5333 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5964,Z1758,Z1758⟩,⟨(R Z2821 u117 117),Z6785,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z290,Z4464,Z290,Z290⟩,⟨Z1028,Z5462,Z1028,Z1028⟩,⟨(R u7 Z1993 7),Z6154,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u116 116),Z6900,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4664,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1217,(R (R Z5573 u93 93) u117 117),Z1217,Z1217⟩,⟨Z2308,Z6390,Z2308,Z2308⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩,⟨⟨(R Z649 u93 93),Z5014,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5696 u100 100),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2547 121),Z6616,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4072,Z7370,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R Z7750 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),Z5371,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,Z6002,Z1820,Z1820⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6816 u116 116),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4508 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5494,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6208,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6934,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z491,Z4699,Z491,Z491⟩,⟨(R u57 Z1253 57),(R Z5596 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2347,Z6440,Z2347,Z2347⟩,⟨Z3519,(R Z7150 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z696,(R Z5196 u100 100),Z696,Z696⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5748 u117 117),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨(R Z4107 u117 117),(R (R Z7451 u28 28) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4403 u93 93),Z7802,(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5413 u117 117),Z928,Z928⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6856,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4568,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,(R (R Z5517 u93 93) u117 117),Z1129,Z1129⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z581 76),(R Z4940 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1336 u94 94),(R Z5639 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2412 43),Z6492,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3641,Z7232,Z3641,Z3641⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5243 u117 117),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨Z2659,Z6719,Z2659,Z2659⟩,⟨Z4228,(R Z7562 u116 116),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4291,Z7627,(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z5304,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4444,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5439 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1954 104),Z6112,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6886,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4640,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R Z5549 u93 93),Z1191,Z1191⟩,⟨Z2253,(R Z6342 u116 116),Z2253,Z2253⟩,⟨Z3413,Z7023,Z3413,Z3413⟩⟩,⟨⟨Z609,Z4983,Z609,Z609⟩,⟨Z1421,(R Z5680 u100 100),Z1421,Z1421⟩,⟨(R u104 Z2495 104),(R Z6554 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3914,Z7303,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4322 u100 100),(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z5344,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1762 u100 100),Z5974,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2828,(R Z6791 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z296,(R Z4483 u100 100),Z296,Z296⟩,⟨Z1046,Z5468,Z1046,Z1046⟩,⟨(R u104 Z2070 104),Z6168,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z3123 u116 116),Z6911,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z472,Z4675,Z472,Z472⟩,⟨Z1223,(R Z5579 u93 93),Z1223,Z1223⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6400,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z653,Z5034,Z653,Z653⟩,⟨(R u84 Z1438 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2576,(R Z6624 u116 116),Z2576,Z2576⟩,⟨Z4084,Z7387,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4369 u93 93),(R Z7755 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),Z5395,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,Z6014,Z1827,Z1827⟩,⟨Z2878,Z6822,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),Z4531,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5499 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),(R Z6226 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z6940,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4704,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1271 121),Z5611,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,(R Z7168 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z703 u94 94),(R Z5210 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u31 Z1574 31),Z5766,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2623,(R Z6694 u116 116),Z2623,Z2623⟩,⟨Z4192,(R Z7472 u116 116),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4407 u93 93) u117 117),(R Z7813 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R Z5420 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1897,Z6056,Z1897,Z1897⟩,⟨(R u121 Z2950 121),(R Z6861 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4579,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1139 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R Z6288 u116 116),Z2186,Z2186⟩,⟨Z3355,Z6985,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z585 76),(R Z4952 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1340 u94 94),Z5644,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6506,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3649,Z7265,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z5253 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z5825,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),Z6724,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4236,Z7577,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4299 u117 117),Z7639,(R u65 Z20 65)⟩,⟨(R u76 Z796 76),Z5310,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1734,(R Z5864 u117 117),Z1734,Z1734⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6760,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z264,Z4451,Z264,Z264⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5446 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6124,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4651,Z436,Z436⟩,⟨(R Z1203 u20 20),(R (R Z5562 u93 93) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2268 u12 12),Z6356,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3422,(R Z7032 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z621,(R Z4992 u100 100),Z621,Z621⟩,⟨(R u84 Z1425 84),(R Z5687 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2503,(R (R Z6564 u28 28) u116 116),Z2503,Z2503⟩,⟨Z4055,(R Z7333 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R Z7710 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5352 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1767 43),Z5982,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u63 Z2833 63),Z6798,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4488 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1072 u117 117),Z5482,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6184,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 Z3198 126),Z6920,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4682,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1227 84),(R Z5587 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2325,(R Z6412 u28 28),Z2325,Z2325⟩,⟨Z3491,(R Z7097 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5040,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u31 Z1459 31),Z5712,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6638,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4095,(R Z7409 u116 116),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4376 u93 93) u100 100),(R (R Z7764 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5400,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R Z6022 u116 116),Z1834,Z1834⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6837 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),Z4542,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,Z5506,Z1112,Z1112⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨(R Z3315 u127 127),(R Z6961 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4716 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1288,Z5615,Z1288,Z1288⟩,⟨(R u126 Z2391 126),Z6462,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3608,(R Z7178 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5223 u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z5774,Z1649,Z1649⟩,⟨(R (R Z2634 u59 59) u179 179),Z6708,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,⟨(R Z4200 u93 93),Z7508,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4413 u93 93),Z7822,(R Z164 u20 20)⟩,⟨(R u84 Z948 84),(R Z5425 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6070,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2954 121),Z6866,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4622,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u43 Z2196 43),Z6300,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z589 76),Z4961,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1358 31),Z5650,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2454,Z6520,Z2454,Z2454⟩,⟨Z3665,Z7275,Z3665,Z3665⟩⟩,⟨⟨Z758,(R Z5264 u117 117),Z758,Z758⟩,⟨(R u65 Z1698 65),Z5830,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6731,Z2668,Z2668⟩,⟨Z4246,(R Z7591 u28 28),Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4263,Z7605,(R u1 Z6 1)⟩,⟨(R Z779 u12 12),Z5285,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z5840,Z1706,Z1706⟩,⟨Z2677,Z6744,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4424 u100 100),(R Z7849 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z5431 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),Z6090,(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨(R u121 Z2959 121),Z6878,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4628,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z5535 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨Z3382,Z7013,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z594 76),(R Z4971 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1381,(R Z5664 u100 100),Z1381,Z1381⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6532,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3756,(R Z7292 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4307,(R (R Z7650 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z808,Z5325,Z808,Z808⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R u126 Z2815 126),Z6780,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z285,Z4457,Z285,Z285⟩,⟨Z1023,(R Z5451 u100 100),Z1023,Z1023⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z6897,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z458,(R Z4659 u117 117),Z458,Z458⟩,⟨Z1212,(R (R Z5568 u93 93) u117 117),Z1212,Z1212⟩,⟨(R (R Z2289 u100 100) u107 107),Z6376,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3441,Z7055,Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z4999 u100 100),Z632,Z632⟩,⟨(R u76 Z1430 76),(R Z5693 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2535 121),Z6606,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4064,(R Z7359 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4348,(R Z7744 u28 28),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5359 u100 100) u117 117),Z864,Z864⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5992 u28 28),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2858,Z6810,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4500 u100 100) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5489,Z1077,Z1077⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6202,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3205 126),Z6928,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨(R u57 Z1244 57),(R Z5593 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,⟨Z3505,(R Z7133 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z683,Z5049,Z683,Z683⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5741,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2610 u116 116),Z6650,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4102,(R Z7442 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4392 u93 93),Z7797,(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5409,Z910,Z910⟩,⟨Z1874,Z6032,Z1874,Z1874⟩,⟨(R u104 Z2924 104),(R Z6845 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R Z5514 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,Z6262,Z2164,Z2164⟩,⟨Z3322,Z6971,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z578 76),Z4930,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5632,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),Z6484,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3633,Z7220,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z720 7),(R Z5233 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5783 u117 117),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2656,Z6716,Z2656,Z2656⟩,⟨Z4216,Z7548,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4276,(R Z7616 u116 116),(R u1 Z13 1)⟩,⟨(R Z784 u12 12),(R Z5299 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1720,(R Z5848 u117 117),Z1720,Z1720⟩,⟨(R Z2692 u20 20),Z6749,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4439,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),Z5436,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1951 104),Z6100,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),(R Z6883 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4635 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1177 u95 95),(R Z5544 u93 93),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u43 Z2247 43),Z6328,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3388,Z7019,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z598 76),(R Z4977 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1391,(R (R Z5668 u100 100) u117 117),Z1391,Z1391⟩,⟨(R u104 Z2488 104),(R Z6544 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3854,Z7299,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4319,Z7672,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R (R Z5336 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),Z5968,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z6786,Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4472 u100 100),Z293,Z293⟩,⟨Z1032,Z5465,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6160,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u116 116),Z6901,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z4666,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1219 84),(R Z5575 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,⟨Z3447,Z7064,Z3447,Z3447⟩⟩,⟨⟨(R Z650 u93 93),Z5016,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 Z1435 84),(R (R Z5698 u100 100) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),Z6618,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4076 u100 100),Z7379,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u117 117),(R Z7751 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z5375,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,Z6004,Z1821,Z1821⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6817,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4516,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5495 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6212,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z6936 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z493,Z4700,Z493,Z493⟩,⟨(R u57 Z1254 57),Z5598,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2377 126),(R Z6442 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z7154,Z3521,Z3521⟩⟩,⟨⟨(R Z699 u94 94),Z5201,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5750,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2617,(R Z6668 u116 116),Z2617,Z2617⟩,⟨Z4111,Z7461,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4404 u93 93),Z7804,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,Z6046,Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z6857,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4571,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5518 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,⟨Z3351,Z6978,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z582 76),Z4945,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1337 u94 94),Z5640,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6494 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3642,(R Z7254 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z733 71),Z5245,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6720,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4231,(R Z7568 u28 28),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4292,(R Z7630 u116 116),(R u1 Z17 1)⟩,⟨(R u76 Z791 76),Z5305,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1729,(R Z5857 u117 117),Z1729,Z1729⟩,⟨Z2738,Z6756,Z2738,Z2738⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨(R u84 Z1010 84),Z5441,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4642,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R Z5559 u93 93),Z1197,Z1197⟩,⟨Z2254,(R Z6344 u116 116),Z2254,Z2254⟩,⟨Z3415,Z7024,Z3415,Z3415⟩⟩,⟨⟨Z615,Z4984,Z615,Z615⟩,⟨(R u84 Z1422 84),(R Z5681 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2497 104),(R Z6558 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3931,(R Z7322 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4323 u100 100),(R Z7691 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5345,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5976,Z1763,Z1763⟩,⟨Z2829,Z6792,Z2829,Z2829⟩⟩,⟨⟨Z297,(R Z4484 u100 100),Z297,Z297⟩,⟨Z1047,(R Z5469 u117 117),Z1047,Z1047⟩,⟨(R u104 Z2072 104),Z6172,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6915 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z473,Z4676,Z473,Z473⟩,⟨Z1224,(R (R Z5581 u93 93) u117 117),Z1224,Z1224⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6404,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3472,Z7076,Z3472,Z3472⟩⟩,⟨⟨Z654,Z5036,Z654,Z654⟩,⟨(R u76 Z1439 76),(R (R Z5703 u100 100) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6626,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4090,Z7392,Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4371 u93 93),(R (R Z7757 u28 28) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5397,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,Z6016,Z1828,Z1828⟩,⟨Z2885,Z6826,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z325 71),Z4535,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,Z5500,Z1103,Z1103⟩,⟨(R Z2131 u107 107),(R Z6228 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3304 126),Z6942,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4711 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1276 121),Z5612,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z6452,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R Z7170 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z704 u94 94),(R Z5218 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨Z2626,Z6700,Z2626,Z2626⟩,⟨Z4196,(R Z7484 u116 116),Z4196,Z4196⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u93 93) u117 117),(R Z7815 u116 116),Z141⟩,⟨Z943,(R Z5421 u93 93),Z943,Z943⟩,⟨Z1902,Z6060,Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6862,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4580,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6292,Z2187,Z2187⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z586 76),(R Z4954 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,Z5645,Z1341,Z1341⟩,⟨(R (R Z2451 u103 103) u127 127),Z6508,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3651,Z7268,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z746 71),(R Z5256 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),Z6725,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4239 u117 117),(R Z7578 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4300 u117 117),(R Z7645 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R Z5315 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1738,Z5866,Z1738,Z1738⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6761,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4452,Z267,Z267⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5447 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6126,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3059 121),(R Z6891 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4652,Z440,Z440⟩,⟨(R Z1205 u20 20),(R Z5563 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2280,Z6360,Z2280,Z2280⟩,⟨Z3424,(R Z7034 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z623,(R Z4995 u100 100),Z623,Z623⟩,⟨(R u76 Z1426 76),(R Z5688 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,(R Z6566 u28 28),Z2507,Z2507⟩,⟨Z4056,Z7342,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4332,Z7714,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5353 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1770 43),Z5984,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u63 Z2836 63),(R Z6804 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4492 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5483,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6188,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u126 Z3200 126),(R Z6922 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4683,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1232,(R Z5588 u100 100),Z1232,Z1232⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3498,Z7107,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5042,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u31 Z1461 31),Z5715,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2596,Z6642,Z2596,Z2596⟩,⟨Z4096,(R Z7413 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4380 u93 93),(R Z7765 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5401,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,(R Z6024 u116 116),Z1838,Z1838⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6840 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4543,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1114,(R (R Z5509 u93 93) u100 100),Z1114,Z1114⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z573 76),Z4722,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1296,Z5625,Z1296,Z1296⟩,⟨(R u126 Z2393 126),Z6464,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,Z7185,Z3609,Z3609⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5227 u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1650,Z5777,Z1650,Z1650⟩,⟨(R (R Z2635 u59 59) u179 179),(R Z6710 u116 116),(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩,⟨Z4203,Z7511,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4414 u93 93),Z7827,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z950 84),(R Z5426 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6074,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6867 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4623,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1148 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2198 43),Z6304,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3375,(R Z6997 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z590 76),Z4964,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1369,(R Z5653 u100 100),Z1369,Z1369⟩,⟨Z2461,Z6522,Z2461,Z2461⟩,⟨Z3666,(R Z7276 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z772,Z5266,Z772,Z772⟩,⟨(R u65 Z1700 65),(R Z5832 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6733,Z2669,Z2669⟩,⟨Z4248,(R Z7593 u28 28),Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4264,(R Z7610 u116 116),(R u1 Z7 1)⟩,⟨(R Z780 u12 12),Z5290,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨Z2678,Z6745,Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4428,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),Z5432,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6092,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R Z6879 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4630,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1167 71),(R Z5536 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2243 43),Z6320,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3384,(R Z7014 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z595 76),(R Z4972 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1388 u95 95),(R Z5665 u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u104 Z2482 104),(R Z6538 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3795,Z7294,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4308,(R Z7651 u28 28),(R u65 Z26 65)⟩,⟨Z811,(R Z5327 u93 93),Z811,Z811⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u126 Z2816 126),Z6782,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,Z4459,Z287,Z287⟩,⟨Z1025,(R Z5452 u100 100),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6144,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6898,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,(R Z4660 u117 117),Z459,Z459⟩,⟨(R u84 Z1213 84),(R Z5569 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2295,Z6380,Z2295,Z2295⟩,⟨Z3443,Z7056,Z3443,Z3443⟩⟩,⟨⟨(R Z646 u93 93),(R Z5000 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1431 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),Z6608,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4068 u93 93),(R (R Z7360 u28 28) u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R (R Z7746 u28 28) u116 116),(R u1 Z42 1)⟩,⟨Z882,(R Z5360 u100 100),Z882,Z882⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5998,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6811,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4504 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5490 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6204,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z6929,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z485,(R Z4695 u117 117),Z485,Z485⟩,⟨(R u57 Z1245 57),(R (R Z5594 u100 100) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2345,Z6434,Z2345,Z2345⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩,⟨⟨Z689,(R Z5052 u117 117),Z689,Z689⟩,⟨(R u31 Z1558 31),Z5744,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2611,Z6652,Z2611,Z2611⟩,⟨Z4103,(R Z7446 u28 28),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4396 u93 93),Z7799,(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z5410,Z915,Z915⟩,⟨Z1876,Z6036,Z1876,Z1876⟩,⟨(R Z2926 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4564,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),(R Z5515 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨Z3323,(R Z6972 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z579 76),Z4932,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1322,Z5636,Z1322,Z1322⟩,⟨(R u43 Z2406 43),(R Z6486 u116 116),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3635,(R Z7225 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5235 u100 100),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5784 u117 117),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2657,Z6717,Z2657,Z2657⟩,⟨Z4224,(R Z7550 u116 116),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4284,(R Z7621 u116 116),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),Z5301,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,Z5850,Z1723,Z1723⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4440,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),Z5437,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1952 104),Z6104,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2964 121),Z6884,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4636 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5545 u93 93),Z1182,Z1182⟩,⟨(R u43 Z2248 43),Z6334,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3390,(R Z7020 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4979 u100 100),Z599,Z599⟩,⟨(R Z1392 u95 95),(R Z5669 u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u104 Z2489 104),(R Z6546 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3866,Z7300,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4320,Z7674,(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5338 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u100 100),Z5970,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,Z6787,Z2826,Z2826⟩⟩,⟨⟨Z294,(R Z4473 u100 100),Z294,Z294⟩,⟨Z1038,Z5466,Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z6162 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,Z6905,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z469 76),Z4668,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1220 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2313,(R Z6394 u116 116),Z2313,Z2313⟩,⟨Z3469,Z7067,Z3469,Z3469⟩⟩,⟨⟨(R Z651 u93 93),Z5019,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u76 Z1436 76),(R Z5699 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2556 u117 117),Z6620,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4079,Z7380,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4360,(R (R Z7752 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z5380,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6006,Z1822,Z1822⟩,⟨(R (R Z2876 u103 103) u127 127),Z6818,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4524,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5496,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6218,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3301 126),Z6938,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u43 Z509 43),Z4702,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u121 Z1265 121),Z5606,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z6444 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3524,Z7155,Z3524,Z3524⟩⟩,⟨⟨(R Z701 u94 94),Z5206,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u31 Z1564 31),(R Z5764 u117 117),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2619,Z6672,Z2619,Z2619⟩,⟨Z4112,(R Z7466 u116 116),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4405 u93 93) u117 117),(R Z7806 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z5418 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6048,Z1893,Z1893⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z6859,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z362 71),Z4572,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5519 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z6284,Z2183,Z2183⟩,⟨Z3352,Z6979,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z583 76),Z4947,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1338,Z5641,Z1338,Z1338⟩,⟨(R u63 Z2415 63),(R Z6496 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3644,(R (R Z7255 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z736 71),(R Z5248 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5820,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),(R Z6721 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4232,Z7571,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4295,(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨Z794,(R Z5307 u117 117),Z794,Z794⟩,⟨Z1730,(R Z5858 u117 117),Z1730,Z1730⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6757,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z261,Z4448,Z261,Z261⟩,⟨(R u84 Z1013 84),(R Z5443 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1960,Z6116,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6888,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R Z5560 u93 93),Z1198,Z1198⟩,⟨Z2256,Z6348,Z2256,Z2256⟩,⟨Z3417,(R Z7025 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4987 u117 117),Z618,Z618⟩,⟨(R u76 Z1423 76),(R Z5682 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u104 Z2498 104),(R Z6560 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3935,Z7329,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4324 u100 100),(R Z7693 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z5348 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),Z5978,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u63 Z2830 63),Z6794,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z298,(R Z4485 u100 100),Z298,Z298⟩,⟨Z1049,Z5471,Z1049,Z1049⟩,⟨(R u104 Z2076 104),Z6176,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3195 126),Z6916,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z476,(R Z4679 u117 117),Z476,Z476⟩,⟨(R u84 Z1225 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6408,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3488,Z7078,Z3488,Z3488⟩⟩,⟨⟨Z657,Z5037,Z657,Z657⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5705 u100 100),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6628,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4091,Z7396,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4372 u93 93),(R Z7758 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5398,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1832,Z6018,Z1832,Z1832⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6828,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4539 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5501,Z1105,Z1105⟩,⟨Z2136,Z6232,Z2136,Z2136⟩,⟨(R u126 Z3305 126),(R Z6944 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4712 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1277 121),(R Z5613 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z6454 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3548,Z7173,Z3548,Z3548⟩⟩,⟨⟨Z705,Z5220,Z705,Z705⟩,⟨(R u31 Z1614 31),(R Z5770 u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2629,(R Z6702 u116 116),Z2629,Z2629⟩,⟨(R Z4197 u93 93),(R Z7491 u28 28),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4411 u93 93),(R Z7817 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z945 84),(R Z5423 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u103 103),(R Z6062 u28 28),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4582,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5526 u93 93) u100 100),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2188,Z6294,Z2188,Z2188⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z587 76),Z4958,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u31 Z1352 31),(R Z5647 u117 117),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6512,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3661,(R Z7270 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),Z5258,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5828 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6728,Z2665,Z2665⟩,⟨(R Z4240 u117 117),(R Z7589 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R Z7646 u28 28),(R u65 Z22 65)⟩,⟨Z798,Z5319,Z798,Z798⟩,⟨Z1743,(R Z5869 u117 117),Z1743,Z1743⟩,⟨(R u126 Z2809 126),(R Z6762 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,(R Z4453 u117 117),Z268,Z268⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5448 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1965 104),Z6128,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨Z446,Z4654,Z446,Z446⟩,⟨Z1206,(R Z5564 u93 93),Z1206,Z1206⟩,⟨(R u76 Z2281 76),(R Z6364 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3425,Z7035,Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z4996 u100 100),Z625,Z625⟩,⟨Z1427,(R (R Z5689 u100 100) u117 117),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z6568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4059,(R Z7343 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,(R Z7716 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5356 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z1773 43),Z5986,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2837,Z6806,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z308 7),(R Z4494 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5484 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6192,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u126 Z3201 126),Z6924,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4684,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1235,(R Z5590 u100 100),Z1235,Z1235⟩,⟨Z2336,Z6420,Z2336,Z2336⟩,⟨Z3500,(R Z7118 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5044,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5730,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2605,Z6644,Z2605,Z2605⟩,⟨Z4098,Z7416,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4384 u93 93),(R (R Z7766 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z907,Z5403,Z907,Z907⟩,⟨(R (R Z1843 u40 40) u164 164),Z6026,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R u104 Z2912 104),(R Z6841 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z334,Z4544,Z334,Z334⟩,⟨Z1118,(R Z5510 u93 93),Z1118,Z1118⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6248,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z574 76),Z4723,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5628 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2394 126),Z6466,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,Z7195,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),(R Z5228 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z5779 u117 117),Z1652,Z1652⟩,⟨Z2651,(R Z6712 u116 116),Z2651,Z2651⟩,⟨Z4204,Z7518,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4415 u93 93),(R Z7828 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5427 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6868,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5530 u93 93) u100 100),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u43 Z2207 43),Z6308,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3376,(R (R Z6999 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z591 76),(R Z4966 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1370,(R Z5656 u100 100),Z1370,Z1370⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6524,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3668,Z7287,Z3668,Z3668⟩⟩,⟨⟨Z773,Z5269,Z773,Z773⟩,⟨(R u65 Z1701 65),(R Z5833 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,(R Z6738 u28 28),Z2671,Z2671⟩,⟨Z4256,(R Z7594 u28 28),Z4256,Z4256⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37413 ok37413)
