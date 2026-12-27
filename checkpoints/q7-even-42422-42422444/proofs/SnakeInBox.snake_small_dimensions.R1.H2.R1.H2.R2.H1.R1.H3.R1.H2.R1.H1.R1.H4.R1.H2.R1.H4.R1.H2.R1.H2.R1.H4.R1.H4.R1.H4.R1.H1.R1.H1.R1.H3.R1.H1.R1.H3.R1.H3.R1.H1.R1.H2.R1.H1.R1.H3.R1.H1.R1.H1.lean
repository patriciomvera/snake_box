import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567329103916) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 1035927976967716918) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 1130511269750145062) (lf 105015575691422) (lf 105015575691422)) (node (lf 531485236082262086) (lf 828753601907441700) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 13490004101) (lf 1080980467862077524) (lf 13490004101) (lf 13490004101)) (node (lf 12282355879) (lf 8265096220299510841420) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1130534361105285182) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 12348751942) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 8855446045267516456984) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1130500272620437512) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 7231979435594699227144) (lf 16040845519) (lf 16040845519)) (lf 3293443)) (node (node (lf 10256524826167014998022) (lf 1080958476085968940) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557064724) (lf 137998642118676) (lf 3557064724) (lf 3557064724)) (node (lf 66526426865737) (lf 5682272796012252938260) (lf 66526426865737) (lf 66526426865737)) (lf 3195211))) (node (node (node (lf 1597573) (lf 100064886997046) (lf 1597573) (lf 1597573)) (node (lf 15101075609) (lf 1035940071326974010) (lf 15101075609) (lf 15101075609)) (node (lf 5570601027) (lf 1103489672254357546) (lf 5570601027) (lf 5570601027)) (node (lf 1974473) (lf 7453250308979743342630) (lf 1974473) (lf 1974473))) (node (node (lf 42334217805837) (lf 125353654681700) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450149) (lf 8855464092651374805076) (lf 1450149) (lf 1450149)) (node (lf 99739700883462732043010058) (lf 16845045830) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 936853182003937342) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 819740902141902876) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 1130525561388253192) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 5682263784414951669772) (lf 132505178595529) (lf 132505178595529)) (lf 3211535)) (node (node (lf 84122774184073) (lf 8265096207105371308084) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 134700241453078) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 101165002440724) (lf 1826911) (lf 1826911)) (lf 3244399))) (node (node (node (lf 1409392645) (lf 9060565050) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1080990361923141690) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1130514568956166192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 999890383050162214) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 7379472332187444281368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 8855464099248444571744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633099788) (lf 134706147213400) (lf 43985633099788) (lf 43985633099788)) (lf 2023655)) (node (node (lf 29139004497941) (lf 1035913683316555804) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 1103486371706159116) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 675616914617319436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 1035927976698921014) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 101717107974297) (lf 1103496268250480666) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321425) (lf 747680006213517334) (lf 15101321425) (lf 15101321425)) (lf 954846692946640920))) (node (node (node (lf 1105927) (lf 954873081494143048) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1035933475465379904) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 16443179096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856716849) (lf 936845484885590064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 864774699392434200) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 1080990362460094566) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 7674521149379438624776) (lf 1695823) (lf 1695823)) (lf 7919747166)) (node (node (lf 99516071190661) (lf 8265042159511796252716) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 1103473178103300116) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 792710504929165324) (lf 117112149942421) (lf 117112149942421)) (lf 3178801)) (node (node (lf 86321998758028) (lf 918834386655871030) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244535) (lf 134701180829732) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 1071939182068957206) (lf 1876069) (lf 1876069)) (lf 85771235835932)))) (node (node (node (node (lf 548869) (lf 954862086109429812) (lf 548869) (lf 548869)) (node (lf 15100797085) (lf 900825483422728250) (lf 15100797085) (lf 15100797085)) (node (lf 532528) (lf 1103496269055787046) (lf 532528) (lf 532528)) (node (lf 16577847527) (lf 765702101304426532) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379382255801213173892) (lf 116557561659476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 1008918474770874444) (lf 11879637157) (lf 11879637157)) (node (lf 48933166948361) (lf 1130514570298343492) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 114361558040656) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 1035911485232824344) (lf 1187981) (lf 1187981)) (node (lf 4228243495) (lf 1130507969201946632) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 8781505937789120135176) (lf 53331750395977) (lf 53331750395977)) (lf 3211529)) (node (node (lf 10268893331) (lf 819754096281436212) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 1130488178931875862) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287234073) (lf 6051225691885624573972) (lf 53332287234073) (lf 53332287234073)) (lf 3244369))) (node (node (node (lf 1204363) (lf 100062672109579) (lf 1204363) (lf 1204363)) (node (lf 1008911880251736216) (lf 116556286296122) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14161584323) (lf 1130514568553513002) (lf 14161584323) (lf 14161584323)) (node (lf 60480320979018) (lf 855785095410728998) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000834017453136196747268) (lf 126452897874022) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416589961) (lf 1035944470581657684) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 138004682096710) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 999906875724578884) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 864776896402423836) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 1130484879725854732) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724066449) (lf 6493920523659648335884) (lf 114912724066449) (lf 114912724066449)) (lf 3326223)) (node (node (lf 101715094462601) (lf 8412724202890844700724) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 1130493676758532122) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087583) (lf 882786896731209748) (lf 6376087583) (lf 6376087583)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 8053538823) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 131949449314362) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 138000521166896) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 909828291207708714) (lf 7449960551) (lf 7449960551))) (node (node (lf 385041) (lf 7379508360984463310872) (lf 385041) (lf 385041)) (node (lf 96218878664867) (lf 1035951067651424352) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082829) (lf 630578719320277000) (lf 114912724082829) (lf 114912724082829)) (lf 991350)) (node (node (lf 46732801187861) (lf 1080949680529866780) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 134699570216972) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 6272586616372495335436) (lf 6107586579) (lf 6107586579)) (lf 3227941)) (node (node (lf 85772310036618) (lf 7527136373262611120182) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953526453) (lf 1130534358689366042) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 7453250300183650320406) (lf 1859683) (lf 1859683)) (lf 1035911486239457304))) (node (node (node (lf 581639) (lf 109960491778120) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 918844283200045128) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 134706147819630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192107217) (lf 999895880608448560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1695883) (lf 7822338305145354944536) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1103463281693196296) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 738665110377365512) (lf 7449747535) (lf 7449747535)) (lf 17248952545)) (node (node (lf 117108525670533) (lf 8486457131592242069548) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840803) (lf 1103478675661520916) (lf 3959840803) (lf 3959840803)) (node (lf 134154714382484) (lf 909828289194442764) (lf 134154714382484) (lf 134154714382484)) (lf 3309887)) (node (node (lf 6375596059) (lf 8855392018564662329398) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 1130517866685792292) (lf 34638576148527) (lf 34638576148527)) (node (lf 6778552356) (lf 828753601236353050) (lf 6778552356) (lf 6778552356)) (lf 85771236081692)))) (node (node (node (node (lf 286739) (lf 98965375500340) (lf 286739) (lf 286739)) (node (lf 10537345169) (lf 1035933474257109050) (lf 10537345169) (lf 10537345169)) (node (lf 17248559295) (lf 1130525563401519142) (lf 17248559295) (lf 17248559295)) (node (lf 1108016365720846502) (lf 855774093852000292) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 7114276871) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 112158239965260) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 138001863344196) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 882809985267433534) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 8486276978811053899804) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 137997836664840) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 909801896486158344) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326217)) (node (node (lf 12282224791) (lf 864790090541957172) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 1130500273559961622) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 6493992585651732906004) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211609))) (node (node (node (lf 1597587) (lf 100064887242806) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 131948912263226) (lf 1335331) (lf 1335331)) (node (lf 1017928978064244931) (lf 1130534359763107882) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16175177957) (lf 936849888703545382) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293049477) (lf 9329115242) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 125352379449434) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263389532298) (lf 1130525565817438282) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007221) (lf 999913472794427462) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 918820093944234012) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 1103472078054785036) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 666609715362562060) (lf 132506252353737) (lf 132506252353737)) (lf 3162391)) (node (node (lf 828746454143238280) (lf 1035926878395613236) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 134702523695130) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 936830092259754004) (lf 123160269275294) (lf 123160269275294)) (lf 774702707851493400))) (node (node (node (lf 11074084997) (lf 105562445135936) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 918839885153534016) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 138001461477438) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507192058031) (lf 7453340383171314171946) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253959) (lf 810731503863889944) (lf 253959) (lf 253959)) (node (lf 94569476931722) (lf 1035953265735155812) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 666607516339306504) (lf 114912724033677) (lf 114912724033677)) (lf 2056429)) (node (node (lf 86321931657363) (lf 918828887084318764) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833297) (lf 1130517865075179532) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 6272640659568023879692) (lf 1728707) (lf 1728707)) (lf 3227943)) (node (node (lf 1946370068) (lf 8486367065097252634678) (lf 1946370068) (lf 1946370068)) (node (lf 864792845495992472) (lf 1130496975964553252) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7181492323) (lf 936849887629803542) (lf 7181492323) (lf 7181492323)) (lf 774704907143184412))) (node (node (node (lf 1122313) (lf 112159515033676) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 109959216578632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 138001460543550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507191877809) (lf 104465953390654) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433759) (lf 8265096191712208519192) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907620) (lf 1103466580228128776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 747672310840082440) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 7822122132367603810436) (lf 94566053789740) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 1103486372243030036) (lf 12148170899) (lf 12148170899)) (node (lf 14899888278) (lf 7231979437793722482700) (lf 14899888278) (lf 14899888278)) (lf 3342661)) (node (node (lf 1302683) (lf 100063611928630) (lf 1302683) (lf 1302683)) (node (lf 96111964126363120197550110) (lf 1130534359360454692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369543845) (lf 765696604954247194) (lf 15369543845) (lf 15369543845)) (lf 900814492802809900)))) (node (node (node (node (lf 1106053) (lf 864791193341919286) (lf 1106053) (lf 1106053)) (node (lf 15100780689) (lf 954873077803057210) (lf 15100780689) (lf 15100780689)) (node (lf 1153027620231119024) (lf 1130500274902138922) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1974503) (lf 90165859631140) (lf 1974503) (lf 1974503))) (node (node (lf 1400971) (lf 1035951068658057312) (lf 1400971) (lf 1400971)) (node (lf 1515687) (lf 8486511196778003169364) (lf 1515687) (lf 1515687)) (node (lf 50032947060803) (lf 138002265882694) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 936853181466984510) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 8486313007608072929308) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1130517864806744072) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 936823495189987336) (lf 114912858317001) (lf 114912858317001)) (lf 3260685)) (node (node (lf 48929945346069) (lf 8265042163909842763828) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581576726) (lf 1130511268676403222) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 50033349713947) (lf 7010528441314304147476) (lf 50033349713947) (lf 50033349713947)) (lf 3293535))) (node (node (node (lf 872488965) (lf 9328869434) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 123153356161082) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1103489672657010736) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 7231979452087373643814) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 7822122132363240767512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58826892337187) (lf 131948912394330) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535388921925) (lf 138002668650576) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 1071971067906162768) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 954848890963263516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491191824) (lf 1103478675124649996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8265082710607389065360) (lf 8191020978444014092300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3293463)) (node (node (lf 50031738724379) (lf 918834384642457654) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 134700509741082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510329944) (lf 6272631657866327261206) (lf 6510329944) (lf 6510329944)) (lf 819738704393715736))) (node (node (node (lf 13221601413) (lf 1080969472745799744) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 105561170067520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 134703731900490) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436039342) (lf 101166881636400) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81605370723245044590002182) (lf 864774695634288664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 125352379498596) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 8781316786604770230280) (lf 936861435992506508) (lf 936861435992506508)) (lf 140754267570412)) (node (node (lf 117108525670547) (lf 94566053527596) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 1130534357749841932) (lf 132504104607889) (lf 132504104607889)) (node (lf 48384216547396) (lf 828755799320117260) (lf 48384216547396) (lf 48384216547396)) (lf 3162411)) (node (node (lf 10537361557) (lf 7822320307239519846454) (lf 10537361557) (lf 10537361557)) (node (lf 34088820293658) (lf 138001058660388) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789603) (lf 82469278236694) (lf 15369789603) (lf 15369789603)) (lf 85771235573788))) (node (node (node (lf 9740205143286557491204) (lf 112159515148364) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 8855473093253559795784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1130517868430622782) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174948529) (lf 936856486981271620) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187857) (lf 954846691940007960) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 1103473177297993736) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 101164197134344) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 7822230220957885309060) (lf 1026915281094344748) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 137998641971220) (lf 1482805) (lf 1482805)) (node (lf 135254830104726) (lf 909804095509413900) (lf 135254830104726) (lf 135254830104726)) (lf 3260743)) (node (node (lf 10671579287) (lf 1008906380142968886) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550638) (lf 134702523793446) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808365607) (lf 936849887898239002) (lf 61029808365607) (lf 61029808365607)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 90117) (lf 819754097556504628) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 1035927977907241014) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 134701315047462) (lf 1581121) (lf 1581121)) (node (lf 531485236082262054) (lf 747687702794911780) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 10268844169) (lf 116556286296071) (lf 10268844169) (lf 10268844169)) (node (lf 15503581351) (lf 954875278302806092) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 134703328313412) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 122058139484230) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 1008889887468552216) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 134702523547656) (lf 3154468903) (lf 3154468903)) (node (lf 1071978771065200842) (lf 855758700689211400) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3318163)) (node (node (lf 10256632912558071889926) (lf 94566053920812) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 1130525562193559572) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972287513) (lf 6272568606372032331796) (lf 48933972287513) (lf 48933972287513)) (lf 3244363))) (node (node (node (lf 1204359) (lf 1008906381149601846) (lf 1204359) (lf 1204359)) (node (lf 15101075601) (lf 112157300195386) (lf 15101075601) (lf 15101075601)) (node (lf 5033746499) (lf 1130511270018580522) (lf 5033746499) (lf 5033746499)) (node (lf 131956832239816) (lf 8781415882289246978086) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 80999653353768227677749252) (lf 126450951569419) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 1026937271326900308) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 134705073340486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 8781587032269226901566) (lf 2056371) (lf 2056371))) (node (node (lf 3422773267) (lf 864776894657544220) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 1103512759717183496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353743) (lf 6051198665889813790732) (lf 132506252353743) (lf 132506252353743)) (lf 3244303)) (node (node (lf 101715094462613) (lf 8486457135990288580660) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 137998776336406) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510338139) (lf 101165002588180) (lf 6510338139) (lf 6510338139)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 7114014731) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 126451891093562) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 1103496269726875696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584211051) (lf 936839987864404006) (lf 7584211051) (lf 7584211051))) (node (node (lf 139275) (lf 7822194189957278826520) (lf 139275) (lf 139275)) (node (lf 90068884478223274941366282) (lf 1026943868396666976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633050636) (lf 138004682096728) (lf 43985633050636) (lf 43985633050636)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 8855473069064303984668) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 1130507969470382092) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 675616915825278988) (lf 1728595) (lf 1728595)) (lf 3293467)) (node (node (lf 85232590957989897410068490) (lf 100062672142390) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 1130517866014703642) (lf 12953526455) (lf 12953526455)) (node (lf 17248821471) (lf 747680007421476886) (lf 17248821471) (lf 17248821471)) (lf 954846693215076376))) (node (node (node (lf 73735) (lf 109960223211592) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 105561170198592) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 16845832280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584202832) (lf 96762929397808) (lf 7584202832) (lf 7584202832))) (node (node (lf 1695889) (lf 7822320290746845429784) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 131949449314410) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 675614716802023432) (lf 5436465227) (lf 5436465227)) (lf 7919747134)) (node (node (lf 117108257235077) (lf 900814491527741484) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187619) (lf 1130494775867523092) (lf 3557187619) (lf 3557187619)) (node (lf 134154714497220) (lf 855785093665898508) (lf 134154714497220) (lf 134154714497220)) (lf 3211569)) (node (node (lf 1302559) (lf 8265096208204882935862) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 137999715713060) (lf 4362592315) (lf 4362592315)) (node (lf 6778798148) (lf 6272631660065350516762) (lf 6778798148) (lf 6778798148)) (lf 1008892087766876188)))) (node (node (node (node (lf 155659) (lf 954862086377865268) (lf 155659) (lf 155659)) (node (lf 12953313433) (lf 954868679756480570) (lf 12953313433) (lf 12953313433)) (node (lf 106115691389105) (lf 1130517866820010022) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 792723699068698660) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 123154631229530) (lf 1138699) (lf 1138699)) (node (lf 12416508069) (lf 1026932873280389196) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852041) (lf 1103496271069052996) (lf 48933703852041) (lf 48933703852041)) (node (lf 64877763379250) (lf 1071971072872398928) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 11879456909) (lf 83570937643032) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 1103489669972656136) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 882780298453483528) (lf 62127843418185) (lf 62127843418185)) (lf 3227913)) (node (node (lf 10671562903) (lf 98962086772788) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 1130493676490096662) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769369) (lf 6493947549655459119124) (lf 66526963769369) (lf 66526963769369)) (lf 3293521))) (node (node (node (lf 1335435) (lf 100064887128118) (lf 1335435) (lf 1335435)) (node (lf 1008911880251736208) (lf 123151745499194) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15235326147) (lf 1130517867088445482) (lf 15235326147) (lf 15235326147)) (node (lf 60480320978986) (lf 882806693175001126) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 95118293082253) (lf 131950724382826) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 116556286476372) (lf 1515697) (lf 1515697)) (node (lf 113263389532354) (lf 1103496271471706186) (lf 113263389532354) (lf 113263389532354)) (node (lf 9224480056518695862450) (lf 936856480538820676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 864776898415689756) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 1103464381473275916) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353741) (lf 828743704692031500) (lf 132506252353741) (lf 132506252353741)) (lf 3178773)) (node (node (lf 10268876937) (lf 8486511179185817124916) (lf 10268876937) (lf 10268876937)) (node (lf 105015642742935) (lf 1130494776270176282) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913153249393756454942) (lf 936830091722801172) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 109960223064075))) (node (node (node (lf 4630814725) (lf 9329115194) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 7822320312737077985344) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1130525564072607792) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960527) (lf 101166478983210) (lf 7449960527) (lf 7449960527))) (node (node (lf 647185) (lf 7822230218754297856024) (lf 647185) (lf 647185)) (node (lf 783720904639398026) (lf 1080987063388291168) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 630578720528236552) (lf 112713566560397) (lf 112713566560397)) (lf 8121139288)) (node (node (lf 83417800140907063963435012) (lf 810742498980167724) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 137998105100300) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 6493947545257412608012) (lf 1745107) (lf 1745107)) (lf 3309861)) (node (node (lf 86871821664394) (lf 7822284278442500816950) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115288703129) (lf 1103473179177041956) (lf 106115288703129) (lf 106115288703129)) (node (lf 6913040483) (lf 792716002487304214) (lf 6913040483) (lf 6913040483)) (lf 83570936971271))) (node (node (node (lf 1122439) (lf 109960223457352) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 8265096218100487585864) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167501956) (lf 138004682702958) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17248952559) (lf 882809992917844030) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302663) (lf 8265060162915189489688) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 1130484879457419272) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 738665111585325064) (lf 5302214727) (lf 5302214727)) (lf 17248952513)) (node (node (lf 117110136348821) (lf 954857687056285740) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 1130500273425743892) (lf 3959840787) (lf 3959840787)) (node (lf 14967005335) (lf 936849886958714892) (lf 14967005335) (lf 14967005335)) (lf 3350935)) (node (node (lf 4228112407) (lf 954863184614424630) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 134701180977188) (lf 34638576148511) (lf 34638576148511)) (node (lf 125909316706469) (lf 6494019610548032061466) (lf 125909316706469) (lf 125909316706469)) (lf 810742500255236140)))) (node (node (node (node (lf 548883) (lf 98965107179572) (lf 548883) (lf 548883)) (node (lf 12953297049) (lf 105560230330426) (lf 12953297049) (lf 12953297049)) (node (lf 12953526449) (lf 1103512761730449446) (lf 12953526449) (lf 12953526449)) (node (lf 16175128805) (lf 7674701308757696561188) (lf 16175128805) (lf 16175128805))) (node (node (lf 614411) (lf 9329000538) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 1080976068808933452) (lf 11879637129) (lf 11879637129)) (node (lf 14027399305) (lf 1130525565414785092) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 7674728344649111994430) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 774704905868115996) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1103492968507588616) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 936823494653034504) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 864790091615698996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 134702523662358) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691900403601361141784) (lf 6272640663966070390804) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227993))) (node (node (node (lf 1597603) (lf 105562444922938) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8053801018) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 134702523875376) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 101166210547750) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479093893) (lf 131950456012912) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 126450951569498) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 1103512764146368586) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023543) (lf 1071971067906097222) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 954848888949997596) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 1130493675819008012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 7453151215494289850380) (lf 123709085524113) (lf 123709085524113)) (lf 3211543)) (node (node (lf 1269787) (lf 98964100431924) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 138001058578458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 999880487445659668) (lf 1843297) (lf 1843297)) (lf 774702708119928856))) (node (node (node (lf 13221568645) (lf 1035933476472012864) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 8265096213702441074752) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 134703329247300) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957436235982) (lf 7674701312056231444522) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385055) (lf 819738698957897752) (lf 385055) (lf 385055)) (node (lf 95668988559498) (lf 8855473108646722584676) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323533) (lf 7674512142180183867400) (lf 130306155323533) (lf 130306155323533)) (lf 2105589)) (node (node (lf 99516071190675) (lf 94564040261676) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460881) (lf 134699570364428) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 828753600296828940) (lf 1728659) (lf 1728659)) (lf 3260711)) (node (node (lf 1946370060) (lf 864791191127326774) (lf 1946370060) (lf 1946370060)) (node (lf 34638576115755) (lf 1103478676735262756) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913024067) (lf 101165136805910) (lf 6913024067) (lf 6913024067)) (lf 810733703893778460))) (node (node (node (lf 9739988966106397196292) (lf 1080976070084001868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 1008916275747618888) (lf 1368103) (lf 1368103)) (node (lf 12027736546106405347334) (lf 1103492972131467326) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177937) (lf 1071961177267748926) (lf 16175177937) (lf 16175177937))) (node (node (lf 1695903) (lf 8412670144302153367576) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907596) (lf 1130488177992351752) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 792708307113869320) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 7822230220957885309074) (lf 8855446056262632734764) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388643) (lf 1130507970007253012) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104726) (lf 7674701295563557027852) (lf 135254830104726) (lf 135254830104726)) (lf 3162439)) (node (node (lf 1302679) (lf 8486511180285328752694) (lf 1302679) (lf 1302679)) (node (lf 106115691372719) (lf 1130496976098770982) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307497435301) (lf 792718201510559770) (lf 130307497435301) (lf 130307497435301)) (lf 918828891312324652)))) (node (node (node (node (lf 1138821) (lf 900819990360948790) (lf 1138821) (lf 1138821)) (node (lf 15101075613) (lf 109957203165242) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 134702523826218) (lf 1597507) (lf 1597507)) (node (lf 1892553) (lf 936838888352776228) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 123154631311456) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 8855446078252865290324) (lf 1368201) (lf 1368201)) (node (lf 58829979623499) (lf 134704133701702) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 104459510792254) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 810733702887145500) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 134699301928968) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 8781587002582412951560) (lf 123709085573325) (lf 123709085573325)) (lf 3293453)) (node (node (lf 48929945346057) (lf 900818889574252596) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957911) (lf 137998776188950) (lf 101717107957911) (lf 101717107957911)) (node (lf 51683154083914) (lf 7010555462912068419604) (lf 51683154083914) (lf 51683154083914)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 123154631229498) (lf 1409359877) (lf 1409359877)) (node (lf 3422904355) (lf 1080989262411497530) (lf 3422904355) (lf 3422904355)) (node (lf 55531042054213) (lf 1130511270421233712) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 8781505954281794551846) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 702645110793535512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 8053932122) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1130525566220091472) (lf 44535388921869) (lf 44535388921869)) (lf 974951)) (node (node (lf 1220629) (lf 85769960767516) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 1130500272888872972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855378520966094717072) (lf 8781316788803793485836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3326231)) (node (node (lf 50031738740763) (lf 954863182198292534) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 137999044624410) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510329936) (lf 738672806958759958) (lf 6510329936) (lf 6510329936)) (lf 83572212318232))) (node (node (node (lf 11074183301) (lf 105562176946240) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 1008911877701107776) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 138002266783818) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 1071957878195994672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 83568923983896) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 1080989262948466788) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697804) (lf 828744803935240200) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7986864191)) (node (node (lf 117110136283283) (lf 864785693569187884) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 1103464382010146836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216547348) (lf 7010528436916257636364) (lf 48384216547348) (lf 48384216547348)) (lf 3195179)) (node (node (lf 10537361549) (lf 8265042165009354391606) (lf 10537361549) (lf 10537361549)) (node (lf 34088820228122) (lf 1130507971080994852) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007363) (lf 999881586957139990) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172))) (node (node (node (lf 9740205143287027277830) (lf 116557561413716) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 1035937873511891016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 134702925807678) (lf 48933166964805) (lf 48933166964805)) (node (lf 141303419117745) (lf 107764488273988) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140957193) (lf 83570937511960) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1130494775062216712) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 936849886690279432) (lf 16040730831) (lf 16040730831)) (lf 3252619)) (node (node (lf 1237015) (lf 1035922479409578028) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 1130514567077117972) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332425) (lf 936825693676290060) (lf 53332287332425) (lf 53332287332425)) (lf 3293511)) (node (node (lf 12819095707) (lf 8486529194683838267446) (lf 12819095707) (lf 12819095707)) (node (lf 105565935550622) (lf 138001058676774) (lf 105565935550622) (lf 105565935550622)) (node (lf 65428391780423) (lf 101165405241370) (lf 65428391780423) (lf 65428391780423)) (lf 1035922481624170540))))) (node (node (node (node (node (lf 155653) (lf 98965375107124) (lf 155653) (lf 155653)) (node (lf 10671595673) (lf 100063612059702) (lf 10671595673) (lf 10671595673)) (node (lf 4362584112) (lf 137999849930790) (lf 4362584112) (lf 4362584112)) (node (lf 16040911075) (lf 828755800930730020) (lf 16040911075) (lf 16040911075))) (node (node (lf 13490069641) (lf 116557293224020) (lf 13490069641) (lf 13490069641)) (node (lf 15503646887) (lf 954875279242330188) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852101) (lf 138001863196740) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 130854232637510) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 1026904285978066968) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 138001058430984) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 7674701293364533772296) (lf 1712209) (lf 1712209)) (lf 3350935)) (node (node (lf 10256632915856673923078) (lf 1080958476622889004) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 99517816152213) (lf 1103512760522489876) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865689) (lf 828744804740546580) (lf 66526426865689) (lf 66526426865689)) (lf 3293515))) (node (node (node (lf 1335431) (lf 1008906381418037302) (lf 1335431) (lf 1335431)) (node (lf 864778000343957648) (lf 112158239719482) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 5570617411) (lf 134701583482922) (lf 5570617411) (lf 5570617411)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 126453166194790) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515685) (lf 1035944469642133588) (lf 1515685) (lf 1515685)) (node (lf 99740291233317385855918090) (lf 138003608223814) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 936856480001867844) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 85767947239452) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 1130534357481406472) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 6124985642184786214924) (lf 123709085556937) (lf 123709085556937)) (lf 3260687)) (node (node (lf 10268893321) (lf 954862085102796852) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841255) (lf 1130525562327777302) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338127) (lf 1071957876316946452) (lf 6510338127) (lf 6510338127)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 9329000506) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 131948912394298) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 1130517867491098672) (lf 112713432342723) (lf 112713432342723)) (node (lf 7584211047) (lf 828759099868315690) (lf 7584211047) (lf 7584211047))) (node (node (lf 139271) (lf 8264916047727113371672) (lf 139271) (lf 139271)) (node (lf 90068884532267570048622602) (lf 1035951066711900256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 1130534363252768862) (lf 114912724082885) (lf 114912724082885)) (lf 2023607)) (node (node (lf 29138736029701) (lf 1035913684256079900) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686383) (lf 1103489670241091596) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 6051225687487578062860) (lf 6107603027) (lf 6107603027)) (lf 3178789)) (node (node (lf 711654513434574986) (lf 100063611666486) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115288719513) (lf 137999044771866) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821457) (lf 6494019608349008805910) (lf 17248821457) (lf 17248821457)) (lf 83572212580376))) (node (node (node (lf 188423) (lf 1026930675532202056) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 1080969471739166784) (lf 11611185285) (lf 11611185285)) (node (lf 8412634141899923931268) (lf 134705074077790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584202800) (lf 999895880608301104) (lf 7584202800) (lf 7584202800))) (node (node (lf 1302667) (lf 8265042148516679974936) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 1103458883646619656) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 828747002958528520) (lf 5436465223) (lf 5436465223)) (lf 7919616062)) (node (node (lf 117110136316053) (lf 918828890037256236) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 1103475377126588436) (lf 3557187603) (lf 3557187603)) (node (lf 134154714497172) (lf 882806691430170636) (lf 134154714497172) (lf 134154714497172)) (lf 3244337)) (node (node (lf 2080595991) (lf 8486457137089800208438) (lf 2080595991) (lf 2080595991)) (node (lf 4362592311) (lf 1130514568150859812) (lf 4362592311) (lf 4362592311)) (node (lf 6778798116) (lf 6493992588950267789338) (lf 6778798116) (lf 6778798116)) (lf 85771235967004)))) (node (node (node (node (lf 286731) (lf 98965375369268) (lf 286731) (lf 286731)) (node (lf 15100797081) (lf 105559156588602) (lf 15100797081) (lf 15100797081)) (node (lf 12953575609) (lf 134701315194918) (lf 12953575609) (lf 12953575609)) (node (lf 131407143526567) (lf 101166076330020) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 126452897726554) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 1035940071595622476) (lf 11208532105) (lf 11208532105)) (node (lf 14027399365) (lf 1130517868833275972) (lf 14027399365) (lf 14027399365)) (node (lf 2023669) (lf 122058139484248) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1080947481506611224) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 1130511267736879112) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (lf 3260681)) (node (node (lf 12282175639) (lf 98963160514612) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 1130494776001740822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426767385) (lf 828747003763834900) (lf 66526426767385) (lf 66526426767385)) (lf 3342673))) (node (node (node (lf 1597579) (lf 1080963975187660854) (lf 1597579) (lf 1597579)) (node (lf 1008911880251703440) (lf 126450683035706) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14161633475) (lf 138000118513706) (lf 14161633475) (lf 14161633475)) (node (lf 60480320782378) (lf 101166210400294) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112710479126669) (lf 9060679786) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 1080980466855444564) (lf 1450121) (lf 1450121)) (node (lf 927853687049044106) (lf 1130517869235929162) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 999906875724726340) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 7822320292945868685340) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 1130485979237498892) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 7010429357724455305228) (lf 123709085556881) (lf 123709085556881)) (lf 3195157)) (node (node (lf 12416393365) (lf 1008905280631341108) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322663) (lf 1130496975293464602) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321423) (lf 81369766608916) (lf 15101321423) (lf 15101321423)) (lf 702645113813434392))) (node (node (node (lf 9463472261) (lf 900825487650652224) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 8265042170506912530496) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1130534360165761072) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449927759) (lf 1071957877793341482) (lf 7449927759) (lf 7449927759))) (node (node (lf 253963) (lf 810731501850624024) (lf 253963) (lf 253963)) (node (lf 783720904639398026) (lf 123153356243040) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871693) (lf 6124985639985762959368) (lf 130305886871693) (lf 130305886871693)) (lf 991320)) (node (node (lf 83418980732527781374738436) (lf 819749694074175532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 1130514566540247052) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 828747003226963980) (lf 14295916739) (lf 14295916739)) (lf 3162407)) (node (node (lf 1286173) (lf 864791190053584950) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1130494776941264932) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 792716003695263766) (lf 7181475939) (lf 7181475939)) (lf 83571944390680))) (node (node (node (lf 1237127) (lf 109960491892808) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 954873079279550536) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027628456416746422278) (lf 1130511271360757822) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175194321) (lf 909831590682116158) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433735) (lf 918817894920978456) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 1103464381204840456) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 828753600028393480) (lf 6375989323) (lf 6375989323)) (lf 17248821441)) (node (node (lf 117110136283269) (lf 1035922479141044268) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 134702523645972) (lf 12282405043) (lf 12282405043)) (node (lf 16577716375) (lf 101164465717260) (lf 16577716375) (lf 16577716375)) (lf 3178821)) (node (node (lf 6375596055) (lf 1035927976699183158) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 1130525563267301412) (lf 4228341815) (lf 4228341815)) (node (lf 15906676933) (lf 828755800259641370) (lf 15906676933) (lf 15906676933)) (lf 819749699509993516)))) (node (node (node (node (lf 548899) (lf 98965375615028) (lf 548899) (lf 548899)) (node (lf 15100780697) (lf 1080969471201902650) (lf 15100780697) (lf 15100780697)) (node (lf 17248559289) (lf 1130534359494672422) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 8781505953182282924068) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 131950724382810) (lf 1155211) (lf 1155211)) (node (lf 1450151) (lf 116556286345300) (lf 1450151) (lf 1450151)) (node (lf 114362699776136) (lf 1130534361507938372) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007219) (lf 882809986475393086) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 7379508363183486566428) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 1130514566271811592) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 74772696842248) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195149)) (node (node (lf 1253401) (lf 864790092555223092) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 138001058545686) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987383320) (lf 828753600833699860) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 116557561364538) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 123152416636986) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 138001058758704) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177901) (lf 999900283486847014) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552835717) (lf 131949449314315) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438747504683) (lf 1080990361923141722) (lf 32438747504683) (lf 32438747504683)) (node (lf 113263322349706) (lf 1130534361910591562) (lf 113263322349706) (lf 113263322349706)) (node (lf 991351) (lf 122052099637318) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 8486457122796149047324) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678124) (lf 1130494775330652172) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353681) (lf 7674512144379207122956) (lf 132506252353681) (lf 132506252353681)) (lf 3227927)) (node (node (lf 32437673631771) (lf 1080962874669400116) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 1130507970409906202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 6272586621870053474326) (lf 53332690018385) (lf 53332690018385)) (lf 810731504870522904))) (node (node (node (lf 10000375941) (lf 105560230330379) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 954868682172563520) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 16443179078) (lf 125908377215173) (lf 125908377215173)) (node (lf 131957436235950) (lf 8781505956480817807402) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647199) (lf 7084369463003828371480) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 1035953266674679908) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 666607517547266056) (lf 130305886822541) (lf 130305886822541)) (lf 2105581)) (node (node (lf 117108257235091) (lf 1035922479140782124) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174817457) (lf 137998105247756) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 747674508655378444) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 15944663597068) (lf 8855301946572114755638) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576050203) (lf 1130500274499485732) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 882787996242837526) (lf 15504023779) (lf 15504023779)) (lf 810733704162213916))) (node (node (node (lf 79791760533807327459983364) (lf 112158239719431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1026930674257133640) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 1130514569895690302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057660081) (lf 107764488126532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695919) (lf 8486457120597125791768) (lf 1695919) (lf 1695919)) (node (lf 1062944631225090188) (lf 1103472077786349576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 855785093397463048) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 7822230218758660702340) (lf 1008900882584829996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 1103489670777962516) (lf 12282388627) (lf 12282388627)) (node (lf 16510501014) (lf 855760900920426508) (lf 16510501014) (lf 16510501014)) (lf 3211591)) (node (node (lf 1564831) (lf 1008906379203444790) (lf 1564831) (lf 1564831)) (node (lf 106115691372703) (lf 1103478676869480486) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 855785094605422618) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954857688331354156)))) (node (node (node (node (lf 1204357) (lf 918834388870463542) (lf 1204357) (lf 1204357)) (node (lf 12953264273) (lf 1035937872303685690) (lf 12953264273) (lf 12953264273)) (node (lf 4765294659) (lf 138001058709546) (lf 4765294659) (lf 4765294659)) (node (lf 1974501) (lf 6494019617145101828134) (lf 1974501) (lf 1974501))) (node (node (lf 1155085) (lf 125353386246244) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 1008922872817385556) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 138002668585030) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 999903577189695550) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 819740897981153308) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 137997836812296) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1071931485487562760) (lf 132505178595533) (lf 132505178595533)) (lf 3326221)) (node (node (lf 48929945329673) (lf 918833288083767348) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 1130514567211335702) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154083866) (lf 855785094202769428) (lf 51683154083866) (lf 51683154083866)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 126452897726522) (lf 2483101701) (lf 2483101701)) (node (lf 6644129827) (lf 125352379449402) (lf 6644129827) (lf 6644129827)) (node (lf 55531042086981) (lf 134701986136112) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080994217999302828) (lf 936839987327451174) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046280383705464964) (lf 8486204919017992585240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 131949449314394) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1130534362313244752) (lf 42336231399437) (lf 42336231399437)) (lf 974903)) (node (node (lf 29138736029715) (lf 1008892086491807772) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124835161333661712) (lf 134702523580428) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8855446076609906966672) (lf 5682272791614206427148) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162395)) (node (node (lf 85231410240267290920763402) (lf 100061598400566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 1103492969715548186) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510280784) (lf 738672808166719510) (lf 6510280784) (lf 6510280784)) (lf 900803497418096664))) (node (node (node (lf 13221666949) (lf 918844284475113544) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 1026926276210622528) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311429) (lf 134704134553680) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 855780690921766960) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 83569997725720) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1080990361923174502) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 7231799291609604079624) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986733119)) (node (node (lf 99516339658901) (lf 864785694508711980) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1130488178797658132) (lf 1466419) (lf 1466419)) (node (lf 46734747664404) (lf 7453250294686092181516) (lf 46734747664404) (lf 46734747664404)) (lf 3244331)) (node (node (lf 86322065875085) (lf 900819989085880374) (lf 86322065875085) (lf 86322065875085)) (node (lf 32438948806682) (lf 1103489671851704356) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504007331) (lf 936831191771381782) (lf 15504007331) (lf 15504007331)) (lf 954848891969896476))) (node (node (node (lf 9731907717) (lf 1008922874092453972) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 109959216709704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 138001460691006) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445818464107209818288) (lf 1071964475802632260) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473613) (lf 8412724187497681911832) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1130496974085505032) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 101164197281800) (lf 14966972619) (lf 14966972619)) (lf 3260675)) (node (node (lf 30238650343447) (lf 8855473077860397006892) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179412) (lf 1103496267847827476) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769429) (lf 76971720097804) (lf 66526963769429) (lf 66526963769429)) (lf 3342663)) (node (node (lf 14966579355) (lf 8855464076158700388406) (lf 14966579355) (lf 14966579355)) (node (lf 105565935485086) (lf 1130507971215212582) (lf 105565935485086) (lf 105565935485086)) (node (lf 65428391780391) (lf 855768597501820954) (lf 65428391780391) (lf 65428391780391)) (lf 94567328989228))))) (node (node (node (node (node (lf 286725) (lf 900818890580885556) (lf 286725) (lf 286725)) (node (lf 12953313437) (lf 1080963974181027894) (lf 12953313437) (lf 12953313437)) (node (lf 532542) (lf 1130514568285077542) (lf 532542) (lf 532542)) (node (lf 15504007335) (lf 7010528450110397169700) (lf 15504007335) (lf 15504007335))) (node (node (lf 13490135177) (lf 116556286296075) (lf 13490135177) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 112158239834188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1103492972534120516) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 936859785516154954) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 8855473066865280729112) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1103486371437723656) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 855758701897170952) (lf 62127843434569) (lf 62127843434569)) (lf 3178761)) (node (node (lf 10256632915856606773254) (lf 819754095341912116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973625493) (lf 1130534358286712852) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 7010438369321756573716) (lf 66526963769417) (lf 66526963769417)) (lf 3178833))) (node (node (node (lf 1597575) (lf 100064618692662) (lf 1597575) (lf 1597575)) (node (lf 1008893188419813520) (lf 116555346772026) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13624713411) (lf 138000118366250) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 792724798580326438) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017446539126980612) (lf 1080990363735162982) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351817) (lf 8855473099850629562452) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 134706147213382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 107758045675588) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 85769960505372) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 1103463281961631756) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 6272559594774731063308) (lf 132505178579145) (lf 132505178579145)) (lf 3293455)) (node (node (lf 12416393367) (lf 98964100300852) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841239) (lf 1130534358420930582) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 855765298966937620) (lf 6376087631) (lf 6376087631)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 131948912001031) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 8053932090) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 134701986283568) (lf 117111478853827) (lf 117111478853827)) (node (lf 7584211023) (lf 7010555475006696325162) (lf 7584211023) (lf 7584211023))) (node (node (lf 253969) (lf 774702706844860440) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 8855473106447699329120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 5460866824533992112136) (lf 130306155323595) (lf 130306155323595)) (lf 8121139288)) (node (node (lf 46732801155093) (lf 85769960898588) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 1130511268005314572) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586627) (lf 6125012663782550487052) (lf 6107586627) (lf 6107586627)) (lf 3195173)) (node (node (lf 86871888846986) (lf 7379562420672666271798) (lf 86871888846986) (lf 86871888846986)) (node (lf 12416639129) (lf 1130525562596212762) (lf 12416639129) (lf 12416639129)) (node (lf 140752589668560) (lf 828755799991205910) (lf 140752589668560) (lf 140752589668560)) (lf 1008889888743620632))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 918844282260521032) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 138003608961118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175194349) (lf 936845485422542896) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433739) (lf 900803496411463704) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 1130480481410842632) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 693629114103578632) (lf 6376005711) (lf 6376005711)) (lf 7382745150)) (node (node (lf 99516339626117) (lf 8265096202707324796972) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 1130496974890811412) (lf 3959873587) (lf 3959873587)) (node (lf 1098995421161226388) (lf 101164465569804) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309873)) (node (node (lf 4228112411) (lf 954863183674900534) (lf 4228112411) (lf 4228112411)) (node (lf 4362592303) (lf 1103496268921569316) (lf 4362592303) (lf 4362592303)) (node (lf 55531914428452) (lf 6272640667264605274138) (lf 55531914428452) (lf 55531914428452)) (lf 85770967646236)))) (node (node (node (node (lf 548875) (lf 1008905281906409524) (lf 548875) (lf 548875)) (node (lf 15101075615) (lf 1026926274868150330) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 137999850078246) (lf 12953575601) (lf 12953575601)) (node (lf 135805726941351) (lf 7231979450987862016036) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 126453166162010) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 1035940072535146572) (lf 1368229) (lf 1368229)) (node (lf 114912455598217) (lf 134703328460868) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056437) (lf 130854232637528) (lf 2056437) (lf 2056437))) (node (node (lf 1187977) (lf 774704903854850076) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 134699301781512) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 882780299661443080) (lf 62128917192777) (lf 62128917192777)) (lf 3293449)) (node (node (lf 12282159251) (lf 98964100038708) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 1130496975025029142) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691900407449987481672) (lf 6272631656766815633428) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3178841))) (node (node (node (lf 1335443) (lf 100064618807350) (lf 1335443) (lf 1335443)) (node (lf 1008911880117485712) (lf 7114276922) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15235375299) (lf 1130525563669954602) (lf 15235375299) (lf 15235375299)) (node (lf 58830449360938) (lf 909828290939273254) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112711552868493) (lf 8053932043) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515657) (lf 123153356161114) (lf 1515657) (lf 1515657)) (node (lf 927853687049044106) (lf 138002265997386) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 114355115524166) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 900805695434719260) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 1130488178260787212) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 7231790286609372577804) (lf 132505178579089) (lf 132505178579089)) (lf 3227925)) (node (node (lf 12416393353) (lf 1026919679140855860) (lf 12416393353) (lf 12416393353)) (node (lf 135802505322647) (lf 1130500273828397082) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321375) (lf 999880487445512212) (lf 15101321375) (lf 15101321375)) (lf 702645114081869848))) (node (node (node (lf 10000343173) (lf 954868683179196480) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 900825486644019264) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 134702926594110) (lf 117111747322053) (lf 117111747322053)) (node (lf 110620845065368920025317422) (lf 7231979454286396899370) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385035) (lf 8486313005409049673752) (lf 385035) (lf 385035)) (node (lf 95669055742090) (lf 1080987063925211232) (lf 95669055742090) (lf 95669055742090)) (node (lf 130306155323589) (lf 828743704423596040) (lf 130306155323589) (lf 130306155323589)) (lf 2105595)) (node (node (lf 83418980840616371454885892) (lf 819749697295401004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607917) (lf 1103496267310956556) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 7010456379322219577356) (lf 14295916691) (lf 14295916691)) (lf 3211559)) (node (node (lf 15944730714125) (lf 8412580088802280210486) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 1103475378200330276) (lf 12953526425) (lf 12953526425)) (node (lf 6778806339) (lf 855785094336987158) (lf 6778806339) (lf 6778806339)) (lf 83572212826136))) (node (node (node (lf 1368199) (lf 1008918476045942860) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 954873080219074632) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 134702925660222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 936853188446388286) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695879) (lf 954846689926742040) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 1130485978969063432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 747672309632122888) (lf 7449731147) (lf 7449731147)) (lf 141303352131776)) (node (node (lf 6641530511650192507012) (lf 94565114265644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 138001058529300) (lf 12148170915) (lf 12148170915)) (node (lf 16510599378) (lf 1071957875780075532) (lf 16510599378) (lf 16510599378)) (lf 3195205)) (node (node (lf 6375858207) (lf 100062672404534) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 1103512761596231716) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 7010528444612839030810) (lf 15906676901) (lf 15906676901)) (lf 94567328596012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064886734902) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953297041) (lf 105561169854522) (lf 12953297041) (lf 12953297041)) (node (lf 17248559281) (lf 1103478677137915946) (lf 17248559281) (lf 17248559281)) (node (lf 16175128777) (lf 936838887815823396) (lf 16175128777) (lf 16175128777))) (node (node (lf 1269899) (lf 9329115226) (lf 1269899) (lf 1269899)) (node (lf 12416508041) (lf 8412724220483030745172) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 134703730999366) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 8781532989073698357310) (lf 2056439) (lf 2056439))) (node (node (lf 1712273) (lf 810733700873879580) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 1103496267042521096) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 999873890375745544) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244301)) (node (node (lf 13745439023113) (lf 7822320306140008218676) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 1130507970141470742) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 6494019607249497178132) (lf 52232909840411) (lf 52232909840411)) (lf 3211615))) (node (node (node (lf 1089541) (lf 9060433978) (lf 1089541) (lf 1089541)) (node (lf 3422855203) (lf 1080987063388209210) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 1130507971886301232) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676941) (lf 1071957877524906022) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 7379400274593406222360) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827026571307) (lf 126451891093594) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 134704133767248) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 999913472794493008) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 8855392004271011168284) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 1130496974353940492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966728) (lf 666609716570521612) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3277079)) (node (node (lf 50029725442067) (lf 900819985864540214) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076626847213796245654) (lf 1130511268944838682) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332622901328) (lf 828747003898052630) (lf 53332622901328) (lf 53332622901328)) (lf 810731505138958360))) (node (node (node (lf 11074117765) (lf 105562445267008) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 1035933474257322048) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 16845832262) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080995317645164718) (lf 909828291610361904) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647215) (lf 819738703118647320) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1080989262411546724) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697860) (lf 8191020976244990836744) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007277)) (node (node (lf 99516339626131) (lf 94565114003500) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686353) (lf 1130525561656688652) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 6494019602851450667020) (lf 48933972254741) (lf 48933972254741)) (lf 3326247)) (node (node (lf 1946320908) (lf 864791192066850870) (lf 1946320908) (lf 1946320908)) (node (lf 34088820293674) (lf 134702523777060) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789635) (lf 936831191234428950) (lf 15369789635) (lf 15369789635)) (lf 819740903416971292))) (node (node (node (lf 9740205138888510980100) (lf 112159246712908) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 1035937872572366920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 1103496270666399806) (lf 1646665) (lf 1646665)) (node (lf 17248952529) (lf 909834889216999492) (lf 17248952529) (lf 17248952529))) (node (node (lf 7600842271574581133446) (lf 8855392002071987912728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693858444) (lf 1130493675550572552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 882806691161735176) (lf 14027448523) (lf 14027448523)) (lf 3219847)) (node (node (lf 7822230220957683957892) (lf 8855464070661142249516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 819754100241744018) (lf 134700107087892) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16510599318) (lf 8781505939988143390732) (lf 16510599318) (lf 16510599318)) (lf 3227975)) (node (node (lf 1826975) (lf 8855446061760190873654) (lf 1826975) (lf 1826975)) (node (lf 864796144030826654) (lf 1130500274633703462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 909828290133966874) (lf 1892455) (lf 1892455)) (lf 94567328858156)))) (node (node (node (node (lf 1335429) (lf 954863185889493046) (lf 1335429) (lf 1335429)) (node (lf 15100747921) (lf 109959216431162) (lf 15100747921) (lf 15100747921)) (node (lf 5033730115) (lf 1130507971483648042) (lf 5033730115) (lf 5033730115)) (node (lf 1876169) (lf 828755801064947750) (lf 1876169) (lf 1876169))) (node (node (lf 24740957921293) (lf 125352379449355) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879620745) (lf 8486529211176512684116) (lf 11879620745) (lf 11879620745)) (node (lf 58829979607107) (lf 16442392646) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 1071961172301365310) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 7084369465202851627036) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 1103503963624030216) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 5534689831825006821388) (lf 123709085573321) (lf 123709085573321)) (lf 3162383)) (node (node (lf 10268893333) (lf 954862083089530932) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 1130517865746268182) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033282596890) (lf 882806691967041556) (lf 50033282596890) (lf 50033282596890)) (lf 3211631))) (node (node (node (lf 4630585349) (lf 7114014727) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 126450951569466) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 138000521019440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 91265371258918) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 702645112806801432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 58827831861283) (lf 8486529217773582450784) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 138003608223832) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647)) (node (node (lf 29139004465171) (lf 1026906485001322524) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 138001058463756) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 6272568601973985820684) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 1026920777309962294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 1130514567479771162) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490641) (lf 828753600967917590) (lf 141302345490641) (lf 141302345490641)) (lf 900803497686532120))) (node (node (node (lf 13221798021) (lf 954873081225707592) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499043) (lf 1035933474525855808) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 138002669437008) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974385) (lf 8781505959779352690736) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 83570937249816) (lf 1302673) (lf 1302673)) (node (lf 24741830492172) (lf 126451891126374) (lf 24741830492172) (lf 24741830492172)) (node (lf 1062963875027648652) (lf 675614715594063880) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7449862207)) (node (node (lf 117108525703317) (lf 7822320301741961707564) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 1103472078591655956) (lf 3691421747) (lf 3691421747)) (node (lf 48384216432660) (lf 7010555458514021908492) (lf 48384216432660) (lf 48384216432660)) (lf 3309867)) (node (node (lf 10537312397) (lf 8486421108292781178934) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1130511269615927332) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 999881586957287446) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954848892238331932))) (node (node (node (lf 10268778629) (lf 116557561544788) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 1080973869785677896) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852103) (lf 1130525565012131902) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 114361557975110) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 8486511163792654336024) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1103478674856214536) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1071957875511640072) (lf 16040714443) (lf 16040714443)) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 1035922480349102124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140413874196) (lf 1130517865612050452) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332287332377) (lf 999876089399001100) (lf 53332287332377) (lf 53332287332377)) (lf 3162443)) (node (node (lf 12819095703) (lf 1026920778652483638) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 1103489671985922086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 6272640672762163413028) (lf 61029808136231) (lf 61029808136231)) (lf 1080958477897957420))))))
set_option maxRecDepth 524288 in
private def p34741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd347ea8f9d1f0e0c7403781f51ee20ff420083ab050a30d459f840305b23ec427084e909ea1fec07b8117044616c465d47fb8ffa19243fd4fb181220b6407e8fb09fab3e747c38f511f3d3f4e08d81211ed22eb27e8c073000a05fa7ddc10509d23eea19cc33901b13f3e07e80431f9b028c1998fcb8e2a3f263d487629f8f026c27b80f69f7f3efc06c4fc58f4a1cd27e1c7351f831e943914fbf8e4a3ef6781817e9f3b0a3c7ce4fbb81b2198419cc72706723ee638187669f6f3ed45e381ed17113ed60f281e917493ece004846e9f630c047a2806500d22e6a7d7c08f01222eb27d2c10502022c627cec31d012a3e5c037834d0da21a8c35082f11f3a07d41fe840108060e741d5810901ee3e647d381391f4a30745ca8c3517660c1c0f2808f09c20254350869f00ca3d14082810118be2c1402684f7017a3bfc26884309f533ea47d582d71f5b2ebc0f28b909f572eb40f28b8e9f532e2c0f28ba89f4b30d47d28bd89f4f02540ef8f3a9f4b0b5c60e4fa38f4e1cc27b6c0651ed93e8603980d91e7f3cfc3834f9f853230723a0c7a30e813e7618e827f1f3707d42004bdf97be2bdc23e8be29f2f091c1694f9388163e361ce83f8921f0e442018f90869b0d347bc8c4c869b0d3448786d1064a0bc418c8f7118d53d8617e806701b23d1439184030df60fe43a8839104ed0d360fa834c9eb73d24201839107f13cce7ad874c869b0d340ca8f8d1f322f247cb83911f262c94031890f05d231341728c3105f63d8437987310e9a3d2460a83ab174e3ccc7cac1e502fd3d861a681951f2e3e3448782e9189a3e4c592810100c60b9461882fb05aa1a8c34b87070ec201cc7ca83330076100c5c383fd035a0c741db434d9f2e0e447c6890f05d231347c98b250202018c1728c3105f60d347b083fd044a0c740ef8c15170e3d2401d874d0de61c1c0398c6b032e0e7c5d34f9983b63dd27cbcf6107f13e560318195033e01cc01d8b869f270a8c6354f9186663c3c13b4f8f8f4e1d327c6c90f1f173de47c34f898f521cfa7c3c6d105e60bdc04c83191f050d3648786d101b6037c07083fd069a04241798f8585ee3e0e12082d29f031e9c3b94f7f81b21c8c37d8f7d8eee11b27bdc73f0f521c827bcc1f51eef0c4c20783fc921f243c6354f75812e071a79bc6a30d2e01b403783b71e6d243e4878f709ee71bcc38380729ee307d47b7c40d07f93db60908f6b81b21c8c37d873503013da60fd8f2c921f243c7a54f65824e064a487c0e101ce3d44618890f0626313416b8bf105b22d6402b80b9063a30541c8839f174e076c0ef8f649ecf1cdc3d187529ecb2f2409081e500ce2e1c1518b25032e00ec0808f6382fe01cc3988f5b8f4e1c1a795c7a90e59243e7b083f91e5607d47b0890f1ea23d6c6184f61881a31aa7adcf5b174d3d4604c8f509ebf13242584f5b9eb63cce08d81211e653d767698cbc9df7026c77d4f5b80ca0fe41fe839105f20c740c38c151eb31ce411c82771eaf1c0c3aa4f558b9a18a27a9c75501b21c0c3934f5186320b3a7a7ced31989243e4878bc903ca2e9c6358f4d873e3d2e20683f8921f078c06680c7012e071c0ec81cd03b62e1c5ac804101461c5437b876303c6034c063890f07fa100c207833318993d1e04b8f4681a3034c0688f49847209da487c1e301a6034407380f5063a0c4c18c8f49182a31346188cc5047216c448783f9072209dc3a986ff0e6e3d2c5e481cb023604bc0948ba7170e060c0cc8cc29e9707947958ba6921f078c06980cd018e100c7a5833317921d84379875904360b040dd81b5121d3d2e10d81c69e9307b40f48ba717923d1e09781ca9e8b0ccc7a1c0d91e831d8479fc7a70e3d3cf608283330ec21bcc38f80d909ca32a279dc05501713ce62788ca89e6f03ac07684009e6b03842004f339e5a2f22798c6bb0dc53cbe1358f149e5b025c0e54f2b873e31aa1fdc6a10d2e15d21fcc3fb01e20fe2794c3210cba03cc1fe4f278d5e113c2b14f25831a0eda791c1b903a13c8635a86e49e3f1ac41b6838a9e3b3bf401a4f1b8a8a167278cc6bd0dc93c5e357854b02be15921acc13b06f90d1e1ac834701ed199e33386d88d0300bc01885de85970c6416544218b36178c2f286810842012c30182330a81152631b845909ad15062a28549087e005c3b687a70de114de29b80e30a813c5635883c907113c4e0cf812702dd3c4619b8f0f8e9a3c363d387609e17038c07982269e1301ac08781ab01113c1e00480050002139423f846d03023c163bc8f038f461cda780c1f70b613bfe07480ef00693bf612182450d553bee27e84b49df3043c0f981a504493bde28080f68a2b138c28a4ef5821e07cc0d282269de73b4c76c4ef1833e3bbe0938170845f0374075822a845308bc06f82289ddb1704775c4f90a7d3ba6078822a9dcf04541ad4ee58a223b8e3b98ee18f4e1e1a2bbc5770d3615c276fc5c50db13b762df86d89db713e429f80df0b613b6658a859716413b5e11282271dab1bb436c44ad8136109c2564ed383ee1704768c4f90b613b3e0358113091e0222256c4c509ee12b2365c6b90b161b2a766c6a10d261b62765c6a10d263b2631d86d88a67147c29980f69d8f1ad43644ec58d721b2a761c54d0a9e00d2760c68306f53afe1b383e107ad3af61238317050d3aee285850f1511) (ReplayFast.packedGroup 6 0x2443fd8ff30d2e1a7c30881ff1e8e0d3437f83011fee038407183fd1e9a088c16c85b11ffd3fde7c38a79120e1fec34b869f0c2207fc7a386ff069a1b443678fd90cfa3fdc4be82d916962cbc5a886610902250c7fd8ae6a0073b4c2b74fff81222cd45978b5720063e727a6c30112da25544bd8643154d29e63fd8ff3069a1bfc1808a791e9a2fcc6138afd09e604047ff8b371ffa3fb2805c71f0f4e1c4a7ffd00b14f21fec7a68afd184e02547ff848108fa30ac611810d09a2404602c80bca01729e43fd8f4d15fa309c7c38fff1ffb120c6164f4d81320c641678ffd1f0d29e6483806d14f2026418c82cf05a63e1c00f81071e9929e648387fb1fe61a5c34f861103fe3d1c1a686ff06021b447d78bf3175a309c2798a7902263fec80582a705e22f4411982790e9a1bcc3b0900d166e403e07e82dd066d403604a804d0171402e18086d1054e0bc45e8823304f21d4437d87232012402c3218940a01706d40dc80d9065e25b2804c643147d250e55a8a410372250a7fdc06d18763d360d280889877013402781e094f30d3461389070ff61a5c34f86110dfe1b44367867d1856198453c847f1859241e3fd8ff30d2e1a7c30881ff1e8e0d3437f83010da21b3c23b89071f0e3d447d78c3b166e2fcc61380fd09e63fb457e84930cfa30ac3308ab514822a9c7a68c629fdb00e47d9807704f21c1c00a86f30ee611ba61dc1ff1e8e241c7c38f511f5e11dc3fd86970d3e18441a686ff0602402461d8ffb1fda026c27b84b10a4e402c16c897d92f6190c4be500b9fe62cd45a58ae71f3a13cc7d950099fee041407e8b50920f11dc3fd86970d3e18440ff8f470dfe0d344838ffd1f5e3ffc8048fa51fed40267f68f5f89ee3d7a7f6c301200e3fb40808af3162a3bcc3128ab2a00f13bc2798c989fdb3fcc7f68c05177632647ce86250ea228fc55990058df606ec8004feda00a3e743aa8fb30e062c543bd8feca00b2eac6038625084628fc559846f03761c163be80d90e0a1ca27d9c74d0eaa1bcc38187070ef63eca7ffc7fb1ffa02547f986970d3e18440ff8f47069a1bfc1808bf3184e2bf427981011ffe043480280f51ebe30a4211846f0ee61dec37987030e0e1d5403b800704f140160ff8f47175a3ebc036840101ee0e4427c827b185e400e3a881e90df6400639180d89fff1b44367867d1fd13ff604a81ff06320b3c20082e5073e0ac27f4cfa506023ebc5d68c2718562bf42798661156a29040dd8fdb81b21c7c39186f30df61c1c3bb8fb39f6601da483c0950ff61a5c34f861103fe3d1c1a686ff0da21b3c0838fe91ff6124c33e8fdb120d3fc63d2877698c70c6460e4aa783fe3d1c1fe840108060e4419d87610de61c7c3a680d904f63fc2483c087120e1a8434782af0922158c5708aa70b0a318a7edc4771fe60c0435086970cc232742798fdb0add3fee23b84931fed3fe63aa879b0ef53fde7f986970d3e184436886cf0cfa3fba7facadd14820aec19b4ff380ce01a46024fef81220c047f784e90cc22b7455a8a4105760cdc3b086f30e3e1d3406c8f9d1fe306ec5d54fef981632747ce84f31fdd3fa6083809508ee1fec1a686ff0602031406581051fae3fa42498c0b193a3e747f7c7550e061dec2394fe99da63f6e0ff806d1856302c64e8319080203dc1c884fd04f632b43aa84230e061dec2374fd584f23f3e11882d2987703141808c3b1f3a3d345fd4f9d847209e261dc0cb018a1d54381877b18763d3462b4c3b88ee11ca37fc7fb069a2fdc033830b1fb63f3c7ce80f90dfe01b40ff8c3b183208e47ea804d034a022423b8fe904f21d54381877b08e630fa7f6c42308dd3fae2ff8fac9fcf124c0444fd597ee07fc61d8c1904723d1c5d780f901860c2c0338b01020631147a68ed30562312c02b8fd50dee1d3c7f54fd5812a3f6c3ad87811faa3d7c62086250b2e0b0c25282d51fbb12dc05e4f5f812a3d7a37fcf9d01f2031c7e7834d0ff62fdc1858067172207d461d8c1904723f9c5808f991fba2ebc13b81210ea61bfc39b817f032a065c61a8b6b081a077c1124fe7855e30d27f1c2bb14813eb621184749f3b07d47e780950ff62fdc1a68fe7187630647ce8fad1fc53e7611c830b00ce3e747f5c2791fd317fc61f4f9d9e8e2ebc7ed830b00ce1d443aa86fb0e061c8c3bd80d903d2312c7698f9d188930ee04a8fdb17ee0c2c03386a30d2e0c6416782e507fa100416983c30722007c012823102120edc1588277034a1d54044870308ee12443bd8c3b187e10742ff846e9fcf023c0488baf18323cb418c8fe5805e0b4a7f1cfdb0616019c06c87230df61d447ee8fe180ce09dc7a4823118320c641694fdd87223f727d6cf991f593f7e10d85b09f9f3f3c7eec3f9081a30d27e7c7fb069a3f3c7ec8c449fb713cc61f4fd99da63f5e35086970add3f5627a84f7188230fc31284230b2e129a7e7cbf71f0e3d4460c82390616019c1c882770eaa1c0c3bd8f9d89d2019c6248c3f08fe26062ff84728ff70d3418e8f9d1f0e3f547eb81e307fa10041e183ab050a30d420181e3018e0c1c048806f167e0b643fd83330ec21d8c37986f70eb21c544c08ed3022e3edc07b8f7503b213dc0e680a3000e0104161862516f526060f186d10d9e19f44c08661173e07941478bc317d23dd40e68fce930325f432489809faf)) (q (ReplayFast.packedGroup 6 0x2e3c04d831905a60ff401980f309690cbe19782bf0ff6318a7efc0f30801318e3518697081a0edc63186a10d2e1004779c2030af12b767798c28865f2a9c2068c5b0ff60afc206879701ea039c201834d0dfe12d40188f6917f61a5c34f86110da21b3c197867d0a0a3d7c7698fb715ba3f7465284f51f612b762798fb1167d0cbe1808fdf173617fc56e8941065e0b645964fdf8602315c5d984f30bfe07947d88add12820cbc59f4fdd813612c45a584c919392a9e553840d1fbe3f7480a8239069a189403380930dfe0c041fc83911e921d3c37b875b05860cac80ccec714c53f7e1a690150c4a3f7c5538fdd09de024c37f830112fa078c0f28f5b05ae0b641528ba91f322cca7adc23900ce0b0c3ac875b0de61bdc3b0874f1eb60cca4bec0670602036438f87230de61bec3b087511f3a25f47a45015869a1bfc15f809309de3f745538fdf202a407480c8f511fa6019c18081f5081a0fe41c890211f322cdc16e901aa043024c7d5901f81b21c8c37d8735030d40767a880f9020a040407e8c2b15fa2cdc0fa840d00d606bc0268089012a02f4292822ca0333d4480e90191f5540767b0823320370a945e850199ea207ec796812916ce3dd40e68067060210347cc83f9166e0e4402080a30e261c5437986f70e9a1d8c13d8645066d405655386d1202a405e15282f0a02b0afc3fd8ef29fbf2a9c7ee834d057e1bfc3fd8fdf1de62e3a7efc0930602189411c82af054a2bbc5c5810105ae250416186450eb63f2419b4aa7857e2e543fd82bf0f2e03d40fa86970d460edc1fc8aa703ca07b45d98fdf18cd2a9e3fd82bf0f2e0c6434b86a3076e0fe420181f5069a13bc37f86a1183a3ec459f8f9917662a9c809ced30ae52a9e1a687fb057e1e5c18c8c1d0c4a3f7427780930dfe0c0436886cf0cfa317c0828661154d401616b8b329e13013c7844fdd8ff63f745fd4ff7807601ca7f1c1e503da2eac6088fdf9fbe3dd27eec34d0ff61bfc15f8ef317e6189436882a505e22f3416b8ec713053bce18c87978d461a5c0fa8f71076e100215fc7fb069a07fc15f8797063210041cf8c570bfe2fea53ccc070bfe32623cbc2bf03fe3d1c1a687fb1f5e29e43cb8a8d1de6301c324896e9f833f2c0534f4d8f521c527a1cf43066d25be3fd86ff15a20d34322896e95a3041407e8c0b1ebe2cd24b7c34d0ff630142798ff30dfe0c0436886cf1e9a0cdc3b086f315a225bc55c8f871ebe19f27a6c2d7179a0a945fd4ef3869a1fec0ff8f47057e1e5c5468a791f5e3bca788c2d717ca0a9462d4ef3869a17fc11c80670dfe0c0464c8ef31e220b0c3ac875b0de61bdc3b0874f1e920e441fc8403066a0ccc33080fd193a3d7c5a54f118c920d32779c34d0bfe1bfc18086d10d9e0b5c16c8be316960a9c7af867d193a3e9427486610c922a9e11c80671572291455381bb0de603643b0872306761bec201875107f232261c88f488f2f07fc7a382bf0ff60d343cb8a8d975617fc5dd4797869a29e40ff82bf0dfe1fec1ef8a8d0f2d22460828ed318151e5e7a38faf0c4a1e5c60285fb8bf61b923cbc4ef060207a42cb86451572188460288910846129c3c086f70e421e5c06c85ab01f204042d98afb1ff63bd2568c71f0eb20b0c162823503762f3406c82a702022bea546c34d057e0f7c2fe8a8d0dc92a9e38f875901b206ec1634a8d857e0d342fe8a790c4a165c3648aba94f30afc1a687fb17e629de2ff8c2692fb0e441fc84030c8a0cea4aac10d1287015c05c49418122019c11c8f9d12230b0c3a789078f521d6a3cfcfc10ea1191e0338f9c857f07fc7a3834d0dfe0c043fd86d10d9e1a7c34b8611120e29e47a68095057e0b5416b832f122219f430e810d1ebe191c31282bb19322f9450e8057054e02f458a84d108fa3222323d00701223fcc53b864f15a21e7c3d086f70df61e043a88f9d180a301c21184a3087217a2197c2d705aa02447f983010cc2402419782bb15662504323810d1ebe250c06c81bb0b523b4c5e34943812a02447f987210e461bdc37d87810ea23e746028c07179a108c25180571fb925060488ff3181632745e18f9d09e640143a849119fc62b7215fcf4d14f202443fd8ff30d2e1a7c30881ff1e8e0d3437f83010da21b3c15f8bab04723e743a6874f0de61bdc3b0875b058618945df8f5f0cfa2f0c08286611fe90afe3688a7905660afc178825104ce3d3404889070ff63fcc34b869f0c220d3437f83010d9e244433e894112aa250c3308c0b04723e743a786f70eb6190c1614943812a07fc7a3830112862b7455a8a4101563fec05b864b1f4a12c407a8aa692ab02446569007180e041433082391ec22ad40dd8a4092231b4453c82b3057e0bc412882671e9a024448387fb1fe61a5c34f861103fe3d1c1a686ff06020f7c0868f5f12aa250460382391f3a1d3c37b875b0586190c4a18ffb122125063128a77147e2acc56881b90bd2250421c80b71519255636882b305e20c0432f82a7122218945598adf0b2e3c82488cc07162a3e740808f10857f3d3453c8091120e1fec34b869f0c2207fc7a386ff069a1b44367896d12aa25ec4be82bf0c4a192c33e810d1ebe301c5df81bb03723d8448881011ff63bca7a6c6ff069a3fdc7a684e909ea13cc801cc9d1fff3b4c6524ff78d421a5c08280fd20062d427a6cf8714f2) (ReplayFast.packedGroup 6 0xf8c15a825106d60a2c1dd89d306f640121b5c72d0d461a5c36783b513a60a8420c42b58e5a025c34786a30d2e1a8415a83b513de274c0f881cb038e04a410d89f50b4616742a2856513cd0ad635182b5077e3c544e942b58e5a0ad44c3837b05ae0b6c1558b3b03e23e6215ac6a30d2e0a7e14c83ba83930f641ed836b06ce0d8415a82b303920a7c7fb8af317660aa41518baf05ae2ea214fc2d5176a2c2414f8b43020e076c806429f85b60b645ed829f186d072680a8bb5012e1cb45cb81f103963e640948b4316e603ec0cb81c88e5b07e47a341c9a03e018c16a80730e0e1c243d387a90e9a1cb47a48bfd03922d0c16d82d917b60a2461b41c9812e40745b9814b039a071c0e480df003a02e280ec0972039407e04b803900762d0c5b9901d825207740e4501585663fd47fb9015203707d41fe5015976640161e183c9130d3fde7fa81fb1fc63dbc7bc8c349feb0c8418982be9fc707ec7a386a30d2e0c9415f83211ede10041db8f99051e1bfa7e9c3ed07b13e9e0848fa69f7b0c847d8c4fb1db319b432c4bed8e5a1ea43844bd186c20f625d1cbad0c4a2efa3b3ced915e516a627084ff09f614042d48f45020a32ec6568597178516a60dd85a9178d032e19282bf06423e6c7a88ba3066a0c9415f83211e6e1a8c34b8391076e07fc1fe84031e8e3ebc3c58ff30ece03e406580fd020a2f4463180e909fe13ec2808fa518162d445e18cbb195a32747a4804d017a108c2cb8755096e1e6c3c284a097a32cdc61580950fff13ec07b478b85f60bf45f947679fe63d1c19987650f4a1d443b3878b1e922fea3c5cff317e609dc11982a717a11d9e19987650f4a1d443858ff31f5e1d9c13d8f4904ee17dc57e8c27000e195403b866d090230aa3b3c3330ece1e6c3c58ff31756301457d87ff0cbe196427085011e8a07a460847ff97da302c08b866d09f61ffc07b4bed89ca12047a1851703d216cc6088bdf8a0216c219ac325057e0c847d8840303ea10041c882850756195432e865f0cda1404147829b1f4a0cd419e87650f4a1be439a8bed05f62f7a5f6c065185e3f4c0f6818697bf0194190865d0a0213fc0488bdf1f6e07b47b48ca516422fb4658811b046a00f42118016866b3e945c782fb066a2e7c5cd876517162bbc24080690f4a00f438580769f630fe41428f289f5713c46024fa9820e40327b0c1291ed13cee06f80e51e752e8e5d18ef386423dbc657c0f318c7197430c8658973301b40ff8b9897bf195432e865f09c20ce25d1c325057d2e661cf8192968f0d841bd464d9f7a019c392875301b2193413e46ff8dfe401459b4add81320c6416782d305aa08c47b04ad188060cea553c4b11fba12dc01c80a494ef019c7a48a7704f5297e3cf8f4892fb1e943a8497b971e2d9c57e8941832e05fa381c10101fa2b9a37fc2dd05b22f4237dc7a50e151bce0338ff68c9f1894603432f80ca407a15fc7fb069a1bfc18082bf154e0cbc6038b8d15a2026c0328c0509e61bcc3278bf301221bec1fc83911ee203d425a80311ed22eac0f28121203d1bee19787fb154e301c1a686ff057e1034379cc0509e62e340328ad106021a8c34b83b707f207d43cb840301ea0c647f18bf31f62024459a80d91ebe1c7c60586f30cc21d8419d432f857e0d3437f83010ff61a8c34b8067065e0edc1fc879701ce03d418c8941096a00c420d84271ed21bec5cd8b99171e13cc2ff8f9d0eaa1c0c3bd846f08f62e8a37dcfaf0806019c1808c1d18ae2ecc11c84f30bfe079413c8fb10ea22cfc37d8f5f0e46317c4b7c10501b125061978aa718b50cbe152832e8c9f026c18c82d3006612d40798f6e865f0abc0338aa7057e0d3437f83010ff61b44367869f0d2e1844327832f17ca2f8c57b87a109e617fc4a0867d17d219842408fb304f62b841cb86c892832bdc5f180671ebe12b45998bdf1fd90cbe1a686ff154e019c18087fb04660cbc58a8a79200e326408082791f661bde2418cae865f0d3437f82bf154e193c19786490dfe1e8411987fb0d2e1a7c3088067069a0c0413c874d0de61c1c37b8b11007a01cc0cd8ca09147109c26f47a1820203f47d28f5f15cd1bde1a684f30e9a1bcc3b0871301361bfc3d088a31ebe13dc2568ae709622c3404682dd008a1bda451c34d0dfe0c0436886cf0cfa2c6433083371fea0b547a88afc8f431d343798713013600f47d9848108fa1e846468f71084e03d425a47a181363d7c27b84ad168e12c404682dd0def12dc053464f80ce0c045ce8b8b15de2e6c119810109e617fc13c8fb3090211f45cf84ad17310cbe55382bf069a1bfc18087fb0d461a5c19783f9076e193c37b8b8d054a2e6c5c585ff05ae250237bc7fb0dfe0afc553832f0c9e0acc04886970d460fe41db8391069a1b4434f80650f42026c30886f7054a3dc41788bcd01ea0b5c25a897b006225bc7b48baa8def1fec34b834d0dfe2a9c19783f907221a8c15f83b70c9e01941598091060208e47a4874f0dee1d6c16182d705b20abc15281f516662f8c57b8f9909e604047d4897c8f4302441808c0704723d243a786f70eb60b0c16b82a517c9193e6318add00ca0fe41c8834d06021a7c34b809b0c223bcc07a8319096a2fcc613803109e617fc7b48a5f114609ec7d587510df61c8c3d080d90662193a779c6a10d2e3bcc1fe4c63973a))) (q (q (ReplayFast.packedGroup 6 0x1c72421c75f107f1e6c38d4829812a042c17489428ffb3de45d74247848e0c5c169478588fa2eda3aec79b0e011a3e06c8f3f00e916a6338865887b715142c2855a866b2ed43968b96853f2e54139c72d176507261b0837c838f072414f8335038e09ca162c5010af10b0e1578b08838f1d74162872d172e019461b81f10396071c7cc802f006204a40e68b4316e6023407e804101461c5438987a90f4e1c843b1875905860b4c07a82f9063612d419b8c8118ea19842778c7901b23b4c0f68c7e85872d0c0468c37183e0bec1618239046a2ff45ed828b18a10b1639686cf0da20b142d483db0ffa10640f88f99054a0bda2d4c75d0d461a5c36883bb076a0a047cb828b07860bc42d442c58eba1a8c34b86d1080616a41b583bb076a0a047cb868e84e70cd45da82c504e60dae201878506d509ce0e48335176a0b141ed829f175e0bfc36786d10ffa10641398bad1f5e20fc1788bab054608e457982c302021d64786833284e70a7c19a8bb5058a09cc5d781c9062e0c6c5d58bc900ce210c17f83ed07de1b7c4148bc71f7621567698bc2858b09cc14f8baf066a2ed417f81c90d461a5c1c8828117560ecc03383c3058a0c6c5e48baf05fe210c1f183ef0dbe2f1c7698bc310aa3eea421cbc9175e1b3c36886df178e3b4c5e1867d104f198452245a992ae0f8c4ad42c580ce2eb47d7823912223d22139c335176a0a7c0e486cf104e2eac162827308320f0c2d44827976a1d743678f97107e209c4ab83e312b60f0c20c48278da2209a41fcbb50da20f6c413c2f105162eca3fec78514250f6e41f895684e7072414f875d066a1b3c13982c5080610641e183cf07b51d763688099012a0bcc3fe45a983e607dc1078b89178e0e544f785a313e90f6e033829f175e0cd45da82ff03920f6c3ae8827105227bc4c3874d0f4e1d8419980f9020a03dc5e185a91da621065e486df178d1d761ed833507da2ed21edc29f066a2ed40e486d112ae21044e183951712064c01782d3202d0b165d58067053e2ebc19a8bb505fe0724368894f07b628bc4ab88451086284c1f289c3130e2ecc3aa8751077e0f1c3cd87a5131a2374380875d058a2eb416980330462090417b8109044a077c05b8b5d0966288c0a2813d177e126400b43db929e0cd41ed806d17560a7c5d78bb503921a8c34b878507660f1c42b80f90202041407e8225045a2bcc5e18b2f1ff6025429948578f0a0e4417f83e310ad261e033898690af019c42b83330eca1e943a889879e9209dc7e78bac929f0cd40f983db97562ed4351869717120eec1ca878513850cd67fa901b053e07241ed8baf066a2eac17e806701963e1c04a82bf1fea100c7798f37021207d420080f7072213fc27d8bbf1786024c0828f5b06662eb43b282d30f4a08c43a88276866b032c7c380951fea3e5c19a468f85160bc21edcff50d461a5c04b872d0d1e07ec7b48f6f005e0edc169833518690c9e2058bb2853f07247bc829f0d461a5c1938bb5129e0d243c282ab07b5253e1938bb5053e1a8c34b83e307da256c4a783c307b520fe1f6894e8f0b0fb41f189d2864f0aac396829f0d461a5c1da832706921e144a743278d461a5c1da829f064e274c3c2c3ed18a10c9e14f83e318a10a7e351869712ae0d245098f7907a61cb415583b5204d07260e48f79053d072614f81c9064e0f4a1b5c3e513850cae14483b2864f1a8c34b872d05560ed44e18327202a284a193c841108a28bc368834306aa0d4c0f88a45038e3e6407b821b146a168c63384f909fa136c62f850d14450a7e0e486a30d2e264c3c2872d20520c9c61b832b053e284a195c2d5056a30643968b91186e40a41e189c303e20dac1ca828b17ed0c9e8148845064e284c1e183cf1386291c46e81f1038e086c3658a34864f40a439686a30d2e0c9c14fc3e5053e270a193c32b064e0b5415a872d108620fc5cb8c1f130e0b5c16c8bfd17b62d0c11c82a3203a0b1c5848b730eba407c0cb87a50e1601ca814c72d0d461a5c3678419076a284c813c9c3202b0f94628478597662ebc0e48993176a211416a901501c203c407a878517520b5c16e8bad165e0b4418d801f179202f405c86df178e16c48128a45065a086c50950258d9e1b44811c52b0cf91e160e48993175e405442282d505160a8c57981010f0a2eac07a8bb5175e0bfc421883f175a0c8c11c82c70eba1d6c3d287a90ea21d8c7a48f9d07ca17dc810c33b0cbe194a80ac1c9108a0b541678bad05ae0a945d450058cbe19524c9cff513263dc45d94ff783fe0eda4c9cff505aa3d440fd8fe31ede30d24c3c28b05222f6c16b8c36856b025c15a478584820b42347cff506d307ec20042b585a20b3c01780f11e590726351869703920f7c15a83dd06d20d9c1b087850e5a0f8c4c9868f051640141dd89d28d1f1cb404b868f0d461a5c1da8987071607c409481ca93271a8c34b8993200a3c541da898693271a3c351899313a60efc1c4478585aa2eb404c82d1059e007c0198241048e038407a82f9061e0c6c25a8ba917562ebc5e48bbf05ba019c13b809309de2cbc3aa80bd0f3612dc39387850946107c5db84d1178604141f780d887b70a541d942b5856a0f6c4f3c2a517650f6e5d482d7175e0f4e1558bb2856b0fb415a436b8566104c7cc86ff16760b6c5ea42b58e5a0f4c1ef86a30d2e) (ReplayFast.packedGroup 6 0x43467698cac8b3342e418681e7011e018c06c87230f4a1ddc2cc89f51852309c857c9f5084617e27fec48108d917e60318ffd08d9166685c830d03ce3fac24c90af19323f5c0f3808f180a1664186806301b217e40768be381321c8c3d287510e3e1e9c3b08707061a40e40318c3f219e0b54168802f0462090413b8be307220e548168b9b032a064a867c30d066e1984866ced3193917e604c82cf05a60b5411882410e461e943a8871f0f4e1d14186806317c600f412b827904ee0d7c2fc50af861a023c0f3806301b21c8c3d287510eee2ccc6038a7904f2005423a4b33811e018c06c87230f4a1ddc2118b33215e11b2865c0990e3e1e9c383806305a609045e6803d00ee42be2418c0e9667108c03180d90e461e943bb90ae89330264047806301b20c3c1708ef3059e0b4c16a82311666126464c50ad822a03da24cc7210f521bd438f87a70e26023c0318be3169600f424c4b33811e018c06c87210f521bd438f87a70e262ccc01e8c93180e2cd421190ac9927018c6494b338e421ea437a871f0f4e1c4c047806317ca2ccc2118039215b42b40514feb861a023c0f3806301b21c8c3d2877718522fcc61380631fd542e67eb90b9196a432c2718f5ca19730c404c824707be40fc0f3808f00c6036439187a50eee32a4863c423218e43262418cc2a18f018c23650c58e461e943a8871f0f4e1c1c6188099048e30541ef903f2072018c814830f046640b41698277032a00940178391072a064c5d350b98a0242e4861c31f1ec542e685b90bd217e42e2860c3951e7142fe85f8c99184e138c76c8c9ca17f13ac2728c291db232b285ec2ff06122fda85cc50103ce023c03180d90e461e943bb8751217242ee6138fd5063640aa7eac063180a309c04c831b1fa942e6280806320da108c23a846d0bee120c32e831b185941b66148ed920d942de2808b96a0d30484825c395065d3f6e662904b060e13cc04780630472324e2ff8f529303324c04781e707aa2602649c0fb020641a24c0ccc5060e324c65284f30136018c06c871f0f4e1c4c4c08c4b1fb642d465d8f5f09ee42ac5ab50b58d9e1b4428286610cfa192452249819926331465284f3060e018c06c87230f4a1ddc14a8cc5194a13cc03189811821324e652847d0902324c2568cbaa1671844858c5ff147d3bce1878ef2a097304482587faa15f17fc23a4499a132028c24c90ad836e005a855c2d92155420604d8063090242043208513096e11b420d84b2a157415484c50a998e20ff42058c56a14f40e484dcbfd21360ff2852c391080141ee04d907aa147109c850c10b09bd41ee27b811920f612d284fc2ab18d5427620083ab0af1426e2058bfa99030d34640504d80c632a48268c94a13300e405345fd8bfe3f6a2fcc5fd0bf21a2a84bc0631e9141de04d84ff096a009c83b8658a12b018c8448f52a1270cec7878f48a11f138c0318423211d4246031908f890211ba846cf490e9a3ecc845c7a70bee1d8483e8654a0230b5480850898bee421e3368652a10b040407d8b3aa1071e1c2894347868e102c79b507381320b4c0129072a0ef026c83b84b0a0e71b4404c82cf05a603dc1209072a103018c2408472a0ff004c236507d8cbe0cea83dc02701ed41e616b80caa0ef14bc07b5075821203da839c10d05ed41c604c831b05a600cc27f84b4a0df17dc7a9506d80c630a46568099048e0c6c081906c9db313ec18d8ed8a0db0b4c2408c0704820c245f2905781b200f482b506b8cb230fc3388c9ca0d32d5c7af8cbaa0cf2d647af8cbca0cb2e9c640812120c70f540e150619f26307282fc72901b108ee312859904760b1a82ec7a50df1416e7e88c1f060e320282cc0d920af1c7c3d3870700ed415625b84b0a09f065c0c046db80c6413a11dc6db0475414e0e38ba31791129e31284a69fa30c147e8504fa09e0362828c5a1204d413e38f87a70e0e018c826c03f08fa01da825cf9318cd412637d8788893f0c141ea8013002a070c24f82c69fb7018c7ed47858e0a11ca11ec41b084e1e14236423b847a08ec3455007a00e32a42758cb4a08f1c7c06c5045a02a0bfc60f50439e82036281cc1f320713d067a0833aa08313c4638503fa07e0c2c1868bfca07f30541848c80a07b1b7c60f503b8bfe3e7281cc1f7204d3d4e7a98278a06740cc13d503781e603c45c450358c4a307a819cf0f067520fe41f8754a06308e41ea82d505813fee1f28ffa939b27341f68a0ca05b018c816502f8df61d9203dc06300f540b601e8072a05717dc32e502998620b845f850278d2e1a842bc501780c63e8280ac30505f630da7b9c0631ee5402e01c803b166a40745b14fd1861a30c27b1c60b0cb93ce60318f390f361d5413b8011000e3d8a79cc0630e1e1ce47e844f589ea3ce23cfc79f04f53fee1f189bc9ee73dcc38f4fcf89e22e6a7ddcc37072a2e427cbc31306d13e0e3cd875e9ef72f5460c80991f053da67b48bc885c309041704f6987aa30c27adc24105e53cfe0938b989e1b1dac3be4ef3812a0b8c1674b97862a2e26337865896bb402c06c4a3587aa03647bd81bc942730641ea8c3693eb026412342e181320b8416849d380c603ec4e949ef832e2dba4e9c0a300ea264e37d8716931b0f54160498783f6256e18983fc929f0244160494387c61012488c30f05a523763c688578ed6)) (q (ReplayFast.packedGroup 6 0x23c51f8fef89e64024771c4731dc6145a255c4f30e3e1c8c3d387a50f0e1ddc288846d08e612dc20d84ab14f117ee24081b709322e5c64084f30d2e1a7c3088fd7207216c42d9808f00c6108c23687730eee1e9c3d287870e46145c2fd8a3f8376036417c830b214d17ee32f8645148112660db8fd70a02126463882bf207203d40db90a9093306dc7eb850109f2126463c82bf207203d40db8fd709f2126463c83fd0816317a24cc1b71fae140464084fd09f213842d0808f00c61b3c3688499060e28fc33e8fef0ff631d461b86250cc229140dd80d90e461e943bb85fb211d3fbe7eb850109f21b3c3688a3f0cfa06dc6408499060e120427e84e1011e06cc031869f0d2e18447f78625213603640dd8a410c8a29127f7c063188229e47f7509b8e461e943bb90678902018c7f44a3f852a28fa830c0d90e461e943bb84811fd3108c2364a3f836e3f5c24c84fd01ea40e47f48a3f18ea0ff42058c5a947f3f5c28086970d3e18440db8c8101ea40e43128a3f0bfe426a7f4c1b71fae14046408499060e13f427080f5011e40e403181bb01b21c8c3d287770ea2429c11c85ff211e09f48528c7489333f5c28081b709323fa44fa87fb183d3fa67eb850109f21b3c36884990cfa12040db8c8109fa138407a80e903661a7c34b8611143a0b3c16a8a2303762904599c5ff216a2fda520d0091481288e510808f00c62ccc62086611e852886180830b17ed2876031807118322fcc2ff8fe8893306dc24c89f520c2307a24cc1b71fae140464084fd09f203d407490390d3e1a5c3088499143a17e45108ef31ef2307a510c1b71ef22d0a2fcc6d1013a12ec26d85f8943b30a453c8c75059e40241fe834f148117e65118649144112660db84e101ea023c81c81bb037217e411d84991de6307c1fe840b183912660db8fd70a02320427e84e1166e126459a45f9836e3f5c2808c8109fa13846148c0709330c2c24c423b8072108c25d80a50e2e1e943bb85f8836f3f5c0db810304764332210c4f9193908ee7eb81b701f6040c8678095020242dc85983d501f240e4038869f0d2e10848688b970476419c3088f5f0962302c26585ff1922125450e50d180de0c4407b44219fae13f421050cf9da62d4211dcb971da632b465e8625047542de7698c44a1673b4c7aecb511de630aa2cccc311de62d62210c1b7020603ec0808fd709f214046008cad188a2d447798c2b07aa189414a823b8d3e1a5c8598c0a836f3f5c2cc830507aa08ec27e81b71eba1084866875989d2430c654442181363f5c27e84b5084e321420d84b1096e125c2d0808f180a42dc31f90cd047200fc031848700ee1c1c38487a70f521d343ac876f04f20b1c22085d1084142de65484e921993d760db8fd7047613f42cc84f309ca3d748618c8d813613f425a8427083600c40138ed3060a023c81c80631816323411c803f08fa01dc38387a70de21d3400b8f49023e04841c88b7f173e064c0d18c5e9ebb3d747eb41b79fae40e411d84fd0b6216cc04d84b5084e106c25884b70b320c140f3808f00c6036438f87230f4e1e9438987870eee42dc642803f036e30145538c3f21423f7416c80a6a143121c2884aa7813612d4213802709621b44188907b214203da0dbc23b01363f5c27e84b5084e40e42d884b1096e106c2cc8305011e079c03180d90e3e1e9c3c387230f4a1ddc85b8c85007e1c843d486f50e2616cc11c8017036e2a9c650848b0a2142de031846d1923120c23e8c9084773f5c11d842519323f5c11d842509c64332212c4eb09ca434211dc599060a079c047806301b21c843d4875b084a42dc11d8c98a16f10947eb8cb91952430c85b8c98a1730c445c450b79fae40e465c85b10b661664182808f03ce018c06c87210f521d6c38f87a70f0e0f546028239058e126c654906f0ca6197c28a90cca0df018c837506983ce023c8344cb98a0232a2212c599060a023c0f3806301b21c8c3d287770e421ea43ad8fd70b4232e411d86f708da10942cd4ffd80c63c46004807684770f54182808f047532e67eb8cb91e2232d47e0c50121853c462cc8305011e079c03180d90e461e943bb87210f521d6c39f849f216e0c7c7e04cb99ffa1664182808f03ce018c06c87210f521d6c1ea8cb9180e310411c8f11058132e62cc8305011e079c03180d90e461e943bb87210f521d6c39f82b307be3f5c24f85f91802330c191846d08ea120c2fb86530cda32e285bc599060a023c0f3806301b21c8c3d287770e421ea43ad873f1fae127c2fc8cc29ffb3f5c7fe90b719693ff62cc8305011e079c03180d90e461e943bb87210f521d6c39f8fd7093e17e466183151f8343242364cc380c630042368475090617dc32e8cc2980313e42808cbc8bf3018c7fe459983ce3f5c0478599013613f425884b5096e00cc21385f917c641c416982d1061e0b546008ca9187e3214274803f1fba3f048674c0189e6139464a9067209a00fc4c980a697c7309c2728ed3185517e627e809b096a109c20d802700660f7c03185f9048e41c4169903f061e036438f87230f4e1e943838777209a30045f18c049803018c236847508fa17fc60045f9a07213f42d885b3013612d4213841b096212dc0318c27184617e423e87730eee1e9c3d287870e46144406c8c2b05f241dc7e845999fae42e42cc84e909de) (q (ReplayFast.packedGroup 6 0x1e0483f8c7f190213f463a842321ad41fe09289f50c4e416c047806301b21c843d4873f0e3e1e9c38386db090206dc7f583d5206b070c00280769fd727d461784fd192b1c8c3d2877713ea42bc61446db8c4e049436d8a578522314236dc08f00c6036439087a90e7e1c7c3d387070a0a1684281848101d206dc36e83d50db6286c0e081c30dbe32540e6811b000a047c2138075170e12cc0ca805d089e05c236ec6df2189189e09289f5036e023c031850109fe328452b8c71184e329464c83d5060a048e51780d90c4e1b7439087a90e7e048c0e14ca183ce07a463f4a57811e018c65080d914ae3fac1828c509fd704944fa8a571839328652b84ff090212646284a57852204924b6c7230f4a1ddc39087a90e7e423c84881bb18e922362d48c5e824b3de4092479f8f3e03623c2c3031e91127e2558c7e824b127c0928c79023206dc81c87850b522234638488f813240d4449488d99022ff434f86970bfe1844446888f156628b407b8643061e2ad460f8341057625b22d4c3150b511e1624f812518f22ff40db869f0d2e13ec6388611190212962ff8ab30c8619e455a4125893e049427084a5172e433427090390b6206dc0d984f3200e32f404d84b120f612b4292830f19223da450d44a5894a13d466284f3216912962708b96824b3f5c24f812503ce023c0318b97207e036439187a50eee129451f90cc894b018c65490c90f0904960db869f0d2e03a407a84f90a0213f46008421181632b430885ff156628b431283e30c863fac52b8ab5069e0b3a091c12502461a2a24fcca1094a2ff424f81b7207241fc2d88b970b663204638869f0d2e12042fe85ff0c221dcc55987a70c861e1c28b507f836e023c28084fd18e2320463a85ff0846423c86b877520cf1ea43c044a5894a328627084e509d22e5c65444a5893e12945cb903f19413ff604c830f01ed328681c8b97011e079c03180d90e461e943bb85fd0e421ea43c0871f0f4e1e1c38385b10b6632a4650848b0a2212dc7fe8c992063026c2584ffd836e023c7fe84bb094e2d2c7798c268bfb018c2408784894b079c24f808f00c6140427e903f01b21c8c3d28777094a30148338c06894b023c0f3806301b21c843d487810eb61c7c3d3871309fa03d407481b70bfa120465c8c99206212942508625001242922fec08f03ce018c06c87210f521e043ad871f0f4e1c1c28084fd036e17f464c90311ffa12822fec08f03ce018c06c87230f4a1ddc39087a90e7e06dc2fe83d50efb41fc0e145fd811e079c03180d90bfa431224fc77d093e31c286fc4e71949127e24f877d172e42d286ec06301b21c7c3d3870700ee001c7a950db81320b3c1a880f6a1b30454113449f8efa127c63850d7894e128460f84bb1de62d0a24fc77d00c606dc24f90b4a1ab1b7c60a50b5994a1b7c654449f83ce138407a80e9011e13fc64c8c050612036438f87210f4e1ea4389873f0eb61e0481884a10012127c852cc271de60b3c5a582d5014d40c618480e301d2023c25b84b9097632145a58ef300b2309c81880bc8efb023c03184e509021df45cb903f216a31fc0f490a4a16b1df45cb903f09021394047806303ce429606c87230f4a1ddc3c24b3397e63bcc59a478588da11cc20d84231e6e29e465a477d8902139404780630efa31fc5fe81e91666320481f85ff0f092cce07a84e5036e023c03184ff18ea108c599908f0cdf17dc337865496671dd43bb87a90f4a1e0439184a101b212ec181885796863bcc60f477d89ca1414047806303ce1df481f850301b21c8c3d287770e421ea439f871f0f4e1e1c38381e701c603a424084e5036e023c81c806308da106c0048013096601d40df84b7032a073428885b3044d1df627f81e701ea03a424084e5011e018c24c80d9060a0c248368bf308463bcc167846d166a0b543be84bb10ae426224cc0630e421c8c3d487a50e7e1ddc23681bb83ce06dc04780130846070c1ea906c836f3f5c0db81bb0202040c2558f79216d06ee24c8b33218642943fd81baa14b3de40dd4b33966606ec7bc82be837706ec0db8c70966706ec24c8b97166630fc819c2fd18092cce0db8499172e06ec63885fba072018c19083fd0802196432e84030722197c2fb8c3f206630120ddc1bb0bf606dc7eb8b33057e12aa7f7c2f90cb219b460582fd18892cce0dd849916653c4606c871f0e461e9c3d287070eee3c442364b33836e3f5c631832109573b4c63c41bb8bf63f5c81c84990b6216cc0db808f00c6139424084ab13ea2ccc64087fb183e30dc18386610a2e1e243c687a50ed61ddc394847301b206ec85a4b33863e4292255c48109ca17ec7eb9039093216c42d981b7011e018c8698c8114422ccc0dd80d9213612aa599c6970d3e18445998feea1a712042728063214a0be4190831b183e2ff411c90cf08da106c2118f3718e9433e3b9877b0f4e1e6c3c387550a2e09e432f85f70ca517ee14a85faa1530eac20050a793ea1a5c3508c1f08020eac2ba50a589ca196432e865f1dc717dc77145fb836e3f5c2fd90099da63de463c4a3f89e6018c51f841b08463cdc53c86f708e53cde04d84b4981f3cdc07b4a3f89e6018c2368475090617fc60745fb836e12645cb8c810bf617fc7bc8bfc8bf7018c24c8fd7207216c42d981b7172e320424085fb095613cc34b869f0c22) (ReplayFast.packedGroup 6 0x1e045098c81183e198425388950a26415463a4a13836a17f44fa905b011e018c06c87210f521cfc38f87a70f0e1c1c0db81250a0a1b3c368867d111a08ec240903914260f5450e4a139862198428b86df0b6616c461745fd8a0a049436786d1036a19f411d81b7011e018c34f8697207e18442fe80d903ce32044b68c368bfb1c8c3d287770bf925b63308a208efb30dc62686df189506d611d8481036e06d419086590cba185c7638a70836b08ec8619039036a079c65085b10b66434a0dac481024a023c03181b5202a3c42385c08f00c6049480a80d90e461e943bb87210f521cfc15981b714261df20dac125036a1c2c85e82fd17f91c2e0da823b0902023c03180d9093241c418d902b12d91266047806301b21c8c3d287510e421ea439f871f0f4e1d8438381b717e6307c86e80770bee00140038653038609dc32f83e1067506d60928c37183241c40da423b8a0a04940db86cf0da21c2c4fa823b0ff619f4446849903ce32846408c1f09fa198463a8625157112660db81250e1627d411d87fb0a0a1b3c368867d111a416c240808f00c6036438f87210e461e9c3d487a50e0e1cfc3bb8499143a0f546408661157219242394a1d836e023c0319034911b284c6268a2f0f17190c51844998a0a1b3c368867d183e3064618866115721b7c3248c2f211e13f4614423b8e1603d481c8501047632848548fb48477140438580f520721a5c350909d09fe049404780630476405406c87230f4a1ddc240806309323fa463a423b89fe1c2c4fa848104751c2e2408505024a06dc34f86970d9e1b44385867d0c2222343c581e7190228843308a1d186d288655c8649156928760318bf7154e17fc7d9478b824a1c2c15f81250e1622343c582b3011e018c06c86970d3e184428286cf0da219f42408a21143a30445fe8c1509fa0f5484d8a79148128861598125111a287486a8bfc943b023c03180d90e421ea439f871f0f4e1c1c0db81b321ba01dc2ff800519023da40e1488da07e28841a6478b8da2049407a80e903661414240870b111a0b3c169824105ee0b54019808f00c6036438f87230f4e1e9438387870eee1e2c50e8a23218e32d250ec481096612dc26585130cc24132446c6970d3e184436786d10cfa2874618478b97ee3dec626823319251c2e07a8481024a40e403185010e16034c0f48ca11822312c1fe840108060e443b2908d185d1d9607a80e905a60b3c11882d51f211c2e092870b05661d943c5830317ed1d96385903901ea2234200839109fe023c03180d90e461e943a88765212e301a3b2c08f00c64182385c0f5207222341fe840309fe03a42408125011e018c52b82d3059e090416a8b8919860bf46038bcd007a01dc383870b0f4e1e943b98765211e0cf47c9c5f72009330e07a812500c631047bd8423007a325603b8bdb8e0e1e9c3b9846c971303d4074848120720ff42018a57059e0b5403180d90e461e943a88f45154f40e407a8401072203a47f08bf694af018c60c8bf305fa036486e908b0e3d223e3108a1a911b13fc07a80e9090204940478063111e22341698241036a2ff461b8bdb05fa415a0dac481024a023c03190bd0369223e27f80e301ea03a42408125011e018c80a80d90e3e25b43d385f70f0e195432f8513093212dc63a8c37097612e47a18b43202231b2446c4ff0477049404780631832307c17f81b589320362092d039064a049418881b509c208ec446906b09ea400a446c23b09c20c4427586f720f616a480346f7954e32b211dc4e109ca138c5538c98836b06d411d81e71ef24024650423b9ef208ec0da8125062201bc19281b720721084835909118f2320408c907b111e03da210c4210dba31c436f8ca48dbb32a4313c4fb193908ee0da81250622023c81c823b07be10047c983910c4e22341a686dd0242429c183832e8c4f08ec0929039062210041d581b513ea06dc0478063058a0d348288a5709f213f46158cad060e189a36ec23b024a40e41888401075606d44fa81b7011e018c5cf8b8f20f60c1c5ce862781b2129c8338720858b1a5c35082c4847706d4092831113ea06dc047903900c608ec5c4905b01b21c8439187a90f4a1e043bb86270dba418c4c08aa7192a1bdc21184a719851b760478063024a27d418881b504762e2482d80d900de06dc81c86dd07aa20e436f80f7023232f211dc1b5024a27d4047806304763f6c82d80d91fd631e427c8c7e9fd71c843d48781036a3f6c09289f5036e023c7f5898109f213f460084a719593f6e28084fb1975189e60f8c79190241ec2538c74847716847eb412387aa048a0dac125062201bc0db808f2072189c7ed81e71ef2045407b8095013620e46388b4318ea06d411d4fdb9ef2189c0928fdb21864244638488f911e31d2848c9f5036e40e46548aa7184e0f54517907f8c4a32627edc627024a27d40db808f2072018c2408fdb20b6036439087a90f02418c60f8c81094e2a9c63a50638e461e943bb87210f521cfc09281b7011e40e40318aa708da32540099062930306dc0478cc5185e26042538cb09fb742e409246279ef2189a253c423094d295e7ed8c2e8db7079c63846278db631c409289f50c4e1b6c0db8ca90dbe309c1ea8a2f0c4a329427e8c988db7049436d81e714ad1b6e09289f50c4e416c0db808f00c6036436d87210f52))))) (q (q (q (ReplayFast.packedGroup 6 0xb5416c82d71fba41fc28344a78bfa08ec0918499011e018c0da8125037627d482280d90e421ea43c0871f0f4e1c4c0db86db18f232042538c7501363d7c27b90ab16851b6e2fe823b024612640478063036a04940dd89f5208a036439187a50eee1c843d4875b0e7e06dc1ea8a2f1072070c0e080130022047c0e682c105aa0b6416b86270a0e192423a4507970e2d645f8805b0a0d189e51786cf0da219f43c58cbc8bfb06ec4fa8c27037627d40918c2b183e08ec6188499011e018c0da8125208a036439087a90f023b4c36f89808477048c24c808f00c606d409281bb13ea411406c87210f521d6c39f831f0bfa189c11d8c788c4f0c7c09181b7011e0f5441c81c30382004408f81cd05820b5416c82d71f622dfc5a88be92186016c07180b88bfb0c7c4fa8c2b047713ec7b141bb824612640da808f00c606ec81f80d90e3e1c8439187a70f521e9438387610e7e1d6c3a8823b0bfa31c40db8123084240fc24c808f07aa28bc0e1801105820b647ee86270c9f193c60a46278246126404781b707aa070c002811b106e40e40318f491f3a01cc1c88627032a064c83245fd847631c411d8c050476048c24c808f00c606ec81f80d90e3e1e9c3b081b5036e17f42fd8ca90c4f1924322896d145d17f611d8c268bf7026406c871f0f4e1d843cf8f53072208c47fd82d105aa0cca11dc1230932023c03181bb207e036439187a50ea21c843d4875b0e7e1c7c3d38707036a04940db85fd047617ec1ea8bfd207632022fdc6970d3e18440db808f145e20e40e181c1145a004408f81cd0c920b045c3904d05aa0b6402e8b590a0f043405c423b8d2e06ec34f8611207e048c24c81b5036e023c031823b17fa307c64080990bfe2acc7a982310c860b4416a8f428477048c0dd8499011e018c81f80d90e461e943bb823b182a2fcc51f80f5219508ee0db8125024606ec2fe86970d3e184424c808f00c640fc06c87230f4a1d4438f87a70ec206d481c823b0c4e026483980e10a0e197c7a1833b05aa3fec1688391046209da283c6970d3e18440db8507036e049409185fd011e018c06c87210f521e0438f87a70e0e41342568cb5084612342fd4627986229dc2ff83ed145908ee0db8125024606ec2fe8499011e018c81f80d90e421ea43c081b501d203d427c862705a608ec1674627986240f44c045fd8d2e1a7c30886cf0da2302c33e8cbd0a0f17fc2fe8ab48377048c24c8125011e06ec3138507202a1c2c36d8bfd0472425236dc08f00c6036439087a90eb61cfc0918627036a06dc1ea88390386070400881cd05820b5416c82d70db6018c06c87230f4a1d4438f87a70ec23d2483783e520411c2e0918499011e018c0928507202a036439187a50ea21c7c3d387610376189c0da81b7181631e411c8f4920de0e443298ffb20f9141e0918499037631c409184990376189c0da808f00c60bfc06c87230f4a1d4485d449983ce12ac65041bb837612640929015036a06dc047806301b21c843d4873f0eb6141c5fe83d51072070c0e08011039a0b0416a82d905ae1b6e59a89551799141e39187a50ea213ec03190891f3912660929015036a048c0db86a30d2e1b3c6058c790472079c1ea888d05ae2fa415283b308323fec50641bb836a048c09281b7011e018c28384fb1db23fbc60f81e701b21264390847708fa1ea4611873f0f0219b425681bb0cb241b407085fb894212dc29d4507836a048c6058c2b18f20c2404c831b05a60b3c0f3823b84620b5444641b5824a06d415f81b5024604947de8c44836b049461f8125186e079c04780630476313418680d90e461e943bb81230a0e27d40da4507989a31143be84f9147d08ee0928c3f024a30dc0f38123188a3b640dacc190e16120c6244123824a048c27080d709ca13a465487590bf606d427484e509c632a486f84e1036e31c464c809b096a41c45f1842707aa3214243888e836b13942748ca909c2196418d8c270ca606dc63883d51462141c30d8a1a8247049409182bf0a0a049436786d1024619f40da81b704761b6c4fa8c711426198451883d5184d284e09181b519511b6e11d8505024a1b3c36881230cfa06d40db86da92db0f8c19d488d811e018c06c87230f4a1d440db8f4504ee0e447fd46db8d3e1a5c654861112d908ee09281b5187d048e0da903902460c84200823b073a315a11dc125187e08ec81985fa847740e419084010722023c0318501180a329417e81e915ba036452f8c26824706d409281b7011e018c446823b13ea430c822850109fe328464c8ca518e2048c613423b836a1b6c0da8c71036a223431f81b7011e018c17f80d90e421ea439f8a1307aa28bc0e18011143a28b42e8823a943b41bc6024a13811e018c0da888d05fe036439187a50ea242ec0db808f00c603a407a850119423014638830901b21c7c39187a70f4a1d843a88a130bee195432f8f4306760b547fd82cf07223d246134a13980a018c7ce8fd4911b049461f423b8d7618020dac505024a06dc34f86970d9e1b440da867d04761fec1a6861112da28845fb85ff0bfb190c559423b8a0a049436786d1036a19f411d8481036e40e403185fd13ea223450981e7194232042d8866112da16cc7714a13836a17f44fa905b036e049428286cf0da219f4446823b0902023c03180d90e3e1c843d387a90f0e) (ReplayFast.packedGroup 6 0x30145cd8b7901220e540cb8fbe80e3138406481c700c601c404880d90e461e9439a87650c4a301c5ce864d16f51d960318ba7170e193460a407189c203d4074806300e210945f98b8f01260e5406c8fc312f5189e0648bba824706d4313829501ea03a481c81cb005e0b4c094811b0e5a03240e3875909fa048c382c1eb174e2e74327c625171d048e7e8810309c203240e3806302461c1404880d90e461e9439a864f00c617fc5d38b870c9b0e544a041238206138407a80e900c6048c65a8c07084a2e745bd8239012219323acc72d204d1c2e7cc8b588c9b0e540cb864c8e0b30c42ff8bf28cdf1b7c61846278206138406481c700c62f24186862713ea3ebc5d184fd0376036438f87230f4e1e943c387772101189e0648bc9061a120408184e1038e2eac2ff86271746129e27e84a68c4f03240318ef31fda2cba253c0c9108106d60649039062a127c09281b5176a31e404b81cb004642b40648335176a025c81c81cb02522dcc0cb901f00c6138427f8c7518e2108c25341b5972e127c06486970d42140431381b50a0f141c5e14627819214040dd84e101d2127c092831500c61264048830501b21c7c3d387070c4d06d6064850109fe1a5c35081b5177e141e3968578836b141c4fa80c90a0206ec27080ef01d2127c09283152072018c0da872d039600bc08d81290cde17dc84781230ef20c143d18b8f16ce1cdc827466f8d461a5c1438291076906d628389f5019214040dd84e101c603a424f8125062a2eb418281b5024612dc25c84bb0bee2edc597865500b20d2c05e4507819214040dd84ff09c203a424f8125062a40e43378c07084a2efc18480910a0d19be0648501037613840748315207219bc0e5802f05a61c14182830917e51c1621180930902127c09280631efd19be06485010376138424f8125062a2eac184866f02451bde04b81cb004642b236dd04f16fd189e064903900c62eec39681cb173604a45bc85a9807616960cb80728a0f1cb40e58b9d0236412a253c48117b601d2252cf810e0d127e27d85a88843032481c8bb5183e025c2104499819240e45dd8421184d10960649039177e30a4210cfe5039506ee0f581ef174a1cb45e341b581261204031812301b217dc38f86550f4e197c841412380c6024c382908e819340e409180f90202040c06481b5210a311404a82bf036f0c8427d8f71181d06d67bc80c98246040c08080c908420a540dd9039036e048c08080fb020603240da8425168632047af8c750c4a2ff4640869f0d2e184463885ff156510960db81bb07aa0324517869f0d2e18445168649213d06ee0918101020603240dd8421a16e1df20ddc12301f6215c14a812301f62ccc08190b30192166481c81b70246040407d8103019206d434f86970c22129485a41b58d3e1a5c6228c79197a3d741ea86df145e32ec3128649195a28b427e86f70c2103260918103020203e40db90390d9e06d427d85a90376421461b809507aa20dc07b831f17ee03242fe89bd08323eec1e788db0326049c624819d16d5032681c81b509f616a40918103020206ec61b83d5036e03e48428095106e03dc18f8bf7018e032404786da836b048c092c103020231141558c5e8247049409181b5057d07060319092836b06d409184e10642318a091c1b5036e10840e084f5094e048c1ea8a2f0c963d3a091c1b5038213d40918c81093231fa0e0c62703820c7c7d841c1836a048c0e09041093d07063138ed3084a06dc21083d5106e189c0da812520721b3c60881c1137a17f41ca8419174a0f3c46d8193024e32fc0ce8b8283830f540db8c1101aa035c047903900c61a8c34b839107663d241e183c70eaa1e6c3a181c1022e07341124425836e049409181b509c210842838627084a0f542d282b30da23f747af82d905e6254a2d2c42107aa06dc0da85a5145613b47d58837024a40e436781170e1626f42fe83950832086c11083c91f9e249446d898b032605040938b7a8e1706dc06a80d7011e40e436dc0630d461a5c1c883bb07663d240c683c30eaa1e6c1128743039a0702212c6270a0e10840da812309e2127c0da84f109d6048c09281b707aa1b6c64684248db70acc3688cb11ebe0bcc5ab82d912a5189e210812318f232740da84e12186048c27584f1195a323465d4507836a1384091812520723114283831f20d641dc2758c408a0f049461b84210a0e30fa2fecffb1399141e0da8123024a13ac2788c41191a312a210c1b5084213d42538f4f09e63ffa253c1b509ea048c65e8cbb093313cc8664421836a091c61384f117c630ba123d071217d06ee6228c19063641ca0dac125037606d415f423b80c61d920dac1bb036a048c81c8321080208ec17d8247084213ec32e828503760c840919039080206d411d82fb048e108427d86590cbe0ff4201808f00c63b4c60881e9208510861c8808f18160eac5cf812103ca0cba123c1b504760bec81c81bb064210041c883fd0806048c04780631e921d543a6879b0f4e1c9c3b080d9067607a432f8fdb0cb108ee0dd8321036a048c7de903908020e441fe840300c630ac04c82471ea20b4c60582d504620bf47c841bb836a048c09281b7011e018c24c81bb13ea411406c87210f521cfc3ad823b0bfa129c6388421208a126404783d5145e20e40e181c10c4e004408f81cd0582)) (q (ReplayFast.packedGroup 6 0x3245d78bbf1756048c27684e310aa2f1a091c0c9177e024c038903900c6036456e87230a0e2eb43d283210ea2322420040d580e2032481c86a30d2e0c4c1fe8401081609cc1db4071819240e4031807101aa2ed461b8335012e1cb40e581b5005e00c408d8129024631d425a84b318e203d427084ff09ee13f425b842105a6416c6408c7f012207b432680d88247032406a8335176a025c81c81cb02522dcc0cb8071036a407c0e3809302462ff44fa8c1f024a1894640823d202e07b47e08c7e847b13ac63841238126032406a8335176a025c81c81cb02522dcc0cb8f75039a01c40da901f0de61c243d48715024607b463f84ab1f322d0c25d80a4824701c406a80c9066a2ed404b9039039604a45b98197036a1bcc38387a70e62046c031818081ab01c4064903900c6048c04d83ef13ea0494313823d018e03540dd84fd0b623cdc25883fb0836109c25b872d175e2eec5e48c910b8211b45e187731dc2192a11ec09b019240e434b86a1047a16a45dd423d813640e434b86a1094e169411e464d80c61c7c39187a70f4a1e1c39a864b0db62e7a325c4810cc2144a11ec0c900c608f2253c0c900c61cb411ecbaf1f5e2f2408084f301b21c8c3d28777094e08f479b462789fe430a1f7c1230192018c1f780c701aa06ec27e8f3707f6106c213872d176e2eec648803f19290fbe03890bd0246026c064903907de30fc5dd8c0502021cb40e581290cdd0fbe0388123013640e434b86a107de16a639685a5839600c425a84fd0af10fbe85e82e50192018c5e48baf17562a342798101094e3cdc2138bb708fa43747d9800d04f10b96064903900c613fc8388f370062109c7968bb7175e2eec5d58faf175a00fc23e810100ee1c1c3d3871f0e9a03647ce84e50bee421c5e141238192071c09182e513ea141c396870502460b944fa8507012e40e40e5812900e206d439680c9038e3f441f780630b4a32a45ce8b7b185200ec0cb80911ee6192c06c45a582460b944fa8507012e40e40e5812900e206d43968fd100c6024c2d485a501b116a606481c713ea193c031871f0f4e1c1c31386250b522d9a313c71f0f4e1c1c03185a9170d0b961f786270e5a0b940f58b9a85cb01c409183ef207e189c04b9039039604a40da872d0d1e048c81f807107de189c39686a30d2e0eec36e82e50b4b13b427784e31e9e32f2172c2b50126025c81c81cb0252046c0da872d00c6036438f87230f4e1e9438387350eca1934172900b171a16945b142e58126018c06c87230f4a1d4438f87a70ec21c4c16a80c9038e0cdc7a286411ff63d4c13d849b000e08cc1ca80a717160b94596464d80c62e445b5864d17ed1b7604b9039039604a408d872d0dba1c2a1f7c12300e203240e383ef13ea141c39681b50e0a3f4428380972072072c094811b0e5a401c06481c700c61bdc04980d90e461e9439a864f0e6e18948278b868e6f018c8278b668c9f193c5d346f780c630a45ce8b7b0122065c7b543ef80e2048c81f86f70d2e1a7c308900701921b3c3688bc9177e2eac2ff873703763b4c33e83ef14811cde2ff809301922ebc08080631ea608cc4f38ba88247048c37b86268cdf2e6c3378b788247048c37bc72d07f51a3e6038b9d16f619be1ca81971e7106d681c8f992109048e09180c9177e430c21184eb00e203245d782ff02022eac631831b175a08e40da8bc5207216c42d980c900c6120c23690cf10a906d60648bab18c60c6c5d6823909d6024c17f810100c606ec06c8f530e3e1c8c2fb87a70f4a194c3b087510cbe0cec1f28276824b40548228c18824701c42808759019214040dd84fb024a13840318baf177e2f0c5dd82ff01264182038c0c9038e40e403181b500e22ed419a8c81012e072c80f803102522dcc0cb812301220c1c3128c75096a31c427084f709fa049463c8c7f090207b4347412380e210841878c1e80e306d481c86d100e219bc4fa83110dee048c2838505013612c425a90a321a119be03880c9207219bc39b809b096a2eec01881ca8e6f19bc0da903f00e203240e390390c4e025c39681cb0dee046c094830f0e1641fc3968c29171e07ac36e470b80c62e9c6188c1503d60e547ac87648dbb025c81c81cb0252046c39680c9038e018c04984ef0c4a2fcc5b38b8f032e0e540bf87370f461c9406c80fb1f322cda337c1b5207e01c4064903900c619bc04d84b5006600c420d8f2d17922eac54684f308ea1dec3cd8755122203240318f9d175919be0da903f0d2e1a84337872d0ae919be80380c900c62f245d58bbf0a0e17fc21182e108ea2ea43bd82330f361d5413c45078192414a038c29500e11266048832e824703240e3903917862f2483d8ba280e30324091849901ea03a40e3903900e21b745dd81cb005e0b4c6138625193241ec64e449981ea03a406481c7207213e460084fd178632b40e58625005e0b4c61540718d2e048c07a80c920721a84038907b0a0d01c606481bb036a40fc07a80e9038e40e424c872d039600bc08d812905a601c407d866f0e1618947cc8b4c8cdf19bc617449989c203d407480c9038e2f245d58bbf1746024c77982d3165e08c407d8c9282470a540648123093206ec0da903f0ef9126607a80e90192071c65c84fd20fe12623bec10309c203d4074903900c6189c39681cb005e046c09482d3184e) (q (ReplayFast.packedGroup 6 0x9dc2d987550f361e642d542b780e20ada255c071055e2c92253cbf101fa0b7419a440b80e20abc58042bd8d9e035420c80c9055e0af21f7c2d712a50cd660a80671e890b06033809901ea300416782d51e7909e67fc827380ce09e2067c0990da23e1416740c980e203240678247962a0abc62d40c981920c6c65740cf8da20354064809906360b3c169824105ee042401282b3217a079c047824701ee13ec2808ff304e60b0415780cf053d0b860d2861b01110b0618d8099059e0b540388afb0ece3e942fd8f931e8509ce03882e11601032606480f301e2318a064c0d5217a079c04780710da209cc58a8c071852019c11c83d50582032428085b11da6102c17882a318b503260388b15009a0f546038067188242f40f3808f196203243d48721066a32b41f78425835e316a1f7c10f00d63f9a19ac10509ce0362064c071162a043c047873f0eb6032416a900d1f4e073419a8b7a858330a462086d105e62d3416c80fd12a60b043ad87a90e4203642d38cb11da632b42728c9887a71aec37042739fb209ca1a3c72501b10b861708c4a84e703543688273068e2fcc1ea8fd70a0216c41e9840b05e20a8c5fd43d397ee2fcc60586d105e6136c59a84bb05b225421a3c0d504e642f40f3808f0da2019c7eb85010b620d1c1e983d50472102c16a82f107de0b04151875f0f361c9c62f842189c625ba205c04d012a043c03586d1201a02f410a84d7092202221f7c6d105e20a8c61a43d3a17a079c0478c19185630b408283d2868f14042d885b300ce42f436882f309b60fbc1ea8347188a2d4416c895712a6126c4a8434780ce079c04784e308162cec5aa810501b21c8c3d283471695102e27183d5021e019c03581e7011e03fc25d80d920d2254438f82d905b61e9c5c88bd50f0e0694028851108ee02221f7d0bd03ce023c60c8b37185630b407e83d389c603643918c270f4a0d1e211847f1ef90cd608f81bc85c3165c157829f8d461a5c36783b3083217f2139d0bd03ce023c0388afb16322bf45808067020a138c1ea823901b21c843d4873f0eb60b0416a82d905ae2b9c57b809500ae3e9c0848aeb0172047c0e681bc824707cc2b940d5824603540fb8273055a0af2139d03701a908f64e189bd093626e2091c07101a103561e9807101a2079c0478123207e035404c830f05a6009477986a30d2e401c13983bb066a0b9411e8c07173a32b45a680ff20d108f63688ef309b60264170830f059e0b541698025011e079c11e86970d3e18447f9823105660a7c1a383ef05522fea1f7c395173e2cb41f685f8868f3bcc159834708162ccc1f78c0a868f0d1c4f6440b8bfe32745a583ef897619244f043479402126c4ef429f811e2e9c65e8599205232a4090829e866b023c0f38273204d08f68038ff300e22c5411e82e5057909ce34b8123200e3fcc06a8099061e0b4c0178025059e0b5477982e10d463f5c172827305520ecc193c1a503250b9608c82c589f203da15ec071164a0ade36f8b20824703540918099061e0b4c01290db0cb10a7e2118043097603fc053801720ba1c5a139c071162a08f60388afb16322bdc5738309008612ec07f81b796ba029a0dac91d07ca248a06ac0d5036a06dc829423b868603da0dbc2ad00e21a7c34b8afb16122c5459283d50c4a18448588b10836b2e5c091c5011fad03560388afd05523072068c2ad1611033e2cb8c6681930b0400882390386301c2cb8c1080e301c47bc80cf019206d403840cf80e2032481c89f501a20fbc7cc8f87056e032403883ef0ff640e40688097063a01bc7ba83fd0802085c07b85010756033c5c881ed1895034603880c920720c7420083ab13ea033c7db8fc10a0d0326038903901a2026c064872d039600c425a80f50f2d0326068809b01aa033c06380d300e2032481c8bab175e048c5d6831907fa10041698403072200cc11d84b4824703540648baf1756034403882bf019e031c069807120720c8427f83fd0802196420183910cbe0702068c0d101aa01c413982be81a3035406780c701a601c4064903900c62eac5d780d101323d4418c82d305aa0ff42008231121d03460648bbf019e031c06980712072141c5d6832107fa100420183910382034432f87550cb219543cd84fb0bee1dec5e1908f1775033e03880cf02460fbc0dac6270ff5048e067809b2072048c0e58031096a03d411e4123819e035403880c917562ebc17e82e5057d033e03880cf064e3de40da40cf80e2048c81c831d08020eac1fe89f5053e0af404b8f751ec207341f787fb1f32085c7c381b7058a033c15bcfe30195033e06780c9038e2dac60c8b3b187e311401d8197056e12044e942c597220bec5c742bd80e240e41fe80c9038e141c5d682fb057a0adc5d782c50cb20d1c1a787ee853f01c40919039063a0ff40378063066a025c7ba81cb1ec2046c10b80f709c20a7c06c80910126109214fc07120720c74200839d0722018c39187a50e6a0a7c4f7817e853f01c481c831d08020e74064829e87df3de4038433580e2048c81c831d08020e740648bb2824701c4351869702460c9c39681b5130e3e5c20583b6864f040403880c90ff9048e038812305f20c9c3968796864f01c481c82f907fa03245d582fd064e2eba139c0710e5a0c843cb412380e2048c7fa823d8e5a1e5c038412381aa) (ReplayFast.packedGroup 6 0x4840c0476586420ff23b0c5f108cd1d7e20183f68ebb1bec039475b822e089a3acc42b08521aaa3aac05705da135405e475383d21c6a3a8c32107fd1d367d181808e970bf439bc0fd00860b7439b4749822e14e23a3c0fd05fa010c11982dd04ee1d3c7c78f4d0ec2028c19981cd08063be239fc7531e06061a205c53f081614ea1b5c05503be0daa1dcc6c507650ec61d8869d07711cf67fc846e8e6f02347e641b7811a06da39ac0671ea515062a3854083830bf40e0473180d23eca397c09113190b8603682e08e5b040c850472989da3eb2393c08d13a51c96046909880ef018c03b407380c601ca03cc06300f101d60318074837b023c0de427780ce09da053c08d014d02a604680a8837f023c0df41c3811e070a238c06908e111be034846e8147023405144a38126128a236c06908d911d6034847488e701a4239427d80ce09f213dc06704f5061e0328186830301940c0418380ca060a0c2c065030905fe032817e8943024c25040a5811a0292163c091058d0cd60d383348deb1e9437a47238f4a1e4a390c7a50e911c7e3d2872e8e371e9c82346f18f4e1bc238ac7a70efd1c2e3b5879c8e0b1dac3c647038ed61dc2380c79b0e951bfe3d187948de71ea437946fd8f521dba37cc7a90e8d005e38080168def1bf400b46f58df2005a379c6f5002d1bc6378801687e30f540f3830507e11b7603387848db704840328f948d1f3fd47b742cb81320b2a337c1171dd9030604a80c0817b025405e438d8d620e32257c09b095d12ce04d84b2850f01bc14342d381320b4a166c09905990b3e04c82ce85a3026416845658d5e15920c9c06d0325022603580888177025405d40b9812a02e205fc095017d17d635685f48ad31abc2b445638d5e158a2b3c6af0acd0e2e358838a871f1ac41c743898d620e220e2c0970389193e24b80d88377079c0dd464d83463cfa325c06f1d79189e0388b248bfb01c458e45fb80e22c622fcc071162116a60388b0c8b4f01c458045a580e22bf22ccc07115f514560388af68a0f01c457744f580e22baa25ac07115cd12c60388af2895701c458444a786421ffa24fc6370db1127603681f3034e064a212c1f300da067c7b2442182021bca205c4d31dbd0fbe20a86d90c6e0f24138436b8212025405d80b9064f089c1238224858701b40f98326855318ec17842979f921d6a123c6ed1d9108f631d84d6824b1e6c3b440d99ef20322068c7a70e79032614b8c5b01920a5c62840c9819207c47ba81d91f32024c0d986a30d2e1cb414b83b5038e1b3c068841901b217f424e849b047a27d40928b9500ca07ac123828d0dfe2f645b78b3f008e03f40db424781a20a5c61a423d819206cc35186970e5a0a5c1da81c70d9e034420c81f11f321b44350823d048e404c26d429781a20324396807105522c5463a8c41173a0a5c15190bd00ca301c5f28395046609dc3aa879b0e3607c47cc8f75169a0734160c08d01fa0b7402180a285530abc15442b5802e1d743aa42a980e22c2406cc09303e23dd40ec81cd1f321cb40388b0115de1c0c5738aeb05fe01940f580410552028c38a87a90e42108406c8b1909da3b4c59042a980e20b5416c82b515f9034603880d105220a4c58241cb806211a20d7c09703fa0b92068c0c90e5a01c435186970776034439681b3038e07c47cc8097039600bc48881af055a0ada0d7c413055206ba123c2470bf908f611e8b94856f01c458241af8bfa01c43688afb162a2bbc57e8395093618940d78b25093e136a123c49b035d08f61ca8bfa835f08f44e440c980e203240d78af3052e2eca0d7c0c900e206bc064829b05860f5412380c913ea01c415b82c106d60a2c582436b80e22c043688af705e20fba19ac06f03e60e840c942c180e23f043b342b780e22c0458a86cf0da22c9415b8ed30cfa0b02161c0c913ea3e7a123c0c90526091a15ec1f301ed0a7e0198468848f01c41488b04835f2c2414b8c50819303245d98071055e2bca06ac0531d9d03260648c5100e20b0a064c08f01aa01c40f390bd0192091c0fb8ed3035e2c546038c41196a32b403384e9020a198406c871f0f4e1d843c3829f084a043c0358225045a30ec2d984a6853f2b4462041af8192035436786d1048e3b4c33e85a1217a079c04786a30d2e0af425584ef081606bc1d9829f066a0dac5fd8c5f0936019c082866108421c7c3d387870a2a144c2dc847f18ad0cd619a8a1507da275219ac66118bd06be06a80c9048e07dc76982bd0956102c27786cf0da219f485e81e7011e01c419a84b115f62244605806b021e06bc3308225045a30ec2d9808908ee145c3c6876b0e5210841f188468963023c0f380d5217a032412384ab08160abc03384ef1da63e9406c87230f4a1ddc0388ed31632019c2778b11084617fc237847f1639102e2058c34847b0f8c11e44ab895631aa253c08908ee145a15ec6cf1da642f40f3808f0806106415e84ef08160cd6157807115f63e9458c806701b219847a042c180e22bf458c83d50c4a209a15ec4031da607dc0388b25189a305465e810f0546138c0828bf1094e0cd45ac82d505ae4034618821b058216c2123c071048e0af406480d500e212c436f8b21055e319a258d0bd03ce01c43518697164a3054662810f00ce13d42cb829f0bfa06bc151839107762fc40f98233045a)))) (q (q (ReplayFast.packedGroup 6 0x25404c802b1016200c3dc814116ca349c6cb80a105ba20741f78d8e901700a400d816f012a026404b8ba903722e7c3e28d2705ba202a3e2c7c502822032405c80b1b32363c1ca828b1b252ea66a48db51bd637bc1ca82dd1bce0a2c6f147e58fae0d9c1f6824d0fc92e9e12a8b46974b025404b8d2105b20b6c6c5829d1b112e8e69e8d47072a353a5cfc0950132355c0e78d96973b0b6c16b8d5e9737025404b82db05ae352a5c8c09b012a14ac26d489b81ce039404d840101911f863f087e49117026c04c882511162e4444d47c38f86207c365887c972f381c6dc83951bfd2e562bf8b838a8a156a419c095012e04ec0f0480b906610346c347d58faa202c3db81490f85202e0a1814110151f563d787d5028e1f7a419cd8307aa36021acc84b10660d645c187e897230aec24d8b911ca10d66418836706b12e466e483951c410d6604a8097079220541ac81e096f715142bf81470ab520ce5bd88331002104c04a8099012e2e2c45882bb1a920b746f54b8b812a026404b8d451bc60b646f24b7b879220545b9c251168d20ce04a809908260bba1cccb7307322dec4198b8b1061181630286aa97171fa41b383d9170706e444b4b7390660e645b94b7f8c6a0bca5b9c3ed106117562ea86aa91271f5c43dc6b90d91214615d862a90330d9c12647e18372224a3edc5cd0bc90e660728b7b1066039c21283990fc21f6c20080e50052208450d819307da025440c822110f6369c0e78d749033025c6fe822110f51f6e41988210d720d9c0bd8b8b10a10e66072802916f620cc073809707320fdc3ed87d7103206e41f1849d1be91f6e1f6817b171e1ae41b387da873303940148193044200a42128a1b16f620cc0bd8095012e12741cc8b7f17062dca5bfc02902f6286c24e83990fc70d9c0dc8fd287331f5c3f187df0afa0e641ef8b7e87330d9c35c8398971f0d9c0dc83d8971b14fc26d47db8fb62e2e1f083988b3b168c2ce4b89807201d44c9872490f721ec2be888a90ff21fc2be889a970f1ac436c4b83903e15f44124b7f8132025c6fd8e4b07aa39c25bdc095012e10940f04833884a20cc3ec8b79812a025c0f048358afa3b12419c0e50052064c4198b791096025404b8221084a20ec5b9857d143620d2419c84b16f6201440b835f005203940c9817b0d720f3c419839896f700a407283cd032520ce41983e5102d2de6419881701ca039c1fb8095012e10941f28df51ac6073c6ce4b739b4637ec0e78d6c96d7016405e4b67831a2d8e2a58574849b0aec1eb424b849609343554b5980ce08cc37844ef89de108c2ff847496af024c276871a96ab08cc12b4b5187962d360b0838e969707ec0e24b43822a2cfe0fa80f69677045459bc1f701ed2cd673d84871d112cce0288088965f01b42bb49bd8a9626f2596c5cd0bcd2c961968404964334dc0cd8d1e963b065c0ce8dcc9633045c0848d34962b1394240896f08e52b9e0fa8ae6962300e425d80a4961b165c250494f85b2253a584c3011c452c1602d8174929f028c421894e96031a74354857495fb069c2ba475d8eba1c5a57dc99301451df6024877c95ef026418c80f695e71224577c5570b212bae244855700ea2fb40a64ae781c20ffa56ec0651ed52b4602f8034956b08d416d894e9567176c36186aa852f0bec1998297129d2a9e0fd831907ed2a362e585e494f305741c54a7784c60e2252fc16507960e2a0bcc129038905ce0bc801d02e5295e32186e29483043429e446b8a1e16f216fc25505bd1186230802108d528fe02c84cb084e118a51ac35f06f528c635385f4945f1b142bc4a2d8d8a0ed2515c57d0d8d288e135838e94431bb42e34a1d8dd21b6250dc54b0ac9285622c85f494271b140c683b48c5b190c3164a018866158a4f7c6c5031a15ca24fc6ad093d27b637586d893cf17642eb803493c3057c2b241d5829207524efc6af0db127561b083dc93a7090416649cd812602444e149c9869210624e1c5cd0c5d26f60b5856486d30c641b449b980ce1dec7f88f5720020034139498d812613bc38d498b812a41d24c3c0590175228e81888a31e6d1e9608b87a493033d343ba497b88de25be2528076858b07dc08b82c48e5301943948f05030d25b602680ba858704bc161495783f204bc0e249558c7613724a9c0e301c219624a8c1a3032505fe0f5839502fd250609481f1124b07640e249238e0e01da48ec1f3081e08b2488c03d00ed243e2ef86aa91b7104c7d381df00aa0bac174812b0d5e215a448c31306b5223e786846c911b02441828a3490af105c36c48558a96158a3d4c1df0f51134e17584d2908f08cc8168f3304ed21061b68388907301b40ff80f6906f00e424384bf104f01d43fec99301491fbe10081928f53067c112467b86923ea215ec06d057919d633d86750db11e9e07d803900e51e962e0822a8f470f540f381bc85cb0c4c10182e48f27080c3c9412b82e205e409583888f3f152c793479d883a11b2253c1ff00da129a3cdc75908cd1e6628087768f2b0ebc1d386aa8f270c8477b478d897e02923c5c1811e061bda205c7870212102a3c3c6770ce61b62176c2ed0db11e1601984648f031c6c841477f805e09c23bec55702991dde190865a8ee71d3439547719dfa09c23b7c0771e661b723b5c6fb00ed134e26980bc8ed3049c0c9476783ca) (ReplayFast.packedGroup 6 0x1f325eac2fd17b6040437680ed01d62f540cd848b108e0e441ca83ff17992f6e0368dd91bb6122c2df8dd697b30e441ff4bd58b863ad25e6ce990b7e3a725e4c831113211dc0358b2f07f62f145e38bc91a2a344c2428d0b0b8601ac5878ba897932f1c0358b2f07f611dc5e48b1b1a3211e468785c317512f265e3806b165e0fec23b847f08f634342e1806b162e2ea60d68ba90db220b42f68bba9753009c00c8ba8978f01ac67c8cfd08fe33ea5e2c8311787170459747638df21d8a5dfc6350db10fee03683fa977721c43114bb7804e006435786ad08cd2ece3c386d9099e14ea5d7d0790b492ea623384630c6e2ea25d6c68306f9224e0378e3f112638f25bace190916385a44cc89900d633445ba8dab091636b25bac8991b5e17044184899913211f423b8bad175e2dd403584f510552ebe24184811b612eb623b889908fa120c2408db3143636c45ba806b09ea16fc5da8da891332eb40358cd7176611dc44c8bae976701ac5d9489980d601bc666806d07d233642ff88990d8218443528574976b253c36c4bb38b822ebe66a847f19a52eb62d9883097571a9434c85749753008c00c8b8702e92e9618490c097470aac733487d84e60e4443e48718d8221c25cfc9ed04592dd601380190d5e1ab42338b74973b0f2c36c4761804e00643b04b9b8c3a11925cbc6b50dc12e4631d80b709bd128621184a0971709542f4482d804e006431985ed08c9208e416882292f70054003897a96cb1bf4384482d8a1e20b2518c7071f0211b24c0c9810149253e01380190bda119a44dc6390db109d6816870704ea1c6a449c06f00d611fc2458cee911701ac68e85ff1a2921fe817833690fb03ac0368ddd1d5e0e542ff8ea10ea23ae2438c06d16c520c64188b2e906b1aec32286e0906303bc07585b08e7f1cfc13e43cb81de03741e5482b81ba03bc3c3853e8fa70f9478c47ad8fa61eb2412c63904da2086518838887d303bc06e83e8903f1c343bc848108da002403a47318e6209ca127c6a50d52093a40ec41d08f611b240dc233102f0c2c139480f8ac605d206bc46f01ae09ca3b5c5110ed61e22406c04d020e0222404c021004e00b401988039d86159a3fcc31d21511d0e07180e10cb91c6626581bd884e12ba002c3d505b21c640de800500221fe238cc7430e823e0c38c872f000e028a0e1c59703851fe617d894e885f154421786aa8fef0c0c13e45338b8e2cbc29947dd816e18ec26d47ad8f5a1f040a487b48fa71fdc3e981470fb91fde0a1814110111fd62a587f38d8a1aaa3f8c43b0fdb17342f147eb87823c7a3f2c4390bc51f862f2867f0d911f7e0fa8af68b37166c3428628869b0d3419086548faf172c2f147d18d8a15ba3e3c37102b60e322cdc5a30b351f0e32085d10c511eee31d80b705e5072e00e81ca8f7333b4715847d1c591ede70f8e2f0c4a38da3d7c7af01151ece04a80990c7209b417a47af812a02641a4826305dd027e131838e8117022c425887b102d022e0458801013e22c4365c36707da09321f7c2dd1ab10fae285866287d319b429f43cb8ce614fa04fc83101170d641e5808b013e21ec3eb88210372026404b880d1bd9074e21e85e2813f027c109821b10fa1f1c2c28ec51049027e10d8095012e078409d816b0392203a045c08b013e074c1f482130116224a1f4c3e90d961eba1f4c095012e078409d816b0d9607243db41d3813e074c2d98213106a1f0a0e9c09f106a1f7a04fc7d7013e207c0e982130f71074e04a809703c204ec5ca8820813f025404b81e102d61f92045c3cb0132025c1f7808b103e20840dc854b013e20346f8409f8b0e206c793881d0142074a045c39906b20f2c35c85b3013602540458099012e1b2c36385870f660d9c15d824d1bda371c6ac8e4907d60fa404f8f6d09c613b42dd47b3839a025404b887f10d2152c3f08f27105635321f7c57d0d990f2e3f683ef0fea1ecc1e587d08f671ae410d8a2b0ff10fbe3f6835907320fbc3fb809b012a025c3d987bb0fa206e46a68df71b6e152c2b18dfb0b1a066c3f88ce51e4e123c3f984bb1bf11eee10d86cb0ff10fbe04a809707961f440af81e087971f8c3fb435986b20fbc3dd88030fda0f243f583cf0f660d9c1e587f5100b051c1be43cb86ce025404b8805043607843fc813b079520164028a1a90df18cc5c843cb8d960df43d983cb0fd5200e1a4809501320bbc12883c90d921ae45a388028f771eec1ac483b812a02641a78b7e90670d7c405481186be0df2402c02900361f661e783c902dd0fbe1ac83ef0f771eec40b47c58d8215d23ddc3cf07921eec402835f0f8a1f64405c14106f91f163dd821b0d9620ea1f7c35911360e641e487c507de1f96401883303910fbe1e48413081a1f9404a809907de202c14c881105ba34fc1ca8d50902337141ca8e1c9017025404c8e4705ba356a1f7c3cf0792104c20687e501320fbc14c8b9687df0fbc5a386cb0f6d0fbe16a801b005609c4356828b043610341f7888b10dd1f9604a82bb10160f545ce87e490170aec5cd87e5968e20423e2c3c9079e0b5444d8399012a00a400d802b012e05bc209840d0fca202c15d880d0f8a2e945cd87d517161abc14583ef174620ae05088708f8b00a400d816f012a06e41ea87c51a5a0b646cd480d857620aa405c40d082600a400d816f05aa)) (q (ReplayFast.packedGroup 6 0x139420e881d0eea3fc437e8789087e15fc288407180a6124404440618d6e1b22013c5ff102d009607780dd00de01b4035847700e2009401380610a0e0eec241803b08fa12046e18dd51bba2ff41558d431b9a03ec205853907d212dc6f085ff054a36f4385883f1035102e0368061004a0eec241847700d6141c2408ddd08fa37545b38ba117aa3b746ef43bb80da01ac23b8ce308fe11ec6708cdd16ce20c4597806d00d62bb42838edc872f1b04311429d83b602ea0bfc13b143503b61c88aa680c30094030848109062f140388027174601bc7218197023a040421082fd0e0e3e8c7c782a502fe386c75088470466103443e40eb8a8a1562030c831004a018423d847f00d62f14686807108ee01ac2fd8b17027601b42bb8a1b0b862ed2030c47700d600940308d1908f2343c1cb883080c301ac58d85fd08ee03bc06e8bc30a7e01843758b9c80c311dc07780dd00e201845e18539096e14fc037806b19e2047401380eb045607341dd8ccb008203b439987391e9a3d5c05280fd19e619c468e888b053a206c67540ed80d601bc67880ed01d605fc0c18bd91a0d0eee0358b1b0bfa11dc205406180d62c6c2fe8027004a01c423b80eb01ba06540308d0f08f234641dd8bc304590eee09d8415173a15a433b406180d601c40ca8b1b00de33c42fe8027027611dc07580dd00c23464231822d082a103468383950db211dc037806d129e20b42b288230d361aa41dd446388ee0e5e038813b072e286c4a7439780d62c6c2fe87550db101860358b1b0bfa2f0c5b380ef01d603745cf853e804f2f1c03580611606009a030cbc700c211dc5db8396879709c4158439780d6009e15b8477004d08be08e8180814f07b40c04061804a11f42418e7a804b08bc0128c5500d617e423b8bbb004f2f0c4154025845e01c423b80ef01ba01b4013801905560f2c0128b1d1cc6122c7308b9b00d617e45fe8d6101f600ec25b80610e1201ca030c0fb00da372c0378e270076008c7a680a5054a07340e78e0b1be61dcc4238b4b072a3972012c47707962edc038822f007601ac2fc8027003204046008197023a00945fe889305fa108438387090e1e3e3c79586f91f720a945ba8233108e09cc1cb85f700c2135405384670bc2096436c84150c3a213c3638bcc814f018406e80190aaa11640a681cd01720b5419b865f0c45018606e8027003202ec23181cd17e100966008197020200ec23b80611126108438387091f463d3437c82a516ea00946bd848b1af9009611980270032009416e84b704b21784232406181de037401380191736131425b819702022edc01d806b0bf201cc38387091f463d34152875d05fa009403087870cdd009601280a70e160b5416c8bf705963822030c0611afe35e40f68b569803040401d806b0bf211dc0368dd9091606746eb80730e121c3c7a68fb917fa350460084b7014e0b741528dba980301b40378dc105fa03bc06e8027003214ec232865f0be20cdc16e8dba97fb2edc205c0ef08151c8616e823305fa1cdc5fe84030e2e1c844be8b5504ee0de41c883d097fb0b740514bf780da36ec708811d02fd0f2e11783cb17ed2266196840887972f0c1e546778442086c1e487ac8797226423b80ef01ba0f2c29f867700d617e436c4bf797ee122c2448ea497ef3a9c2438eae97e707ac5d24bf18aaa05323b9c02305fa0c245a58e5c845f01ac0388cf9045e34523aac5c3165d08be23b822f0aaa01ac2ab8d0b129e01ac58785f90db22f540358d170b8620c2117c06b00da337c0cc80eb00461dcc664822f19ce076c0e2422f80d601b466f81990ee6332458785f901ba00643aa80bb017218ec03685770db210542e1822e8eab01ac0368cdf033204740f281810e663cac7c48773199203bc0e6814d037e01240238d0b19d21c6468885971a2e03743aa806b161e17e407780eb0db2170c2d8477380d601b466f811d17e2339c0f2877317d92fc607580231e592fb602081cf02991cee35285668e170b7405345ab8b561c2c39d4be9a0be1c2c2d54be5846609da300c6450c012f8e354869d0af12f6e5ed8cf9091239d25edc48308f633da038c07117ab16845974bc7978e2eee5dd8483179312047444bbb9d022ece2458e7e9133327c2448c8280e32f2444c807110612ea611c87348b7f09541c0407188ee11f42418bb30b7e01c45d44bb3976e323a038c48308fa01c423b86d916ce17047564ba9890611f4240807108ee32dc75586d9105a17b45dd894e913322644188bc90b7e01c423b806d004e00645d98ba90912122c7528e7f1bae326c152819b1c2e06b436c82ab0bda3984232863b09aa1ec416e8d7a975301c423b8e811d5e327c2438ba91d4d191e1818646976720c45e485c117652e6e5cd853a96cf03bc06e84cf105a14ea440c6c516cd213e42785811799213e427832d11012f36459832d10b51d76080806f1c06355401e82dd0eba1c925d9c5bf00e211dc07780dd1d6a328c244848b1d522ecc75845bf979a2f6c5ea8be30b7e0aac7324be3855639842458e6297b712042418bdb0b7e2e8c7444bdb9d1a0aac7344bcd979a120424185c30b8a3ada5e6c06f17aa2f3472085bf11252f567408e83091616fc73f4bcd97aa0bf45ed8101179a0a9470c4bcd8336122c5e681eb21812f3637680ed01d62f341ff8f21078e) (q (ReplayFast.packedGroup 6 0x30626f0c1570069377e4b0857d12bd37761b78371006937661b98dd89bb7258c4ba857b12d537661ba80349baf13e429c4a6b9bae238c2c58a6a9baf16142be88e49bab1b8437386bb14860f8c5304d4f83ee339a678ca1707da275a5abcb5719e2353c54e4dcd948e19245214dcb82d60e3a6e4cec3006a05642b24dc78dce3cc455b85a3159137163628f249b8706341d84dc182ba0e3a526c7d114171b1435483b293f327e44f549a19342293c52a857b14b526864d085810afa29324e5ca0b07da272a6dec3e507c627126ddc191145d36e61f183d69b6f038c079822c9b6b0f8c5e64db38a1210dc2bd8eaa9b630a841c44daf89b6228c2548efa9b5b232c2c68996918336b42c08585118136b64af858d1185364e0148d929b57131c36c4da98aea1fbc2b74d9b8566366a3aac2dd0ea9369e21285749b3b076450d4d9b892e18ba6cccd63071135fe21e8d7e9b27006c0ba8b789b17261412a89b49b1317042bb4d87851e0eda6c1c3550cf936061f28b249aff10ec5344d7d8a5a146c07b4d7b8ba218aa65ac565196a27fa626cd4b189935e636086ab0bbb176c2ee4d758892159a6adc54b1ab532a63758ca89ab7356c2b34d6384ba09a401a4d618c66137a38ac55115651c4e38a87128cff1b1c33f85e48eff016c3bf4b758afe051c5ba4d5f828e0e026adc4330bcd356632185289aaf2eb43724d5584aa0dee1bd86870bc914a62e6862a8a3314642944d51828e20426a7c58914dd353608b822d01e614f26a5c4fd2061351e2a886aa9a8b13dc81840eb81d62a426a1cf2b0ee933de67b8d4180b2078269fc64119a10cb619686430cc934f628685ba9a3b13f42574d178a1a337a378c6f10eda1102688c14711cd33de0f08109017933ce22585f496af2d5c6784bc78afa16042c288e4816718dc0598bc688bb18dc01080b308ba31aa5abc57f0b0629ca4fcc9f90af62772529c4250ae126866798a52933326644cd89ad0af626924ccc99916ae161c4cb4999933216044d04cf38b0e292a4f1c9e30b02276a678c90311ce15ec47c4b8d812a026c06d80e9171933be01287bc99d71744320862a99d3036c072822c989b40c4626857899cf0784084822c98d731ac26e4ce5861e0b32671c643172d324e24d8c9299c30fa47454cdf8c86198a66ec6450cc533667638a9c99af3b1c55e4cd58c8618a433f86e28983143405084c099a719143324cd1865a1992666c4270965332e02a80b8999309546584cc593e2330e64a8970997f20444fc4cbd88b22152500c5cd0a962802658c37f1962179a65dc427197301742324cb582762042500ca010bc532c6219813b0acd32be02f805b0acd299e21e843b14cd03ae21b857b01d5149e2938b90995b042405c4ca986aa1062652c6c3076d328e0788224916f051c45b4c9d84aa2eea64cc2550fb5325612a8a348bab1b042ea4c938ba219243144c918142075a646c057017532262e681d2990b043405d4c8189ee13fc33e4c7f89ee12ba63cc14916cf2d9c2ae4c7584ce0bc24a7c94f0aed31c627b853e98d73cdc27b84de98cf03cc1ff4c6384a217a262fc4590ac5315e012886a909b00944264c5182760742626c0f30325312e017803105a603d479b4c4983f60ff2622c13b039131060d989d4987f00c401081748a5314a407b4c3b8aa200d21edc14707b530de37485c6986b0d2c17b4c2f8d7a0f943714c2d8d821842615cec7148d30a60a481c8984f1b042b746998d4a1a642b74c23822e14fa605c6a91815307e5d686c8958f190c3248ac69833154c3554c1587be3c82608cacd0b462aea607c1491021302e34e856e980f168c78c4781820a1e0259acb3519f916762a2859c980b1bac1a782a508311d7628e84ff0eb93006078822c97fb0f8c51e4bf786920bda5f8c1490ab52fb622e826f0be92f66343837c97ab25240a48aac979b19147984bc788ba137a5e1c25107012efe0a4837c977705241c04bb784ce17d25dac57b0afa29d25d1c57b0afa29f25cfcec71365217e012885e973b188432b4b9b83e208aa5bac55b16cf1a241be4b578af615f44cd476b82061daa002c2ff000922360f3888c8c031aec300481f8206207a5aac4390fad2c560818b148e5307b439441c18202070248ec11512392d2e08f8bec8e17010c385459b8c86166a0e1c1e903851fd635787f4968700f45aa478d81fe1e3258ec313168520de07f883685c3043c170472f860a1cba393c0390e4d194e0fe86528ff307f40e2475183fe1fe2101c2030ea11e960fb87a494470f2451144d3821a134a392c0fb0e4919de0fe86768fd705743f54a8f80ae09c24bdc01f00420b3407a84ae92db17fc39849518a020c6c07b462d81260244316494f8fa21092449c1010e61222e35483b690fb1074238465789fe0c6c32b473192f61cc2427c501040616c23fbc2390fed211e21e8b2c907f0524464858111a120ae45c88b70b0222fa411caa9087a2a3a3aac0390ea9206e119830904ed205e083896c8f53013c09381a102e105e60fe81788bbb177401a47738d6a1b1a3aec6eb0cf91d5607d8afb00e519de09b8f2c8ce3092c169465583e604243d4465389fa16c2283c12f1731118e3748bbe88430084213842f06da203a205c1270736254211fc23f050d0fa632980f50ca90eee02c80b881df121425f804501fe) (ReplayFast.packedGroup 6 0x42414782a1162e08ac57c8aff09ca076c17e873d020a11b45788b231fe2213c80081e7160d2636349868d0aea069c043898d1605260607f8e75097626024c6c55706ae171c04384770106065403c87070e123e047a6898d092a320c08b84f90f4a14f473a81cd096e321c5208b4501f602924c6c19508ee01e438386930d1a15d41ab813b1f0a3e442468faf01ea138427e850107fe3d1c007cf81131a39d42368cab196631cc5de800f02060c340f38e8c931b018c64d8c97194e31bc5dc8103061a079c4c64faf8d261a342ba81a718aa021c2e3819508ee01e43838f81091a186c38887050e123d34349868d0aea069c09d8f9106ae3e1435686af1f4a038407c8109022a08447d78fb108d212dc7348fb5169e2f040e780a49f6b155c58a84e50a2215f43eb8fb38d5a1ac44d78149127d3ec673a841b084e11b42728caa9f5f007c02f8fad850e0ac27d2c7071f0211dc73a813b04563e940de8c589f4b11dc70e84cb1c83194c0f04e1d9f0239d462c4dd583d608ba6c1c1031c811f4e38686518dfe16522e3c5c70dfe021c1ab85c1032a1a343498575034e315462e881f1605171e2d98477032a1656763859486af1a34349856e868b12ec3b540838fa608843e980830d1a1a4c7be83570b8e083407b83450add171e36985ad0a46171a1a2c5a1068a18fc3288b971ba90d1636983450dae19f42e087d2934326846418c5309060abc58549a188f6122462a82af161d1f4e34686930c4215d43468693031a26842b786d30dae168428084f91b061abc3e989da93431a4c346856f031616c249ec93d02922a723e9c6af0fa626821abc68d0d2615d40c68398843f3df434686931d39020e10f8621043a0d5c041813b0da61abc36b8e1d13b6045c33e863f1f493eae35886af13321ab46ed8255176b2a8c5da8ac29f4b1abc61789a09c3b0f1c70e4f9f8d6223442c1899a9f3b0f0c1d941238d1a1a4c0fb81228a6716b42994f999532162c47a4f9791a209544824f958d5e1ac44d288f9028224e247fc57d0b0a23fa7c9c939028e246a3eac13b0d5e1ac45bc87d4920315f42c289009f230f1c7104f858d1a1a4c0c581f70ae524de2be893693531ab4358857d029226a27bec68d0d2601b42ba4f7b89b611a27bcc14712193dce484814713613dc60248e648d7b1af41f686e29edf0f246544f6d864a17923c2c01f0f093dae080902c9ed3043c1134a2d945a00d2711c5011c450d8e1b1837c8ec7040417d8235007a0b5c199876304ad3d967a7902c820f013408349ef9be2109c06445cf8a9627ba21aca1b00ba158a1ebc3ed06ce0f5a12cc2dd002a00243a78f4d0df21c2c12c85cf086a178a713c3bf1081284604c831b1c4d274650883ed13a125b6279896c9ec703ec03b4f6186360b4a7aec02f02dd3d6601c80a29ea704840df4f5185b20bec1994f4fa05e0cca7a4c7230b213d0e01c8074852f08d416b829686ef00cc01883770eb11c7604882fb05ae3d12381c7030e393d0608781f304593b461008ed0957f013c0ba4a9f957e2a7c2be8ad49e7f003c39ac0150e693cf62138d1c9e4b1b541784f19901a0ac277bc63505e13bce0b2838e90ff040443f80769ddb086c1e8429f80be0a7c1384ee380be09c276ccddd006a054c1c548c582d63c7a461ced9118a15f44614ee192d625d42bf88c69db3162c2c289669d9f3b0c2b14ec584d63ac275ec5530ae93ade763893c9d6b0ef478f4eb1877a2102723c10509ce3d122f2c5cd1c8e1792756cefb0add3aa602f8bae94831324520489385fa224a74ec2c50add1bde20f804b0ded07760ee81c49d1b018c82c4e8b83da08ba741c4f1103939fe272881c9ceb13ac211846c904f122425e88269cd304bc3fc4aeb80762baa208c4110db1399e0f681869ccb107423d8557087d398e05d8021095d398608080769cbb0b540514e5189e608cc39e4b5999da17fc67c4923807a2d644914e478a52094415982f09c8b02ec17b42b584660ad440d481f89ca207a721c0b712a92fb631d8bec942b18dc50a470b81fa1c2a210c42d08411c8607d872084eb019c13a483f828620fa39ec5ff0e7a009a720c487007e01d271fc04f011138f61b8838a9c4f045c3ff45458a8a050c2ad4e23862a2cea710c0871c3b06340d84dd39b4633f40cb8dd29c3703c407986588e9739647068d6d0e9638ca70cc0950136137270bc18f0ae938460c783b6945b376460c49f98d5228b209cc69b0d3a04e2083c1070179001607e80048c1f183c35548d387c6234a4edc9db13f1057e5bc815f19d130060708c009c1707c47964e0980ba05d2703c5510861351e3628d4686830bd417b834105a52a0615d89d4896b162c54040cb8b4e032c25a4e0585ae1012404c44d10110f6634183d89bfb07d46f1822c87df39141f78e04975f026c6fe494d87ca0f8c4a645158b4e03245d785148b4b057411640cb9ea2032c16c85a48f1b01143c64e0384820b426ffc5b10fa107e60fc812f032537f621380349bf70d3c17b4df586320b4a6f9c9b312952ebe7a88bae9be33cdc06449e3885a12ba4edc9e30b0e276a6f7c3210cb937b61f184069bd70db41dc47f386da1fca6decc812061276e4ec89db0afa2772678cdbd19e126de1f189b69bcf00ec03a4de594aa0f8c5144de381c2037c1fe49b3931e0aec4d94c198d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf62ff841d09e611d2304c6df1a711816304860494d729ac68784811d5529ae23c847d1a3123c65ab8a6b178e16342c388f095db0e2478f8a9780b605c2507c6e30d6a371a4e8c5850b162a5a283c6350696141a4e7cbfd14b926fe4df89cf07da283a4dfc3e507c626fa4e0c9d107ca0f8c4e04a9994aa24ac0a489949187230c770418b831606c2411c82315a9276607d8b88926b01540bb473d80b21ab435784270e792466081848b0a2e412403a48dd80022ba2289c8dd0a252356009846c917b22f449a81471231234e46988d4936f04d40e24113822638fa4d5c55708f6238a4d4c3e5136d221e0ae8b788f23006c0158271110e1e42465c6371195211615d809b012a026404b80a11aba352424d81b91089232e22c8e18910f006c015888686b3039c072840106b1221e1a582709107025404c86d505e920fe16d82d91b211e4604a809916fd0d661ac879090730aec1f747d5884613ac23a4791812a0264045834913921b54179435987860d6239dc2631b81180622c873b1429176617a810b821602ea2c7c5d904c22852283c26305e104fe1b2813f06f9114e481850d11d90e664c98724856b1abc35889b51ef22ab213cc10f1665072e3088622830707344c0412382060404621407f823a060a007cf810f1d000600780010aae01fc0a38ec70245051603c813d894a39d2091c6ad010b24143f6890a80ff1ab4358807f1f3e26bc30d87d7136101fe35885810b0a01fc464400f8d5e1ac400780839d8e2692007c6af0106003c09e81ca801f020c00086af028a020c2d986af04f23df400087d50d1a1b4c3498199033a16242c58a6f155a003c5c98b0309220a6c04282a71e8231542b78c5317f22f5c20c841d1ca21e4c634400f8d5a1abc5518279010616cc00780010dae0abc1528af50246095477082f7015602dc1168a85081a143458385bb0dbe198a13cc0830b66000435686af064a072c2c4858b14de2a8c30d8aa9043e3b841a4840914a9087e12a8a8c8397000404186af028b087c47c413d8b12162c3108a6e8107020c3578001153a23c42c68a6b0c36018454c40838002020c09e86af039504f6007800102761abc0cc819d027a051476382b5101a2c0c576827907860e7c6f28b06856b1ac410d81e1056a0e441cc42b583c2114c1578aed15ca0a6415282ab0a0e023457c8af515fe2c1c03382b504b2206a229cb9316062cf415682a7053630cc5eb874717f10e661e881f9172509e63588eed1605020e00086af0106072e76388f881071abc310861b028a04f423b86ad1d8e221c5518aad0b1e2aa4441879101061bcc3eb85cb083a1802041c6ad0d5e2d94551400f8002020c00782788107000435786b103960e6404188ca843f161c471861b043d0e6600081cb029209e67638f94843f018447a41cb8d5e22fc415861b00c222f2041c83f00ff1ac4468861b00c2233a007c6b10b0a051c0a1891a800304ec00083cf00fe021c10981b1043a020c00781cb0da61b5c30d8295051e192c20c82f1063a20e413c82868397020c0078001079e04ec03f808703621b4c1d582950831020e00083cf027601fc04381b11c420e62007c07f00020f3c04382130c360884041868d0da61ac4349800f0686106415883df04a215bc2d081cb0aae087c2be8eb71352052454689aa843f17a47d941cb8d5e3c845568bcd1551003e00083cf001e1b4c20c807f010e04ec00083cf036207cc7c88400801f00041e7807f010e08741098349081e087c09d81b11efa07cc07b827908ee065424a800f08a611140c48efe801f3df40f980f709c21ab434686af0d26072c2b78e2309fa0714581803b00f2003c38342798d5a1a3435786d70d26007c01980b90ade087c27e8f7b092901fe00083cf01061ab4346869318aa188c2fb807f04f22c0c58a8c5d0cde15ba03fc68d0d2606942ba400195fa000403f89d90d5e1ab42338427055e106c0418623054e0a6c15685f717ae2fe46198c5518b208cc17e84eb04e63fe423a49d995fa0abc4ec8c5308f631524eccafd13b20abc62949d995fa000434a86af0aae29bc157829b1b8a21ec4ec4bb98912122c6454afd95fa2ee2639c23318df0bf41394afd8d1a1a4c57e4bb99772020c0008279032a31bc35686af18a6188c23085f718aa120c58a807918ba1c1c2628e1c98df2ee400086af0aae12246394bb980022ef45dc8b0315ea020c35686230bee0a641558af915fe0bf411982730eae3c346374c739d8e29ba637cb0b161e268443e4bb9977a2bd404180010d5a188c2fb86af08c212dc581829905562be457f82fd046609cc3a787571e9a3c343858ae500b22ee45874bbd854a2c0a5dcc6ad0d5e2ee423d847f16162c5c268846097731ab4357887d08e22c2c20d846684f31ab4357800700760104024804716162b9457a862308c228fc14782a10bee13445878b1315f22bfc58b84eb05fa11fc13c847296cb094c5464b4b9f021db2578ce6516ca01e2520c4e5131b3b9473a473d899611a22e3c4d1130d000e2ab8ec70b25000604384770106065409d868d0d26171c7c283570aea069c0008c55160600ec03c87070e123e047958e7518b2000c59e8b4b17623904734400389fa04245208fa5092900061ab80871f0a171c23b8557131a00040018009000e00ec0208047161e2c2c5728af5091a) (ReplayFast.packedGroup 6 0xb1c0be807a830f34c409b8d251a3200a401181391a760a5c69c8e231a522c5466388930bee04cc68f829100ca002c1ea860f1e221b6c28080f71cea0864699413980160a5c69c8023027234840c38d29035e34d469881371a4a0f541488b15068d061e69881371a4a0a5c69c800b004600a458a82c5198e325c69a400b826e349469881331a3e0a440c383111a7617fc0058d2d06260c646948d271a1e191c69a87571e1a13bc57e8d33095a34ba0c3c0f5026e349414b8d391a6204cc68f811b018e39947728d351a520b9418a830f030e34ec69387390bfe3bb2188c1371a4a04cc68f829102360c8418d8d2d1a4e07ac1ca8498826f2c546638137062234a477281331a3e0c7469681eb062e349c04882910c0904de14b8d390272348409b81350266347c148811b005e2ca459383d5094e34ec306860f050e0e4419781eb183234b2253c4a70536331c3038d30894f0a5c69c802300520b1469a43d5804600a436d80f91cca03dc27c8d34852f321c3048d291a621ca469d85ff052e04cc68f86db094e18941ea42978266347c08d830f0626349c6968395052e399a253cd310e5234ec2ff81331a3e07b414884a68e53182469481331a3e07b4148811b0db60c5439a860f065e18961c883951a5a103c1fb460f8062183a304ceab1dca04cc68f81ed1a620a4401884a70bfe34ec304860f81263c3c69946098266347c14881ed0c0b046c5908adc894f26e479f8474827304cc0d981391d790f5669881331a3e046c01180290db603e473280f71a6a13e427b8d390e5234ca181c60b1a750b960998d1f004600a436d82e5023234b486883951a49001e0038076858f3984003c00704ed0a5e7b387f683130e5413b41339a6204cc0c48d3b063e3494163831b1a4e0c5469483211a5a1b746958391025e34841ea8ee5054a348c17782d7129a0a5a163c133031234ec18f8d2500ce04bc69083151a523b9418180f5011e0a44018897d1e8e40020c4c2c70e9e04cc0c48d29062234941878d2704722d5a163c12f1a4204cc0c48d29062634b41878d2707aa0c44692823901ea0a440188907058e18947a04189894e349458a8cc700c604bc6908133063a34b418b8d2707aa3b94070811b0db6183c4468189039a181420182248c0b3b9414b8e1c894f183c7728eab0606019c0978d21011e0a448008d3116fe329a181c13301c204bc6908291004600a406381e903ce34e46968793162a0c7469d8cc71a4a34c45bf896c826734c40998d3b0052008c36d84a701ee0c0c692829101f22c5458c83479a3225b46634133894e0d1c696813302622ca459386051bdd129e69884a71a6a0c0c692873f1e66349c2708067025e348404782910c1234ec28084ff1a7234cc0f48d9097533fc473a4609847213840978d210522009c2ff875717523c340f486091a72108c27e8d32894f1cfc7998d2709c2038c1a38d2d060634940978d21052200a425384f91a6234ec69c85ff03d22ea239fcb15198e040413e460989c234642374347825e348408d802f0c120d1c3a0873f0a0213fc6458d388e7f182439a812f1a420c0c692802f196617dc698873f03ce0a440188ba91e8f13ac7a0cf371a6532ce32e8608991734cc0e183d50e7d0d1e3048735025e34840f383031a4a019c0478291068e38fc304812f1a42079c0478291060634940338735068e00a401186db09c22c6407b4735804600a436d80f91cca03dc27d8d348c13008c01486db1a761cd407c8e6501ee34d427c86088e7f0b4c69347359a7604bc69081e706063494033808f0522183c8008ff11a6217fc39a84748c1f13cc698430387420c0a303c29519150c0e0998131005e0a1c5938b290d82181c355429185f2183c69d802f06060a44305828685230c0c1488d2905fe32ca307c30306021cfa306c60d0c1d0c0e69283031a4e0be4799c02f05a53c3e27f8f368fff0c543ff4eed9eae1fda732c1031d55206e23c879c8db73aac36d81f51a591b6e36d81f31a3d1b6e7328bfd1a4a0e5436d87391eae2ff4692839503c62e9440d81011a460a846944ee582023aaa36dc1f303e2347c36d8d20996732cc6964ee190fa34ba755cb15198d39960f98b2085230a44695473f852a34a213ecd2900230aac695400b83d601941ca800b20020cbc4be801104f9002e005800d0e7d343e330810505f20c7418c8d251a4e0a8c69186471e1e343a3c0c6610f01390679980769c7f13946984e218326347a3afc2fb05ae1d7c7b24c19863a2ca4593802f026a38843558c190d820a1a710c02f063a183465982869c3b34ac1458d229bcb3ccc13d4dc784ee3ccc03d4ad18eb22b42161c23305fa041428084ff1a720b0c6994d91a0023fc468c8e748587024c27280691a3239d43bd8ff11eae400413b81ed03d20e4468f82c31a41357668c8d29020a00f403b87071f02322c69d84ff1cea34ca6a4c10300ed346623f8d369a1f0b5c19b43a1874234aa659c39d1a552ea60488ba88547325c1514ca78bfe13cc7f8897d08de00540134c97820a0c2c240896c8547331c1518d2a8433325c69681e703d6348468f8e690432194a64bc4fd1bdd2d965b28d2a991734a41808105090225b4643cd2517fb0a646954bc79a5606a60d48b89998e2dfe2418d3696cb12740978d2103ce3d2c6964b57804e34c258ac2af1a55)) (q (ReplayFast.packedGroup 6 0xc6e18d89d28d371a6c4454185830a29ac241847f08f634320c2c185113612242428d1291373a942458d0a830b061475348938c6a277a2acc5590d0a178a447c63f172d1ffe22b85668fef18ec4ef47ab8a0219623bdc54b0add1d7e356889a8e9f13ec008473f9436152c52947378d5e28720c2c1851d5d1cd631c834918e906a637581a88e630d8440547299c9a35bc16c8e5a8e370b04570864915c50b06321864515bd0966119806705ba010c046874f04b23d3437c86f3058204fc12b47038772064a380c6ed170d045608a822c8dbb15d40938da88ccf3fc43ce428785620c74143440b87c2101a0e9c5cb03a508062a58a1b0ac6017423280310856109c2b785750402068c5cc8193081603243fa46258c4a16cc2be8ddb0c36199c4bf46db8a0a1254340c4330fad199e32286630b6a20d2312c62512be25ac30d89690c8a33742da8b968c4b16cc23b85871bb5183e022843f0e060292306c43b0abd18263248d7a8c0f0b0c2ef8681003e05ba163c4fd058d181600f802f02e113be0708ca2894f0e1c58244a5917a12940a18149119d129647a81411345127608480be893301643cd43f783fe0c741fb4473823e2baa1e0c47d078111c62768b0c87ab08642728a30878325bc73a422b81b6039411543a384fe37121d0c2bb19d50e760968c3a86ff0154642434782120cd602a80ba848f1a3434b8246865f1434331432b8c66287218fc63504ca30d2189cddd07190c46758805b1d690c161b683c114250c0e1b683c11b890b9631d82f685bf0db475883bd06561062163c4271e6d0b0e018802102dd0a2e14589330282267a145c143028e245a13bc8ff1f3109d604d84fd166d09ce36a8418847327e451741eb9ba607ac6c2819d19b507ae0cd8199199d077647488eb0afa23b20d7c3010e6d06a61a78418830b29ac2438d1482fb0d8412a8a8105760b7c0e7837e82533fd41fe40ed889e15a2066c6390be902463758b8680cb1c7c0a640378866125c72140158866318a008c321167d00362658ccc801704a40ee400991a60f941f688d8800f321c695800705fa0aac6944007800e01946984007990e002c695840d162a331c36d80371a4608cc00380f901c2002c04887071f1e09dc1c8800d002234a43af8d2704e6002468f8015154e09d40f28d20801b00dc691823301221c1c7c782771a56002c00380f9162a331c031817d0e3610340064091806e348c58a8cc7007a002400380f9164201ca01bc2a51a550036048808f001a349c69080ed04ed00560048d1f000e03e458a8cc70122023c0668d271a4203b479c400b990e002468f8d2d03d6001c07c8b15198e2e9458a8cc71642002600381151a6234a40c28d2505fa00243838f811f1e06a4005803704e60054238400b80121c1c7c081a91a52061469282fd1f1e002c69a84e508da005413b8391093a34aa0d4cb151711002658a8cc7000e03e400586db0012064c0ca8bc700f5002658a8cc71a520614692800701f2037406d800b16522c9c1c886c5001234e42b58d37090606bc03b807b1a4600fc11c8efd15a234ba004c2fd162a331c00384f11632346410c82c70012223c3ab418580161b6c0c283a1032506166988195000e03e458a8cc7030a1c1c8168e1c830b0654694800701f22c546638f811a5606a41458d23205a06142fb847309e60c0a14bc5f708e5001e0038d3084fb00fc2438d488473002c36d819503260e6c695417d8722002c36d819502fa388201bc5ff006d001e58a8cc716fe001c69a827d17fa349417e8b15198e3b944b68037806e34ea003c27d17fa349417e8b15198e3b9436d8c97000e12042728d3b0e6217dc11c8d2701320c6c07b806d1a3e0b0c14b80930f562e7469942c383d60b0c696423997fa349458a8cc704fa0bf42728ee509021cc42fb8c971a76001c11c8def1a590b0e5948b2703da34e43cc82a38cd6199a14bc0631e2108e65fe8d25047202442728b15198e120413e82fd1dca018c78884e5162a331c240827d17fa349417e829704ee1d5c7c787071cc20024447429783d6347c1c88b648523123411fc4c50a7508662408d48830f1c043874133807a3902003cd311a4a001c69181871a76325c755400785fa01a473284e1054634ec27f85011a6634e404984231a323dfc00586db03da347c58a8cc71cea1dec7868f570e2201ec00381950265061e19282c31aba331a0c2c00b030a0cd468f41858e0e08646968fa303d6061c1c88184830f03e407081871c7e2c6210cc0e10516348c07c86db073a192c3af8d26835f00f407c807682670e440c94037802234a46958d371dca19b427d81af006e349c38382191a4a0c7c0994037962a331c0058b29164e08fc03d8077164200dc01f803d093a34bc69183a3073612342f88a1b0f3508fe2418d308433002c7c786470dba17dc1c8849d1a3e0e543bb8d2c835f2c5466381170cda13ec36d80990636284415e80251a622c8403d84a51cea34cc32b85f7095a3b820c3c0630c9608fc6938d2301220c1401e8fa08273108c23a413782321ffa099c60b0cb5002e698800b00cb13c42728d391da634d2005c02300521b6c14b8d39001604e469d850101ee2c6400581391a76183c14b8d3907aa04dc6928d310266347c0328291004600a458a8e231a32331c6948f11030e1dec7868f570e22) (ReplayFast.packedGroup 6 0x1b2c51d4be98aa62eba54dc26b1c4d240631c8ed491ef240454d858b11ed036606480d901952f460968e0880df18e40374bc781c203d429e44fb92a613ea4d2c54b13492f1603586768c9f193c62d4baf8d8a385a47ecc8d05e514be297851d01ed23ce47e857d11e5217e223885e973b152c4a78a1a920f013c2b345798d520ea42bc445b82da2e72224c45b0aca158c224890688b715343e6890708b615a224cc4d70932136a464c5850b0223225d2c8cf08ca21525cec15b00692e261fa80f696af15444c54ac7958e3a2259dcec713ba2cec5ab8a1e96ff314450d4b57925e1f8c5384b3b9d8e277450f8b3b16ae29ca5b9cb7305c92d961f68c0696af0fb46038a70967f29f436589629677086c59bcec70817293c50f840b13b92cbe0fa8f35044d2ca61a48f1917ed282632187ac938f0aac17249a99352271c4d483ed14112c9e12582d096432d1c50f4b1d879e272258cc54b13152bde0708ee895bb038c079822495a30e941584a2d945a2b4425d84b91ac92b4673b84bf1ad128b66b58e87097a39e245bce0b03c1200e0b586768c0b1f0445b43538c0a0e3211dc3530475006600c880292a300644a84a1180322b724f3c0191459226e00c889a923f006448f49078032241a3a7c0190e9d0c4e00c831284eb006413a439d80320e722eec0190bb9262e00c8d7891df00647e348b380322b42456c0191d5104de00c81368023006400848a98032279a11dc0190475227600c8ece910b0064508487780323a72438c0191db1219e00c8e2290c700645d7485f8032372242dc0191bb9210e00c8d7c906300646ec451980321462417c0191ac51f7e00c87de905b00647fe481380322cea403c01915ed1f9e00c8b1c8fb300644c542c580320b123c9c0190f2503de00c80f6806b006401a47cd80323b0a3e4c2a10cf91f060a4814311911ef61dd80b900423bea3dac6b11d911ec631d80b705e91eb67b686648e5f29bc6bf8a748db700646cc46818892158a1fdc34703be05bc0b9812d1e4d01b602182db046a028c421872e80d700640b38de0804b00bc70540238c3e11a200cc0190db6086c4184019804a0a841fd86db00d60f24036802300320e3c78a81710d3a2d8a06ecf2f0c4501ae340801900460fec0b780dd004a1b6c1a480b900d61f343f388130282001c050887718ae1e7c44288ef07863544417406b80d60fec3e4806b07f6009436d87b50f821eb4209885a80d7009400c802307f605bc03546818032008c1fd816f004a1b6c1a4806b0f6110fe20e843e8bdf1074728406b8db601b4035841303d50fee36d8221106100965e2802480df09b417b40259d8e0094035806f092a227430d8681115101be30f8025804a286c01288310db61bb41fd806f00d6008c00c8221043605bc3de8b87056217bc4388855105a188a3dec6db004600643ec47618dd60f6e31989de804b315c01287610db6008c00c88310436219c0b840258db6009442f83cf079233bc40383db10c51d86036806b036201bc036806b03d61ef4158876103090246319809090d70aec294486784421b6a42ccf8f0e0e3982426c4e508d920f631c89de8db7009436d885910ce20f442648598db6186c41e88a8909b186c435483d8db620f40368b2f1756168442c483d909a2cbc2d08f2107c620f236dc061164218844598b19113a22b403586410db6198a590c06118ad2c66030861f18ad0f861f08e051d7d0b9605b82e4962b031c03a47c990e201843e4485b965e16840368bab06f21554418885b00de008c00c81751b42365442c87c90bfe2e5a477c06d00d607aa447c16b0ace1aa41c5485b842a23ba429c6e90a6219f2426c84d00da2cbc5d585a110b6216441a885290b301bc4478c2c909b2164310884c961b01746a04a5f82ca297c57ec6a90ac9072e14781ca95d72ac42d18ac287fb03941fe4add8d8a15d45d586a10d5228b2261c43d098528b66a38a2c8b372b0c56d8ad90b362ac2221c5570092110a563ce8f0cc2396228bc4e90cc2145a553c5350cf926de5638aca92a302644a84753811e1d4a0fdc1fb136d2a0606f80f30a7d25862c0857d12c129ae4c28a53979a25fa3c0c4e90f0120fe41f8006945f3c143b34677877e3c7a0bcc67702f215921ddc4db0776135a50ec0b70c7631aa066c2670199284e2a7816e93f3317c3528a148a8b15fc2a241fd83fa3dd24dcc70b1f96403a27dc4fb0a7d26962d78dba934716142c6892c933f0254177496f988a286a4b4c173119e05ba477c019004601ac4b441b591de06d24b4c177036113b6047859709da2fa248fc25b04ca00d2477c3e307da247a466ced30ae10a2e14588ef029223320e8c1b9028207422b8c54b0ae1257e4af8f93028605044d2495f91f222fc0a488d0900b0d8440244b58b0a12d24a6cacf0afe2ab2499c3e317a1245e34e86950d461aa4338490782aa058c01a474f822e1d3a0c4c30903110a4627b829091ff03f47a8400583ce0012250c4eb0941206e272881a87ef0eac1fb40cb9f0e032a39dc3cd0e7523d607d8f4291d70d3c77b48e980723d8a46cc1991d15234e31a8dfa868f077c1a348cf8a9610d22e3c10d0b8d10863628420868318d41a047f38d621fca3aec6330eb916ae2d5822e917b04244c3429d82120a7244dc05b1e39222e02c84270996119211fc4f7047d))) (q (q (ReplayFast.packedGroup 6 0x374435821317fa3cba3d5c0310d8236a218ac31507d21eac613486b879203744358213167622cc5fe838a91ff1dcc56148b38792037410986b102d623c404887871a1921ae06e83c910d60e2c0b3815701162286358862316ae01aa435c0dd04262ff2339c97713fa28ec56b45eb958226dc51b897310d62b2a2cdc69d0d5236a206ec3c90b361a8c1c4826307920374376859b0d460e2c7d380cb0b360f243518db08b3719cc75886c507920db406e8d8704423ac412886c506da1ac40c7858f0a9621543fa8efd086622cc2f5859a8ce70374110820f11421ac433983c917922cea450c6c304c603741e48221041e34144508b010715228606e808b0d86016c1e48221041e3414135825d073a1f1431146c3879205b647f838e81bb0f2415b80dd06da0c4475a8eb102da0f2436186eb07b63bc469346c38d86037454d86228d87186406e816d1d8a3ac412886c3012a026c06d80e90a7e1364219859b9d8e17a445044fb927e2ac451e87e313fd054e5c78a0481bb03741e48f6f03ea302c3d985b081bb1ebc0a9816d01ba1aa434e83711b5227dc6288d290792208431141538c3205b41e48a2304ba09a40a9838b0d4e098c12886150d820a840e5859b09f62fdc4a982730775166e30a84971d8e166c689c7db1317344c50241538d821ac41c2839d1316054c36e4a238d820f241c783890d52369a26bc4d709b218ec7d346318b1e361a0b6c16d0c622a6c3118a9b1d6209443618ec711621f6c450416d8c6205b46928a230c4534966928d2984d6188a692c3c911ff0e24354869d1b4d05b60b686310a6e185423088fe82db18c41e48a5f02da288c7858623071e0a3c1c58a5f192e30d432c416d8c6205b434e815b0a96297c6d4416d82b605b43d78f2f1632188a318c3550c61302e6928c0b07153496212857696131b042ee86108c630f2469286311d620db40c68d268c631bac1e48d2514be10640fa84010f660c843a4867d0c6211841e486eb08321ecc3a488ff830a2cea19dc8e90e1e3ee419d88ff16110f5601f83d49a4b1bac1e4841903ea3c2c6928eb11d6a0c441b68d271de2152c6ff4d278d8a361a692c6eb07922eca682c4251c7a064a2fec9bd11e217f2626cc4d006212ca243cd251a0a11f42438e989a4b3a4c68084811d212306460896b0b06231a691c03108cd348613c8cf29a3f14dc2548c229a3329fc534850d14e5341668184791a0934567cd8272979322a45e44d13928e291c3f18aba99f333e46764bdb9c66066c6df410d97b60432687cec711cd34362308b349a173aec5498aad1b662b3a5e4ce81179233f20c3c187168533e671684811c6133ce784838e8eb7017423346738ce63b7c3ad4cef9c02354c16d8e1e80df18e40374b8f928e291c5c78aba996700c40108170825704ac1c74c3581c203c411348218c6e112c410406f871e0584358826d00de0bc405d80e10ce12fde1908bf6850f0a1c20c40cb819610625d9cb2f08312a5e2fd85a908f217e2454c8a919f611fc67c48a989062eca42dc23304b231ba412c63713bd04360868e7a90130aec4b545098a122a4a3d9c0f51fbd180608b853c8b1f0e241c5805b1ddd154e3608c350aea0e241c58553152d15265e68aa486a31c6c65943418e361af2086ccfd08fa3a0205cc43b0ab1015e45488310fe9006630088cb08b218dc4048c6b00ae00642c780b901c6043479b854886270b943d8830f0ce1058e1a880bb068105564658601142a05540b188a884db0c4c3d9826d104a0e240b0885a99b7178c342855c97db180422c858f04de006217ac099012a0bd2189c26d0c760e3418986a719e50c4e13687b3071a0c4c3538bec8f7b1ef46d74c75864a31d2667c3cd199e1a8c53b4ccf8d6218d404f8263069629dc195816105ee0d4405d485b8896216a1ebc2b307ad005600a8dca998f05a40ac88a890c72e4443187dc86a318d40708351122e0bc2603c61504ce18e430f8c0695070bfc7234a6d954a2a0c5aa8a6c99670fa47474bfd8d3a30d248ac6c10a962ff23e0c34b0c6a301a302c7c10c0a2452653c4ef0fb1301e17882f70c963c6243bc0f510ed209e07d88268af31a742bc4aa78dd22a9a28bc1050a2d26964d28c0697a315845e84ca38a563582576c54d1ae925b63688c8c884300c4210472180721c824b3c36d15d91e06180878090ef03a443b4827808a209a1eac48107a90f0601f83c088e70674239430b861625b237bc0930ded0c7e18f8dda92c31ec46cd8e42863f377c4b0858712cd02d605a831e8e6f18d439b428385060cfc1584c978d821a9c3084c8d85ee0bd4645c33f05a5321e3ac8c8580ba11a262fc87b13b520be22b8562802b005444743fd81ce0ff2361c36d0d860efc14283b70d62063c38a882e98b7116c417838e98a30f3442d8c5098af0f24354854f0a9a1b6a22bc457088e116c3e6856498a321c401786da96a3176c70349f784d22d424f4c9f70afa27a2622c57d158930ee6e7819b19e930b6223885493f70bf443f49f38d721adc4fd49e5803e096c72249d193e615f44f248f393a223ca4f6c6310d5a27b2035cc2d04d209740354c358d520dc46d44c2d87120e3c0b3885a80d701ac42d838a86a70dbc1a948fd91fa0bc260cc10905e50f760dc83dc980f16bc39f4b198d5e2c625fec6dd14352fde70d84009477) (ReplayFast.packedGroup 6 0x3cc41dd454399e2160427d4519810204ac008861b1d8e33c459b83d318c60e3c1c4813b06ba336c18144fb93960f8c1f289ba89df10ec66d445784d22d321ddcec70e3629846178a0286a728f44ff8ad906ce0d4a0b0ca8d165a2b7a0a9c01102c209ac1288ec719e221740a941658a6e342c7508e9307a62ed20b0c1610c420e3c0b08fa700220fe47638cf10dca0e241b782d10c361c6c1f48e151caa35dc16d8a5282c30e241ae838f027600440b281610c3a2cdc1dd8cf10606054c1a9860d063e276c2bd86cb147110de21b843b15150f4e21c843b150905861c4836f06ba02041c7816102ca00441fc8ec719e2115c37282d109de0f4c30a882102a61c6c1f488711caa200415d884a89df277459f8a1e88af00446788b3707eb0c0c0a987f109f50f4e29b80c11d76384c7508d731ca60b6c18f43bb98be1b321c2c6cb15b10d4e51e824d12f10c0e22b896a85973aec68c4165810204ae0b283ba8103020476388df11ae22fc3f188fa81030b2c1c2830304c604ac040801107f23b1c67883d309ad0c0e165862100220e141a980090606154c763890d179a24221a9c38506a600441fc83030aa60fd415384d7987639c21faccf100c227021a9c2cb070a04ac040835300220c0c2a984ef1dce3eb21c2c2cb07ea0974008854b07090fd61c4836f0d520b2c0088385870a20ba165c2cb01ba01f41fa82cb054e0e243e3859a87eb0a9c095438581ca036c11242cb85962ff453b42cb80220e141c5835d07a607ac1654385870a09ac1c486a90d3a1b721c2c38519661d6c00883f507a61e942bb44579556093451443f58022061459b43d383e634121e4ccf10e3639ca1c2c38507772bf41c54385802210941fc88cd166e3b1c67888a906a33a8468384811d350c0e5fe858e85973b1c00488c711be093448542778536325a0e9c9a91ce105c6683847d1d35022e3ed8a8d15bd004600882210022022c0adce27051e0c0a045c01102e2024452f861f04261b0c12882630c36218435a86c702b60f7c04581d3179a2a7a0e9c7db0a922a34622408b8ce627a404587db148a1f8c55c415b802205c404887af0c3e1b0c13189f718a2094452f808704260f242a8861b04ee0e2c0d8869d0ade168476884950866074c35a815b0d8d09de09d801102e202444fb87af18a2186c1f485510c3e1b0c131803305a2094452f821305420a3c191821d033e253c13a8bab0b42381c219855f02b6074e2f484fa82b7056c6718835158a15f4552415b8d6a19cc2f589e91e4228ac3f683ed144d022e49b8eb68023024431083c902b6022c10d80910022074c1c283c90116088c376827712ce163c014835107ea0fcc16580f684ef022c0e9825d04d6098c048827710d2026c1dd87010c7a113c29284d687770ed4064435188320a241d840118116086c00842cb8dda14ca008c08b03a609743d7809107920d44376841904c60b2c30d82230f6600441ef8fa707a616841dd8c1508310f4e1e481d304ba1ebc13b83850b1e15da1ddc3bb14d50d4615081d284ef024422b8c570ac5074e78a869d0d52389c36e408b8792022c0adc38b1d6a2ff2045c17101221dcc12e808b02b60d441f9861b07ea1b14135816b070a094435883b504ee1a942ef802d0eb21f442d085430a0a14640e988650f361c6c1e941d384d6074c13585450b6e23fa2a2c2510cfd150e153849484ef1dcc1a8809104ba09a4045815b0c360ed41ef816b070a1ac44f3854304ee1ca43cd88b10d76295a13bc8f7179a09da2a1c09104ba09a430d83b502d60e1409d86b10fe6279c2a186cd0ab622221dac3e905420afa1a8c08b0d8a1dcc1c283c905830a3c1d9415b81161dcc1c283c90d8a056c31841d38b6e074a0adc08b0ee6097416083f502b50b061e48773070a1b1412e83b503e6056e0ad80db044d022e04581718c420242045c77304d2098c045825d073a05c40b5815710d20f246d486b30a8a253c2d083510e520b04370454582e205ac434854483a72a745448ac303a62b22434c61b01211e6e4848aa90afe2b22394c94d12191516366806104ed0b1e21e8aac82e31dcc134825d0f5e1e6c1e4815b0122098c13583850b1e154c5d98f0b02e21b5416385b10aed0eee38d8728858f00c412880f101be3cec32d854518d612342bb82c70775151629e854510c221964798a8d04ed1516563854490c3262c42ec7db09f5056e1e4809102b630b462d479b85421dca2a2c6cd12922ab455e890d0a8a2b3a2afc6cd0abe17a4551477387923ac45fe83888dcb26145718a490d96281a16fcec70e3503765998089009e0e3a048c3c90121032e33882ee812302441538cf30123037410d886b01ba0f2475a8eb1019621b430e83c901ba21ac4368eb104a21b14462836d06221ac43cd82df01b603a40488539030a217216fc86b0d8a21b437582df07be037443587eb07922314478831106da1b14358879b10da3ad403586190aa2253c3c385a1030a1dcc37286bb14f5217642e886510c2211c434486d90d63b1443580dd079223143f5836d06223ac435888b30d8a1e6c06d80e90a7e0944478818510da19fc43248b390d60c441b680dd07923ad40ab88a090d7037410d83c901ba21ac351838b0712032e36781df0542032a435c7af10d6037439d886b01ba0f240358a770062154434e8da890d7)) (q (ReplayFast.packedGroup 6 0x3762a5868108b6286a004c009071d02f653e8a69093629c2040c2b31af5002630a8011017a3b1c38d8cf100123cc45704009817a004476380150e360fe467883e9001202041318e1505aa11dc1bc80dd05560a641578e5f1c763424198803d030e01da06ec01106f2298c52e852905560abc72f87631a1102067638cf1010203745e6898514ca281c52483e1151903765308ae1140636044bf40cb888e116a05ec61b00130024311406f94361182004c015055e002405e8263002a01bc1e682ab05ca245423040bd80de002400a83cd05560a9414c80bd071a0dc4353869d0d52184470d81930ae902f6358838302d6059c0ab875b005a109c28a8b5680df004476383f9166e33c4037408192f2020452e83e513fd020656d8b2514b9002600a8299054a0aac00883cd0102286c59b83f9001202f4230806e817b0e341ae836f017a0aa47b08c96817b2cdc0048ec707e9020600a83cd0022245404040ad9216190c486408181020fe459b800900dd0206659875a80df0204037817081033a4468084831d2901be244847b1a0500260da84fb0012058a035cc7109b900260a18008802b0204310801100de005435880811d8e33c41fc8215015a18cc195886f0a560324255806b0952203445140ad802205b41358b3700de3b1c67889bd07f211840958e6a813f027c45b408181020fa40088ec707f20f2204fc0bd01be3cb2040c06f01020e2c0ab838904d2185436080110c360a9c04f80e701d2369c35286590395027e1fc88a11d8e33c42554081802a01bc10a8bfc806703d4633401580de0044065810b010200441fc806f0d62188430c861d166e054c04f8ec7002a18cc0198433084e0374064878709b602b40ae826d1b9a1f5c4bf8adf0d96280a0aec2a71b8201c2019c10b00de00cc04f8011010218841688ec702a6187459b861907f21ac444780dd02ba074c21d8c6d0f0e3a4424381850bfe0a6c71c41d395561924554415d9d2e395421d815c802b01bc085809f002202043108ec702a6187459b861907f21ac40e9842708c203246e58787054e09b400a8ad50c922b62136ce9f1d46120468441d39d8e223c06e83d303171f5c0c2c7ed15bd027e30c809e8217054c0858ec70e36283a0aecaab101228a20a9c01102c9042e008806f01023b1c678861b166e0fe40858429004200c40168b090f560a3c6e0410b8bb6381c30d8021006200b468f848705362c22065c06b0183221c674409f84c61cec31087c0810300441fc8081013e032406586330181037651e89ff070a25e2065c01107f2027c064806f01021bbc5c383e90196135406e8a7902ba0dc445b40dd80de0044674806b08521eaa065c06f019629e40ae86a90d4e2de4218806a819701bc0088ce916a201aa04fc06f0102027c35880cb14f21a8c15140cb80de0044040809b00d63b1c213888f19e2027c310863307f223c463e80c18cd62e1a04fc06f0022026c0358ec70062254c70d80c100220fe467886ef013e2e1a060c4cd0b4a22da04fc6a309560a9c1c4408180de020453c86a90d3a37040ae82a703162f7c2b7408180de027c00889bd0c4218742308081166d027e04f861b07d1027e008806f137a23c429b809f0182254c06e40c180220fe40b28350810302043368536813f0fe40e940819a420612037c0810182027c22b826304da18e41a98a7706de1a7435186a9191601ba04fc0c114ee1a8c131808108ae1ac40a9809f0f6a0cac4418c510196188c0438525088a1252065c0c104c61ac40a98a770d46027c195836f0d4e1a7406582770215095e3218aac821718ec14182d305e20a5430840cb8c761aa47b0831505e1027e0a980c10102333c060826305aa00441fc8081032a0de404f8477010e3b1c678861b0605027e060809f027602041318ef300220fe42308b3702c63b1c095862314ee0dbc34e86a30d52027c1318457032a1ac41bc85f70196042c70740cb84ae0dfc065425783560a0a085c2d5067e042c1698d711c9e010c11a82570e8a1be47c787090c8e1e9c71c82931a010dfe40b837f090d0d4e2ec82f082a7030404f808104c629dc34e86a902a60d2c28389f5056206842ba41659d8e33c20a9c0c102a629dc35180110dde1ed20b1c9bf09f6150c3064153810203041318ef314ee0dbc16a801107f2115c0ca83791d8e058c678815308ee021c0b283038e360fa470a8d09007a01e438486f904ae2d0c11a8e3b0c9639520b2c08100220fe406082631de63b1c53b836f08ae058c678861b02a711840b28b3682570f4c21b8aa281830d4c30e835302a600441fc808108ae1ac4060886f065614ac3198c5101923b1c25488a319e23ea425540c18022020422b812b06a60eec3108b3708c203041fc8ec70a9233c41e98d710a8a0f4c63686b10712383c354835d0d3a2c9c1818e4f05b61fc44c143bb8c320d4e040801108ae1464763835304d62084678838918a20d74458884b049a20021a9c353071f00441dd4353802202047638cf10c360d4c0958ec719e22cdc1c782511a250e3e1c7838902760d7427783028a33020400883f908ae030428c826b07120dbc76382d119e218541f4871b1aee395470a82db1e6225fa2a8ca3d15b629746da8ad48a33004428c8549937e3b1c1a94519802214641dd454584a21f6c2f48a6714d90eee763871b19e2) (q (ReplayFast.packedGroup 6 0x4a41fc829305563fda012c6390166099c05b81e1004a3232059c371033e084405b8639019a136c5c8844b0a2a054413087b10166218c16482750aed0336102838f0199081613389c6819b3b1c1b880cd040a065405b84b705aa11743d882e5052a18540738885085a33fc0b08d6e885b2d640b0842c88bb17c450e40cd8896175c066442d9ace17fc6a94371816e00241b880310042112c721842d0a0d0dc6004845d016e18e435683710a363b7c7c58df086e3099c1b8802f016e18e46464371816e18e426d80b308ce2e4422c8eff06e200940f044678c72228a22ec61d099a36dc23380b70d5a00243778ec91d9637f479b845d13de00c4283c80f116d119e3ee81170fba390c228853e886f04ec6ad43858b9a141a073c0e714850d064a1832516e5039e0738ded14c1039e521834115c2187407343418cbe0d02073c34115be039c554862115aa1fc453d40e781ce0d0621b83411405039e21b854f0dd60d3c31a80e71b7a0e142ae8ac8870b1abc76a80c90f6637bc15f40e78a9e18d41a786eb086e280c3fb86a107da157456486210442039c8128467070a0adc34784aa8abb10dc5018b65156d153e4bf843714062b7c3658a42886f10dc109854f0aba0724521455d82763ad47b98a1b155110de21b8a43001207244d84437801226c409d8a1b086d156e1f48e4c8aa70db41de8eb104821b141cc455197b218aa2a7c0091361153635685f50da21aaa2a4c817042a2032238c009173d0a0620f84bd08e21c4c0524007800e0a022a2c01f1eb9150e763895e82d305a43e6426f9d821b220e9cec714fd006e00d81d284c309bc13080348a670fb446f41358d563bf409a88ac8a5f29ec3248a7c8a3b01a404984eb2001146617e8be4811715942b4854f0115145604a809b09b51426120800904e1141e3f687db086609444b044fb8c8633543738597126513c632087ac89df0fe406444ed918e0aec46f44dd89c612e439644d99f463e0427888d5014d135600e8d22896b0e4440682ad054e35b472c8e0d05fa12d2266c34904ce0b9225ac25917c912a67cb88c6893314043084495805e007413844879c5a13c471a4467811201c4483428985120bca229c4531219117e60c88fc88b7247c17743e58d8a0f9222bc2b319d5111629980f6887f251c0a48aaa886f2aa40a489448863436420c40378fda00dc314437f8d520dcc1ba84350aca0dfc0b7406b80d614da217c52f0eba1362003c007107e0b746cb43fd9226050446343fb8372269a1facd1113350f961ba8e10847306440fb823887c30b0c57643d787a60dfa1eac169161a159a1e9c1690ffd0f362878cdc879337d46e142cb85962b3c2848a7e877f0a1465243bb80b609c21d1c37307450ede5a5843e8133026404a82f2873337d44fa83b2871f0ab415382e4871b0a3c4fa88ea8713006c01684671c310e1607880f30cb90e0e04c899e86ff217c44e40ed9e4e284c0764371987e3824635436f89262032169c2d3193d077625a81dc86a706e42ce43518f0a3b8a198c8c91b590cae2a68680852704a407983f9050a37bc3fd82931f1a0ada18ac0090ee10c160f484ec860701541fd42d388fa323a15ec64507d50a360048269910209a2145c28b117509de3528cc70acd09b622f844d00ad09ae00e8169116d09a650d88cf0a962ebc0b7425d87860ac20f6c21311e105c61a48213180d059e1a482be8223044417b416187321e9a013c23304b2009a0adc6c50d5615d41cf80c882a707b42d540dd8eb203720a1c02b005a177a085c8fb093623b206ecefd121d03060a986cc813f2a24542857f11d9005609d80188023149463f400980120efc1b68015050a1b041d9801107fa00541b686b100221b041df8285076632940c881290e2a063c36d408b916e027c67b4015802a0044358810b01ba00241df836d0fd619dc54d8e270d8a059c12e808b0c66050c0608bc5073a188406585fd13ce09a42ba86990a3a06442d84143802a18cc713836d077e004429586e904d9042e00480dd02e2056c00483bf0d8a042a06ec0091c4e0a3c0048e2704ba1b1400a836d077e00441d983fd01b9022e0088ec702e20944135808b0aa1032e1468277011100560a180150196389c128867702762a6c4018ec70022058431082d282c304ac0b041d381b602220c3c62512e9042e147810a8197050c065801506da00446e281d30609032e0a180150d8a032c0c3810b802a0db42c783b68197050c00a8ec702163c7c09d82bd10aa005478f80cb04ba389a085c143002a3b1c78f813b1536042c19585cb062a0c0a195ca43128a3c8c55b430394fa29a46498a70825704ac397416182c2042a169c55105a60c0a18ac7e5126228947918a86858f0b1c54943038bce1a142e5855d15510b4e5468822858322c43f4884b100221e44228896857b1fa44258f23112d0a0e3c287590bbd086601e8218850320fc6c742779bc60eca136c7c91e520b02134c42f0931098e09480c883a70a0480d41b586460af20c3c28f02e10616248856282e3389c004416d8856177a0b1c5cb0c0505764f986c882af10741ea41538d921adc35c89d082870efc004409f80b2027a004c00900223b1c678840680130044763800914c6275c50b814312ba0f5c283414399e2275c40c8a1682172b645458ad519262ac2073c743154d) (ReplayFast.packedGroup 6 0x38ac2678e09190e17cc42040df88ee03ec32f85310a4208b420186eb0db210643348807067501b60148e3117f22fec33a80c719da2f6c0f980291c62065406d806d0b82147c5ce80df081e1f9c11280091b25037e0148e3101ab17040638ced17b638cc0ce8d95149a1092036c0c719da2f6c719819d1b2a1094362812703e6023c6a980fb005238c40ca80db044e24740e681d91c52282c6f58de910ee20b43008e1f0f3e01b45828e00818f00a4718819501aa031c06f8569009e002406940df805238c424980c71c6600a471881950226365400481510b1a257a063c0291c62065406a8e2b018e170410d80df1b2a15a407680db1c6606646df8209011200740c98e330aae38b4526847b07be101c52540ed8052124c71840df839a00a471880c70b8238d4719819501aa38ac08981d90a4a00246f48e2d03d23a0c42a8775157e30fc7c4811b18fe055c0df40c7805238c40ca80c71b2a124c08940d382e605bc0968562818f04ec71981991b7e3bd404781e1025e22da04dc7870a6d023e04781df1b2a00a471881951c6606741b78cec811f00a4718819501b6023c676809b044e38cc5ed819d1b2a0d1c29280ee811f00a47188195101a013440b80090a4a38cc07681731dea36540cc8dbe8053037c71684e5005214140ca80db17f22fec04785b304a608940cb81e319f2031c10e819501b6037c0478253044a078c06380d30dda100c5fd8bf90052065c71682d51dae0bb41758e251e9e0862129c0df0052026e0ca809b101a205c3cf80090a8605cc6ca409b83e6026a0f1c08f0b66037c71684e5005214140ca80db17f22fec107819719da33e408181e3043b127465684b700b2144471586670f11078e5fd8bf901b6065401480df011e083c0cb8ced02061bb42018e2d09ca01a41768ed71c020b9c1758252832f205c1938fa8811f037c71680690052065406d82270452078c0f881f703ea100c6f48e351c52023c0cb8fa90cf60b545418e24832f38b406d819501be089c0f98dbf03e237a404781f51c52078c7858229186a139403480290a0a2fec6768cf90206065c6ca83471f4e236c25b81a91c4a1e0417f8e372002196c7f8829681bf00a40ef8d95043a037a129ce250e3a387a10ec1950052203423b81df1b2a076c6f4811f011e0734716814f829e38ca0abc5971c5d053e03480db00e20a9c7158e01083a01242ab881b0eea1bf479586f30886094c0a740ef80aa077c32a80911e25026e5ed8cec8067036c0384029805203bc715819501b600ca046c4bb131900ce5ed807119d900a66a981f3032a026c10e81930052055c07f8e2d00d207cc0ca87691b2a01040fc8de9039e064c08d802f006638a40f3888d1c3e0c3c046403383e6064c014840f00661f9a04dc0ef1c56026c6ca819501b601c406fc0df19d9026e1f281f3043a03bc7158d53032a036c02e807103060c5404d8e2f06360734112816f081e0db4381431b99da03fc2828b110e2e3fc47168cf91ce9060e676803900ba14145fd84290856109c3f98e2f1c5a33e40c18f12862b01740f98f7701990c365fc8bfb08420b3671789811c590b2604d8e2d17f22fec2b7889b071e12dc79e421d81de38ac0ca80db00e20872149c0ff0a26029210ec0ef1c5608740048d5301fe06545fc8bfb19da0ac401c8d4900be17c43848f4d1c662f6c0ce8d95084a3c4c5e886c5039a397418a421d832a036c0388ced03f7122c71941bd88f238b2077cd5301de38ca0abc4e909ce38dc4338e34826b0dc43b64109897e183a051c00902e5023604682cd1ec20b5471b80a3061a2d7207cc00902e9037e0ce8e3281b7045c71881bd021e036c71581171c6233b40ab8e2c81b7045c71880db09ca38b206dce3301b60b240878ced01be2f6c0ce83a7084a365206fc0db19da0b2414980e301be03843ec8d5311ea1c1c7d180f91b7e1d9c6f481fb042e312207cc2c9074e04c43f7821d15cd036e16486a70d3a1aa414981171c62038c07080db17f22fec71481091aa6043c4098ced1c4a0bfc71980f903ce37a4716831b11ea1c1c7c0884d1cea106c7178d1d026a12dc1c7431b833a25046ca40f999da00e4046829301f23a32164c31b1c66045c71882c91c560d14077c0ef1c590d1622e80db01c60d1407088131c4a043c676829313b20b5416e82d91c02274c70f42c988ba036c071834501c2204c712810f19da0a4c23382c913b113362718e2e88cf117406d80e3068a0384409810f19da38cc08b8e3117f22fec5ed819d1b2a049c2b6856b0eb2226c1c78e2c88bb0d1408b8e31096e12ec25f8e2f1e7a38aa216c4b709763cf471743b98f123fc473f438f9c4a380410c89930e150dc67c0881a868b045c71881bd9c6a06f42da8e3285930b5416e82d91c02387c02f8344837b38d40848d53021e06f41648e2e837b043c6768039022e38c427382930ed6045c71880e3096e12fc0de8e2a868b17c4284421999da0864700431b8212354a164cced0072045c71884e7068a0a4e08b8e311c66122c0878cec84eb142470f426193b21c2c16a82d91c020c6c70f40378b9a00da108c2cf01ea37c2102c1e1056631020a8c60511c624b40a0899682530f8c27d40cd90620ee2006c6390d421a5c34f86a30c2a187413383e90a9a02cc064800d05ee0ab415582b681671a8c34b8167057e))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc71640ed8016365402082cd1c6101967188e2b037a38c4715801100163654719878d0e2e1c7c07f85570efa004c08440339c6203fc0058d950082004471980331c5612142ab878d02121c5c0098064806738c432f8e331c5a13940058d95008200440768e350aee16d448c8ced034a00ca076c65f1c6638b4272800b1b2a010423f842d0525023e248808e818f11dc06d8cf90cf208fa051cced1c0200443aa8e248047002c50d800b0146016426584270045028e50d8a3e811f109c06d80530112069477d8576811b11fc71940558016365408f8011095a38ac022ce831a861df2014cd8320921372005ce2d0016023442a400b808a023c6a9800b00aa36fa005c17b0146036c022808f1aa6332c31d808d1c5600a40088bf917f615dc2d7800b1dba37a40cc8e30811f00a40478e31018e3622051c0db008a0cd46a9808f1c6200a405185c1090d031e0478e311c660234715847b008a00a400887a919da23d43838f811d06031a051ce33011a38ac23d80290b6600443ce86510ef1023e719808d1c5611ec02280290b6613940ab80ff07721442046ce33008a0044716808d1c62171c6a980a31c5e023c0468e31091e3c22051c08d095a38c2046ce2d1c66011400880db08fe023407687890df603e471781131aa623d40518cec8227132c19a40ed9c5a38cc23f80290b6600440898ced01da354c3e988f48227023402280a38356028a07cce3308fe2ea2046ce2d1c6611fc2728045005216cc06d80f9084e0cac71789871aa603fc04640f98ac215547168e3308fe139401485b3002216443c787231f021e2473a8e2f129e13f468e8719096e354c07f851081db01142e38e3101b60cd471980290b66040c24580ec808b01140c040ef890638ca076c4b709961334288404581da33b401c80451c560734014801103b237a40778dbf084a03e4718818319f2049c25b84bb022503e600884ad1c6638bc0368e2c81df00440f280ef0b8238d43b387331f123d4c2cb84ad1c5d03be09081e500221d347188ced00221c1c0fd88f481db0114715802901b6085403840459c6610cc0e680ed1b7e01140778cec808b011401480110912049c41b8827096e38c471784f70b82109436289e30add03be42a804e81db00a4076877901de38b2076c0111e061d9c07640ef9cfe3a0c71880c78b8238d2014c01101de11dc07c812f1c5600a406381cd023612dc2648d53008a049c2498cec824f23d407d87fc823703e401484f701b614f407c8bf917f61e1a063c02901f2036c06384c90669031e07780c7023633b404380a2823704bc71580ef01f238b423b8d53002223d43838f811c663a0c71a870f1f721c247a6802909ee036c08d8e01024e14f425b89d90e1633bc71281f71059049e32f86790cda389471b8301201d046e07780f9002200a427b80c701b6016c23b80090c3e18840bb853d005e12dc13882d513b101560938009126900a60638029009e33b471780ef08ee0044716811b03be01540638ef1005338bc07c80ef08ee00446df84931c5a33b40148e751aa61de47818767203a37a20c0c1df1aa504be07c848d01dd046e0148d5281f3031c08d8e2b00ba04bc093819f01f104be6df8e31023638ac0778e2d092204bc676412d9f023e8c23680130301046e0968e31023636fc00881991c59046e06380db033e07cc0278227023633b2027c127009e068407c4199945e206a0abc0db096e12fc19a8d52823700440e681df106e354a077c13b018e38cc004899911e20df4408835d1b8a276a076c1d91bd1031e71680ed1c66031c71885550022036c23f854b02ae049c08d85b51c6a3c240fb80ef033e10942b68ced1aa61efc11380df007201b40e68e2b061a38bc18a82c882af031c71880ed1b7e04bc7848cec825f004440f8f030ece04b64a08de8823738cc0638e3108fe03b42aa801111ca16440d086ff103e33b2076ce330022036c2a5879f1c5a03b44f0885500e2111c67683471aa601b4089c4b31c5d03b60638e2d0f3e11dc7198e310aaa004406d83351aa6037c7158447092233b440f806d0dfe38bc2c885b51a3a38d206fc81b008a12fc1db40c790aa1234063400f801e164a063c0c717f22fec04d40c79c5a38cc008885509a2113c2628d531c5e3c24047cced00db120c014c42309d628c447a401181b62fec0ca80291c62031c6768e3317b606740f98d95084a1b14008806d045a23c42a588770e921d84611406d80122fec0148e31018e33b45ed8e33033a365421286c50022036c0ca81f3024e01b45fc80d5039a24942e08e350b8a37a40478d53007203ec61f8e091c560a047178dab18fd03562e0877a80db089404889688023031c6768bdb1c6606746ca812703e624940368e25018e33b45ed81f3005238c406f851f01b603544038e1f05f6170471a85b31c6606746ca8425011e354c07d8063032a2fe45fd8de9060a38bc210801081ab00a471880d501bf2fec5fc80db032a00a4718808f1aa6031c6768bdb03e638cc0ce8d9500da389406f84250d8a049c113822d039a07642018de901da38a45058deb000a21dc70f8601110a1e7c71b8b05035e3802076c0c719da38cc0ce8d9501b606545ed81f3044e07646f481cd045a10943628127011e354c01c80fb005238c45fc8bfb07e60e9c20888ef1c5e3b4c71a8b9d0502) (ReplayFast.packedGroup 6 0x36c01181f3006208940058eb51b2a286c2a14031831a008a001c023001e38bc716800b1b2a004477a8ced1c6601b42418d531cea171c3bc8e2b0dfe000a014c00f1c5e002c6ca80110076040c01480751c561c443828511096e12ec45e8d528047008c0058d951b7e04740078e2f1c5a108c2758069012600c439990671e9a128425180331c6a165c6f48045039a076c6a98041014a03f405486f31c4a0b5411882b919ca387a022c1f11ee900ce716800f1c5e108c2758dbf0046011423a80310e66419c25185d10e7204947a68f890bee39d406d81f7008e254470f804900660134714805503fa37a202ac4030c7e0fc435f8602809b14046f7404983ee036c4a88e1f0016365408e81cd009a37a43d180491c52086c427404d839a002c6ca809703b6219c6a98e25008203f4052404983ee036c4a88e1f0016365408e87a30eca38a2023ce2d001e38bc21184eb1b7e008c022847500621ccc83384a30c9238da019c7a5011a38c2018c00f1c5e38b46df8023084613ac018800b1b2a04740348093002201fc05387671baa0e4471a8de91c520a9c70080470066128c3c186f5046a0da470f403381b6025c3c9800f006501160058d95023a003c717842309d6004406d87750ef2419c78184a300fe029c3b38dd5072238d46f48e29012e1e4c019c3690f6d00c66df8e2d001e38bc0058d95002233b401d8031006639d2018cced01de38b2011c00b1b2a36fc0078e2f1c5a13ac00884b7004638ac25e8d53006233b43dc80490f3a00ce3bc8f0d1e061c4458a822e8063002c6ca811d001e38bc2758011009a205c14e81cd1bd238cc0f2847b0efa04b439540239b7e008c71884b71c5a036c0188d53006633b424785770b82375a019c00f1c5e00440368e32806336fc0118e31096e003c7178e2d09d6002c6ca801117f22fec2e381db1bd207940188e25006633b401d81011c66120c03a812d0e0d00ce2478549013500c602c84d310ae19d476f85371a9a123c0d84023896e002c6ca811d001e38bc716842300d2024c00880db097612e46a98e2b00b222f45b5829d039a37a40f28023020a389417182e91c66387c7008f07046a1e2a011c1e50016365408e8e2d001e38bc01187331f8a3e2428e81bf05f2165c71a81f70fb2140471b8301060e38941718e1e804707940058d95002208ba007c0731aa6003c0268e330016365406d8e2d004602ec25b84c9099638c40438e2a8047023c71a8e331c5a002c6ca80311bd2047c0398d530022073402280231c55003e0478e35006237a40398d531c66125c67680331c6238b4241800f039a0152007c00b1b2a00442e38ec71c56155c0078e82811f352c0398d53099638ac2648e31096e38cc0058d951c5a021e09a8f708063021c71a808f039a00c2047c0a31c6238cc0398d53010e38d427e87191c56002c6ca8011011e36fc08e877d0e563e0473f8e2c811f01cc6a980871c6a076c734408780e6354c0ed808f00e6354c24b80a31c6200cc719800b1b2a004440b84cb1c5615a42ab8485125a021c45c408f80e6354c24b80a31c6200cc71985b509ce002c6ca8011039a205c25b84cb1c56155c242808f0a223d243c4408f814638c471980731aa6073424b8033102e132c71584850016365402484b71f5216d427381b30022031406181051c4a023c17188291b7e387c700823502a615042cf403399da040c01940a381b601cc6a984c909ee398c03981db1aa501ce719800b1b2a028c67680fb00e637a40e78473002612b47154073814633b40088e331c5a120c47a870d0dfe1c1c7c0800b1b2a01cc2568e2b0aae21f4030859280e7125c05180731c6a33b47198e2d090613f400981cd1cd23c040638dbe814738cc71680df1c5612b4718847f0145037e7168e330212044c6df800b1b2a00442ab847b01da037c07c80a31c6a207433784f30cda38da089ce330016365400880db034a02240298e2b0ad226aa084c4770926028a07cc5570ef21bfc2dd859081db23647828e82814738b4719800b1b2a00447188013039a073c6f4808f1b7e031c3298e350b6a028a063c0110b66028c71a80318ff200c477d40a389b21e3c2ca408f9cd23be45108ef480e733b407d803280df33b41568e24806738bc71980331c6216d4676848b0022002c6ca803b0fa601d2019ce3300163654676803b0022036c27b803300de14e423b80750e0e3e042468e331c563a0c716406f8016365401d801101b62fe45fd84b7099213142638d531c56122403a81270e1207340e78f4d1bd22e6c42b84111c4a38a413086df1c6d00ce2d98e3300163654676803b002201cc38686ff00662bcc71540338066036c1484065827a01d2019cced0066380400880db0cbe19e4295866d1c4a38dc08083011ed61c3c7dc900f066e354c16a8b6a806717c4005848d00de2fe45fd84cf1dbd004e0198e25011e33b4032801300be00442f88cf90e4e0b5416c827480670a84009c08f014633b40058d950066004c0328e3101fe010400880730e0e1c247c08f4d162238bc063884d1c5900ce03280331c62002c6ca8041013a004406d8e3301da109c07c808f19da049c47a8727096e1c2416a8f2b029a052c2aa83790212028c677830f06b6044c4bd846882273b1c30f82cb0442239a084c5f1053d023e032808f01db38cc71880ed01f3)) (q (ReplayFast.packedGroup 6 0x1440618ec708160fe46788e7119ea122c3c38e6e80bf02dc0358b90809b3c5c002854b0d2e1b72024c635069e117a023c3fb131d00ae30d802a805b3d6c17b402b9d8e00ac42a8433031500ae42a8455001200142a5815d196a26ba011c9ff15862ac45b28a3c800b152c016802b1102011c3cf885500be111c00285650966032430d800904b6008c03287910769001601586af000a00b402388550d8a152c30d80dc808f2204015802d008e0124026862300a31bac449404d878609e415b404980560a94357854b0d8a0014016802b008e220402480dd0fea3bf40a18caf1139012602882b6808f00ac132802b008e0a140244047808e01343fb863b000a1abc58c8515013219d42e28b8c809b00b42a580050d5e011c0634049854a0f92023c02b054e0a9415b402b910200b400286c50a961abc06a8047005602540a1896d0d55011e02480a310aa111c2a583d31436056401a827f0a961f44362854b0aea012405188550a960f4c223804d0322038406682ab0a96012402680a3032200b43cf8a1b137a215422380d507a6056401a86af0d8a3cf4131824b02760384219845b1dee3c9405583e90646011c05440e1873e256c0c282b08153040c05440a39436152c21a80a2809b286c0268049000a035401687f502863ac4303806504922154248834904b9013606a80490f3e0014362854b0d5e1a7c2b18ccd019215bc0ad804d0c9e0afa06ac61b0093012450d405d8d8a1abc14187f48093017401680490c76152c00286d10d5e031e5598ba480bb00b402486350c45012602486c516c5012617a802d000a1b142a586af031e215402e810900921d64232803504961ec4051c0090045012602484271d59012615b8b99019100b64678005001a1fd42eb863904ce0bd45f4805680472fa40b74005919e0dd41b9836d0d461b142a586af00461fdc01680350092286c42a888108420dfc4a083471e120b0c13680d50402073423185750ade2f241d483a700e6188c5848f6110ce0bbc00282510fc202f2024c0491102300402480a30c6a0dcc0168881045201946db8639018e196431183750af22c22063c049110236dc78040a38d46008c4ef40498d46008c4ef83c3004622040248f0b020e028c2d88be280930d240168373042e019431a86a30046081c1e1804906ea1a9c362854b0d5e10643ca83a507e603dc5f180c70c4501263538639005a0dd4351826d176d00b601686a300461fdc3578a1b10aa10cc36c875f0c6a32e45ce85a10c36038402480a881c322ac43988951926229a024cb97106a190c45240238a96008c2e187d080471b5401188310132105c08840238daa0dcc1b686a30d5e00b4440804910ae03840118c35122e117a070c54b0aca1abc36a86a30092215c10386c50a96077c179867101ea16c43bd40499102044c36a8229009204140ef80e101e206440fa891705120ec2082c8810452044c36a854b15da042c051829d01c308b408a80e1020901261b9888104521b5435186c50a961abc02441138daa0dcc35186c50a961abc20a8881054a08a4024cc8d06260d1c024810a8223057c115410b9a9e36ec6734109901a0444044410783220e9c1cd843081b7036c49840059c9239b472b8d69000a37da082c91705e5040e60f86cd001e162c03740ff8c3623c2049c107145a024c3a540f98ad2158c127816881df2db45b786d881db2d1c05d40df85660f7206dc8ed133a2a1c0e88a2481a7148c28d863c8197002404b40c781d2177424c40c5828e2d9a054c0e70fae2a2c5588c9315b1012602481db15b9006622c801913f2016c05440c380120f4205dcec711bd02a60698568814f0034412404983e20122051c1f50471027e4658bec81370f1c1d140979d8e26d2028c0510195024e0ee809e811f2154478408788ee230200ac087002a01ca02cc03d10b2146200ac0151d8e187450f896f143e29bc1b081d306f20df41fa861501ce36d41108a4e802b18740e98ec7143e29f41b08643012624bc5df808f06fa29bc00a8058812718740e98ec714fa190c50f86630596009430a89630742039a047cec7011b37b452740879d8e277203fc54b1436233c10d8f130ae501d61e189c880e73b1c53a406f9d8e26b2036cf550cc612e42f140658a960f5a02cc3c30c2a14dc1658ce080ab3b1c51c404983b6329a023c9a5088901161bb8cb8806700cc4d1882a8083042c485403791f62a542c18a70806722fc4978583127100c629786e080531ab42ea402388920f82009c643006d00463568900801f3b1c468400b816e08143d840039c5a008c001800b0926044a005ce2d19da03bc0058d950076003c7178e2d00220512001c003004638b423b811319f1000e7188003020604140374003804600440058d95001e38bc7168e751e1a1c446f38ced034a000c0e680131aa6076c6f4811f1c62024c0a74003804638b40078e2f0016365400880031c6200a477a8ced19f200ec08180648053000c718802303e638b40078e2f01b62fe45fd85b3005206940cb8d5301fe12ec5208477022500a60018e31001e38bc71684eb19da33e40144003804638b40078e2f0016365400880030b6617047198e35006200cc0d28ced00da120c6a98e750b8e1de471586ff15dd00ce0f9800f1c5e002c6ca8011032607e450d81311bd20e2c2cb828a8063) (q (ReplayFast.packedGroup 6 0xd3c172404192160024007803111c2006405d8361117e05f44638b47069e094447d80df055100664858009001e24340568019120a326433187ed1eaa231c282807c803302b400e890b00622384004800f0f9e116400c802504ee231c50a80bb09da380c1b0824d0a66235c30a83c30ab5006600e8009003100760208009001e00744af805111f20e04254861f11e22e0c47d40418012003c00e895f1786023c31d803111c2242c020890506920bc41598529015a19240224041811e12dc004801d12be22fc044805111f2240c00787cb0bc200845b38381177e107c0258689046e0d945f8857b0de10076042890d0012003c02080bb06c2242c463803111c2022424b824d07be03244f684a900390216004800f00a2242c02080bb09da240c4ea808911f6165c67580e701fe16e2020c089010a00940204085811e02dc044849712aa10cc042408f8082022604782b31216024c486861d0111024e04782b31216270c67580531209023e01888e1011e23e4028809304a223ac04a890506920aa417788ed08a6027426140958062238439a808e8127023c04980310e6a2382049c03111c2023c4828349121623e4004800f108e23b41c087bb12bd023e48584ed1216002404784a90c5e1744029408f801203b4007408993862412028c03111c2086c05d805100120724007407d892e10cc11e405d8c3a2414476861901ce18845aa8d0e808b186407340318012003c485807d120a01742018031070a0112028c0090276286c4af40458012003c03e88bf008a100c0188051096e102417f808f02fe02241c0408f88060024007807d117e014420482ff006212dc02288f912be2eec044c9b903ad01f6022807c80bb0114486890b0c3a231c004800f19322412022c045011222644634045808a0172044c90b0c7601145048904808b00240478089008a009409d809f12bd022648580410111023e463890b0c2a34fc07340898f86014a03ec61d121901c609d800a80d718ec504405d8012003c201803080a718540734051880e2382018c8ed120a242c0188c8911f100c6482890b06f2173401884a9086e0e0201bc99d123602844a54033986a0b12010cec7004100be64e8072804322bc4e6889f0c3a18b445a401f96fa2da43308b84803b0e045a388df028e28a200dcec70255001e1aa84030cbe065430e86210c32001c00e801b0722007c10d8ca9004207b40f58e5919fa0e9c1d583af00060ac40e08e4b04820e62010cca9056e0d54375805107b615a41a88ad100b9007e00f82690035007e0ca8621000e007430e801f0042368c01981eb12ae00dc6c681b9147a287c51487f1148d00866d181950b1a0cc42c281c91431007e30c8621032a257c25281510d6e1634363401b8c3a188459d8195000e007400d820f03d6064c50d84d50219006e0ca801b165e32a200dc195000e007415b86210436009c0f58ca904361864310861d06aa1bac00d8635071a3b2459487b31bde1d243e4401d856e1864310861d003a32a400f821b0042009e35788f118c1008630e8621167632a40fa82b706aa10443c386330c6a0084158831d080100861a8808f1669007e1aa86eb0a8a05cc1438df507b601241dd401d8c42007c00e8ca8803f1abc0b9821b03da318200ec2b70c3a00742088635077600bc12282430fea2c1200ec1f5056e0dac1aa82b1074a0eb415b86190c42187420182a3003a05cc0e6821b03da35b47068e59035e3a3a00ec27f056e152c355816d0ac5006e0ff8193005e00743a883ca800f0a6c0018621032a20341538355021e01c40038d611946023c3368d6d1c1a3a0472c80271d1d001e1538621032a2034469810f0112007c168802100e23c24035861d00a62cec14d8355095e006c763807d000e252c4b2897907fa10e46cf400787de001c0a089b280fb251c4898839124d006e40688d300360d5420181cd04361d2407c809280d7065402982a70c422034469801b05360d5420180f501c60b3c038806b039a086c07c88f10e9501ae07a80f3101a006c1aa842f0dd63da4291806b190228b404a406b86aa3452029c621101a006c14d82a70c3218741aa806b003e008402985df00fa03d4079842f013219b427f880d00a628b44698355080602540e6821b04d6024a04ccca900360d5415f80f501e62034217839111a6000c04c83a70fea028c3ca84b3096a15ac478850301a63b7a051cb3d18661d1c5eb40998d8a1a6c2ba407d854e188440688d306aa01ac00f82d100fa006c14d809901460fcc5c440a3836a0ec204cc6191bde32a204acec701b501ae087808880cb18cc8114045801e072405d4015802a266a018ca1b005600142a5842510aa32ec3e28045000a286c212854b005615d435980350aee1e942d087c51e1208a40d68bc91d8e00c2026ccbf00dd0116311800509de1cda01ac54b0aca01940158f171e12001401a80c31d8e0fe46788cf51ce20114687890b121a122c66f404587f233c421284d6806b01942a58563005601340b580050d5e00d41bb844d072d00d600283591b3a152c2b1804d02d605641ea802b0d5e00d4035889b04960c4c39a804480d70134015806b0022091c5d2406b800a10942bb80650a9636741ea8159000a0d6401a82170ac600ac0268efb1dd61f743c2883d082a05c2032c02b1e2e3c2402680050d5e) (ReplayFast.packedGroup 6 0x34e01f80870062023c060848d017a034c06ac1170fbd034e06980338e0e11dc730803281a7123423b8f8101aa034c610887d1849035623b8be110fa2f72069cf8108ee009c0698c3d10fa30e2069c4770d1a1a4c08082fb05ae01dc3878fb90666100c1fb8574818300c4060868d0d2615d42fb8ec7000200c438d8b850c9a31a2060c5f70d1a1a4c053c7990add023e047868d0d2621da047c087091a00fc01884770c361ddc59180dd014d021e018803f0d5a002c31185f701822c6c0438b0b08f62c3a043caf51636009c57f800b0d5a1abc36b846109a212dc1c482f715ca023c16e870b0a3614b40438717041a25f407b8c73063a2be2060c6ad007e188c2fb800b004e1ab435780c101a6035206ec2991605010e0138c3d18e6300a018c0310c36010a03cc1ad060500ce23b80270d6201dc03c8033032a06741818b6881b711dc2fb80271636311c64f848d007a04046478077083a1c1c7c08f8f08de13cc660860b181a035e11980d6808700c42fb803f004e1ab4357800b0182010c58d80d5988e327c23e8c8f08c213445a98c6110b60a646064043801600fc01386ad0d5e034c57f8b07161e0bfc034847b1616118426284d1096e2c4c57284eb008603f416e81b703de19bc58f40d38016009c35686af0dae12242418c83187a118426884b705ee2d2416e8161032a021a060caf517c2120c5f540a984ae2aaa047c00b0d5e023c7d5403180620d5a053cb0b161e2bd42f78af88067009c08080fb167100c601f80270d5a1abc36b86b109f200c407283830b62029c0548ec7058100c6356862308ee00fc06980bd004e1b4c16285c1178e12dc0608c39187a2bfc62380d516d200cc59c80fb11d2264c01840d5833a2bc2060c03f01a602f406a80c117c1035601f80d3017a1ab4311847701b6040403b87091e9a0b142e08bc7096e1b4c38580dd01aa2d2206ec03f01a602f406040db807e034c05e80c1161d02f605e8b0b00962bd2060c2c50b822f1c25b86ad0c4611dc069803f0da6030457a8bdd17d6040403b87091e9a1bf47b88b5f00622cc4019c0dd1f4d00c62e082c5004e1c940528031039a0c5c01981ad0561030616285c1178e12dc17c80d30b4200fc36980c101b6035606a80dd8b820b1405b8033163a2bda06ac5c10b42141476386ad01ce03542dd8ac281ab1ac406a40db896e1ab43118477007e009c36b86b105ee2d14572841d020201dc38486fd08823b1c07380d5906a362a060c6af0d5a188c23b80270dae027416e870b13720bdc38b86fb11d22c6c461818716060f1c06040d38d5a1234311403f854a00fc6298b03091a002c62a848318c1031e17e8de51cc100fe01f8b03051e000c0138c33020231a435686910d1a072c62a8477061500fe013828f0d1a1a546198b0300063154080803f08fa002c730861b0e0e31847c08e8318ca1e641d98c4f018e195c60d876f072a2e4c212801c818f2c0c0138c3302020f0462c40bd807e00f45ee40739492190c523402f97e62dc2013c02f0d1a1a5401380731f3a103c01740819d8e003a039c027050a02f2013c295055a02f430d800b004e03a407980d301b9009e017802706b208ea013c0bd0c36002c1568081005e009c1e78221150201ca013c0bd0c3600bc1078026811b1b4c35786d70d6205cc046402f817a186406380d50556036c08c8891005d036e05e861b01b6002a06ec2ab00e5035606a80c703ea0cfc1ff40d5855600bc063c0d5032202f434a80c681ab020405e82850c36002c06a80db85560ab403940d58d5a1abc36b811901a603a41c4853a81a71a4434681370c21031e15583be804f0aac01340bd9d8e020415583e90e3631a2040c2ad010102362a180ee81030aac58186790c4201b662e806d001501ce5818c5d00db120462a402f82ca313a010c6450d761b8c33186e103de058c33283090041005632185cd00d9002e7638a1f011a02444cd800b125e031c4b1807314de00bc2f08149102200544ee40738102074c06389630122266c005892f01a601cc00a89dd106628d4007825102aa08845348a73017a130200ac09107220052069c0911336031c6aa8962818f29f4005892f0102074c048899b143e30a453786430d7a00144ee400b943e02040e980911336002c4b180c714fa03361d08052818f031c4b1400b94fa02444cd83610102074c10d837d168e04ec128800b01762cec1e1803500b902ee30a873508ae039a040c0bb12c60024040899a8177002405d899a818f2e9c03940bb8c3a01cc12a8b20810329f450f8635168e09441a5861905e2039c2978080817303f416e8332815b10fc1be40ab85323182047c581011d02a610a8d92814f0e2429285148147088400740a1968e291a04fca3d04aa263a04cc8fd13ca3d8204ac5870af62a52049cec714a900460068010811f161c66c40218042391a044c0211245005e0108016810b008419c407d80423d1200ec01d18c1017629b8461059604ac73c40518af602e2022c03913f501065df8a94806300c416d82dd182d00c65e782d917a500760008b6c8033129c1c3877e801f014400c890d001e114c66f890a80330174007c01d121600c447080190dd6003c482861301ce174432480a709da18aa007c009001e007401888e1003202ec1b086330dd6242c2e680411d9a332465888c704a2)))) (q (q (ReplayFast.packedGroup 6 0xbe0178971068200fa017c02f146500c6001803115620094020844b0c6e11642288abb0c8625c432f8a33057600f430a83e9069a0844618403d80160004321803d1daa29641f1824d00871a0c37140419576190c0018031156200944b880410b9221445194041946600c455886370bea0944020403d955e02542354031800600f4018404180122d1c4d3403f8012269a01ec013157500ee285800a803310ec00c40338876002a001c003001200cc506892913220d840e48bbf0276286c04940339bda3b1c51940039d8e00740018009134e24ec5198361000a010200ec01d157a28cc01980398c3a2ac2019c971005f00245d389a6803b25c400489a7003a2ac455d861501ce0e84519401d84aa2d1c519400380123b1c4d389f1005e2ac46618003001600ac00e400380063b1c0178ab100662aec32183eb00d62a1a019cec7005e2ac4018c009134e35544b8401d9d8e002400e89a6805f3b1c30a80e7000627c451986450d79009e30f800b057a014a00fc61f0015000e0018cd6803b24ec4f88c0f1529000e763801d00062ac4662834f0c6a2aec30c85e50c92039a00ecec70c3a2af2001c0091d8e269a000c0010d5e00740278002803b0004157801c80071a3434985748003000431080028003000400f800b004e120c2458003005e14ac64d4001803e002c01384830d1a1a4c2ba80010d5e23c45bb81a318a9009e01383570b82007c0008ae916061abc0d688f0804f007c0058b1708fe2c3a00fcb1b00161ab43578027003d00be00586ad0d5e007e230801e804f327c005848106ae000c3468693196e14ac7688574803f268416940198c42002a001c68d0d26000c00c81a70ae6000c00c81a7035a0f3c1e38195007a009c018808f024601b4019801f000232dc6068ba10cc233045f9820318f5007e013812316c2007c5ad8203005d0066001808f010e01b401980310d5e1ac401c8c0900762df40b98019039a077c5f38721169d00ee0368031006600e460482fd0006009c0478123010e1abc358803b00ee1c1c38782a501a23ee45f3803f00b20e4435f80c30a86100c20681cd017231dc5a7839303b62f0408f81e7011206fc2e985470d15006601381230d5a1abc3588173003207340ef82d500b62d3a01cc0870016186c036803d0cc2000c0138031011e048c043800b00660a9401c80770e0e1c3c7c78fb907d2304c5f782fd046601641c880c30806103405c8043003e00046604003807a009c018808f0246021c005806d00661ab435786b10562186c00180610e123d3404681cd003a2c140ef8495167a0b547ac4061806200cc0368087011e00f401382b10016186c00181230da61b5c35888e900ee2cf401d830301dd000e013812300c61ab436986b1032a01ec383870f1f72018420184190426082c62e80030cc20bf463483330f320b54632849509ce07143a98bb080c31c3c7dc8251004e048c03c86b100060bf419980a5014e01844ca40a78d5a09bc6aa8a5c814b3b1c07340798e0e3e3c1288329000601e4073887b04f501e603086ad0d1a1a543588407151a0f7c4d783b3146a27fa022cec714c9010e35786b102e610940ef8b2b03122d0201ec043004e00c40478123010e002c0368033014a186c022803900ee21fc38782ff1f72101c19e40398d6200ec01c803d16be01e459840458d5a1ac416a80a71d8e2b6c6c58044814f1ac404b86ad1796095456d806115a50296152804280b700e457d88e8808b1ac404b86ad15b6011402d8c95018d016e01d85be808b1ab45468ada80871ac404b80270062023c091808700da00cc35682b100060bf4022819500f61c3c7dc833705aa3b1c56d8043046232546e340458da61b5c02280ef1d8e0ad2022c6ad0d5e1ac402d817502e612540ef82d5008a2cf2047cbbd0066021c01382b1011e2c6c00586b1000201e4574408f963600cc57a8af900da1a343498ae504b214641c88da711b9021e036803300621ab423b8087162e2be40478b0b014a2bd431182330bee31bc42d875715ca3c3439e8b0f1626139409c40a5810e2ef2047c031010e2c5c2428b1a810f00c4043808f177232da047c031010e11dc04782a518b9023e35680310c4617dc64d8033181201b45f38c7310b61d5c5a78f0d0e7a1f5465540878902122c64f406d8062009c6218aff024601b40438c33035a0202043c02716d20004623406d80da1c247a68027010e2da40ce8c46810f065401386ad0d5e1ac461f8173039a021c59c80390f1a029461c84b71909021e0ca86af0d62077c0b9406d804e1ab435786b104fa30e4036891111d201dc03d8bd3167200ec0ca8b691866006461f8173016e3212036c0270916311a01fc0330062009c58b8c0918862f9c091813318e500ce018803305323172019c299051e009c06e80330d5a188c23b8c3317ae00fc1f48c6880871ab456d86af0dae1ac47718a8f18a6137c163403381ba00c4019403f807a1ac4330809706021ab4357887f1cc209543888adb15421c1435a8a2b0a2d00ce30d829900d900c6346869310ee021c23b8031007e00cc5f5848d191e036c02180ab1819010e64f868d0d2617bc0538cc08067023c0438477006200fc060848d017a034c06a8033004e3e047c780df0086035a06fcbcb0c8e2f3a06bcc3d17ea30e420e80d6808731cc021887d17fd) (ReplayFast.packedGroup 6 0x1ae110854280a7019c0458a2100ce022c110852500a60a3439f40538102020c2a180531706000a01cc02f0071019e20383e30111002e23e800a80cb120c00540538b06002a028c50f0015011e2bd800a800f0024003400d8112003404b80011bda022a008c61b01490036002800d0006008c3218f55093601ac051400d8c2a003400280a50146324c001400d804a00ac30e802f001a00440458089008e0f8c1ec86e2801b187404b8005001a02ec045400d8c3a003420186ef093d00f6362807e8073033c002803d000a033c30a803880931854011403d805e35ec05240398a52008a00ec36106be019a00dc61d00450006375834f1076000400d80530a56019400e8f87015e1e4c61b401d8002006c029821b01ae188404881a90442150c0b980388037000406b86210c3a18d400d8461003a06a401f82af0b5100760008223069e1bac31a801d0cfa18fc30e80010436008c47e82b30a52001200ec00104360d3c31a85230a6a1f7c47e40018dd618d4000801d0079000631080910002035c47886eb0c6a150c0b98b81007900061a786eb0c6a2c740fa8001009219f4190840080931bac58e883b0c6a1d3c05940019076063404d8049016a0002024c21300a20122059c0b30079035e30e80d5800a280401140d38c2a0292002cc2b000a37b480c40d19d8e24f2054cec70151008e763802280e73b1c039409f9d8e027a066cec7019902ee76380ba806f3b1c01b405d9d8e0172026cec70099011e7638046819f3b1c6f940c99d8e362a063cec717a9030676382ca817b3b1c16340b99d8e2a6205bcec7102902c67638a16815b3b1c52d40ab9d8e2a12053cec712c9028e763899c81433b1c52840999d8e2a4a04acec710e9023e7638948811b3b1c489408b9d8e2652044cec7131d021e7638988810b3b1c4f5407d9d8e25aa03dcec7130901e6763897480ef3b1c4ae40719d8e2892036cec712b101a67638a4880cf3b1c4e240639d8e28a2030cec71095016e763884880833b1c49540359d8e249a018cec7129500ae763891a803f3b1c490400f9d8e2ab2002cec70006291c00f8947000a2aac01887e314090016007802b000900c6763800f148e000c00f8947037222c478d85a118522e7c75883111d6a097c1ce87d0803f11c4763800f04362b34608801f15c6291c0278d3d1521007e763800f0dd61874011801f128e0074449804115562a4421e8009173e031402d401f9d8e003c31a834f000a291c00181cd0372007c56688530c2e1d0c04c81c700a5007e2388ec70006291c5b28a05039a018c7918881087d00167638a470006007c4a380051e45007e7638031159a007c375800b0006003c00e8893008203ac55540059d8e000c0188acd001e02445cf8a47039a2d9421f8005140900c67638091173e291c001821b128e3c8c0a080a2803f3b1c5238091173e0d8400f8947015a3b1c0188a46803f3b1c571800b001e086c5668c110a1e16dc5d180351555003e7638009173e260c007802304aa0282007c01f0436003a00fc61d1d8e2b34571861501ce0f3400f400f8c3a3b1c0078a470442187c030400f9d8e251c5238009173e0d84405800e80c73b1c0e8800e80c33b1c566800315c6002c287894703722d945028009173e0d4c0e88aab001e173c0bc8edb078e37e202fcec7140a190c503405b8426003a02ccb8b063d00be017809680a327d41e3809b079100e615784f4805b0144005401d84260074368834905e227d417b80b105ca1b3c01681090072106431083190f2e059c17083e880731a5c35083c3081a3134064402d803a1b441a482f113ea0bdc05882e505aa169c15b859900ce0bf4201840d053a032425890311a961e846508038803b084c15382b70806099c20684ab01920d2402c800b003a3d7c4458a96803b0d2406486d1043600b417980cf189603d44569031180a007202cc5f900d20b542d382ff0f4201646a290311a9617ec27084ff03760214330862680b31e7c05b87bb1896129c45b403989c201f2011c02300da018402c803900b500c601880028073008c036822114b9008e51e805900e2003c03b802300b201c40078ac300c6000a011c05906f201c40078ac3147a01b452e805f00f200e4575879f0016008c2c485b70786143c0038ada80f30164038805b80b6003a03bc731127d01c6011888100062b0c51e806d14ba2a8c1a98213127d016e49f814100b5018e5bd806280db37b451e4063806a2a8a030c21b14b900e601c85b3004500e601c890500be0184045403992f21fac4d78361168e084c52e89cf00721012030c13b02d607244d7405f954600245ba89ae80b7072451e4059801226ba029c63b007d013e5a381c904a201c2000c001142101060008ec8807f000476a403d80021b6201cc2d71b7100c60dc8b7e805f190c5cf40278b12002a00ec21700bd000e763801d005e2a1c0138ab1000600e421e80308073009c55887ed157500c601a8a94804f187455e802f004e2a1a017c031157a00e45198003007a00bc52c403d946600f44f883ed00622af40018abb007e1b2c4b8403f80021bac31986d9016e234c1a78f87054e12aa01ec00100622af43198003007a1bac36c803f12e202dc1a78f8700e900fe000803d00622af455d86eb0c661b6451982bb1932269c2a983bd183900f65198a590006)) (q (ReplayFast.packedGroup 6 0x32001c36100060df4003800d00d60342001c00706f2000c2a181c8800716cc0098011010a000a008c0010022005c03e4013802200040038c29011a004c00bc1c9168e04ec12a8f910046005602880188027001c0088c2900260012008c001002218ec00a8023002e186c05284f10009005e01180010cbe014401680a90cc5005600086150c3e02940288cdc802300042d9865f00ae008c00682d50002100c00a80ab012a00b40108010802b0004011850d0cc6000432f82df0152186c0164007802a018c006821b00aa0004003800f19ba029403c804d0b6d001e003801500c600341a482e504a2084c6af8080802b001c027800d0436084c000865f0102201466c80a9065e02aa003c00d000e002e110800a800f001c00c8005002e0054000865f000e033401440198c2a00fc0004017802a00040318055008e01442de40158c3e001a007c0550a1a01c2003c02f00460954036807d001a20140304001801a003c0008007002a01f405a8062802b001c00a8017001a051c0304007800e0034004809b00120224006800f0002006c0184015801e0024003800d000200640188089002a0f1400d8086802b002400a801900de020c0408b950005005e004800d000e005c0048019011200ac791800280370fb40574019801a00740034017879e150a00ac00700ca0032003c00f001a001c04086210c3a005c00a8221004600cc004800d001e000402c8998802f003c00680010012008c0418d5500f9005600786210c3a00540114013803e02343658034801f032c034800f011e01a400b8013009e032a009c013004601a4004809701922d1a009c017004a185405280130009005e04c800f000a005c0118847003200240644019801200640078017004602f40068097018a010c040861b079e017200cc099000a003c00b8023108e094405e800d014a0b7c01e8d7b00120d241ef82b3012e3c9458e807e802f0014006801700ea1cd200bc0d3002701ec30482bb00d1003600c800d0026032c06381c900d1005601985588027003400980090081004e0068013002a00240334015800a005432181490702006c1f183e700b62efc63c813f06c61544343804b0c52107c37b80170e823e0c55a868303aa070c370401b8dc61a0c5df4015800a011401a401380c637b4049400d80120014024800d002637b403840138026008c00a801a8027006c32180490026003401d80a300e2029c1b086391b720acc63a86648077190c01d86628093003400d8093014202c4004808b100a02040028d17042a02b2009c013001a028400d805f01622d1c12a805280270014196801a801b00240098049009e0032024c0050026006c03980770122173402440918026006c321885080ef00141d080a480e7001400d801300ee002401880458252000a009c0190036004c036807319a202c2009c0250046006c0098004803700640228ded00d1006600c861d016d00660048019011602c40488019017201dc04980b30036028205cc0190012022c05a80b08083022c0498041185202c205ac61d0169006e21e801a816710cc01285270165006600c8ded00c5006630e8019004502160428b6519b102be1b3824d0009023e614808e812302e40e4403b8c3e00ea03cc61b008d01961e7800a80af185430f80c1007d01362d18002807f3374052402f86f6008a014c07b00a201e2013c855086602dc50d861d197a015c05f80270cde15c2013c02700ae04ec05f803f001215dc05785a1102200ba013c02700ae02fc01f80290102030c067402980ae00a40d680d48053152c3e2402780ae2c0405f80270102088406085370a9601342fd820b005202442d8850105be0192048c54b129d013605f8f08804f065400580bf0122030409d803f009a009c2de40d585be3382067cdd11d12066c7848cfa80cb3acc68d80651d7101d630a82b300e9015e212803f919e286c5f480d5197a035405f80090276215422680cf007e015a067c3471e1212cc06c40bf8c3e035205bc0050fda008a05acba7004501d603a80a480ff03140404075800a0b7c6bd40618426020202fc0090115014e01186150c3e029401d8cdc807b029416f8f30806f0024006401d87860072005c21b00160024029803704360024021800b010201ac1e18007016a0b7c1f48da5007a05ca021c6ed00be01d41ef8009001a000403581c906fa01cc021405f801200dc006402f80be2eb4370400b8436002c1e18009000600dc015802f010d00de035801c805f1f8c044400b80161bb410d802f006e272413982230b821ef201bc0090102001c067807e805f088c10d8081000e002403080d7016e1e4c004800d017e00dc0178d6e81af0184067c3df0b4201ac6ab40618436002403586ed1392033c0e4806d00e2324401a400b801201ac1a480610016086c067c02b006e075a005c349001602d603581c90c2a008c2df806c80c3083c03040b38066008a030c343001201840598843144102ce00480610165007600e837c80c301ac01fc0b703920182005c0b506aa0fa416f803f0826187c15685ed19fe39f40058e84807f427c01f40b586920d541928009014a02d4011821f19a601ea05accd3012d01ae004817f043601aa059c5ad047502be04b803b0145026e1e1808680ff003401c405380ce022c006802b00a600dc0eb813b1436) (q (ReplayFast.packedGroup 1 0xd2405d8023000e356412882b305de0aa404e8071001e130a008c011000f000c0318007177600d2008c003001601540008379013e187c00a400b8016) (ReplayFast.packedGroup 0 0x9c00480030002197c01c803700070034008800300da002c0008063000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34741 : (runProg 6 (evenMask 217) (s34741,get4 s34741 0) p34741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h99 h107 h108 h109 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4248 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R Z5499 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6420,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7491 u28 28),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u84 Z183 84),Z4578,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z948 84),Z5710,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,Z6600,Z1825,Z1825⟩,⟨(R u57 Z2940 57),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4886,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5988,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z6848,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325⟩,⟨⟨(R Z515 u43 43),(R Z5307 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6156 u108 108),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,Z7037,Z2256,Z2256⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4340 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z803 80),(R Z5537 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1668 1),Z6462,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7572,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z267,(R Z4688 u124 124),Z267,Z267⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5776,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1893,(R (R Z6640 u99 99) u108 108),Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R Z7787 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4964 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z6020,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2062,Z6885,Z2062,Z2062⟩,Z3384⟩,⟨⟨Z574,Z5375,Z574,Z574⟩,⟨Z1375,(R Z6218 u108 108),Z1375,Z1375⟩,⟨Z2401,(R (R Z7130 u28 28) u99 99),Z2401,Z2401⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4406 u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z5578 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,⟨Z2826,(R Z7615 u99 99),Z2826,Z2826⟩⟩,⟨⟨Z298,Z4772,Z298,Z298⟩,⟨Z1044,Z5840,Z1044,Z1044⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6698 u108 108),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z452,(R Z5047 u117 117),Z452,Z452⟩,⟨Z1212,Z6066,Z1212,Z1212⟩,⟨Z2082,(R Z6910 u99 99),Z2082,Z2082⟩,Z3446⟩,⟨⟨Z623,(R Z5426 u93 93),Z623,Z623⟩,⟨Z1423,Z6274,Z1423,Z1423⟩,⟨(R u80 Z2489 80),(R Z7220 u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z4010⟩⟩,⟨⟨⟨Z88,Z4476,Z88,Z88⟩,⟨Z897,(R Z5645 u124 124),Z897,Z897⟩,⟨Z1759,(R (R Z6554 u28 28) u108 108),Z1759,Z1759⟩,⟨Z2888,(R Z7713 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4836 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5866 u124 124),Z1103,Z1103⟩,⟨Z1977,Z6759,Z1977,Z1977⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z480,Z5251,Z480,Z480⟩,⟨(R u57 Z1242 57),Z6118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R Z6985 u99 99),Z2171,Z2171⟩,Z3545⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5460 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1554,(R Z6374 u99 99),Z1554,Z1554⟩,⟨Z2560,(R Z7289 u108 108),Z2560,Z2560⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4274,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z788 80),(R Z5509 u93 93),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6430,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2644 116),(R Z7505 u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z189,(R Z4584 u124 124),Z189,Z189⟩,⟨(R u84 Z997 84),(R Z5736 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1833,Z6608,Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R (R Z7759 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4896 u124 124),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1146 7),Z5996,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z6855,Z2041,Z2041⟩,Z3352⟩,⟨⟨(R u107 Z523 107),(R Z5325 u124 124),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1336 u94 94),Z6172,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2260,Z7054,Z2260,Z2260⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4355 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z807 80),(R (R Z5549 u93 93) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1694 65),Z6472,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7588 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z272,(R Z4702 u124 124),Z272,Z272⟩,⟨(R u84 Z1013 84),(R Z5781 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,(R Z6652 u99 99),Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z7800 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4983 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,Z6032,Z1191,Z1191⟩,⟨Z2069,Z6890,Z2069,Z2069⟩,Z3390⟩,⟨⟨Z580,Z5397,Z580,Z580⟩,⟨Z1381,Z6240,Z1381,Z1381⟩,⟨(R u63 Z2417 63),(R Z7148 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4413 u93 93) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R Z5584 u93 93) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z6520 u108 108),Z1743,Z1743⟩,⟨(R u63 Z2836 63),(R Z7646 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4787,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1050,(R Z5845 u124 124),Z1050,Z1050⟩,⟨Z1954,(R Z6724 u99 99),Z1954,Z1954⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z459,(R Z5054 u124 124),Z459,Z459⟩,⟨(R u84 Z1219 84),(R Z6074 u99 99),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2102 57),Z6920,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3491⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5432,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u84 Z1431 84),Z6292,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,Z7232,Z2507,Z2507⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R Z5661 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,(R Z6566 u28 28),Z1763,Z1763⟩,⟨Z2907,(R Z7727 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z326 71),Z4849,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,Z5958,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z6799 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3304 126)⟩,⟨⟨Z484,Z5272,Z484,Z484⟩,⟨(R u57 Z1253 57),Z6126,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6995 u28 28),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3611⟩,⟨⟨(R u7 Z720 7),Z5470,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z6384,Z1564,Z1564⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7322 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4300 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z795 80),(R Z5516 u93 93),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1642 80),Z6440,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2665 u99 99),(R Z7532 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4633 u109 109) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5748 u117 117) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1860 116),(R Z6616 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2951 121),(R Z7769 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4932,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z6004 u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z6863 u99 99),Z2052,Z2052⟩,Z3359⟩,⟨⟨(R u107 Z538 107),(R Z5344 u109 109),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1341,Z6192,Z1341,Z1341⟩,⟨(R Z2264 u43 43),Z7084,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z5563 u93 93) u109 109),Z811,Z811⟩,⟨(R Z1706 u99 99),Z6492,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2809 126),(R Z7592 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z290,(R (R Z4716 u117 117) u124 124),Z290,Z290⟩,⟨(R u84 Z1017 84),(R (R Z5826 u109 109) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6664,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7824 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5010 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,Z6046,Z1202,Z1202⟩,⟨Z2073,(R Z6894 u99 99),Z2073,Z2073⟩,Z3422⟩,⟨⟨(R Z596 u108 108),(R Z5410 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1388,(R Z6254 u28 28),Z1388,Z1388⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7163 u108 108),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4440 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z5606 u124 124),Z864,Z864⟩,⟨Z1750,(R Z6536 u28 28),Z1750,Z1750⟩,⟨Z2858,Z7654,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z311 7),(R Z4797 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5853 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1963,(R Z6741 u99 99),Z1963,Z1963⟩,(R u126 Z3197 126)⟩,⟨⟨Z467,(R Z5224 u93 93),Z467,Z467⟩,⟨Z1224,Z6084,Z1224,Z1224⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6959,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3501⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5438,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1443 u124 124),Z6356,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u57 Z2518 57),(R Z7252 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4056⟩⟩,⟨⟨⟨Z141,(R Z4540 u117 117),Z141,Z141⟩,⟨Z915,(R (R Z5685 u109 109) u124 124),Z915,Z915⟩,⟨(R Z1789 u43 43),(R Z6576 u99 99),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2914,(R (R Z7737 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z330 71),Z4861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u94 94),Z5966,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z6814 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨Z488,(R (R Z5290 u109 109) u124 124),Z488,Z488⟩,⟨(R u121 Z1271 121),Z6134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z7001,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,Z3641⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5486 u109 109) u124 124),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1574,Z6400,Z1574,Z1574⟩,⟨(R u116 Z2602 116),(R Z7339 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z799 80),(R Z5522 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1654 u94 94),Z6452,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7548 u99 99) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4654,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5769,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1876,(R Z6632 u99 99),Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R Z7777 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4947,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),Z6012,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R Z6874 u108 108),Z2057,Z2057⟩,Z3376⟩,⟨⟨Z550,Z5356,Z550,Z550⟩,⟨(R (R Z1364 u28 28) u155 155),Z6204,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2313,Z7109,Z2313,Z2313⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4392 u93 93) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5570 u93 93) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z6502,Z1724,Z1724⟩,⟨(R u126 Z2816 126),Z7597,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,Z4741,Z294,Z294⟩,⟨Z1030,(R (R Z5832 u109 109) u117 117),Z1030,Z1030⟩,⟨Z1925,(R Z6676 u108 108),Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R Z7845 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z5019 u124 124),Z436,Z436⟩,⟨Z1206,Z6058,Z1206,Z1206⟩,⟨Z2078,Z6898,Z2078,Z2078⟩,Z3428⟩,⟨⟨Z609,(R Z5420 u93 93),Z609,Z609⟩,⟨Z1392,(R Z6266 u99 99),Z1392,Z1392⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z7203,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R (R Z5630 u109 109) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R Z6546 u28 28),Z1755,Z1755⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7693 u28 28) u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4813 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R (R Z5858 u117 117) u124 124),Z1079,Z1079⟩,⟨(R Z1972 u110 110),Z6747,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z473,(R (R Z5233 u93 93) u124 124),Z473,Z473⟩,⟨Z1228,Z6100,Z1228,Z1228⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6972 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R u80 Z679 80),Z5444,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6364 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R (R Z7274 u99 99) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4548 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z5699,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z6584,Z1819,Z1819⟩,⟨(R u116 Z2923 116),(R Z7743 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z334,(R Z4866 u124 124),Z334,Z334⟩,⟨Z1129,Z5978,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R (R Z6841 u28 28) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨Z492,(R Z5301 u124 124),Z492,Z492⟩,⟨Z1288,(R Z6144 u99 99),Z1288,Z1288⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z7016 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3647⟩,⟨⟨(R u71 Z742 71),(R Z5492 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6410 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2626,(R Z7357 u28 28),Z2626,Z2626⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z5501 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z6422 u99 99),Z1606,Z1606⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7494 u99 99),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4581 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z950 84),(R Z5713 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1827,(R Z6602 u99 99),Z1827,Z1827⟩,⟨(R u57 Z2941 57),(R (R Z7751 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4887 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5990 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2024 u99 99),(R Z6849 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3326⟩,⟨⟨(R Z517 u43 43),(R (R Z5308 u117 117) u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1317,Z6160,Z1317,Z1317⟩,⟨Z2257,Z7041,Z2257,Z2257⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4342,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z804 80),(R (R Z5538 u93 93) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1672 1),Z6464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u116 Z2713 116) u124 124),Z7577,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨Z268,(R Z4695 u117 117),Z268,Z268⟩,⟨(R u84 Z1010 84),(R Z5777 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R Z6642 u99 99),Z1894,Z1894⟩,⟨(R u121 Z2960 121),Z7790,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4966 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1177,Z6026,Z1177,Z1177⟩,⟨Z2064,Z6887,Z2064,Z2064⟩,Z3385⟩,⟨⟨Z575,Z5377,Z575,Z575⟩,⟨Z1377,(R Z6220 u108 108),Z1377,Z1377⟩,⟨(R u63 Z2404 63),(R (R Z7133 u28 28) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4407 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R Z5579 u93 93) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z6514,Z1736,Z1736⟩,⟨(R u63 Z2827 63),(R Z7623 u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4774,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1046,(R Z5841 u124 124),Z1046,Z1046⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6700 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z3059 121)⟩,⟨⟨Z453,Z5048,Z453,Z453⟩,⟨(R u84 Z1213 84),Z6068,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R Z6913 u108 108),Z2083,Z2083⟩,Z3447⟩,⟨⟨Z625,(R (R Z5427 u93 93) u117 117),Z625,Z625⟩,⟨(R u84 Z1425 84),Z6276,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u80 Z2490 80),(R Z7223 u108 108),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4482 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5648 u117 117) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1760,(R (R Z6556 u28 28) u108 108),Z1760,Z1760⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z7714 u99 99) u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),Z4839,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R Z5869 u117 117) u124 124),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z6760 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z481,(R Z5256 u124 124),Z481,Z481⟩,⟨(R u57 Z1244 57),Z6120,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6992 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3546⟩,⟨⟨Z705,Z5466,Z705,Z705⟩,⟨(R u63 Z1557 63),(R Z6376 u99 99),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7308,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4276,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z790 80),(R Z5511 u93 93),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1637,Z6432,Z1637,Z1637⟩,⟨(R u116 Z2646 116),(R Z7515 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z194,(R Z4624 u109 109),Z194,Z194⟩,⟨(R u84 Z998 84),(R Z5741 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1836,Z6610,Z1836,Z1836⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7762 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4899 u117 117) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5998,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z6856 u99 99),Z2042,Z2042⟩,Z3353⟩,⟨⟨(R u107 Z526 107),(R (R Z5332 u93 93) u109 109),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1337 u94 94),Z6180,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2261,Z7057,Z2261,Z2261⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4356 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z808 80),(R (R Z5559 u93 93) u109 109),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1695 65),Z6476,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7589 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,(R Z4712 u117 117),Z287,Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5784 u117 117) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6654,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z7808 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4989 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z6034,Z1196,Z1196⟩,⟨Z2070,(R Z6891 u28 28),Z2070,Z2070⟩,Z3412⟩,⟨⟨(R u80 Z583 80),Z5398,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1384,Z6244,Z1384,Z1384⟩,⟨(R Z2423 u43 43),(R Z7153 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4416 u93 93) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z5588,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6524,Z1744,Z1744⟩,⟨(R u63 Z2839 63),(R (R Z7648 u28 28) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4789,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u93 93),(R Z5847 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R Z6727 u108 108),Z1957,Z1957⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z461,(R Z5206 u124 124),Z461,Z461⟩,⟨(R u84 Z1221 84),(R Z6076 u99 99),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6921,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3495⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5433,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1432,Z6350,Z1432,Z1432⟩,⟨(R u57 Z2509 57),(R Z7241 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4041 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4506 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z5665,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1764,(R Z6568 u28 28),Z1764,Z1764⟩,⟨(R u116 Z2909 116),(R Z7733 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4852,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,Z5960,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z6802 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3305 126)⟩,⟨⟨Z485,(R Z5275 u124 124),Z485,Z485⟩,⟨(R u57 Z1254 57),Z6128,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2228 107),(R Z6996 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R Z5471 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1565,(R Z6386 u108 108),Z1565,Z1565⟩,⟨Z2596,Z7332,Z2596,Z2596⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4306 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z796 80),(R (R Z5517 u93 93) u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1649 80),Z6446,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2693 116),Z7534,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5750 u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1863 116),Z6620,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2952 121),Z7771,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4935 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z6006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R Z6864 u99 99),Z2053,Z2053⟩,Z3372⟩,⟨⟨Z540,(R Z5348 u117 117),Z540,Z540⟩,⟨Z1352,(R Z6194 u28 28),Z1352,Z1352⟩,⟨(R Z2266 u43 43),Z7095,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4372 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z6494 u28 28),Z1712,Z1712⟩,⟨(R u126 Z2812 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z291,(R Z4722 u124 124),Z291,Z291⟩,⟨Z1023,(R (R Z5828 u109 109) u117 117),Z1023,Z1023⟩,⟨(R (R Z1922 u109 109) u117 117),Z6670,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3018,(R Z7826 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z5013 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),Z6048,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,Z6895,Z2074,Z2074⟩,Z3424⟩,⟨⟨Z599,(R (R Z5413 u117 117) u124 124),Z599,Z599⟩,⟨Z1389,(R Z6256 u28 28),Z1389,Z1389⟩,⟨Z2454,(R Z7167 u108 108),Z2454,Z2454⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4450,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z5610,Z873,Z873⟩,⟨Z1751,(R Z6538 u28 28),Z1751,Z1751⟩,⟨(R (R Z2872 u117 117) u127 127),Z7655,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4799 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5854,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1966,Z6743,Z1966,Z1966⟩,(R u126 Z3200 126)⟩,⟨⟨Z469,(R (R Z5227 u93 93) u109 109),Z469,Z469⟩,⟨(R u84 Z1225 84),(R Z6086 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3503⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5439 u117 117),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1458,Z6358,Z1458,Z1458⟩,⟨(R u57 Z2521 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4058⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4544,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z5691 u124 124),Z917,Z917⟩,⟨(R Z1790 u43 43),Z6578,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2916 116),(R Z7740 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u94 94),Z5968,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R Z6835 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨Z489,Z5295,Z489,Z489⟩,⟨(R u121 Z1276 121),Z6136,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7004,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5489,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1584,Z6404,Z1584,Z1584⟩,⟨Z2605,(R Z7346 u99 99),Z2605,Z2605⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4324,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z800 80),(R (R Z5524 u93 93) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,(R Z6454 u28 28),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7557 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5771,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1879,(R Z6634 u99 99),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z7778 u99 99) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4950 u124 124),Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z6014 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z6877,Z2058,Z2058⟩,Z3378⟩,⟨⟨Z555,(R Z5361 u124 124),Z555,Z555⟩,⟨Z1370,(R Z6208 u99 99),Z1370,Z1370⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7119,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4396 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z828 1),(R Z5574 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1726,Z6504,Z1726,Z1726⟩,⟨(R u126 Z2818 126),Z7604,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,(R Z4743 u109 109),Z295,Z295⟩,⟨Z1032,(R (R (R Z5833 u109 109) u117 117) u124 124),Z1032,Z1032⟩,⟨Z1928,Z6680,Z1928,Z1928⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z440,(R (R Z5034 u109 109) u124 124),Z440,Z440⟩,⟨(R Z1207 u20 20),Z6060,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2079,Z6900,Z2079,Z2079⟩,Z3430⟩,⟨⟨Z615,(R Z5421 u93 93),Z615,Z615⟩,⟨Z1393,(R Z6268 u99 99),Z1393,Z1393⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7208 u99 99),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4462 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z5636 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R Z6548 u28 28),Z1756,Z1756⟩,⟨(R Z2876 u127 127),(R Z7696 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4818 u93 93) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z5860 u124 124),Z1082,Z1082⟩,⟨(R Z1974 u110 110),(R Z6754 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u63 Z3229 63)⟩,⟨⟨Z476,(R Z5243 u117 117),Z476,Z476⟩,⟨Z1232,Z6102,Z1232,Z1232⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6973,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u80 Z680 80),Z5447,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6368,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),(R Z7275 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4560 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R Z5700 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,(R Z6586 u108 108),Z1820,Z1820⟩,⟨Z2924,(R (R Z7744 u28 28) u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4881 u109 109) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5980,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z6843 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322⟩,⟨⟨Z493,(R Z5303 u117 117),Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6148,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z7017 u99 99),Z2253,Z2253⟩,Z3649⟩,⟨⟨(R u71 Z745 71),Z5494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6412 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2630,(R (R Z7358 u28 28) u108 108),Z2630,Z2630⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4260 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z785 80),(R (R Z5504 u117 117) u124 124),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6424 u99 99),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2640 116),(R Z7502 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4582 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z5715 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1829,(R Z6604 u99 99),Z1829,Z1829⟩,⟨(R u57 Z2945 57),(R (R Z7753 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4892 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z5992 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6851,Z2030,Z2030⟩,Z3328⟩,⟨⟨(R Z518 u43 43),(R Z5310 u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1322,Z6166,Z1322,Z1322⟩,⟨Z2258,(R Z7043 u28 28),Z2258,Z2258⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4344,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z805 80),(R (R Z5540 u93 93) u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u1 Z1674 1),(R Z6466 u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4696 u117 117),Z269,Z269⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5779 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1895,(R Z6644 u99 99),Z1895,Z1895⟩,⟨(R u121 Z2961 121),(R Z7798 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4971 u93 93) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,Z6028,Z1182,Z1182⟩,⟨Z2067,Z6888,Z2067,Z2067⟩,Z3386⟩,⟨⟨(R u80 Z577 80),(R Z5380 u124 124),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1378,Z6224,Z1378,Z1378⟩,⟨(R u63 Z2409 63),(R Z7136 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4408 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R (R Z5581 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,Z6516,Z1739,Z1739⟩,⟨(R u63 Z2830 63),(R Z7633 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4777,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1047,(R Z5843 u117 117),Z1047,Z1047⟩,⟨Z1951,Z6708,Z1951,Z1951⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z454,(R Z5049 u124 124),Z454,Z454⟩,⟨(R u84 Z1215 84),Z6070,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2089 57),Z6918,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3488⟩,⟨⟨(R Z646 u93 93),(R (R Z5429 u93 93) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1426,(R Z6280 u108 108),Z1426,Z1426⟩,⟨(R u80 Z2500 80),Z7227,(R u80 Z2500 80),(R u80 Z2500 80)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4492,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z5650 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1761,(R Z6558 u28 28),Z1761,Z1761⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7715 u99 99),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),Z4842,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,Z5954,Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R Z6769 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z482,(R Z5266 u124 124),Z482,Z482⟩,⟨(R u57 Z1245 57),Z6122,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6993 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3547⟩,⟨⟨(R u7 Z716 7),Z5468,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1560 63),Z6380,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7309,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4284 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z791 80),(R (R Z5513 u93 93) u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u80 Z1638 80),(R Z6434 u108 108),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2652,(R (R Z7527 u28 28) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4630 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R Z5743 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1856 116),Z6612,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2949 121),(R (R Z7763 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4901 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z6000,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6858,Z2044,Z2044⟩,Z3355⟩,⟨⟨(R u107 Z529 107),(R (R Z5336 u93 93) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1339 u94 94),Z6184,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2262,(R Z7058 u28 28),Z2262,Z2262⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4358,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z809 80),(R (R Z5561 u93 93) u109 109),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1703 65),(R Z6480 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7590 u28 28) u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,(R (R Z4714 u117 117) u124 124),Z288,Z288⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5786 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1919 u109 109),Z6656,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7812 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4992,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z6036,Z1197,Z1197⟩,⟨Z2071,Z6892,Z2071,Z2071⟩,Z3413⟩,⟨⟨(R u80 Z584 80),(R Z5401 u124 124),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1385,Z6248,Z1385,Z1385⟩,⟨(R u107 Z2432 107),(R (R Z7154 u99 99) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4422,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z5591,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6532,Z1746,Z1746⟩,⟨(R u63 Z2842 63),(R Z7651 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4791 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),(R (R Z5848 u117 117) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1960,Z6735,Z1960,Z1960⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z462,(R Z5208 u93 93),Z462,Z462⟩,⟨Z1222,Z6080,Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z6922 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498⟩,⟨⟨Z652,(R Z5435 u109 109),Z652,Z652⟩,⟨(R u84 Z1434 84),Z6352,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),(R Z7244 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4508 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z5668 u117 117),Z908,Z908⟩,⟨(R Z1787 u43 43),Z6572,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2910 116),(R Z7735 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4857 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z5962,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z6808 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3306 126)⟩,⟨⟨Z486,(R Z5287 u109 109),Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z6130 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2234 107),(R (R Z6997 u28 28) u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3632⟩,⟨⟨(R u7 Z723 7),(R Z5483 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1566 63),Z6392,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2598 116),(R Z7333 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z797 80),(R Z5518 u93 93),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1651 80),Z6448,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7538,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4640 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5766 u109 109) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6628,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2953 121),(R Z7772 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4940,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1165 71),Z6008,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,(R (R Z6865 u99 99) u108 108),Z2054,Z2054⟩,Z3373⟩,⟨⟨Z546,(R Z5350 u124 124),Z546,Z546⟩,⟨Z1358,(R Z6196 u28 28),Z1358,Z1358⟩,⟨(R Z2267 u43 43),(R Z7097 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4384 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R Z5568 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R Z6496 u28 28),Z1718,Z1718⟩,⟨(R u126 Z2813 126),(R Z7594 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z292,(R Z4723 u124 124),Z292,Z292⟩,⟨Z1025,(R Z5829 u109 109),Z1025,Z1025⟩,⟨(R (R Z1923 u109 109) u117 117),Z6672,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7827 u99 99) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z5016,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1204 u20 20),Z6052,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2076,Z6896,Z2076,Z2076⟩,Z3425⟩,⟨⟨Z602,(R Z5415 u124 124),Z602,Z602⟩,⟨Z1390,Z6260,Z1390,Z1390⟩,⟨Z2459,Z7176,Z2459,Z2459⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4455 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R Z5615 u124 124),Z882,Z882⟩,⟨Z1752,(R (R Z6542 u28 28) u99 99),Z1752,Z1752⟩,⟨(R (R Z2873 u117 117) u127 127),Z7659,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4800,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5855 u124 124),Z1076,Z1076⟩,⟨Z1969,(R Z6744 u108 108),Z1969,Z1969⟩,(R u126 Z3201 126)⟩,⟨⟨Z470,(R Z5230 u93 93),Z470,Z470⟩,⟨(R u84 Z1226 84),(R Z6088 u108 108),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2136,(R Z6964 u99 99),Z2136,Z2136⟩,Z3505⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5440,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6360,Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R Z7268 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4060⟩⟩,⟨⟨⟨Z163,(R Z4545 u124 124),Z163,Z163⟩,⟨Z935,(R Z5696 u124 124),Z935,Z935⟩,⟨(R Z1791 u43 43),Z6580,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2920,(R (R Z7741 u28 28) u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z332 71),Z4863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u94 94),Z5974,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6839 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨Z490,(R Z5296 u124 124),Z490,Z490⟩,⟨(R u121 Z1277 121),Z6138,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z7005 u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,Z3644⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5490 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1585,Z6406,Z1585,Z1585⟩,⟨Z2611,(R Z7353 u28 28),Z2611,Z2611⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z801 80),(R Z5527 u93 93),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1663 1),(R Z6456 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7567,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z247,(R Z4686 u124 124),Z247,Z247⟩,⟨(R u84 Z1007 84),(R Z5772 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,(R Z6636 u99 99),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z7779 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4952 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z6016 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R Z6880 u108 108),Z2059,Z2059⟩,Z3380⟩,⟨⟨Z561,(R Z5371 u124 124),Z561,Z561⟩,⟨Z1372,Z6212,Z1372,Z1372⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7128 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4402 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),(R (R Z5575 u93 93) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1729,(R Z6506 u99 99),Z1729,Z1729⟩,⟨(R Z2821 u117 117),(R Z7613 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z296,Z4746,Z296,Z296⟩,⟨Z1038,(R (R Z5835 u109 109) u124 124),Z1038,Z1038⟩,⟨Z1931,Z6688,Z1931,Z1931⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z443,(R Z5040 u124 124),Z443,Z443⟩,⟨(R Z1208 u20 20),(R Z6062 u28 28),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2080,Z6901,Z2080,Z2080⟩,Z3441⟩,⟨⟨Z620,(R (R Z5423 u93 93) u109 109),Z620,Z620⟩,⟨Z1421,Z6270,Z1421,Z1421⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z7211 u108 108),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4472,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5641 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1757,(R Z6550 u28 28),Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7698 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4822 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5863 u117 117),Z1088,Z1088⟩,⟨(R Z1975 u110 110),Z6756,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u63 Z3230 63)⟩,⟨⟨Z478,(R Z5245 u124 124),Z478,Z478⟩,⟨Z1235,Z6108,Z1235,Z1235⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6976,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨Z683,(R Z5452 u124 124),Z683,Z683⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6370,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z7283 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4082⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4564,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,(R (R Z5703 u117 117) u124 124),Z943,Z943⟩,⟨Z1822,(R Z6588 u108 108),Z1822,Z1822⟩,⟨Z2928,(R Z7747 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z337 7),Z4883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3323⟩,⟨⟨Z499,Z5304,Z499,Z499⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6150,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R (R Z7018 u99 99) u108 108),Z2254,Z2254⟩,Z3651⟩,⟨⟨(R u71 Z746 71),Z5496,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6416,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2631,(R Z7366 u108 108),Z2631,Z2631⟩,(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4266,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z787 80),(R Z5506 u124 124),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6428,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2643 116),Z7503,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4583 u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z969,(R (R Z5730 u109 109) u124 124),Z969,Z969⟩,⟨Z1831,Z6606,Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4895,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5994,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,(R Z6852 u108 108),Z2036,Z2036⟩,Z3351⟩,⟨⟨(R Z519 u43 43),(R Z5323 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1328,Z6168,Z1328,Z1328⟩,⟨Z2259,Z7044,Z2259,Z2259⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4354 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z806 80),(R (R Z5547 u93 93) u117 117),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u65 Z1692 65),(R Z6468 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,(R Z7581 u99 99),Z2738,Z2738⟩⟩,⟨⟨Z270,Z4700,Z270,Z270⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5780,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1897,(R Z6650 u99 99),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R (R Z7799 u99 99) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4977 u93 93) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,Z6030,Z1184,Z1184⟩,⟨Z2068,Z6889,Z2068,Z2068⟩,Z3388⟩,⟨⟨(R u80 Z578 80),(R (R Z5395 u109 109) u124 124),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1379,Z6232,Z1379,Z1379⟩,⟨(R u63 Z2415 63),(R Z7141 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4409 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z6518 u108 108),Z1740,Z1740⟩,⟨(R u63 Z2833 63),Z7634,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4782 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,Z5844,Z1049,Z1049⟩,⟨Z1953,Z6713,Z1953,Z1953⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z456,(R (R Z5052 u117 117) u124 124),Z456,Z456⟩,⟨Z1217,Z6072,Z1217,Z1217⟩,⟨(R u57 Z2100 57),Z6919,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3489⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5431,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u84 Z1428 84),Z6284,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7228 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R Z5659 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1762,(R Z6560 u28 28),Z1762,Z1762⟩,⟨(R u116 Z2905 116),(R Z7723 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4847 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,Z5956,Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z6772 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z483,Z5270,Z483,Z483⟩,⟨(R u57 Z1248 57),Z6124,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u110 110),(R (R Z6994 u28 28) u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R Z5469 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1562 63),Z6382,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7320,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4288,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z794 80),(R Z5515 u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1640 80),(R Z6436 u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2657,Z7531,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4632 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5745 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1857,(R Z6614 u108 108),Z1857,Z1857⟩,⟨(R u121 Z2950 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4929 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1158 71),(R Z6002 u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R Z6859 u108 108),Z2047,Z2047⟩,Z3357⟩,⟨⟨(R u107 Z535 107),(R (R Z5338 u93 93) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1340 u94 94),Z6188,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2263 u43 43),Z7083,(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4362 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z810 80),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u65 Z1704 65),Z6484,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7591 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,(R (R Z4715 u117 117) u124 124),Z289,Z289⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5821 u109 109) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1920 u117 117),(R Z6660 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7823 u99 99) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5000 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z6040,Z1198,Z1198⟩,⟨Z2072,Z6893,Z2072,Z2072⟩,Z3415⟩,⟨⟨(R u80 Z589 80),(R Z5406 u124 124),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1386,Z6252,Z1386,Z1386⟩,⟨(R u107 Z2434 107),(R Z7155 u99 99),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4430,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5596 u124 124),Z859,Z859⟩,⟨Z1749,(R Z6534 u28 28),Z1749,Z1749⟩,⟨Z2848,Z7652,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z309 7),Z4794,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5850 u124 124),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1962,(R Z6738 u28 28),Z1962,Z1962⟩,(R u126 Z3195 126)⟩,⟨⟨Z465,(R Z5218 u117 117),Z465,Z465⟩,⟨Z1223,Z6082,Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z6923,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500⟩,⟨⟨Z657,Z5437,Z657,Z657⟩,⟨(R u84 Z1437 84),Z6354,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2515 57),(R Z7248 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4528,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z5670 u124 124),Z909,Z909⟩,⟨Z1788,(R Z6574 u99 99),Z1788,Z1788⟩,⟨(R u116 Z2911 116),(R Z7736 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4860 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),Z5964,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R Z6811 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z487,(R (R Z5288 u109 109) u117 117),Z487,Z487⟩,⟨(R u121 Z1270 121),(R Z6132 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z7000 u28 28),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,Z3633⟩,⟨⟨(R u7 Z725 7),(R (R Z5484 u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1569 63),Z6398,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u116 Z2599 116),Z7334,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4316 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z798 80),(R (R Z5519 u93 93) u124 124),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1652 80),Z6450,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2698 116),(R Z7547 u99 99),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4644 u109 109) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1004 84),Z5768,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z6630 u99 99),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z7775,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4944 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1167 71),Z6010,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z6866 u99 99),Z2055,Z2055⟩,Z3375⟩,⟨⟨Z548,Z5353,Z548,Z548⟩,⟨Z1361,Z6200,Z1361,Z1361⟩,⟨Z2310,Z7107,Z2310,Z2310⟩,Z3752⟩⟩,⟨⟨⟨Z35,(R (R Z4390 u93 93) u109 109),Z35,Z35⟩,⟨(R u1 Z819 1),(R Z5569 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,Z6500,Z1723,Z1723⟩,⟨(R u126 Z2815 126),(R Z7596 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,Z4739,Z293,Z293⟩,⟨Z1027,(R (R Z5830 u109 109) u124 124),Z1027,Z1027⟩,⟨Z1924,(R Z6674 u108 108),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7843 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z5018,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),Z6056,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2077,(R Z6897 u108 108),Z2077,Z2077⟩,Z3427⟩,⟨⟨Z606,(R Z5419 u93 93),Z606,Z606⟩,⟨Z1391,Z6264,Z1391,Z1391⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7178 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4456 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z5627 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1753,(R (R Z6544 u28 28) u99 99),Z1753,Z1753⟩,⟨(R Z2874 u117 117),(R Z7691 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4811 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5857 u117 117),Z1077,Z1077⟩,⟨(R Z1971 u110 110),Z6745,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨Z472,(R (R Z5231 u93 93) u117 117),Z472,Z472⟩,⟨(R u84 Z1227 84),Z6092,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2151,Z6971,Z2151,Z2151⟩,Z3506⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5441 u124 124),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6362 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z7273 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4064⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4546 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z5698 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z6582,Z1818,Z1818⟩,⟨(R u116 Z2921 116),(R Z7742 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4865,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u94 94),Z5976,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z6840 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3320⟩,⟨⟨Z491,Z5300,Z491,Z491⟩,⟨(R Z1282 u93 93),(R Z6142 u99 99),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z7008,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,Z3645⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5491,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1600 u93 93),Z6408,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2613,(R Z7356 u28 28),Z2613,Z2613⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4332,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z802 80),(R (R Z5530 u93 93) u124 124),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u1 Z1666 1),Z6460,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7568 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z261,(R Z4687 u124 124),Z261,Z261⟩,⟨(R u84 Z1008 84),Z5774,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1888,(R (R Z6638 u99 99) u108 108),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z7781 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4953,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z6018,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z6884,Z2061,Z2061⟩,Z3382⟩,⟨⟨(R u80 Z573 80),(R Z5374 u109 109),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1373,Z6216,Z1373,Z1373⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7129 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4405 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R Z5577 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z6508 u99 99),Z1734,Z1734⟩,⟨Z2825,(R (R Z7614 u99 99) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z297,(R Z4749 u124 124),Z297,Z297⟩,⟨Z1041,Z5838,Z1041,Z1041⟩,⟨Z1937,(R Z6692 u108 108),Z1937,Z1937⟩,(R u57 Z3033 57)⟩,⟨⟨Z446,(R Z5045 u124 124),Z446,Z446⟩,⟨(R u84 Z1209 84),(R Z6064 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,Z6905,Z2081,Z2081⟩,Z3443⟩,⟨⟨Z621,(R Z5425 u93 93),Z621,Z621⟩,⟨(R u84 Z1422 84),Z6272,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2488,(R Z7217 u28 28),Z2488,Z2488⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4474,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z895,(R Z5643 u117 117),Z895,Z895⟩,⟨Z1758,(R Z6552 u28 28),Z1758,Z1758⟩,⟨Z2878,Z7704,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4824 u93 93) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5864 u117 117) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1976 u110 110),(R Z6757 u99 99),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u63 Z3231 63)⟩,⟨⟨Z479,Z5248,Z479,Z479⟩,⟨(R u57 Z1239 57),Z6114,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6983,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3524⟩,⟨⟨(R u80 Z689 80),Z5459,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1553,Z6372,Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z7287 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4084⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4576 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),(R Z5705 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1823,Z6592,Z1823,Z1823⟩,⟨(R u57 Z2939 57),(R (R Z7749 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4884,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5986,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6847 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3324⟩,⟨⟨Z514,(R Z5305 u124 124),Z514,Z514⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6152,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2255,(R Z7019 u99 99),Z2255,Z2255⟩,Z3661⟩,⟨⟨(R u71 Z748 71),(R Z5497 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),Z6418,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,Z7489,Z2632,Z2632⟩,Z4244⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34741 ok34741)
