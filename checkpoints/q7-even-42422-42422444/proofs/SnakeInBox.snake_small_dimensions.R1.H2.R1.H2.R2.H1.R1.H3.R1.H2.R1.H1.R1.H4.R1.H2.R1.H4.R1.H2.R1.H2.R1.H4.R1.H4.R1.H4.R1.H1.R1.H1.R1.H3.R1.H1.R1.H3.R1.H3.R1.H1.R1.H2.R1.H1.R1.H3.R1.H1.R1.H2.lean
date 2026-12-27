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
private def s26035 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265042148516679974936) (lf 57349) (lf 57349)) (node (lf 15100747921) (lf 134699570216972) (lf 15100747921) (lf 15100747921)) (lf 117111747289283) (lf 1080995317645164718)) (node (node (lf 13490135177) (lf 94566053789740) (lf 13490135177) (lf 13490135177)) (node (lf 1450149) (lf 134704133767248) (lf 1450149) (lf 1450149)) (lf 130305886822541) (lf 7919616062)) (node (node (lf 14026940553) (lf 8265060179407863906358) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 792710504929165324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1744981) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 1008922871206723668) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526453) (lf 792724798580326438) (lf 12953526453) (lf 12953526453)) (lf 6778806339) (lf 100064618807350))) (node (node (node (lf 1597573) (lf 1008889887468552216) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 134700509741082) (lf 11476967587) (lf 11476967587)) (lf 8412670172896167501956) (lf 132507057660081)) (node (node (lf 81000834017453136196747268) (lf 819754095341912116) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 783720904639398026) (lf 675614716802023432) (lf 783720904639398026) (lf 783720904639398026)) (lf 14027448523) (lf 3227913)) (node (node (lf 14161240211) (lf 1035927977907241014) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 7453277320681902964756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 135254830104726) (lf 3342673)) (node (node (lf 1269787) (lf 1080980466855444564) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 792726998811541546) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 1080980467862077524))) (node (node (node (lf 4630585349) (lf 954848888949997596) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 1103478677137915946) (lf 12148056227) (lf 12148056227)) (lf 48933703852041) (lf 2023651)) (node (node (lf 385035) (lf 918833287144243252) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 882780298453483528) (lf 130303739076749) (lf 130303739076749)) (lf 123709085573325) (lf 3178773)) (node (node (lf 86321931657363) (lf 7822338331533634011208) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557179428) (lf 747680006213517334) (lf 3557179428) (lf 3557179428)) (lf 12691900403601361141784) (lf 810731505138958360)) (node (node (lf 10537312397) (lf 123153356243040) (lf 10537312397) (lf 10537312397)) (node (lf 532528) (lf 999906881764573252) (lf 532528) (lf 532528)) (lf 16175128805) (lf 125353654681700))) (node (node (node (lf 1105927) (lf 810742498980167724) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109417990) (lf 134706147819630) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1679437) (lf 7986798647)) (node (node (lf 1433759) (lf 1008905279691817012) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 828743704692031500) (lf 7449600047) (lf 7449600047)) (lf 8265082710607389065360) (lf 3162407)) (node (node (lf 7822230218758660702340) (lf 1026930674257133640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 882806692369694746) (lf 105015777091751) (lf 105015777091751)) (lf 15101321375) (lf 1008900883859898412)) (node (node (lf 12819095703) (lf 134702523547656) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 107758045675588) (lf 15235326147) (lf 15235326147)) (lf 58830449360938) (lf 7822194189957278826520)))) (node (node (node (node (lf 548869) (lf 954846689926742040) (lf 548869) (lf 548869)) (node (lf 1008893188419813520) (lf 1103472078591655956) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 125907840344261) (lf 1974385)) (node (node (lf 352267) (lf 1026915281094344748) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 630578720528236552) (lf 12416589961) (lf 12416589961)) (lf 1062962225558880396) (lf 17248821441)) (node (node (lf 1204243) (lf 8486457137089800208438) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 936849886958714892) (lf 106114751783085) (lf 106114751783085)) (lf 48384216547348) (lf 3162439)) (node (node (lf 48929945346057) (lf 8412724220483030745172) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 909828290939273254) (lf 864792845495992472) (lf 864792845495992472)) (lf 7181459491) (lf 918844284475113544))) (node (node (node (lf 1597575) (lf 1035911485232824344) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1103475378200330276) (lf 12013854883) (lf 12013854883)) (lf 12027736546106405347334) (lf 9445818464107209818288)) (node (node (lf 95118293049477) (lf 864790091615698996) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 828753600028393480) (lf 24741897609229) (lf 24741897609229)) (lf 16040714443) (lf 3178765)) (node (node (lf 29139004465171) (lf 8265042170506912530496) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 101165002588180) (lf 3557187603) (lf 3557187603)) (lf 53332287332425) (lf 3277145)) (node (node (lf 10671595675) (lf 123153356161114) (lf 10671595675) (lf 10671595675)) (node (lf 12953575607) (lf 855780690921766960) (lf 12953575607) (lf 12953575607)) (lf 9003074083391570215076) (lf 116557561659476))) (node (node (node (lf 2483200005) (lf 85769021243420) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 134702523875376) (lf 12148121765) (lf 12148121765)) (lf 14027399305) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 8412670159695316156468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 936823494653034504) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132506252353743) (lf 3211543)) (node (node (lf 117108525670547) (lf 8265096218100487585864) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 936849887629803542) (lf 101716973740181) (lf 101716973740181)) (lf 51683154083914) (lf 954846693215076376)) (node (node (lf 4228112411) (lf 125352379498596) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 122058139484230) (lf 17248559295) (lf 17248559295)) (lf 1974503) (lf 9060679786))) (node (node (node (lf 581639) (lf 864785694508711980) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 134702925807678) (lf 15503515811) (lf 15503515811)) (lf 44535388872717) (lf 8121139288)) (node (node (lf 1187857) (lf 1026919678201331764) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 7453151215494289850380) (lf 16040468655) (lf 16040468655)) (lf 8855446076609772716176) (lf 3309863)) (node (node (lf 30238650343447) (lf 954875277229064268) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 765702102512386084) (lf 105015642841239) (lf 105015642841239)) (lf 53332622901328) (lf 900818890580885556)) (node (node (lf 12953313437) (lf 1103492968507588616) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 114355115524166) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 7822230218754297856024)))) (node (node (node (node (lf 286739) (lf 954846691000483864) (lf 286739) (lf 286739)) (node (lf 1008911880117485712) (lf 1103486372243030036) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 117111747289221) (lf 62129789599792)) (node (node (lf 1400971) (lf 94566053920812) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 7674512142180183867400) (lf 828759099600830600) (lf 828759099600830600)) (lf 5436465223) (lf 3195139)) (node (node (lf 10134659219) (lf 100063611928630) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 936825693676290060) (lf 12953460909) (lf 12953460909)) (lf 134154714497220) (lf 3293511)) (node (node (lf 84122774184073) (lf 1008922872817385556) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752142506) (lf 1071957877524906022) (lf 12752142506) (lf 12752142506)) (lf 15504007363) (lf 1026930675532202056))) (node (node (node (lf 1335443) (lf 7379508363183486566428) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 134701180829732) (lf 1351717) (lf 1351717)) (lf 48933166964805) (lf 811091)) (node (node (lf 6346382602072256233604) (lf 8265042163909842763828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741830492172) (lf 792708305905909768) (lf 24741830492172) (lf 24741830492172)) (lf 62127843418185) (lf 3293453)) (node (node (lf 29138736029701) (lf 954868681233039424) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 81369766608916) (lf 12148170899) (lf 12148170899)) (lf 48933972287513) (lf 3252619)) (node (node (lf 15944730714125) (lf 126451891093594) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 999895880608301104) (lf 106115691372703) (lf 106115691372703)) (lf 531485236082262054) (lf 9329115226))) (node (node (node (lf 10000343173) (lf 8855464061865049227292) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 134701986283568) (lf 15369412773) (lf 15369412773)) (lf 99739700883462732043010058) (lf 2007253)) (node (node (lf 1433745) (lf 1008905279020679220) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 8781587002582412951560) (lf 3288719399) (lf 3288719399)) (lf 132506252353741) (lf 3326231)) (node (node (lf 117108257235077) (lf 1008916274136957000) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319124) (lf 82469278236694) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1826911) (lf 83570936971271)) (node (node (lf 6375858207) (lf 131949449314410) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 114361558040656) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1876169) (lf 131949449314315))) (node (node (node (lf 9739988966106397196292) (lf 918828889097732140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 134703328460868) (lf 11879637157) (lf 11879637157)) (lf 43985633050636) (lf 2105589)) (node (node (lf 3288473609) (lf 1035926878395613236) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 5704933395) (lf 3244331)) (node (node (lf 10256632915856673923078) (lf 112158239834188) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 855774093852000292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 141302345490641) (lf 1008905281906409524)) (node (node (lf 15101075615) (lf 1103512759717183496) (lf 15101075615) (lf 15101075615)) (node (lf 55530505183301) (lf 999913472794493008) (lf 55530505183301) (lf 55530505183301)) (lf 62129856929895) (lf 810731503863889944)))) (node (node (node (node (lf 1106053) (lf 8412724187497681911832) (lf 1106053) (lf 1106053)) (node (lf 3422855203) (lf 1103512760522489876) (lf 3422855203) (lf 3422855203)) (lf 7822338331541218279556) (lf 16175194321)) (node (node (lf 42334217805837) (lf 7822239241346715402292) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736874783047434250) (lf 828744803935240200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 6375989323) (lf 3293443)) (node (node (lf 10403111059) (lf 1008906380142968886) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 7453223277486374420500) (lf 132503030833297) (lf 132503030833297)) (lf 14967005335) (lf 3244363)) (node (node (lf 101715094462601) (lf 8855473099850629562452) (lf 101715094462601) (lf 101715094462601)) (node (lf 104465551409306) (lf 999890383050162214) (lf 104465551409306) (lf 104465551409306)) (lf 6778798148) (lf 109960223457352))) (node (node (node (lf 1089541) (lf 864776898415689756) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 134702523793446) (lf 55528894275589) (lf 55528894275589)) (lf 48933166964745) (lf 2023669)) (node (node (lf 7527046286980775231620) (lf 900818889574252596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 101164197281800) (lf 95119232770189) (lf 95119232770189)) (lf 101553901283135817486237712) (lf 3244303)) (node (node (lf 46732801122309) (lf 1026926276210622528) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466531) (lf 1071938082557329428) (lf 1466531) (lf 1466531)) (lf 66526963769369) (lf 702645113813434392)) (node (node (lf 1946320908) (lf 1026943867457142880) (lf 1946320908) (lf 1946320908)) (node (lf 1581121) (lf 1071953475720118320) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 123153356161035))) (node (node (node (lf 13221601413) (lf 1080949680529866780) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 134703731900490) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 927853687049044106) (lf 8121147495)) (node (node (lf 1695883) (lf 1080962874132348980) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 6051198665889813790732) (lf 4228243499) (lf 4228243499)) (lf 123709085524113) (lf 3277083)) (node (node (lf 117110136283269) (lf 8486511190180933402696) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 1071939182068957206) (lf 34638307680295) (lf 34638307680295)) (lf 6376087631) (lf 954848891969896476)) (node (node (lf 1826975) (lf 1103466580228128776) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 936853181466984510) (lf 5033746499) (lf 5033746499)) (lf 61030076604459) (lf 702645110793535512))) (node (node (node (lf 9740205143287027277830) (lf 954857686116761644) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450151) (lf 134705073340486) (lf 1450151) (lf 1450151)) (lf 112713566560397) (lf 7986864223)) (node (node (lf 1187981) (lf 7822320307239519846454) (lf 1187981) (lf 1187981)) (node (lf 62126769446959) (lf 828753600296828940) (lf 62126769446959) (lf 62126769446959)) (lf 14295916739) (lf 3244337)) (node (node (lf 10671562903) (lf 1026932873280389196) (lf 10671562903) (lf 10671562903)) (node (lf 101717107974297) (lf 936838888352776228) (lf 101717107974297) (lf 101717107974297)) (lf 140752589668560) (lf 98965375615028)) (node (node (lf 12953297041) (lf 1103478675124649996) (lf 12953297041) (lf 12953297041)) (lf 97926681079912863791333380) (lf 7449960551) (lf 864774699392434200))))) (node (node (node (node (node (lf 90117) (lf 900803495471939608) (lf 90117) (lf 90117)) (node (lf 15101075609) (lf 1103496267310956556) (lf 15101075609) (lf 15101075609)) (lf 125907840311491) (lf 131957436039342)) (node (node (lf 7379382255801213173892) (lf 1008900881645305900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 134706147213400) (lf 12416491657) (lf 12416491657)) (lf 1062963875027697860) (lf 7382745150)) (node (node (lf 1450129) (lf 918834387595395126) (lf 1450129) (lf 1450129)) (node (lf 11216124835161333678096) (lf 792710506137124876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 48933972369429) (lf 3178821)) (node (node (lf 1253401) (lf 1026937269984641108) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 855785095410728998) (lf 106115288703129) (lf 106115288703129)) (lf 7181492323) (lf 954868683179196480))) (node (node (node (lf 1138823) (lf 1026904285038542872) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 1103492969715548186) (lf 12013838499) (lf 12013838499)) (lf 12027628456416746422278) (lf 17248952529)) (node (node (lf 95118293082253) (lf 819754096281436212) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 693629114103578632) (lf 1417261) (lf 1417261)) (lf 14966989007) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 100063612059702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 882806691967041556) (lf 1466419) (lf 1466419)) (lf 16510501014) (lf 3178841)) (node (node (lf 10404098780955983101962) (lf 1026943867054456922) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228309039) (lf 8781559999676346351658) (lf 4228309039) (lf 4228309039)) (lf 15906676901) (lf 116556286296071))) (node (node (node (lf 1409392645) (lf 8412670146501176623132) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 134702523826218) (lf 15369281699) (lf 15369281699)) (lf 14027399365) (lf 2023635)) (node (node (lf 385031) (lf 918833288083767348) (lf 385031) (lf 385031)) (node (lf 792728653582860428) (lf 7674728314962298044424) (lf 792728653582860428) (lf 792728653582860428)) (lf 132505178595533) (lf 3195157)) (node (node (lf 99516071190675) (lf 8265060189303468556360) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557179412) (lf 747680007421476886) (lf 3557179412) (lf 3557179412)) (lf 12691900407449987383320) (lf 900803497418096664)) (node (node (lf 86321998758028) (lf 1080987063925211232) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691389105) (lf 1071964475802632260) (lf 106115691389105) (lf 106115691389105)) (lf 15504023753) (lf 126452897874022))) (node (node (node (lf 73735) (lf 8264961094718503436332) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 134702925660222) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535388921925) (lf 2023655)) (node (node (lf 1695903) (lf 8855446060660679245876) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 7010429357724455305228) (lf 11879702699) (lf 11879702699)) (lf 8855378520966094717072) (lf 3211559)) (node (node (lf 7822230220957683957892) (lf 1035937873511891016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 828753601907441700) (lf 105015777091735) (lf 105015777091735)) (lf 123160269275294) (lf 94566053412871)) (node (node (lf 14966579351) (lf 1103486371437723656) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 999906875724578884) (lf 14161633475) (lf 14161633475)) (lf 16175177957) (lf 8264916047727113371672)))) (node (node (node (node (lf 155659) (lf 8265096191712208519192) (lf 155659) (lf 155659)) (node (lf 1008911880251736216) (lf 1103473178103300116) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 112713432342661) (lf 62129856716849)) (node (node (lf 614411) (lf 8855473077860397006892) (lf 614411) (lf 614411)) (node (lf 1515697) (lf 6124985639985762959368) (lf 1515697) (lf 1515697)) (lf 1062963875027648652) (lf 141303352131776)) (node (node (lf 1543675923) (lf 954863183674900534) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 1071957875780075532) (lf 132503030849709) (lf 132503030849709)) (lf 46734747664404) (lf 3211591)) (node (node (lf 48929945329673) (lf 8486511196778003169364) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819259547) (lf 936849888703545382) (lf 12819259547) (lf 12819259547)) (lf 15504023779) (lf 954873081225707592))) (node (node (node (lf 1204363) (lf 83570937643032) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 1103478676735262756) (lf 12013887651) (lf 12013887651)) (lf 12027736546106338197510) (lf 974947)) (node (node (lf 112710479093893) (lf 864790092555223092) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 747672309632122888) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 3195149)) (node (node (lf 46732801122323) (lf 900825486644019264) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 1071957876316946452) (lf 12282405043) (lf 12282405043)) (lf 66526963769429) (lf 3318163)) (node (node (lf 10537361555) (lf 125351439925338) (lf 10537361555) (lf 10537361555)) (node (lf 12953575599) (lf 855780692129726512) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 8053800967))) (node (node (node (lf 4630683653) (lf 85769960767516) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 1103489672657010736) (lf 11611185285) (lf 11611185285)) (lf 114362699776136) (lf 1728691)) (node (node (lf 1187979) (lf 954862084163272756) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 74772696842248) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709085556937) (lf 3227927)) (node (node (lf 117110136283283) (lf 8412670170690432434248) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 101165136805910) (lf 99517816152213) (lf 99517816152213)) (lf 51683154083866) (lf 1035911486239457304)) (node (node (lf 6375596059) (lf 1080989262948466788) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 130854232637510) (lf 12953526449) (lf 12953526449)) (lf 1892553) (lf 8053932043))) (node (node (node (lf 1122439) (lf 7822320301741961707564) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 134703328313412) (lf 15503646887) (lf 15503646887)) (lf 43985633099844) (lf 991350)) (node (node (lf 1140957193) (lf 8855464075059188760628) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 7674512144379207122956) (lf 11745452199) (lf 11745452199)) (lf 1728595) (lf 3326247)) (node (node (lf 84022336846697872777953286) (lf 8265096220299510841420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 792723699068698660) (lf 105015642742935) (lf 105015642742935)) (lf 6510329944) (lf 954862086109429812)) (node (node (lf 15100797085) (lf 1103496267042521096) (lf 15100797085) (lf 15100797085)) (node (lf 46734412128323) (lf 999913472794427462) (lf 46734412128323) (lf 46734412128323)) (lf 15906676909) (lf 810731501850624024)))) (node (node (node (node (lf 548883) (lf 8855392002071987912728) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1103489670777962516) (lf 1335331) (lf 1335331)) (lf 125907840311429) (lf 16175194349)) (node (node (lf 1663115) (lf 1080958476622889004) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 666607517547266056) (lf 1400875) (lf 1400875)) (lf 6376005711) (lf 3227907)) (node (node (lf 10403094675) (lf 8486511180285328752694) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 76971720097804) (lf 11879686289) (lf 11879686289)) (lf 134154714497172) (lf 3342663)) (node (node (lf 101715094462613) (lf 1026937270387376212) (lf 101715094462613) (lf 101715094462613)) (node (lf 12752142490) (lf 855775194571587622) (lf 12752142490) (lf 12752142490)) (lf 15504007331) (lf 1035937874518523976))) (node (node (node (lf 1597587) (lf 810733700873879580) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 1103496268921569316) (lf 29140078338083) (lf 29140078338083)) (lf 40136939708425) (lf 811059)) (node (node (lf 7526974222789667537028) (lf 8486403092794760036404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299260428) (lf 792708307113869320) (lf 26391299260428) (lf 26391299260428)) (lf 62128917192781) (lf 3326221)) (node (node (lf 46732801155093) (lf 954868682172563520) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499315) (lf 999880487445512212) (lf 1499315) (lf 1499315)) (lf 66526426865689) (lf 3187075)) (node (node (lf 1946370068) (lf 8053932122) (lf 1946370068) (lf 1946370068)) (node (lf 12819292335) (lf 8781560002974881234992) (lf 12819292335) (lf 12819292335)) (lf 16040911075) (lf 1035951068658057312))) (node (node (node (lf 13221568645) (lf 1026906485001322524) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 134702926594110) (lf 99517413499013) (lf 99517413499013)) (lf 99740291179273090748661770) (lf 2007221)) (node (node (lf 1695889) (lf 1026919677798596660) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1071931485487562760) (lf 4228259887) (lf 4228259887)) (lf 123709085556881) (lf 3162395)) (node (node (lf 99516339626117) (lf 1080973869248626760) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 999881586957139990) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510338139) (lf 83571944390680)) (node (node (lf 1302683) (lf 1103458883646619656) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 1071971072872398928) (lf 1597507) (lf 1597507)) (lf 1974473) (lf 131950724448368))) (node (node (node (lf 79791760533807327459983364) (lf 918828890037256236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508069) (lf 134703730999366) (lf 12416508069) (lf 12416508069)) (lf 114912724082885) (lf 2105581)) (node (node (lf 5435957257) (lf 98964100431924) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 675616914617319436) (lf 16040452263) (lf 16040452263)) (lf 6107586627) (lf 3309867)) (node (node (lf 10256632915856606773254) (lf 1008918473831350348) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 855774095059959844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101321425) (lf 1026919680147488820)) (node (node (lf 10537345169) (lf 1103463281961631756) (lf 10537345169) (lf 10537345169)) (node (lf 55531042054213) (lf 1071971067906162768) (lf 55531042054213) (lf 55531042054213)) (lf 7584211051) (lf 7822239225953552613400)))) (node (node (node (node (lf 1138821) (lf 8486511163792654336024) (lf 1138821) (lf 1138821)) (node (lf 6644080675) (lf 134702523662358) (lf 6644080675) (lf 6644080675)) (lf 8412634141899923931268) (lf 141303419363537)) (node (node (lf 80999653353768227677749252) (lf 819754094268170292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 7231799291609604079624) (lf 11745468587) (lf 11745468587)) (lf 7449731147) (lf 3318163)) (node (node (lf 12013723795) (lf 8486529194683838267446) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 828753600833699860) (lf 12953460881) (lf 12953460881)) (lf 16577716375) (lf 3342667)) (node (node (lf 10268876937) (lf 1035944470581657684) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 8781559997477323096102) (lf 1564735) (lf 1564735)) (lf 6778798116) (lf 109960491892808))) (node (node (node (lf 872488965) (lf 7822320292945868685340) (lf 872488965) (lf 872488965)) (node (lf 10773132750418740527108) (lf 1103496269055787046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 48933703852101) (lf 2007267)) (node (node (lf 139275) (lf 918833286070501428) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 1071957875511640072) (lf 130303739125901) (lf 130303739125901)) (lf 101553901350691461298487312) (lf 3260687)) (node (node (lf 83417800140907063963435012) (lf 1035933475465379904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 738672806958759958) (lf 1466515) (lf 1466515)) (lf 66526426767385) (lf 702645114081869848)) (node (node (lf 10537361557) (lf 8855464099248444571744) (lf 10537361557) (lf 10537361557)) (node (lf 4362584112) (lf 909834889216999492) (lf 4362584112) (lf 4362584112)) (lf 131407143526567) (lf 125352379449351))) (node (node (node (lf 11074183301) (lf 810742496966901804) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 134704134553680) (lf 56628540203047) (lf 56628540203047)) (lf 113263389532298) (lf 8121147447)) (node (node (lf 1302663) (lf 98964100300852) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 6124985642184786214924) (lf 7449468971) (lf 7449468971)) (lf 132505178546321) (lf 3293467)) (node (node (lf 6641530511650192507012) (lf 1008916274808094792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 738675005982015514) (lf 34638307581975) (lf 34638307581975)) (lf 6376087583) (lf 954848892238331932)) (node (node (lf 10671579287) (lf 1103472077786349576) (lf 10671579287) (lf 10671579287)) (node (lf 6644392003) (lf 999903577189695550) (lf 6644392003) (lf 6644392003)) (lf 60480320979018) (lf 8486204919017992585240))) (node (node (node (lf 10268778629) (lf 954857687056285740) (lf 10268778629) (lf 10268778629)) (node (lf 1515687) (lf 134706147213382) (lf 1515687) (lf 1515687)) (lf 130306155323589) (lf 7449862207)) (node (node (lf 11879456909) (lf 8265042165009354391606) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 747674508655378444) (lf 62126769446957) (lf 62126769446957)) (lf 14295916691) (lf 3309873)) (node (node (lf 12282175639) (lf 1035940072535146572) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 828755801064947750) (lf 12953526455) (lf 12953526455)) (lf 1859683) (lf 1008906381149601846)) (node (node (lf 15100780689) (lf 134702523580428) (lf 15100780689) (lf 15100780689)) (lf 97926681115941660810297348) (lf 7449960495) (lf 7527172385566955733016))))) (node (node (node (node (node (lf 155653) (lf 900803496411463704) (lf 155653) (lf 155653)) (node (lf 15101075601) (lf 134699570364428) (lf 15101075601) (lf 15101075601)) (lf 125908377182403) (lf 1080995317645164718)) (node (node (lf 106507) (lf 1008900882584829996) (lf 106507) (lf 106507)) (node (lf 1515685) (lf 5460866824533992112136) (lf 1515685) (lf 1515685)) (lf 936861435992506508) (lf 17248952545)) (node (node (lf 1712273) (lf 954863182601158710) (lf 1712273) (lf 1712273)) (node (lf 11216124835161333661712) (lf 882806691430170636) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 48933972254741) (lf 3195205)) (node (node (lf 13745439023113) (lf 116555346821204) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 882806693175001126) (lf 12416622745) (lf 12416622745)) (lf 6913024067) (lf 1035933476472012864))) (node (node (node (lf 1204359) (lf 8855464059666025971736) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1103496268250480666) (lf 15235063971) (lf 15235063971)) (lf 98531217785703672605851654) (lf 16174948529)) (node (node (lf 112710479126669) (lf 7379562419573154644020) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 738665110377365512) (lf 26941055131685) (lf 26941055131685)) (lf 16040730831) (lf 3293449)) (node (node (lf 1220629) (lf 1080963974181027894) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 101165002440724) (lf 3691421747) (lf 3691421747)) (lf 16510599318) (lf 3211609)) (node (node (lf 85232590831888008332066826) (lf 1035951066443415642) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309023) (lf 8191291210914331230250) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 116557293224020))) (node (node (node (lf 2483134469) (lf 954848890963263516) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 1103489672254357546) (lf 99517413499043) (lf 99517413499043)) (lf 114912455598217) (lf 2023603)) (node (node (lf 385055) (lf 954862083089530932) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 882780299661443080) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709085573321) (lf 3227925)) (node (node (lf 117108257235091) (lf 918844283200045128) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140413874196) (lf 792716002487304214) (lf 29140413874196) (lf 29140413874196)) (lf 52232909840411) (lf 900803497686532120)) (node (node (lf 1302559) (lf 8855473108646722584676) (lf 1302559) (lf 1302559)) (node (lf 12953575609) (lf 114361557975110) (lf 12953575609) (lf 12953575609)) (lf 1892581) (lf 126453166309478))) (node (node (node (lf 188423) (lf 819749697295401004) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 1103492972131467326) (lf 11745419427) (lf 11745419427)) (lf 44535388921869) (lf 16577781943)) (node (node (lf 1695919) (lf 1008905280631341108) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 7231790286609372577804) (lf 11879702695) (lf 11879702695)) (lf 8855446076609906966672) (lf 3227943)) (node (node (lf 7822230220957885309060) (lf 109959216709704) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 747687702794911780) (lf 101717107859607) (lf 101717107859607)) (lf 1843297) (lf 94567060668460)) (node (node (lf 14966841503) (lf 1103489669972656136) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 936856480538820676) (lf 15235375299) (lf 15235375299)) (lf 16175177933) (lf 774702706844860440)))) (node (node (node (node (lf 286731) (lf 8412670144302153367576) (lf 286731) (lf 286731)) (node (lf 1008911880251736208) (lf 1103478675661520916) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 125908377215173) (lf 7584202832)) (node (node (lf 1155211) (lf 1035922480349102124) (lf 1155211) (lf 1155211)) (node (lf 1450121) (lf 828743704423596040) (lf 1450121) (lf 1450121)) (lf 1695823) (lf 3162371)) (node (node (lf 1812111379) (lf 954863184614424630) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 855760900920426508) (lf 12953460911) (lf 12953460911)) (lf 48384216432660) (lf 3227975)) (node (node (lf 48380189523988) (lf 1008922871877861460) (lf 48380189523988) (lf 48380189523988)) (node (lf 12819194011) (lf 101166210547750) (lf 12819194011) (lf 12819194011)) (lf 15369789635) (lf 954873081494143048))) (node (node (node (lf 1335435) (lf 1080947481506611224) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 134702523777060) (lf 15235113123) (lf 15235113123)) (lf 1646665) (lf 974931)) (node (node (lf 112711552835717) (lf 7822320306140008218676) (lf 112711552835717) (lf 112711552835717)) (node (lf 26391299309604) (lf 747672310840082440) (lf 26391299309604) (lf 26391299309604)) (lf 1712209) (lf 3244301)) (node (node (lf 29139004497941) (lf 918839885153534016) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482931) (lf 882786896731209748) (lf 1482931) (lf 1482931)) (lf 53332287332377) (lf 3342687)) (node (node (lf 711654513434574986) (lf 1080989262411497562) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575583) (lf 936845484885590064) (lf 12953575583) (lf 12953575583)) (lf 61029808136231) (lf 9060679770))) (node (node (node (lf 4630814725) (lf 8412724189696705167388) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 134701986136112) (lf 15369347237) (lf 15369347237)) (lf 1663051) (lf 1108019663920054450)) (node (node (lf 1187975) (lf 8855392017465150701620) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 999873890375745544) (lf 1433647) (lf 1433647)) (lf 132505178579145) (lf 3277079)) (node (node (lf 99516339658901) (lf 954873079279550536) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 882787996242837526) (lf 101716973625493) (lf 101716973625493)) (lf 51683154018330) (lf 83571944275992)) (node (node (lf 4228112407) (lf 126451891126374) (lf 4228112407) (lf 4228112407)) (node (lf 17248559289) (lf 936859785516154954) (lf 17248559289) (lf 17248559289)) (lf 16175112393) (lf 9329115242))) (node (node (node (lf 1237127) (lf 8265042159511796252716) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 1103492972534120516) (lf 127005875298467) (lf 127005875298467)) (lf 43985633099788) (lf 8121139288)) (node (node (lf 3288473613) (lf 1026919679140855860) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 666609716570521612) (lf 12819226795) (lf 12819226795)) (lf 6107603027) (lf 3162411)) (node (node (lf 10256524826167014998022) (lf 954875279242330188) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 792723700276658212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510329936) (lf 954862086377865268)) (node (node (lf 12953313433) (lf 134699301928968) (lf 12953313433) (lf 12953313433)) (node (lf 55530505150531) (lf 1071971067906097222) (lf 55530505150531) (lf 55530505150531)) (lf 15906480301) (lf 8264952076524132401176)))) (node (node (node (node (lf 548899) (lf 954846691940007960) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 134700107087892) (lf 2617548835) (lf 2617548835)) (lf 125908377182341) (lf 132507192107217)) (node (node (lf 1155085) (lf 7379517383576880857140) (lf 1155085) (lf 1155085)) (node (lf 58826892337187) (lf 8191020976244990836744) (lf 58826892337187) (lf 58826892337187)) (lf 7449747535) (lf 3252619)) (node (node (lf 12013707411) (lf 1008906379203444790) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 999876089399001100) (lf 16174686381) (lf 16174686381)) (lf 1098995421161226388) (lf 3162443)) (node (node (lf 10268893321) (lf 8855464092651374805076) (lf 10268893321) (lf 10268893321)) (node (lf 12752076954) (lf 936839987327451174) (lf 12752076954) (lf 12752076954)) (lf 1035953273856082082) (lf 109960491778120))) (node (node (node (lf 1597603) (lf 810733702887145500) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 134701180977188) (lf 55528894275619) (lf 55528894275619)) (lf 48933703852103) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 900818888634728500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 101164197134344) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192777) (lf 3162383)) (node (node (lf 29139004465157) (lf 105561170067520) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388643) (lf 936830092259754004) (lf 12282388643) (lf 12282388643)) (lf 66526963769417) (lf 3219847)) (node (node (lf 1946370060) (lf 131949449314394) (lf 1946370060) (lf 1946370060)) (node (lf 12819292319) (lf 936845485422542896) (lf 12819292319) (lf 12819292319)) (lf 15504007335) (lf 123154362876000))) (node (node (node (lf 10000375941) (lf 1035913684256079900) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 134703329247300) (lf 125905692565637) (lf 125905692565637)) (lf 113813212455107) (lf 2023543)) (node (node (lf 1302667) (lf 1035926877187555380) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 5534689831825006821388) (lf 7449485359) (lf 7449485359)) (lf 132505178579089) (lf 3195163)) (node (node (lf 117108525670533) (lf 109959216578632) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296204436) (lf 936831191771381782) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510338127) (lf 810733703893778460)) (node (node (lf 1302679) (lf 1103463281693196296) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 122058139484248) (lf 4765294659) (lf 4765294659)) (lf 131956832239816) (lf 7379400274593406222360))) (node (node (node (lf 9740205138888510980100) (lf 8265096202707324796972) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368229) (lf 134704133701702) (lf 1368229) (lf 1368229)) (lf 130306155323595) (lf 2007277)) (node (node (lf 5436219409) (lf 1080962874669400116) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 675616915825278988) (lf 16040583343) (lf 16040583343)) (lf 6107586579) (lf 3178801)) (node (node (lf 100615582834835) (lf 1008918474770874444) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 936838887815823396) (lf 106115288719541) (lf 106115288719541)) (lf 17248821471) (lf 98965107064884)) (node (node (lf 12953297049) (lf 1103464381473275916) (lf 12953297049) (lf 12953297049)) (lf 55531042086981) (lf 7584211047) (lf 819738703118647320)))) (node (node (node (node (lf 1204357) (lf 1008889886529028120) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 134700241453078) (lf 2886000675) (lf 2886000675)) (lf 8412670170696942895236) (lf 132507191877809)) (node (node (lf 81000833945388945089052676) (lf 8264961099116549947444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 675614715594063880) (lf 11611234467) (lf 11611234467)) (lf 6375989319) (lf 3178761)) (node (node (lf 14161207443) (lf 1026920777712959542) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 7453250299084138692628) (lf 16174817457) (lf 16174817457)) (lf 16510599378) (lf 3178833)) (node (node (lf 12416393365) (lf 1080980466318524500) (lf 12416393365) (lf 12416393365)) (node (lf 4362592311) (lf 936839987864404006) (lf 4362592311) (lf 4362592311)) (lf 55531914428452) (lf 112159246712908))) (node (node (node (lf 1409359877) (lf 900805695434719260) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 134701315194918) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 44535120437257) (lf 2007251)) (node (node (lf 139271) (lf 8265060178308352278580) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 855758700689211400) (lf 97318390243469) (lf 97318390243469)) (lf 101553901350691461298454544) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 105561170198592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 738672808166719510) (lf 1482805) (lf 1482805)) (lf 12691900407449987481672) (lf 774702707851493400)) (node (node (lf 10537361549) (lf 1026943868396666976) (lf 10537361549) (lf 10537361549)) (node (lf 532542) (lf 936856486981271620) (lf 532542) (lf 532542)) (lf 135805726941351) (lf 125353386246244))) (node (node (node (lf 13221666949) (lf 8264952087519248678956) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 16443179096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 112163810721930) (lf 974951)) (node (node (lf 1433735) (lf 8412724202890844700724) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (lf 132506252353681) (lf 3195173)) (node (node (lf 7822122132367603810436) (lf 8855446071655795523656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 828753601236353050) (lf 65424633159703) (lf 65424633159703)) (lf 12913153249393756454942) (lf 85770967646236)) (node (node (lf 12819095707) (lf 1103473177297993736) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 936853182003937342) (lf 13624713411) (lf 13624713411)) (lf 60480320978986) (lf 702645112806801432))) (node (node (node (lf 10268844169) (lf 1008900880974168108) (lf 10268844169) (lf 10268844169)) (node (lf 1368201) (lf 1103496271471706186) (lf 1368201) (lf 1368201)) (lf 114912724033677) (lf 7919747166)) (node (node (lf 14026940557) (lf 900819988146356278) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 765688908372852748) (lf 62126769446929) (lf 62126769446929)) (lf 1728707) (lf 3326257)) (node (node (lf 12282159251) (lf 112158239965260) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 8781415882289246978086) (lf 106115288719513) (lf 106115288719513)) (lf 6913040483) (lf 1035927978913873974)) (node (node (lf 15101075613) (lf 1103486371706159116) (lf 15101075613) (lf 15101075613)) (lf 112713432342723) (lf 131957436235982) (lf 7822320290746845429784))))) (node (node (node (node (node (lf 286725) (lf 918817894920978456) (lf 286725) (lf 286725)) (node (lf 864778000343957648) (lf 1103464382010146836) (lf 864778000343957648) (lf 864778000343957648)) (lf 117111747322053) (lf 131407076245678)) (node (node (lf 221195) (lf 1026915280154820652) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 630578719320277000) (lf 1351817) (lf 1351817)) (lf 1062963875027697804) (lf 17248952513)) (node (node (lf 14027202705) (lf 8265096208204882935862) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 909828289194442764) (lf 11879702701) (lf 11879702701)) (lf 48384216547396) (lf 3342661)) (node (node (lf 48929945346069) (lf 116556286345300) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 101166210400294) (lf 12953526425) (lf 12953526425)) (lf 7181459523) (lf 105562176946240))) (node (node (node (lf 1335431) (lf 1026904285978066968) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1103473179177041956) (lf 11476983971) (lf 11476983971)) (lf 12027736542807803314182) (lf 141303419117745)) (node (node (lf 112711552868493) (lf 8486367063997741006900) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 738665111585325064) (lf 26941055131661) (lf 26941055131661)) (lf 14966972619) (lf 3326217)) (node (node (lf 29138736029715) (lf 7822320312737077985344) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 936849887495585812) (lf 3557187619) (lf 3557187619)) (lf 135254830104726) (lf 3227993)) (node (node (lf 10404368998033136959498) (lf 123152416637018) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 936849889374634032) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 130307497435301) (lf 116556286296075))) (node (node (node (lf 4630618117) (lf 1026906483659063324) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 134701583482922) (lf 125905692565667) (lf 125905692565667)) (lf 13490495625) (lf 1859795)) (node (node (lf 647215) (lf 8265096207105371308084) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 909801896486158344) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132505178595529) (lf 3162391)) (node (node (lf 99516339626131) (lf 954873078205808712) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557064724) (lf 792716003695263766) (lf 3557064724) (lf 3557064724)) (lf 50033349713947) (lf 954846692946640920)) (node (node (lf 2080595991) (lf 1035953266674679908) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 12348751942) (lf 12953575601) (lf 12953575601)) (lf 16175128777) (lf 8053932039))) (node (node (node (lf 319495) (lf 819749698234925100) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 1103496270666399806) (lf 12282290339) (lf 12282290339)) (lf 42336231399437) (lf 2023607)) (node (node (lf 7600842271574581133446) (lf 8486529193584326639668) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 666609715362562060) (lf 12819243183) (lf 12819243183)) (lf 8855446076609906933904) (lf 3260711)) (node (node (lf 1237015) (lf 1080973869785677896) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 765702101304426532) (lf 135802102669463) (lf 135802102669463)) (lf 53332690018385) (lf 94567329103916)) (node (node (lf 10671595673) (lf 134699301781512) (lf 10671595673) (lf 10671595673)) (node (lf 1017928978064244931) (lf 999906875724726340) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 16175177901) (lf 7379508360984463310872)))) (node (node (node (node (lf 548875) (lf 8486457120597125791768) (lf 548875) (lf 548875)) (node (lf 1008911880251703440) (lf 134702523645972) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 125908377247941) (lf 7584202800)) (node (node (lf 1269899) (lf 1080958476085968940) (lf 1269899) (lf 1269899)) (node (lf 1515657) (lf 666607516339306504) (lf 1515657) (lf 1515657)) (lf 5436465227) (lf 3187075)) (node (node (lf 1812127763) (lf 1008906378532306998) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 909804095509413900) (lf 16174686383) (lf 16174686383)) (lf 117112149942421) (lf 3260743)) (node (node (lf 10268893333) (lf 8855446078252865290324) (lf 10268893333) (lf 10268893333)) (node (lf 12013887643) (lf 999900283486847014) (lf 12013887643) (lf 12013887643)) (lf 15369789603) (lf 109960223211592))) (node (node (node (lf 1597579) (lf 774704905868115996) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 1103489671851704356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 44535120453701) (lf 974899)) (node (node (lf 112711552966797) (lf 900818887560986676) (lf 112711552966797) (lf 112711552966797)) (node (lf 26391299309580) (lf 765686708141637640) (lf 26391299309580) (lf 26391299309580)) (lf 53331750395977) (lf 3260685)) (node (node (lf 46731190542357) (lf 8265096213702441074752) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 936830091722801172) (lf 12148170915) (lf 12148170915)) (lf 66526426865737) (lf 3285391)) (node (node (lf 1286173) (lf 125352379449434) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 96762929397808) (lf 106115691372719) (lf 106115691372719)) (lf 531485236082262086) (lf 8053800971))) (node (node (node (lf 9463472261) (lf 1008892086491807772) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 1103496269726875696) (lf 12148056197) (lf 12148056197)) (lf 58829979623499) (lf 2007269)) (node (node (lf 1302673) (lf 954862085102796852) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 936823495189987336) (lf 3288719403) (lf 3288719403)) (lf 114912724066449) (lf 3293463)) (node (node (lf 117108525703317) (lf 954873080219074632) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296319140) (lf 936831191234428950) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 50033282596890) (lf 83572212711448)) (node (node (lf 6375596055) (lf 1080990362460094566) (lf 6375596055) (lf 6375596055)) (node (lf 17248559281) (lf 111063023157322) (lf 17248559281) (lf 17248559281)) (lf 1974501) (lf 131950456012912))) (node (node (node (lf 1368199) (lf 900814491527741484) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1103496271069052996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 42336164282380) (lf 991320)) (node (node (lf 5435957261) (lf 8855473082258443518004) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 8191020978444014092300) (lf 16040452267) (lf 16040452267)) (lf 5704933443) (lf 3195179)) (node (node (lf 10256632912558071889926) (lf 1008918473160212556) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 101166076330020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510280784) (lf 1008905281637974068)) (node (node (lf 15100797081) (lf 1103503963624030216) (lf 15100797081) (lf 15100797081)) (node (lf 46734412161093) (lf 122052099637318) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 8486313005409049673752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570937511960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1103496267847827476) (lf 2885984291) (lf 2885984291)) (lf 8412670172896167502018) (lf 17248952559)) (node (node (lf 42334217707533) (lf 7527091336166825705524) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994466657705893576714) (lf 8781316786604770230280) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 5302214727) (lf 3260675)) (node (node (lf 14161191059) (lf 8855446061760190873654) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 828744804740546580) (lf 132504104607917) (lf 132504104607917)) (lf 134154714382484) (lf 3195211)) (node (node (lf 12416393367) (lf 1026937271326900308) (lf 12416393367) (lf 12416393367)) (node (lf 11946770586) (lf 91265371258918) (lf 11946770586) (lf 11946770586)) (lf 1876069) (lf 109959216431111))) (node (node (node (lf 7158066364012550996100) (lf 819740902141902876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 1103512761596231716) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453641) (lf 64877763379250)) (node (node (lf 7527046286980976582794) (lf 8855337974269622157364) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 936849886690279432) (lf 97318390292621) (lf 97318390292621)) (lf 101553310987325458780586000) (lf 3211535)) (node (node (lf 46732801187861) (lf 1008911877701107776) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 999880487445659668) (lf 12282388627) (lf 12282388627)) (lf 53332287234073) (lf 109960223064075)) (node (node (lf 15944663597068) (lf 8486529217773582450784) (lf 15944663597068) (lf 15944663597068)) (node (lf 864796144030826654) (lf 999895880608448560) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577847527) (lf 123153356161031))) (node (node (node (lf 11074117765) (lf 85769960898588) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 16443179078) (lf 125906229436549) (lf 125906229436549)) (lf 927853687049044106) (lf 991351)) (node (node (lf 1433739) (lf 98963160776756) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 5682263784414951669772) (lf 3154468903) (lf 3154468903)) (lf 132506252353737) (lf 3244315)) (node (node (lf 117110136348821) (lf 8412724213885960978504) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 999881586957287446) (lf 1499191) (lf 1499191)) (lf 6510338079) (lf 810733704162213916)) (node (node (lf 1564831) (lf 1103464381204840456) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 130854232637528) (lf 5033730115) (lf 5033730115)) (lf 61030076801099) (lf 7822122132363240767512))) (node (node (node (lf 9740205143286557491204) (lf 8486457131592242069548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 16442392646) (lf 12416589991) (lf 12416589991)) (lf 114912724082829) (lf 17181868268)) (node (node (lf 9731940489) (lf 864791192066850870) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 738667310608580620) (lf 1450033) (lf 1450033)) (lf 1745107) (lf 3211569)) (node (node (lf 10268893331) (lf 1026932872340865100) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 90165859631140) (lf 12416639157) (lf 12416639157)) (lf 17248821457) (lf 98965107179572)) (node (node (lf 15100780697) (lf 1103472078054785036) (lf 15100780697) (lf 15100780697)) (lf 97926090784102505085681668) (lf 7584211023) (lf 7822284261949826400280)))) (node (node (node (node (lf 1335429) (lf 8855446045267516456984) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 134702523695130) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 16175177937)) (node (node (lf 81000834017446539126980612) (lf 8486322028001467220020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 7674521149379438624776) (lf 11745452195) (lf 11745452195)) (lf 7449731143) (lf 3211529)) (node (node (lf 12013756563) (lf 1026920778652483638) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 828759098391920660) (lf 16174686353) (lf 16174686353)) (lf 14899888278) (lf 3244369)) (node (node (lf 828746454143238280) (lf 116556286476372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 792726997603581994) (lf 4362592303) (lf 4362592303)) (lf 6778552356) (lf 1026937272333533268))) (node (node (node (lf 2483101701) (lf 918820093944234012) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 1103512761730449446) (lf 11611185315) (lf 11611185315)) (lf 48933166948361) (lf 2007219)) (node (node (lf 253969) (lf 8412634130898297126964) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 855758701897170952) (lf 130304007577741) (lf 130304007577741)) (lf 114912858317001) (lf 3326223)) (node (node (lf 83418980840616371454885892) (lf 1080969471739166784) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 828753600967917590) (lf 29140480991253) (lf 29140480991253)) (lf 12691792317210304249880) (lf 810731504870522904)) (node (node (lf 86322065875085) (lf 1035951067651424352) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362584112) (lf 107764488273988) (lf 4362584112) (lf 4362584112)) (lf 1108016365720846502) (lf 125352379449355))) (node (node (node (lf 13221798021) (lf 810742498040643628) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 134705074077790) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 113263322349706) (lf 974903)) (node (node (lf 1695879) (lf 8486511179185817124916) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 6493920523659648335884) (lf 7449468967) (lf 7449468967)) (lf 8855446076609906966728) (lf 3227941)) (node (node (lf 7822230220957885309074) (lf 1008916275747618888) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957911) (lf 792718201510559770) (lf 101717107957911) (lf 101717107957911)) (lf 15101321423) (lf 1008900883591462956)) (node (node (lf 14966579355) (lf 1103478674856214536) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 936856480001867844) (lf 14161584323) (lf 14161584323)) (lf 60480320782378) (lf 7379472332187444281368))) (node (node (node (lf 13490069641) (lf 94565114265644) (lf 13490069641) (lf 13490069641)) (node (lf 12416589989) (lf 1103512764146368586) (lf 12416589989) (lf 12416589989)) (lf 130306155323533) (lf 7919747134)) (node (node (lf 1187977) (lf 900819989085880374) (lf 1187977) (lf 1187977)) (node (lf 11215908654132681342992) (lf 828759097855049740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1728659) (lf 3309887)) (node (node (lf 12282224791) (lf 1080976068808933452) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 828759099599880230) (lf 12416639129) (lf 12416639129)) (lf 7181475939) (lf 1080963975187660854)) (node (node (lf 12953264273) (lf 1103489670241091596) (lf 12953264273) (lf 12953264273)) (lf 117111478853827) (lf 131957436235950) (lf 900803494398197784))))))
set_option maxRecDepth 524288 in
private def p26035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21404f40a1810a02820d2c0870349069e04381a6884f01a4213442580d2109204dc0850135114e0458452884701a4211442b80d210aa214c0690851098e033826284c3019c130417380ca05ca0b6c06502d905be032816e82e301940b8416b80ca05aa228c08b08a10276042809c8533022414c472d832e33ca349c7310d251c9e39887268dbf1cc436f46c58e621b12394c73319951a36399868c8e2b1ccc38a47018e021cb2390c7010e411c1e38087068e0b1cbc39446918e6a1a4236ec7350e091a6639a86dc802f1a6400b46978d2e005a349c693002d1a4634880168d1b1a3400b43a783920b641d34c7580ce31d2646c10f00ca3232625c091189530860828c208173023405c40b5811a02d21a9c65306a51166049845888bb024c22e426f80de09ba150c0910541144e3288512830301b40c0408380d6020a059c08d016502c604680b0816f023405b45a98c9e16a228bc6510a2d144632885108a2b194428a43518ca60d421aac65306a90d3e329834e9803023c60041ad811e06b2663c193198d30de3298c3697f301bc5fc4d038bd219da680c06d03aa065c0c04c8383aa01b40c78c8299ff155433e4cb181e232c267ec47f183533ee1048cfb040d339e03681d519cd1bde2f682c48ddf1bdc3774cfb8d12301a395c5ed09051bfe39586fe8e371c0438d4cf9899a120a369c7330da532f604280ed0556011404d46e9802e32f43744cf78066107a67ac08f03be3392679c06f03aa0d940c04cf183aa039a677c035083d303e0298c0e99db197c31b45478a8e18da675cca104bf019c12f4c9d81fe01ac64e46bb8cba19f2064c6bb019133a60ea852099cf06540c04ce5820e338e25180e6994f329c04f4ce1861a039a66fc0890d293366384869c98eb0b5c63a47178e6a1c5a386c09105c6039a22dc09308b51ae618c80e68d6b032435a86b90e661cc434e870d19b2108a22fc09308bd337603782e501cd336e21e84b699b3002403a4c8186b6320266bc5d70c6d335601d809e99a7123c03183d9086e109238ec71d0971334607c80e68d7f1afc0644ccf81921ad4399869d00e93336350871e99971ad40644c7798ee097a358c6b10dd1326e0318c9a8df31a8437c407980c601e264dc03f00e132060318c9b0e561ba412e8011000e320264dc0630d4a1b3c64d46b7802e032435b86908de71cac3794cc984420b1a663c11119691c4e3808712994f329c0644c878192321c0d14cc580c603ac04d807319871a84356429781120a5a660c7210e021aca65fc6f30d631cac3584c678cae319a656c08d01f60af46564cbd8e561a6265dc4ed0a66142235ec6bd019109c6138836c98db03e463646c38d861cd434f4cb989da18da65bc4a501cd1b8607b86e0996b01b40f0836303011bb639986ec8dcb1cc437246a18e621a82658c06719611a56032869499670f7424546cb980624f234ac0c90d721a543658172987b014461e4cb1807a01c2657cc0311211aae39a86aa98e331c41804cad80ae02c2655c7350ddd327e0338c9e911717cc4454ca981920274653c6b50e661aa2647c0ed05560c02370c08d009e02c234dc04f00a2070a347c6e10dd21a3c34d869d0e22323a652c6b90191323e647807499471cc43864ca18dd21cac3884c9f843a097a64ec4490105223e1ec842a9117222c2fc888e993701c4002816a9933026c17f8c978d561bde39a86f6992b024c649c4a101cd324639886ca8df71a6c37d4c8f80121092636c08d038231b2363c7330d8d31be03880c918de1a7236cc72f0db131fe63f86e0991b071c0b54c8b8e661b8236ac7350da91c2639987089913032435c86950e1a108a643c6d50d6f1cd435b4c8581921ae434a86cb02d9320e0888180990305ac03886c718ff1ccc34e4c7d8e6a1b0a618c093186131ee34d86e898f315fc2ed4c778dd2032434d86bc98eb087412e4c7385fe31c606486f518df1ccc35a4c6d80aa02c2635c65d0cfd31a61288c4498cf14d43344c658ca2101c2884c638c6a152a630c17b06e10296052848a98bf19643344c5d8cae1a0262dc65306560d4262cc225006d315e276854a98ab197c3404c538ca213dc0a7851298a304941a14c4f87260e5419c82a0989b184c33b4c4b85d60a82624c5e9081e120a274c4ed09ea0fdc00b87030e661a3226fc4df01a613a2111c22304420e5a623c393072e024411082ed054131163298381069d310e0c7811102b5310637087330de930fe06980e3041130f603580ff0336020a61dc009000a00042488435084605b461cc70f0d9b1cbc3664c37865a0d3a61ac1d90ac530ce06c80df006d089611182250c9930c6253845e985f03fc0ea8195040d30b625580e69857190432385209853154c2b64c2781fe07540ca8208984b063c611c11102b9084606680db0419082e10880cf041530862b984a309cd307e070820c983b12dc38487330e39149629286430a3d306e2bb8676983315c433b4c17840e082460ac6890ced115e04983dd08ad304e0ec85731823128c2b14c0f80d60404222808288af11cc25084568cdb196c29c866c981b113c2a44c0b889e177a604c63d180f17b433b4c05889e153a26cc4c509b2039a601c6570cd5300609081ac97ff196c3364bfd89f213ec01b4bfb8c5e0d025fcc22705d609ba5fbc2fb05592fd625884b512e9) (q (ReplayFast.packedGroup 6 0xe4a74dc3d50862108a74cc2151d2f0b7c12f4e958a220582063c425018e097a68ec4b71a3a1c7a749c04f01ee020a748c021005200bc01a8e8f97fa14526fbc0d301a2181a36dc4790d5f0f7422c4005854e1abc0d18005002237da357c6db0db21bcc3578297000e026a0d3c545034d37de1678df69d1b03e40de80b09d1713f41f2864c8ed70b5c1314759815e17b424347398e721d1c09b873e8eab1dac3aa81330eb11dae097812d0ed53a2627b8e878cce1932742c63306893a0e1f98e818afe166273fc62d0a110de61bc8c5a9cfb18ac3354e7b83ae37aa73cce6d0c62176a73bc57d0b3139d604c84709ce7199c28e4e718be631e2737c33102960d4a736c5530a9139ae2f885830bb539a62f680af058d33de00e8cf69ccf0e741de4e6595522e142198b869cc72dec5c485d91721398611b82ac9cbf19842c186369cbb0fd42cf4e5b8962183272cc4b50c19395e30c84e69cab187c2734e53846e0d12728c3f50b31393e2f7867e9c9b14ac3374e3d811a024418b8e3c9c970c943b64e49864a0d0a723c3870702056a722c6630a451db609683428eb7113c2ed47578a5a1d2627685088e8304940e1473b8e761d5c3a081370e911d5e097812d0ed91cee39d875702661d6a721cc510385390622785e09c7f13b429681330a1116ce2d9864c9c7b179c1634e3b8b16193271cc65b0cd538de2bf859a9c6b13b4719c553181938c627384869c5f154c2a54e2d807601cc661872e9c57194c33b4e29811a023c0e14e2780b202d2712c17b1c4713dc2914e218bf231aa115c22b045a193270fc64d045a0e5a70ec089059e1af270dc067042a1a3224dc49b07b216b42154e19811612643944e17842a08ea70ac10303ae039a709c10303b2039a708c06d0a49361627b8d849c1f15fc2ce4e0d9bd6039c04783969c170e2419681d7040e0a141a981bb1b8a0e5a704c2fb0775184617d86109c0f2bb40c48ad49c0b06140c58b469c07041407c8aea9c03124421b8d77085137fe15282969bc7075c6f14dfd8076119404e4dfb8a8a11426fbc2a71bed2df616a8b7c9bf3016c0b04df7813632fc14b4df581a2083a6f9c6451be3192c2914def832e148a689cd130d5937b6661809a9a53012c6944deb81220bb40734de9887e379e282853e8d8710fc28286c300e5379617383b68d871b0c09e4de381a20eda642c065190934460e38d110dae068a6f0c05f006d377e10b82a9052d37762c886650c99376e05382c68ddf0b3c17f86ef052d376630583029baf17746eac39b1ba70a4c1c84dd18c5619f26e7c3a91b9b0ccc1c84dcb8afa166a6e4c14d06a10596124834e82bf059400e815e9b8f17cc33f4dc585da0eda6e1c0fd09c93706294850c884308dc1584417882e00842104dbf80b211e41ee84189b7b0c941a04dbb8aa615aa6dcc32d072d36de19683529b6b199c2934db38cce0dba6d8c52b0cd136be34485789b5b1a1433b4dab89ee144a6d4c40f0b51369e333817b06dd36962f985de9b470fa42884da18cce05ec2904d9f8aa61532681c64f1a05367634386769b37055428a4d998b1e163401b4d97895a15a235cc30b0d7136560fd81eb01cd364e0a78512836f04dc0db4d918ca219da6c7c221054136361c08c369b17022c0448d869b130c441e84d878afe17826c2c1570a25360e276854e9b03019c3888ca318f63294006825e9aff022c24d872899a302346684d7d80b202ca659c45b1966117a6a2c1051a8935ee355870a9af310946bbccd900e9338e0ec810519c535d60328733187205ca6b9c0ed08ce011c63b4d71809e02ca673c11919cd35be2f684889adb034c06886029ad7064c0c0416b839a0d6c0b54d698d3a01d26b3c1d5078e083a6b2c03f00e9358e2ca864c9a7b0f2c63681c100aa0afc15e8d3d0ca235726b0c2e70641357e3898422990f022416c8c869abb0f3c33b4d5b89ee14426a5c1c11a9511fe15f847e9ab3085464d8c7f04b9355e195834e9aab01b40f080e69aa700ec21e84691aa301cc6a7ccc3013935360f181809a97063c1034d4986221b82678c06d19e1188631386210ced351e075803b00e135162b9820c9a870edc6a0c333072d34fe1d680e699cb0b9c0f28ce4985b07946164d3d82ba059408a834e9a7713dc6324d3987aa108a69bcd0f083934d62558d26985b0bd46164d3388d20272698c16d0d9a1a5a66ac62301f23352311c6230c3e19da160c2c10ced34be01a841a8e3b1ca438e4d2d80620962695c147048200da694c5050279349e17a86049a4b341c3604d23997e026a690c22504b1347e03a8c7f18e93476350807488ff11fc05a4d1b83c204440c04d19838e043c0b64d1787360ef268ac5a50839344e35080709a2332440b64d0f87c20f7c3264d0d80ae0b0424080b49a17072c3944d0985ea0eda683c6c702d93266076804505563262682c10509c133f61f88cf3896211aa66dc4ed07de141a37ac0ed05a2011410a82ab04ba1b8c64586ab0dea026c17f81af077230ba373c6e70d9a05ca66ac4e719fa138a665c66706e53316333836c994f32842124c99810a326263bc085194d223e0338c7689d313cc274468f80d21a3a39ac0f319b51cce24c888e8e630214662472f810a335203ac06300e901c6031807080ef018c03b407380c601ca0d1c08703450976033825c813f) (ReplayFast.packedGroup 6 0x29e459687b3042200f4014801901e22bcc0c2810b00c22b3454582d119621a7434f86a5191631f434c86fb050a284c10a8d5904be0d742d58a9709022a8c20e8597047a19dc1e685cf0f0619a43c34aa3952e033400c8501081e04f40d780b105460c0430485d4952f03340148019016610640d78aa280c32bcc0c280f1007a10b40308a8b19621a7434f86c70d561a641428a13152e2c442208b12952f0854014801915560aac230823d0b2e106a030c0df019a00a400c8b6508e611840c280f1165a00f4038869d0d3e1b1c3558285152e0b4455580610c463082555c09d013e06c438082a715562d6c1c68b6680c3018458a8b0f039e3862579c0f1007a10b40368b510882062c5a780710d3e1a9435586fb159a2bcc5a08461013e0aac1428b3a968301b40378b4105a2037c06680290032138c20d86090b4a0c041558b3a959b2cb4563c0df19a91b7e155821505a2326456383b90d5a1b7c3728e1704ba0cf41ab8388958f0aac04d4aab80da2cec5b8810b02d529e61088a7915552af6142835295630bec1e04a79966629e2557c20303fa0e0439c4a7994f210b47514aab9556110421f8bde95572f8421e8be8954b07347654aa38a0204f254ec2d105ba0b5c5d4838d173d084603587b3156a08445654a878aea3842108c42d04221404035850515823adc03589e70cee2e540358acd0aea3a92108c06b00da2a740c380db004a2aac5438211154606f40d6421180d601b454e818715562a1c4f380cd00322a9405980b10bda01b42928677079a15d41084aa580d601b454e81870216071c0b686c918fa1b545558a8701be06bc09e81a5009601245608aa50db62b1c2a28acd019a343403589e701be036c33b85750ac52aae035806d153a042c5558aa3038e34945ec4aab808601ac0368a9d021601bc55580db004a06b40d7813d0d821b1436386ad02d605b455e80bf071a026c5588aae97b3010c0d8813c97ab191c28a4ab1854e0aa4558827f15491c06155809e8da30f14705455d8aba1c043684bc98d7e1c042ae4bc5842a09722d7c5f50b5d2ede0368c2a976317d45ccc39d18d52e5e32285268f671ecc5cac5511c212cde59b8b5396a610e45bac43717a12d4e5e38b2f88822f1253cca77087e29aa3d9cb950f6629e47524a95846e0d1a53cc42d086610e45978b53152a29e2597cb2d14e12a5621c8433085a19dc57d857317cd29e621c8433086e10b45408be50cee1dfc2d08b2f1d6d1ece3d98ea5172a2d4c216806d0052006453c8a95087e11045ef8bc5169e29d4142818916ea067433b828b0b422eb420d85ed09021cf41558b10952b10b45e38be914ee10f454a8be096ef0b5c64f4a799d4a2e542b98a7896cb3b1c2714afb81be033423d877f09c51e863338e248f071e0c29787868f071e0c17d87a08f0f1f3c17d8786952f03c40378b6515f600fc1558d130e5d29e65a9842d01be03345f78a79087e11045f18a9717d52d4e5a98b9716ee2e642b8828b17612e661458bad08822eba5cbc43708722e5c2b88bb517a12e5e5ea828b176d2d4e5a98437087215d42bb8bf096a701bc5bb8b53173215c45454b77978e2f24220857117892d4e5ec82d116a603c45cb828516ed2e5e0c48441172e07346404b978d12037406d8b97076e31741bf875297b30b445a980f10d12037406d8bd9031211046ac835706b60edc5cb4b5380da2d445a984410ae22d3a5edc357076d2f662ba8bee972f2f642b88bda972b3a943d9842d00d6384459a8b37172a2b2c564843b158215d403589e715292e5659b806b1c2210b45ca89ed159e10bc562857515292e5659b806b1c2210b421a8431158615d403589eb152b067454a86770efe16845974a958052006454a4b3780d62ad455c8435156d2cd67528b338ae63842598c5e70ced2cbe75585d4965b00a400c86510c9e107254bc6230cee11ec2714a95883a10642f48ecc952714bc3374a918cce3a82547c62f06852a2e0378b971d662e52509cb7708822dd23d9c7b300d62a3c5098b2f08822cc2509c7b3166615cc75247b38f6610cc2168a8b1522284c7514a91887210dc59a4a8b885a1ecc2198439086e2cdc6d58b35142615c47688b2c8f673b3c0358a95151610b43d98a90951701ac54947b380d601bc545806d1cae2a5c2d687b30cc616fc32385229da33adc33b4a938ae62a46549843515213b3e2b28ea48c83191c32085229d9b009400c8e2b02c13b2e16e8c80976b0a2c5da4ead84be0d5c7564eab8cc63aaa764cd9d041d284e01480190ca2193c20e8a129cab395433b4d158052006468a4ec78b9e106a762c6570cf93b0e2f680af091511461ec84509d831d943bb82370f793afe11b859e8eff00a400c85e50b42106a3bdc77f0ef535e600a80071af13af61928e5e9d771b7434f477f896a1dfa75cc69d0e12108a6bdcd7b01393ade01480190b42107275ac5eb0ced096e64d869d04b61ca2759c06f00d610d42208aaa9d6301ac56985ad15953abe37c83009d5b036c0368b5517d20d6c2d68bdd1a122fca755c06d1c453a967528e109d531974753c5f50cf93a9606f80db0ac51b9e37382629cab037c0668e549d47033406f862309cd1e161ce87848eab0e7462a47398eaa1ce2750c33306e5395e06f80cd1cad3a7e351870f086e108c00480728d1f1a3c12f4e9d8666))) (q (q (ReplayFast.packedGroup 6 0x1494245844b03aa029c0ca8c168bff14940bc817702f617fc0d683930c963762604c6770c72302273cc39b0cfd3026604851c937726ec6958e579856393472acd79136538be5ab88da90a3361c4284e25951e19aa475cd8711d538760d08392937726ec5f38da51b0e35e44d64e1989da142a421c8e1119635e446b41b7836e210a6dac3150c5135c60bd83b69acf13fc32641b78952115426180e301be0c540db478b9af223820dbcd67053a024c22686290d0a1e2c24580ad006e173c19d8095053606dc1c98849876e13fc0be8db4836f0a4c0d08d71036e2124695cc03133d1e2e23c878b0596017c6954843862a210a70ace191381382e311848a9087117c42183dd07c600a40498e150572382c26a848a9c170a6c7054e198aa626ca70bc63f0c45385622f884307c600a414d80930596029c705c0e71cf607545cb83929c0b154c3aa4e01826e39226ecc6450a3935e62768e6c9aeb154c62a471d81ea1c72423c4d11965210e22f80331aa506de6c38843036e360c4234849836e360c4244d719ae223246c388d31ad623726b8c8cb11ae23846b5c4ed1c5d359e14d8093062e352c22f802900660f746a98d671b3a122c31f84d51a7e0e4a6b3c3171a96024c05380e71b3a0eb46acc63f0725354e0e981ac9a97130c2548a9a9a8b08842d44d119b0e34442ef4d3386220b2a695c5d3083934966c38da513953476205848a9a2704dc2844d118be623aa686c4131a1309542d44cd58c660d0a65ac859026e2682658c4d10af1327e2fa8c6a990f0c5c54d4c818826122a625c231068d26ee6c38da5137530ae60189c0909b361c2f08989109a18cc5f8c13706852fbe09b834697d706840d94be79b0e36944ca4be38a5214ac4b04bdd8a5214ac4b24bdb980623ca3c5c5a505951dd6030878a8ee71dcc6c3877497b3174c3004bb583a60832421c1b5108523264648d8711952ebe2848bad8c6a0d0a5d4c1d301cd2e7e294852b11712e7647a8da511e52e560798d1c800b0b4c0024b81849e34aa5bcc1c9190d16be32e85ae96e303cc74f4b6b87e239da5b3c0f51bb12d960798e0096bf073c6ba4b5b8206359a5acc10d17b11c06022870096af17cc73c41a78396069a5aac6511d112d4e0778d3296a30b9c70a4b4f821e34425a6c0ef1aa529e616c82968e6701a4399473180761cc20efc1df14f12d1e0ef81ac968b07946844b4383b2351223fc0fd08fd1cbe075872e96830cb41c84b3d829a0de259dc05704b12cde1ee85149667007c01082a101ca1162598c5ad0d1d2cb6318854e962b12ac17780e69627160c2f04b118c8a0e42587c33306d92c0604580891b492bee7398c8295eb044400e80331b561072579c0f10d1d2b4e1968392959b0f54213460189520bbc300468f9af21a3a563c4ab03ca158a3b5c21d0ed52afe1fa8e0e956704dc3f3852f0fe12abe3eb87d50a5e1f72556c397056a311a544c03b15112aae10a82dd04b903de07b8d70954f0144088819102b92a8e077849518ed2a863268d0f153f164c01b4a9d8cae19a254dc6870c512a5e2af8d949517089c6254a8981d637b40384a8783aa03e46a54a79894e158a509c11919691ece3428b308f0f00841ee8e8b06563a523c1c11106be35aa2ffc1e1076d087e10f826e8bfb17f407285fe8ef7016405846b1887611a402380ef09220f5474d870b19461b7438f83f70a5a12da30ec053088e020a1e6c6590cd5036e1928636813f16b474b406181be0334037806d085a1ecc030809f01b60f3421c803d086610dc5a18b4d16aa2b341458af5168e03ac30e84e11cae11845ac85ad050a2cf438086b11d31187603680db00c20f3421c842d086e2d542198b4d15f628745ca8c1916ad0f36036806b085a2a8421a8431153e2a6c57d8ea51c2201b403589d718310dce33185d484ff06f40594211824a36aa0b5c2970de6387206dc06101b610dc21c8b350f66027c5da806f173a061408580f119620b4434e86c719160a140b58b7917ba356410a83c51d5905be276850681b73a9403080db086210d40358b3515861ecc216806b13d6049403685251b5615d476840db885a01ac03080db159e10bc56287831d49036e03589ed085a037c0668b3309ce036c3438e5481b710b406f80cd0f66084459984e108c2139c037806b155a042c04f80db041a06bc1b98a89008605bc36486cf0d5631ec04e80ed156618745698eb104fe3a64553416f80d601bc55680dd01b605ac0b78bdb157d0dce03589ed085a2b1a108c06b13da027c03087b3085a036c066818304222b142178acf06e62ccc1074373824a0f3472a8517155d084603587b3030627b40378aad013e049421680db019a08445678787041e0f341e28abf06b619dc216806f00da3adc3bf85130ef6190c32583728f0f10b43c1c7b3024a1e0c6d58eb68f0701ac4f68a870ced084603589ed16662bec06f80db019a3b24273409f966e01ac10889e1013d084659b8211085a2cb404fc42d013d1206085816c86bb073c0b6421180c210cc21c8bbe80c308440308a57085a2d4c04fcb331d45018610887b3085a037c066806d005200641458a7900c238145d78441175a2d945668b0101d600f4230809f0d3e01c204fc0eb00da2d140378b81007a1aac04e809f050a06c45b58b5f05522a745cf8d59071a0d6c5d44061885a) (ReplayFast.packedGroup 6 0x216c6bc885c9b6b31e476388d51af2237c3428eda91cf06bc226845b08ba039407180331b0e0a4c46cc1ad1b6917fe22685ff0b9e22ce4698d7911de23722ffc1af08b6038c22e8033035a11741ee83e507c6116c07180e5089a23642e085a90b9a17fc1db83950cde0a4c2978b13116517fe2268333072e2ab414985ff1d3d236676388d911cd36d66da83949a47026409b81b884730fd463c8d870bf62afc237846b0472377c0778d229de704dc1fa8e889de3300c4224eef863a0f42776c66506e13bae2268ec70b8223c271dc6671c753ba607082068fab04cc3ea4ee7846e2fba772ca8b161d3b665458ed895370c7454d4ee39d9e171c741886e97d72fac7594ee1826e389276cc37b161d317e1778390913f227c2958ed8913f317c5ff889e914f361c63c82931b9e17e445385c71d06229276fcc791dba171c74188b89dbb17e44784edb9c9a3b6665885f911bd0efe0da82a7077d3b5e11b8e3699db0c946764ed5846e36f24bbc3f51b0e11bc1548abe910f2a544bb4871826e21c444383f51c9221942858ed389d639ca768c31d1d3d3b3e763888c9d9b14bc4594ec98cc638ea763c5830bf2176a75bc57f1ca2230a72ec2371cb93ace19983a9072523a63328b0e918308dc55f485f90be23a44608eb187ea3ab604c846e9d4715fc7284b97894215e2588cb970a3a0edc5884ea184620d0274fc4a1095218a22ffc6851626170447885ff11bd3a5e25084589d2b04dc744cbad0a1539e61998ddc9bb709341624db5835a350a424c0a70052024c42484d10d0a19dc744863f072236d46ed4b97972e39e2744c1d303ae0e5273ec333076a0e42424c84901c6117c1f180a71cfa2e5e0ee81e1172e0e5a73ec0e308be0f8c73cc391072a19140ed85269093029c73c8849072a0e5c19983b701a20832424c0a71cf206b4019833b08be0e4407288489cf31a1c18b82c5058e352c160845f0c7e00cc1cb83911c8707740d64e2f862a0b1a6edc6b91bb60bd43144ddb8d72376c0734db5895236d257dcafb0a49382e25084e69bb3024c5fe85110a260f740a48036815b0a7457a8093005202b45fe899895eb0a740498029015a2ff457a40ad804210440568d9b88be12842454af59a76024c288852508220f7457a80369b2b008420880ad08be130c2454d2581c60eda596c0930a26044c59680369a2306b4071845e965b0f7428849b78822366a4cecc031379266620785108f6b01843cc41b781c606020a0c03300420582053c0a7052611340a087b51a4a1ed4149844d036e369458985c5139d06de3da81b7015e0a4c226899d0bc218cc42881a11c85252e31a854e8f6b300c3da44cf899e039a014c02916591ed64d987b5133d238e1cd86808f6b11343da893d1b0606845f383bc8f6b11340fe8d7913811e7e27e80368c370bdc1e04141814e0a74149844d02821ed430d8999136e34443cf88ef13111e7e32b86690f3e024c29a85391296203426688e29a230a4c6c349b78cae11345898d791b0e19a44778957936e14bc2e38956997704cc65d4999889a260e5898d870b92271a30dc29b0c360a740a08293089a26646888d871305344632b8dd9052611346c38db11345266622688cd9b0e26ba3dac0a7015e0a740db844d119a1ed44cc8d9f1cda068431a8e428f6b23bc3da4b9d8d0a15e240ec1a11b051ed62268b9d0cae35e433487b50126302429984cd103a238e761852507ba102c4714b9d89da113473689c0919b0a6c30d89851366195c6d88dd9134d232647a8e2f11c922de32f839d0cfd079e0f380e690870fa474047739af2239230dc0930952117c01483dd1d86135430d80e70cee06a431f81d7072506de14e8293089a1dcc0a08843173a23340db85c31b4a2a4c45b45ff8a5617fa421c64f089a235c46584ed10862e744648c1b1d8523261f48409116a14bc28341418c9e19dc0578d9d0d0a23242018141165b037c22f48c98c9e02bc70541418126100c209845f006e034c07181ab0386050410747738526113446487731b0e344458985c911cd1dce2268293165a13b43b9829b015e024c6c18d79034223840e181251b2a142c25083e91d85376626886851b692cb646b8d8711a526b633185be933b361c6d289ac93332634477c6851961214659685e0836f369458988ee814f06dc0538293089a21444cc8c031339349673e85e0933b36944cf4999852611344ce8b130b8a266246cc6630a39214646c81b7014e300c4284c098a5614bc4ad48e382ee00da428c29d052611344288da51366238c42b4be787360e7474e892291c7238c2e289cc91c717d432e81371c92248c6c181a11cf23a72428c44d13a226d442c84ed026e2c4c4e785090f9e024c2c585c31a1a259c298882d0a4a05dc3318851006d23660db8293089a236446588cd9b4a233246cc44d052606dc0538b9d0c9e302446c8c151b4a195c334852f17ce22da46ccda511c635e446c4c09889a0a4c5ce864f1086305454e852f116a2f9e29284cb081230bc22549bb83b623ae08c81ac90a30f8c28e457b826e17842bd86310c660d14285823107d216a2412c10509cd17fe2f0862b0cd1029e0db829b052611344dd8c090ce21a240538da511d634944288d8717ce26b409b8cbb0bfe2092053c9bb17b634ac60189c91366215c27681370a160fa41f989650996)) (q (ReplayFast.packedGroup 6 0x8dc43e48bb846e383a056c5df180611340568ec70b9223c2056cc03015a11741ee83e308b612a425080a7089a22ec45f88490a2a173c4668293130523362f3831501c6039416388cd037e350a466c2c7037e0e5245fc0ad08b612a425088bb1092117401980e301ca300c22688d90526252c6c388cd12f226f44738553117d252e056845b0952128445d884901c6117401980e50bce0f741f283e3014e11342d482310a2a049474288e69177300c2e7844d0b9222ec76b8ece815b300c05688e5014e269c45588db0aa611343aa85491da6228a056c0ad129621c62f280a71b2a00a4438494b815a029c60184f7129526ae488839d1269252e4d3844d1296173c4d5857f190e34444b7887d046e35164348e0510cd34464428ed51231321e4888be79daa22024d5c9af137a24e4702891e9297194422683331356173c2ff88bb0afe361c1498ecf072e08dc0d0887d12963b1c4d848bb9d8e271a2ffc6650b261932056c0a70bca300c2268be71a2202b446988bb0a2a04942ff8c871962154c7368d9f0c5a068446a86809a23113476b85c91d9d32c67248918990f39244884be7814e269c601844d0b9e26bc4de89390aa61d547368ed3123d2e765458390972f22ec28845ff866617fc0898396935717940148093066626ac54d81ab16222ff4589c0ab0822122a588c093136e00dc1ee848b037e145254dc39707260bb415049ab8942117c1f28b54934f19444d2c5e51b39268e46880a692df18d473648719bb20a7443848d38c9613ec4698e43072d255e31a887c923b235c1ca48e9881e356a473c8d911af0a4c2f048d587360e5243fc57f09ee21fa469c64b09f213ec688839891a311741ee83e30a2122fe3188c0c9177179423c8e2e914f0ccc5aa487d868a21f42ce48a58afe08dc6d1859c913f049472448878cc6193243fcda30b3121f61f481250a29218e19983b3072121761188e3690b73b1c4df423980be016c28a40a7814e08e4695478b8f160a82424c5e7190d08e62e78239014e300c2268c790bf215ea40ec3b7072108e605382388ee70cec1c8457b8b92266a11ccc03132d029e05385e50ce608e45cb845a8473029c2f285e30bce11343b9844d014e179c2f185e508b6117401a80e5054208e4071881d0af6373c424885b114e35e44bb897490b725c44bb8880909315fc32b884909da35e442d89770c6e0c94480485b8afe036c43148499c9a25bc4bb887c8af717242bd481d9806227a053c0a70bbf177c5ce478b8b1e35123b9c7730f1635e44dc88831cba25ca3b9c9b31c9a269a053c0a7089a395a33cc5530a05177e2508956814f029c3428cb1014e116c2508b9c8af711342bd844d0bbe024c726867919763b1c6c1881b0342313c6b885248cf33b1c4d245df8bbe35e476388de8bbf3b1c46a45038bf21aea053c5cf014d0efe1f7852902dd0cfe13588e8814f029c22683bf0a0613b419f889f0afe31e46c382930a92360c33c88a4867f13b432b8d790bbe15fc712833f0cdd177e2ef866e8a07113428188811dae227a281c6570ee615fc712866f0a060cfe31b8505067e383a3b9ce4d13450efe1df877309da195c6bc88dd0afe178431b8293064620721dfc8d11c9a236a11cc23909da0efc6bc885d12ee22f21dfc8bf1c66237211cc8d3117625dc42d40a784721a1c18b8e9f08b621240538e6884730efc443887f047122ce191839084730a8c2268c03116626f411c897491670a8c4598d79047225c2459c9af1c6a25e2443c87f089a116c22e80e507c6221c3b988da910f393446e88bd11a213b42e6852f116239cc58885c705262c4c46f487f9092029c438c3151cd117361fa8506877f173c47383bf0b9a22ca42fc0e5006a0a822e6c85f026e06bc226887f0b9a116c22e887101ca00d415088871b9e3924758891c90bf06bc22688d710be17343c5495789a2116a459c3bf11ce255c09b844d13562a6c268887f90fe22ca54dca9b173a21fe54a887f1af2220a54dcb9d116526ae0d7845b08ba0394071803500660a8446c4957889a235c42f8d7911de2382473c1af10921174019845b01c612842548c87077e06b40698c03041a1a1474f82f7127a2f9c1dd48b3935635e44dc484783420e522e6c0930b9a367407280e31a9618fc1e38c4f072206b401882a0877f173c1df457b9d8e26fc6bc89b0877f211c0d7857b10920efc477813711662a542268ee29167113444f48a7910235e4442489f937a35e44d7484d81f202c2423cee1077d17fe19983971cfa06b22efcec712ad15ee22d845d01ca12842548035006615ec1508a9b01c603940d788d88af711741ee83e50066116c25484a101c603941df81af089a321c46c8293180615ec74f82f7056a16a46c38979127226bc2ef84ed181a19ec1dd457b889a1a142bd8d87035e25e44d78e351099173622f8021108e081405843bf877e17342268eeb1dbe22ca2e6ceb70b9e23b21dfc44d077e0ee434385ff0b9a15fc6c38c79114e0a4c7418657113e171c76d88af103b20741cb48a58c6e068419183968b9b0efc2ff844d116617042e6866f1d8e3b322ffc6871da2116a1dfc1af089a17fc2bf88e71092361c7418db50cae3b6c1df85c711490efe1df8e4d0b8e32c445843bf8d0a0efc6ef4edb864618dc27685c7115d0efe1498397072206841cd83be9bbf) (ReplayFast.packedGroup 6 0x30125dbc78b0542007c01a84188cf3113c42844038c9e38ea1f3c66f0a6a25044a38cf31299090e2c7858d1cd9037e06f8e7c814b14ac2978533100100a62e88eb1014a340c121802908060f2476c40298bd2193c6ce8e31048607e475b85a90052311c32586451cae0f9c62780e101ca158c28e43e787560eb4073845507cd10262f480ab1901029605282438bd2008405584131b35029632785e91d6236741f28bb71dbe02941f484090b8a2e9412188c70cde239446d88f31dba3b9445142439806090c33c8e5909da141c771852917ba0c9472f89629cb326cc4aa89b50be6396233cc919137e3b4c75e89c08487266c4c889870cf2267a06fc52d0a62257a052c08f0c9e17a46ce85a90ba2090c0148e6d037a029406f4ee58cbe154c33e4ee3923214a447f4ee1936638844d84edf9a060f247584bb7835606a4047858f0b1a30cc5db8e6c9db7320c28f4eb78c92163c54d492f9d6e24ba76cc393072a008c19c88ae9da726a42768990973f142c4c848c7918e22e44728529119d231e4638b9f0a6a22b2463c8b10a5e231a75bc535124d241e483852f11f53ac66818ea18b9e1a2a73ec821100a14a440a4e31811a024c06580d91c61254e03087428047023c0118e9e916b395c1c848af9d4239b23fdc08f01aa035c1db8e9e8ee3023c0168a9a814b04140524029819a00a206fc0df1d6e122a053c0a719f1037e2448483037a139c0728c4e8053037c01484e709050f966c283e48edf1dc43b78e6c87cb0f946ad840f081a22d44648c5312a619bc3fd8535115d22d61f28d5b081a103c45a8c531cfa170475887fb115e14d429b87f08ff71fec4614eb19cfa3ac44578eb1095e3b4c47988db1ba623c2769c5690aa6226e5ff889a9d63230c44bcbff112d39f647289539d621fb429d88b0916b193c2f18d9d1ab61054202833309ee314c33388a71cfa254c54d8e6d0352037c5db48af916a33cc4574ed18b0617c42ee4ecf8be63b3632f867c9d6f11542734bb78ac62eda758c66f11c93a8606e82a0919323cc46d88c3089e232274fc393072a024472b4e85811e02441ca4e7d819603541074e6d9cae00dc72ec1ab15351ffe3ff89a89caf0ce419d8036836f116c0db85269c87274417d88909b37366c2444e3385c60a82679c44f10bd254e32783390b1e19323ffc9c312ea257c2278cf28a07113c5ab43e59ab6103420783e50ffe390c2818e3312a610344aa85371cad254e72e840d0ade12cc25789529cbb103c4b84e338aa6217c2278e33081e25fa281c64f0bc63674281897112aa12bc5968e5798a6205a596c5370add140e2a9885f0a06113c4bd892d165a1d544814e438ffe356c206840f1c860f9272acbad0a95390e4be89b312ca154c257856c8fff356c206840f07ca390c72a866f0a7214d462987fe9baf160c2fc8dd718d5395642f844f0cde1fee29c853518a61fea721c6570cd2200e29c853518a6200a719c5f30cfa1a0c3158e2f8c5a0e6c2ee854b108f0a4c4234e1d8cce2c3a6efce1d0a95374e2278ec687cb0f9448b4bd38bfa2f4a1f2cd5b081e30ac60183e5138625d4605c5f3089e302c68885db05260e6c31883951b6b06846024da58be618326d1c44f1b4a0a4c1c8839b1a2136562fa860c87cb0f9448b4b378666374a48bcc0313510f961f2891718562cdc2278d71980625d259bcc030b82216a596c58b114d245e327862318910f9604983e5094e077c2b180e103ca313a1f2c33d07c913d6601899087cb245c1f284f5165a300c4404b2d889a217a48bc5df09ea0f94226885f11a217cc6d288e90bb6117431983e307ba1454092834511ab0a9430748d1980626d242fc5531b3e39b40d086310c5a1784340829311a90f962ef84f511a2217c2268917064a2cdc19285e9081e0f9475085a8922f245c6b8890e90bf373c596845b10be11721f2c64707c92cb620785e900523acc6e7878b01ca0a7c22f802107c62cb26b8c5f31b4a34442ed8293073618c41ca81a10a9d2cde1a1845d024a0f8c59b48d18c9e1a2c33b85e911a1352e31983409a2317cc2ed862b0cfd2e961d48dcf0cce3b625cbc34505621d0604a874096230e6c74e446d896602642364af58bea183a27ac4f5185611346018e55133d2a861cd83ba937317d44d1c2fb0c1d23f66e783a91dc922fe155834689eb23f41f485df180613d445f48fd8bbe300c27a8c2b09ee14544d98125089a22444e4823712de0d1227ac4f5081e0f7422e44f5889a270447e845b08ba039424684a1006a26cc15084f513a124562a98ea889eb22443e3897d0966154c7368d9f08da2e9431684f5012e02645bc868091fb27044d988fd0a2a04942268bad1cd923f62f480290126191c27c85a908be034c250848b00ae02c45fe8223037e145a1f2c40f0a2a17a401486490b1e0f9454d845f0226038c2508b11035921c602a80b08bbf177c43848d9846e36f448a48d38aa61a02438c9a3015a029c43888f311c234ec46c4871814e23f42f28d9510e2234c2e78af5172d21c643888fd8b9e02b405388fd1122272411b8dbd124613dc73948fd89ee26e433785390a6a144c6328803024a368472488fc9373220c4dc82371b7a39cc48a4983846e08441a348d38052024c469829d17f9252e44888e79daa248a46ccc67116923363318aa0917f272475f889090fb)))) (q (q (ReplayFast.packedGroup 6 0xacc1198861112215fc3c5833310ce22042768cec8f1722042a983e51d660e4c66d8866856715ec119889110d222042a9898d0bde17e43aa8d6b111a198c43381a106660e5c54d8a8b045b08b42df42338af604e411983230666239c38a8d6b034213b42bf863710be263432f85d912b6228a119c57b02720acc47989b31c7e3b546b5882b1246068411942b38af604e415981a11ad63b5c46d42b382720e5c54d8a8b0afe0e5c14985dd0bde0e4c1cd822d1bae0acc2a986810caa18bc4ad85bf1db90ace4d689b085630e4c0eb868c8347199c0d14139865a194c09c82b11b1a311c0d082b3138626943c542b39382155c44242b182722704442832d0af624dc4d48bdd1cce24641588231188e383c0d083e907e6360c4af844d0566270c2f28cf88eaf179424541398af604e46e4875710ce090c44047578af61d5c4d989230487154c1218c548eaf15ec09c832d0eae36341f28c468eaf15ec09c8d8d0462194c55f8971134a26d42abc5f318cd155627e8591110d04e62bd8139167a15544d98a931055155619687711bae155c6b581a10aa9155e32987ad13620ddc1a78351170213f46ee4555988e0ac61bb8c36827304e46a28880827315ec19686530562248c488857f12ee25cc4c089030bf224946b585e51242068462383530c46171c0a680df02710ac6158893d073a1fca158c1af1ba22b4c5a081a10526197c70e839d1b0e1a043ab8d6b0116155c2aa82310f5622dc15882ad1c1e2afc2fd8ca89c3b35ac49a4ca981da011c6544dd1873621743abc32d06a604940a683bd0ff21d5c49a4dc987520dd46e2c667161d34b62278d9e99b70e6c62a457b932215ec467887b1dae267a2bdc99f065a261c4c089a11bae15ea473c8e711e51c5664388da8d531c5435446698cd218ac2cd450d87ea1432665c32d072e31a614984ce98cf38dc30782a5099d1fce1de893c82d70874167816a8f5f1ebc3f947f78f5e1fda482c90517fe14e43d7880898170ddc587489d97fe2272604c505068d2f764e089a9110a25dc4ba4b9d8bca19da587c333173a2c3a5dbc0311cb92e7e0dd8350972f016c6964b2d9ba217724bbc44f12ed14362868abf024a08c41a94abd8aa60e441cb839b03421a04316c62d0a952a4e2a985c0931b154c6e889729303154c2bf85f30d0638bc33e49738aa61a0c6b585dd108f0e6c42349478aa63b3a159c44d05f60acc04a8bf71c1e17641f489470c2125ae1f4859c92d317cc267495d8caa1a024adc237172d2566547868092a3387c54d494d846e0d04319859a928f12b424244cf8afe177225fc4bf099d250e11b834092830fcc0b7490f82663922480c3f502dd226e29b894e91332af41a8489781c6138244ac105041e038c272485b8a1204941bb83508f5f0e146e440298ba200a21c1c3831b911706296856a812f129c22d402980520cb4634809687cf13f432643e5834235aa121c2431ad5025e7588096848706841cd8ad28273217c0b7844d07d2120a04bc029065a0f941218139131a26044b58da3131e375c04b413984860f9c09c89c112e6256c6048cda87cf254454989a88273090c1f28029065a0f9c09c8a9312e904e6549844f1b4604e442d43e7928622542f183e70342313a121c3e50052090c3d785c1129a319c4cf45c1913217042278c6712d917065ab8ec718ce266c2e089a08487090c5ee88970cde26ca44bcbdd0cde25941df897c848700a444d832d04ae225c29482430cde25c2121c52907de19bc12148af98fa1c2a121c7710c9e1eb4121850709d6375c32686631361226e2a9889b0a5215aa44dce351c9a25123d7c987128e25a429a8bff0f5e2cf4482489999e6250244bce4d12a922564ad89431b4625723dcc5f30c2103761968771006e22bc06e83b71681095e0a9825706a502d60b080b48f6f01640e147af928e20242578b2c8d2f17cc45b468d872e37141c94547855211ba278c2e3072113be17d85f30c1d11ae259856c8833129c22c43e7872e0e4c1768bb684670ccc33383971516068e1bf8c60827317044e140298ba200a2095c68d0e060fe204bc5c1131500a6014809707ca231c09588c31172233c66d88da8257025c01483e50832231c095889b112e336c5ff88948257025c1f28419118e2ffc44c4097883200a41f283e7025639340d18955122226cc3d587af110225c429483ef095e0c94283850d08e215a4235863109de13c409c80970932155c1a0823305521a4c2ee85fb1949068e6b581a3077e38d44b241a392fa240c42f865f0aa60c942a385d70cf904ae1f283e7035e240448c897512be1ee43db8ed3135227043c5832507de197c6068637089e11bc5cf81cb0b12161c021812b03461b6434b4901920214bc604894312a2113c6058ec712ba17044ac490197fe240447d8cdb121d0f9e27a83e7128e319c4c343e787ce387220cc029180610623ffc13310091e2e4ba8ed3135230144e0441987ca38ec19987ff1cda2a2c6658a9b003e00d414f84190f16178c72c84ed016a04942848bdd0a5225146058966816b070c07c80b499970ccc0d0838d1ad625c44aa84af165a205c0bd8cca9cdb0ccc1cb839103420e6c6b5897112aa3b841f78529080613ac28347ff92ea257c4d489c1089e0fbc42d85c10ffd38ee4c389911c3b267c679896c99030ea470e4c4f89da) (q (ReplayFast.packedGroup 6 0x113c4458c7890b723d446d8da31185210e0f581bb0d191fee3f986510ff61dc45db8dab09ee314c69d81550a220e243da854707d2233470785fd046e222c5eb47fb8c96144463289b708021ed43fd8e569047320c29147b9814e1ee4408c1bb1b55200e22685e08fe7239c44847b9805207ac346474f90e608dc461474d89921374706466d9b0a029e33780a682df0acc1a740a7814e05bc336450d87ea1d3a0b7c0290c7e1a145ce8333065a14343a6894b0afe1ee4276816f19da219a0b7c16f07ea3b5448147b9910223044b8466d8cda029a3a6c8c311e621844bb88da8cdb00a40fe802906660cb4286866d190e13b4284813303ee1fe473387f48cdb23cc2a3c8f50aae2182286c87b119e3b5448644858036058471440a7814e121428689b309da1d32286c0a7090a151c2868901128225122a3c50d1202375c2e5897a8a1b22044b88abf046e143446d4485814e21ec4b6899f130e113c2bf8485129e0fc42f085471c1d12164c3844f1b4631e44d085f90b8e266a210c893046e23d2053c0a7015b07f401440a780521084056893d136613b40b783e907e614244b281250996200c623866d06a6029c72140ad884200a424286850bca2e7471580ad0f7213b43f9816f07d20fcc053886e8fe7108424280290bca1a145ce8e2b015a1ee4276816f1dae0fa41f980a711711ee644088db046e28d40de8c46890b108424287659d0621bc6eb85cb1119121621084850aae141e76b88f4890b2edc3b880290ca6141c43487651102224c2f98e83199621bc0d084cb1b0611343d6866706ee0d441a781bf090a0aca3d6c8b710cd141e01487ad095a132c3f9881109da141c1f987b912cd204674189548fe73a0c49547ad8fe61eb4276885a8f5b199c3298bb70ee21eb41bb8351069e311c15981bf1d16121668784848fe71fcc276850707d214240928353188e200e0d08d83089a06f424247f3935624444da865f1b8d1fb62ab893e884321ec4cf80290fda268434285e51c56233c0568095037a10823f6c87b0aae267a3c5c5730a491dbe13a83708ec30c743144421872e0a4c21040ad8bca134424380ad094e32ca3afc39d1c111d3e1f989448e9b267c2e6897c8cdb2a841c941398be2319a06ec4d30982039a014c0dd0052267406e802902722724336852b0a72264c62988228cdb00a406e81390cde27222ffc5830bb904e6601802901ba04e42ff866d0666247c4d7855319e625e44d38ecf139519b62ff80dd005204e44d7855319e625e44d38abd13960a4c2f98b2c8bff037401489390bfe0ccc48f865f073a234c4d745ff81ba00a449c81390ca21ef43e08bb7135e154c67989791bae1d5427b89c70bfe247a2b5c513113e247a06ec56b01ba0cb433688e111060ccc46c466d8ad6037419d83390c96217c336874d0a2614440a7815507d21d3c45d875f0ec21f8c01b853b07fe21b23a7c85f01ba192c3a6851302aa053c288866d0ad60cb419c87ed0ede14ec1ff88b08e9b1d3442f884301b91d3606e832d0ad619b4199889c8cdb15ac06e832d11ca192c42f888506461fca2b5c0dd06760ce4325856b102219b42898511029e05543c588030a720ffc3a6874f1cad1e2e3e687c9105600dc29b83ff12c919b606e856b10f219b41998323068208dc3c5466d90f215ac448881101ba192c33648798ad60374196887d11e520462b580dd06660cb409c88110a56232c4858ed510f121f61998bff114106de04b81b68ad7300c2b548438646192c62885128fe715fc43e456b82720374191864b0ad60d0c09288430a2915ae06e813918a60cb42b588da81bb300c3f980dd110a260c42f48a58cc619342c8c591153d21961cd8dde90bf300c09c48118cde04e22ffc9b71cf217fc01b47f398061fca3fbc4010a291fce06e88e501ba04e44e0815706a608c42bf863189ee18c23d7c1a118c51e2e5ff88648af70dec47e438386f608ce3438eee81bb300c06e813904661e2c5d2865109ee154c2bd87af03421fcc11b83830a951fce44888670aa63b3c44989a71a5a21ca3d7c39312a20e6c4ae457b8aa6228c32f857b0526238c1c8457b8aa615ea336c2370cd91e2e09c84f718a608cc328878b0cce25440d48abd045637d4150456b8aa623cc3f88cf30ad6230c29b8d3b11711e2e09c84f7046603742a9878b0cda08dc434875510cd1e2e4558755114519b61a38341024a18cc318c96b0a2915ee47988a30afe1784767844f11ea269c46143838c62255a119c13901ba13dc46d8881114a26ca06ec0dd0272393411940dd82ae0d441c0815706a6311c0d48351176e0904127837701ba13e428942b38482093c01b4233827208cc1c18dc905662044336890a856708cc42e8c4484872e7c62342338272195c11989851262154c340839b073a242c1bb8dc4846704e41198b3d0cde14e440489811026375c2e4880e846719bc29c87f70f5e0e7432b88d31209029e2f284cd014e120c2a8844d0a9108b61cd8c0a827300a409c89bd132e272411683230666247c32f89af09da217c66b898c845b00a409c8997139226f41168939135e13b411988ed10be26342eb8d6b19da0684759891e84673724121891e845b265c4e48dd7138e26bc2a9898d157a35ac3aa85ef1516068448f8a9b0cca08b209cc233110a04e447282371c6e2702119c1390af6) (ReplayFast.packedGroup 6 0x174c29186390c7a05ec483851d0ce219d42a884ab09461d8438a4df58c9e194471b89968e2b194438a8764920f18f431c851d02f2158a427c84f026e264238ac6510eaa1c5218fcda30c7218f45a9407d8402174c0ff831f00fa049433886510cea241c3b281050c5217bc6fa4be38ca61944463864f10da08dc4cb8be3137937d632888b70e29241e1bf89069bbf194c3f88531117133a631c863d03b233a26ecc98b0a72203a6e8c7f1046e209a6e4c6510ca6233c40a812d1089206e295853310353716422813310691cee09286510ca638a439d481f8a5614cc40f490b86fe242a6e1c6390c7a05e40ec852091bb193c329852b026e23726d4c63f11c5368e31c863d00da148a6cec487083d3636099882c9ad320a409988f09acf012c54440db8afe036a6a8c2f70b35155e2ab80369a8b0a741cb4d2f803e34ba69fc0f1193534b607f82088247048c01b4929895624a245ac3270685009e01a802d004e007c45a45999b56017428845818be617721f6c4ab0c0508f6155801500121b8c35586990e0208f42c083ed0b31343626884829263024417789309663127c5984cff81d601d2316c5530c5a19f2301c2f50c0533e63288c1499e700c40ad4cef8076026a66dc10f0349333e15382cf05fd1be637c82fe99971c9c29f4ca9807601ca653c0cf01c6138a649c0990fc931ce00e8c728ddf085c15286ee98e700cc20d470781120b3c1528c728d671c1c3594c6381fe07541074c1183c6304262dc05102c1223e0078015111d31461ee84189817179c1624c09870e08ca2fbc5f719fd2ffe0788eaf00e92f760fe8388979f017c677825890eb017c12c47e382ae316a3f0c8750fc614ac3f04bb790f6221429687e490eb14e4299887497432ff42884b9f84a22dba5cec4ff0a452e06601884e96e30dd462d4b6f86ea355a4c0c0f5092631ca2cdc57f1302166a5b6c05f11612da623b8dc296cf179c6ce4af385a22bca5a9cce30a392d2e0e9808f020a324a581c1bf03592bf60318cce8dfb1c8437e4af7839e120255ec49d1d352ace2488e9a9543125c1ec8422953f10fc2338d50952f04645a346c3807a1b0a549c3c90ced2a261ea84310a0a0fda4dbc0b3004211624cec0f100e9264e151809a931b03d41e04985893e08544a84983807e386c6b44981899e08c414982c48dd308543748aaa92ef12445b8497385aa2d9a4b5c0af1add25762f68d0c92b717a46d4470181da1c023c3c3e30f0d1b7e07586de84b7019c12d4957825e2aca4a8c5ad194e027a4a5c43d008201ca4a4cdad005122fe45f83c0928301440414931820a32da497c4ed025e1422494c2e91c25242e040890782f6067a482cb29157206145a54901811a024c244489982fa148a1b8c17d06e1048e42d888281af190c322812281ab19142914023811e024406a80d71a86008a002c0ed000916f62de864c8ecb22643b248fd822e070a47dc05d02c123ce01b81ab1d3d0f9e33383e691cf101474848e3811e02441cb48b1812622c246cc56303be07941c948cd8356051c0e148cb91962e8458182a916d9232e46582a505562bf2465caf7054e2da244bc0cf112d23060238b5291770cb41a841db83b604640c048b187ba00da454c317059522861f184589133241c29a8898913f0e6c6d9460785ea181a44ec32b1989226e1958e86913323e447d852b11fd1996332885b0c99222e01e80729107199c6b3487d828e00da43cc32f066200da42dc33510b521b643788850a5221ea42dc337006d200e25184e08fe71fcc3fe853912911fce299852b1001037e06f8e7d113626423f6cbfd006e052428947df8cce31820a6c14d06a91ee673987718cce192c1b647659dc6243238ac715125624cc29489368e2b24bc297852b1251155e08a81170c99079e0f981e68a8f12bc1f7852917c9141e1d58d3e8487090c1a7422d805207f4014854706661dc411686850bca13442bc8455037a0e5c54d829f004e2a5a116c547045a194442d422d8a0e32bc601850713a2029c2a38507045a267c2ab833305f623cc11b8bf705262a841c84557915208dc604859e8a0f300c2a383330a0e1d9443d4507814e151c11687ed1562141a116cb3d045a21ec3f2853110de00a4440833303f607ac38a85510aad1c5601484cb0af219cc2928715034206f46c1844d090d1c561998ad3188e0d8c1a7422d845a2744558893c8aaf157c62b81a10e2908b63338557127e08b41de45478052151c34285e509a22e742bc863f03d61a340de8455890e32cc22a8c308a8f300c2a347ad8f5a14bc29987de8f5b21ac29d87e0890b00ac24245478f721fcc3d687f30a8e3b542ab89248ff711d433b471587262a6c38a83968f5b21a444985f30f591ee6014832d108622623a7cd8f1681029e05680a68cdb148c6a6851c814f19bc05341b787d2356a0a7c2931005029e33680a70ca200a40db8685173a1ee432583390666144c288814f02aa0fa412c838916de3b043a78dd9179e1fec448823711e51fee22788db117622023dcc0a70ca236ac27b87fb0f71217e1558a88836f029c32881b710b70ccc6d584f70ff7199c0dd89508e2b009c6f541b78cda029c32887f30ff636ac27b8c5302aa0524288838910b6191419c81b704b22f3c5b7874f089e1c5242dc3e90fe61dc442d8c871c1e3b043a78237119a))) (q (q (ReplayFast.packedGroup 6 0x1832205c07d0aca0004327865105ee0c7c29b8539129e265c2e5899b06d62edc18883c112650dae11b8dca863f000403e86510447088c40a41798a6e14e42e9894e80fb01f432880011322202c29d87f30b960f344c5407d800201f418f865102f10c7e0078001024a18fc0c3818b024e04c41b58e9313c2275c18f81bd06c60e4a1b5c65303fa070c205835706d5102e0e1840b051e275c4e9827b050a0a2c509808513ba276c4ef89e300ce1ba411e8aaa8817286c4f089fb051a0a1c13e8a49145a1bd451c436b8712076c50d431f8ca62f744f0407d8002194403e81799806205203ec6510ba6172c0988127085a193c60187a7132e268429e899b0f461c9403e86911cee15f41ea85ae80fb193c3288a23132d003e000807d001e0c7a03ec0010ca2194c0bc836b00fa1fa2111c5350ffa172c111436b800205e409b831f98063722111c3cd101d05e632887dd155e172c1e687da80fb255c03dc6530fe2172c1e687ee801f194c2998133025e20d2000c12500020e1c03d808103ea067c0ff8da9001e01f433886750b9609e413a8bf907a20b141788d5514c609ba03ecda9001e00041c3812500f602040cf867106d609e41e8400f80f600041c3808103ea172c101807d0c7219c4329863d001e0c341e88291073608c428e855102f21414111852b1702237409b8dcb11bd088e2cf8e2e82f3194462e89a1193e266a007c001070e01ec040800f052219c41e8807b010201f4092800103ea0e1c0cf8203063e112c02f82310736368c0ea86390ca618f4475851d02ee1544111803707fa102c0bc852b1702237409b88bd1d4623820bcc653119204dc0bc440b98ba23e2007c001070e01ec04081ff03ea0c441e3831f024a067c6d181d501ce298c21681830896003c20583fd02ee30ca007cda303aa039c246864f0c72194431e8cf70a3a24a425381ad13c200f403b800f0d39298e32786390ca219d431e801f006a02c428e831f094e367422548f98ca237d44cf407b80020e1c03e864f0c7218f452b85d50b5601ec53189e116ca296c610851c80f718e431e81950a450006532800100f623e4328864f083a0f7414783d300fa1754143827d051a16ac5168a391492295c52c821505a2125c12f8ca1085523e6532828f11f229542188a5691f3299447c828f14a923e653280010c7e1944282894f051e09f43ef8e3911f129be21f844114dd29965398a6494ff085453dc2d104bd29ce31c863d1bdd2996532807d0002298c0c18a730c9e194452a85d5082e16ac52b843916ca01dc52d869d08e63832539ca6500021944282843f14f529960008a6d14ca27844ed807d0c9e17542d5827b051627744ef82d1042a097c375871314e529ee601894e94e727944f387611599299653689db00fa000432785d50b56194420b846113c209ec14589dd13be0b4410a825f0dc61bac35587130e02274c02c8a6513cd29b614289e094cb193c3288a65086210d44f289eb08fa105a532c64f0ca22b3421389e507a61072531c64f0ca2001c01e8043009601244f289d313b6175420b8dbf04ea0a042d5847d13ce27a44ee89df13d6125c168843519d610a2511c2351b952886384870293b32a2475d807692a31244422cc1d1541083623c841e83e711f46be40038a0a300c2a04001810210b403e8183024a18e431e88451b861c5429181970002295c4f0803d00ee1a7434f870918fa2a8452c800313f62d6450f8e0f152d000e25380f916d2386c22540018e2a02046e18845085a14140f9800100060024003803d008601244f389e513a6276c22180f904ea0a044f5820d13ba277c24881bd05a2254407a842313b227c46518ac7194a07244f141f38c7a18e42918197010207cc4f0490b81de2a842328d7a83e7141438a8845010210b403e818300ee1a7434f87090d5607cc2258a6b020a128c5a184e5154206bc2308a6d16d227fc075809c83e721140c1842d00ee1a7431e86390a46065c38a81251b86242c22181f301ca034c24684a7095608341db81af001e06f401482a30e6227ea007c70914422a842118a7d14fe2994511800f01e60b840e48afc9443018c53a8a7314f6298c51080f305c207246bf41f38c7a18e4291819714ae02044228183085a01dc34e87090886172c35387210d3e1aac31e86390a46065c092890b0e2a370c32786511c36034407480f9020607cc70e8e1f083e118454b8e35140628940d8809c9c6b14145b28491096e14ac73b8e2f8c9e194c476813710a5387e55083d307ba108c2488a7c9c3b007c02f826f0521386e34e8709085a2a84092820d1c361abc52c4e1b885a383423c8e0f83be070a706c709154229626d0c1cd0901252e079894a93771a8c483c7050a852116422870501021c542b981830c7218f4291819714ae296c4bb89e0908b159421681830a87300c2a147158c7218f428e430f88ca2e5203ec715040601f20bcc64f0ca2215c42988451d4620fa03ecda3061e1c5403e863f0ce219d44718393072205e42b0855f01ce1c3417785730c5105e631c863d0a4205e40bb81f703590c3e38a807d061e0dfc0f786390c7e18f46d18da118c2157c1788e0c8ec31d845358a5508720a3c4f24761886210fc52b828f13cd0c3e38a81f703de18e431f86710cea18f41db868d061e0bd431485731376148238ac6390c7a) (ReplayFast.packedGroup 6 0x32340f08aeb06b62d2c5718ae115d20f0c399820703063302131cae705ae2bc42d6809f15aa073c060826285af0a6456f809f15aa073c06b8ad70182042455582e905ae0d8c642869503060d6c57183c7020606ac103436380660d8a14ccd091aaa027c56a81cf15ce030401982630b5a2bc414c8363811635ec5744299813e2b5406081cf051304247038c8484c73604447842a81af027c0d080d717390786573809f15aa0424012802b155603a464680e715d6128c2508aef16be2ba20d3c5b915e105de04f8ad5004a00ac5558ce5020e2b8c66e835b15b5001e0038074823b2674003c00704b904661ad825c813f027c08e8af105de0bd408c811b073104760bb86e3013e047456f82e515b60b8c56e821d101505de04f811d15be0b8c56e82e515b6087407280c1006632ac14c85d90b75047608e8adb0fe62a14031811915ae027c1788ae305d62b746aa80d102122aac1448b7902ee06bc0d383b9040d069e6aa86ef19cd04761448d551a120474033811915ae021c0608ca515ce2624567411d813e034408c8ad70182009401580bf039607245778ae3185a1fcc1788af1150a2b6c57389891661027e573811d15e200ac0128aab013e039c1318adb018203a43f98e0302eb2da45988a84823b027c2de8ae3023a046c4f985b30c0d03266518aa0813f027c3f98a8501e2004204fc5bd15c6027c57083630da1027e246826315b6019c08c8ad7010e030406486bd194a1b6463d8ca30b6a2bc40ba84a115ce2bac2d6809f091a2da4212417582322b5c04380c1091a098c56d806701921b642da8af1194a328c06985bd15c6042400e8ae9034e2bbc2518ae715d616b41ec8cd3084a2a1421681e102ea020a2dac109095612a42da8aee8b7b04641cd811b072516ee22f8ae88b6b069c57442d7804a00ac55580e9191a039c2528aea8513127c573426386ca098a13bc279155d098e08e811b006209bc4f986630b6a1932060c2cd04c62bc401880c104ee16e41374277818209dc56f82d316b1098e06082d504c5030e2dd85bc81830b34012802b00622aac56d82df05a20b5c5788adf15ba030407382a10d7235b2060cadb05be2bc42548ae915ce0f642558aef004a0b5c56e82d115be0b7457180c301820424019801d0056395c1c68ad7034e1b5c5568ad9042a1a4c01f82889af712a422f4cb785d232da3b5cc7b0ed532360798d08988310bc69c428985122a12555cd091556075c5714aab9556075456a4aab988229cc56d835b191a1b3c63d8a7315b60d6c0e28ecb155603c456c828115bd35560788d08991b07540e98ad5191a2b5a5accb5915c535065668ae49a131fcc5424c4183aa381a13bc27715c11b9e24783d708a5098e13c8ade80232b7c006c28b15c1002e0e6806506b6002c65286950dca0044131400b801600343734b658c1603d416682f105da2b6c56e828315b22ddc6208b648e3b182c38e4c7f98fe01d267bc49115cd33ae0c08ad499d30b3c6ff488385e227cc018811f19d21934441866304dd33a601882f10b762d641374ce795c209cc56c4cc18e1e1c443668c7b02da004412f4ca198fe098264ec25d18fe01e260ecd0f1bc12f7610a82d101ea12ac2548aef15d2022c248806916d22a843888ca318f6329412e81cf03960d5c56a8ce715ad2f565b48adf01ea00fc03a869d0e122abc57884a915422ba25dbc0f300e90a261448ae096d310d45764b65854a0c021b2c36515c12d661b08ae085072b1c1414acf8b5a127c65186e5084a027e00a809e958f03d416f843716610a0e542828315c107ee5638ae30392073456b8ad5152e07ec0ef4ac7894e181a562c6d115c12abe56f82d501ea10dc5988a8995b629ce13d8ae083c307845328181003a2bb421a843915d632745424a6595c206660cc8a63950a262621c8aec8da334040cb811915ae072457183c51bc61b42405c09f15cd1fce1478ae08b6f16b41ea849f085516ce2db85b281bf037c562843717c9037e2178433159d029606f87f3014a14ec29a880a8a6714cc29c8988944724cc41c813711551f863f08bb6942703ac71649d780aa058a106c0590c9e1944106498b80ba058a106c3dd0419203e40782c892af03cc22084bd199a01ca47cc00113a912e666084b891d70f7420e48e18026108a46fc39703ba0e42080c1011281237628284310ff91d6e2c1875a919317a42078900917b38f4014480f803600b418a82588fdf08c416147e98122023c6a047db87b2125c21547a78122023c6dc414d8492053239dc40f17aa256a392c5eb082a342237ac58f048e256a374c32902520d0a2d7c8210966201a2cfccc30e5d14f6328865311ea36344d0440b8b7e17520bcc1af121501ee07980f1149d003e38487228003003c000850500f604cc6018178863f01dc111ccd9154105e632780a3904e3a04415407b8c9e194c03d8ddf11da172c03fce7711e101ee329852f0a6601ec3f3400f8ca2194c007807d9806233a007c65100fa003c0bc831e801f01f40008651044601f42b286510816368c000873b0c7219c431e8187031614dc29c894f1342003c50d89e1088e09f403f828718c6295c28e8a55147228b41e883d5130a30b4530400f8c9e19444cb840b00fa159400780010cea0a3c14289db19d208dc5db82cb014602bc107896d078a12cc4f1856d0cf6)) (q (ReplayFast.packedGroup 6 0x1e0c5aa442987520ccc6d34427884e1594295886d0b9610a4446449b9762219a246c4ad089610f61f48e76885317d430685671d51109e213886b10f6172c43b85f51b2a159c76244278aca10b429a886c8787011c1fb86b30139094e2538252873301740a0841c86eb007c018815c86cf0344774436582a6051c2c84363869a37e21b0c0f9016d0d7e08686c285db10cc17642f5893237ea179c17109223ae2176cd7715410ba613387de85cb0fd428542d7822e1e7a14cc11303590a260898d52850703e413ec055016509de331826b18c205ec6f842738bca36b210fc153043d09c643c835284c72dbc02d8b7084bb17b4165425b86562dbc1ba827107a1094e1ee845e843f094c6db421d806600840ad41a7834e210409688c4834f04bc09988328333206c6ec41698ce60f42090c90502422c5c0c58a98824306240c38a8c823b0b5464c4103862e0f4206bc0df087a2b2a044c44f0a990196203851680731a1c71540158d8a04f2008c3e9089a25aa006c03717fa1fda005c113160500260528b28800f2a24570800705a20a2c56f4007800e0194573400795121fcc542801515b2085400380e90016022434e8c8b04ba00e4376800d15be33a456e825f00122b54008838d04b6071c56b4039802a2b6410a80890d3a322c12e800b000e03a43f98a8500c600e400887288113005456c87f3150a00fc004800701d2381c0384015850a2b82008c089010e2b741c68ad680172a240048ad515c6073400380e90fe62a1476587f3150a381c004c00702062b9c56f80d715b60b44004869d0e12322c08e800b0022097c00a84268017002434e8709023a2b7c06b8adb05a2322c0058aeb0922108c00a825d06ae3404570411d8fe6298a004c7f3150a001c074800b155600240c0818314ca01e2004c7f3150a2b7c06b8adb000e03a406680cb001627cc1ab866700122bbc28c8aed0872048403a807915b201040b48225183a2b92004c2d10fe62a14003849d1c062da40b8811d0012357c37540d780162aac06b83650301035e5738183000e03a43f98a8501ae1a7464d8ce681af060c56f800701d21fcc542870915c206641398ad91936035c2d58429093e069a0f0c5ab0851001e0038ae682ef010421e8bb682d3002c555818303020d7c570403986ae002c555818302d233aa008c5ad0071001e3f98a851312001c575801114e62b6c16887f3150a3554598803980722bc2003c01114e62b6c16887f3150a35545558ac7000e10dc2488af10d1e16ac0bb8add01220bbc073806d15aa08740f0808b0e6e2f64574421d839a0874571417794e62b6c3f98a8500220b442488d55086e1a3c2d58ac715e2001c0bb860715c508764f981cf15de34d40fdc6171899078603186b482ef29cc56d821d011212443f98a85086e00441688d5500c61ad424887f3150a10dc0088a7315b60b440bb825d0dd6322c34e899d0012357a0bbc1cd15aa0d5c5624175888605ce23984e282e310dc5db409f807e31fa003cae715b6001c56c817115e22b1c684400785a201a4646848d05062bc425484ab15d22bbc04583d916d232240058aab039e2b543f98a8515421c443898c7b0d4e01e40038183013d05c617b8bdd17aa2a1206bc00b01ae1cb456a40d78d3a1bb40b98ae30d8e073406b835702e1035e07480d101ae33dc701417381a209cc56c836104de2fe41098ce915b9048601f80e900e9027e1ab81808073003456f8ae115da355430c84a5024200e456e869d02e62b6c179809e80731fcc542800b13e605d403c80751c0e00e4020803f1a022b9456c836706be110c2d28dab1a6d05d621c8ae682e7002c6458b7718ea16ac1ab8d0115aa0d6c6938ae282431fcc54281050c321294555809105de24c4678806115ce381c03c8cd915422ba430085ab08ae350206bc06317f2087c56e8ad901120b6401f8c6e81870f6421540c1820e32da04fc5b90c09002e573800b00cb12742488aef18262baa005c02500562aac0f08aef0016035c57884ab01ce380c00580d715e20d8c0f08aef04c6030c56d8ae7013e2b5403280c1004a00ac3f9892916d22a1456f86b502421c443898c7b0d4e04740b4807882432b9c0618adb16d200ac01280d715e20784577892915be1fcc5428af30b56027c56a80c100ca002c13183630d6a2aac25580e7154207ec57440d780160784577802501ae2b5c0908adf19ea2bac57380c315b6098c06087f302e9048657380c315b60784577800b004a00ac3f98ce3150a2b1c575400b81862b6c573809f15aa03040b9812115e216b40058ae305ce0bb456f8add16ca2ddc57586eb0e26126c2db8ae908ae2b920b9c0e501862b6c0f08aef15ce027c56a8109017e32346aa8aeb15be05dc17482e302e62bc456e86cf0b5a1daa090c0c315b6027c56a80c102120bd41778ae315ba07341ad8cde81871fcc54280c305ca2b7c6aa809f15aa0bc457181cd05d62b7404480c10511030e0f08aef01ae2b5c090811f013e2b540608109006227cc131827715e2030c1b1826f06ae1a540e6888315c509de14c827d150a09dc573429983c22bbc012802b19c62baa131c02500562aac0748c8d01ce128c57541e195120b5c578829915be035c56b81ab03c20b9c33d8ae283c30a6456f810315ce0b5c57885ad013e2b540e780d715ae03040128aab04c6) (ReplayFast.packedGroup 6 0xda19fc3a906f60cfa1b2c4d104ba1d64761805f11d5050e1c088bb065a3114120824f1262194c16b8887114a0d940a581431311221e16b8886933313f44524989865a31141c0824f188e22ec4c2c11302b9254e1f484b31ce924c6196838102c924be469895e925302a401b49058be62592286c5f30a1923f62bf896491e71a5401448b1870e36223f6c4f711490c4e183831301cd1f560688c1e848b09143ea846508c62c123eacbbb08d22c1a122cb09179a119c5de400d815e070c0d58e29043e36dc122800c86eb1d1c3ea435386ea0d4a18dc31b0fd9006600c8e8e9153006445441238032048a177c01905dd1fae00c87ea8ed700643b54877803221da138c01904e10b5e00c82d68b2300642c848a5803222921b2c01906c921f600c8c9490f300645b640c180320302006c0190019199600c866490b700646cc47ed803233823f3c01917411f3e00c89308f9300645a947c3803224a23dec01911e5079e00c81e68f6b006445845078032141a3d2c0190fd91e7600c887881bb006406e474d80321d323ccc01910b512fe00c84be8567006415947938032395a3c7c0191d3d1e0600c8e7a8e1b0064386477f8032384a3bbc0191bd51dd600c8b508ed30064668475d8032338a3a9c0191859039e00c80e689b3006426c4037803200da3a5c01917f91d1e09b812f0fcd1cfe196838502c91cf62278c788c3736f4118861b04b9183e4b38945091a183c4af4739980e08b2307c4b317c9120e241860f01611ca632982728c1f008461845ad889a1ca22d1c5ed015e0b22286cd510c1d12364a7850d12c105be0a1801902dd0c6614e80af06320f7c1f18d6e863300644798037071a23f2066c1d30376081a04dc4010a2101be14181c102b6057c08b8c6480db01141548217013632fc53c406b8032054c43e4061803202bc12e830b0632070c48284c30eb2129c6db85de804b174420f4019803212340fe8ea480330184140806f091a01ac1c0806d004a00641aa8c4502ba1914711406b8b460064012806f02b60334030848d062202c403587530eba1ddc096800701321e743da8d3b0f4a24bc1bd890f0f0101ae035806f0e9601ac0378061091a1cfc3a38739079616b2035c06100320094037815b00d5168e00c802500de056c030848d062201ac39e43f787aa0fda21ec3d5130901ae246806d00d60f2c090406f891a080c7524061966a300c030806b00de112c3de85cb087a1f0a037c5d100c301846d580611d4a1234344806f00d6009400c820303fa056c3b48e2b0522168c7558d5b0efe17523b4c48d004a006472347438bca3642030c7b500c21d0c246802500323a940fe879302b9018624680610eea0e1c1c089530ed232ec3c7474380da01ac0cf806f00da01ac09087430522345406b40398bca00e23c9c20309191e16645869d13391df624884228c2f0a146db45f18bd63642246c061091a1df43c985f10c2d1df624685cb0be21f0a30bc5cb0f3117c624685f100da384432085510c2d17c6037806d1c22154462e839b0f0a2a443be448d879a26642e987cf13121ef43e4806b0be212343064999879a1ed24c4c3cd0ba21ed212ec0af04b91fde05f80728e973aac1e6874a8b5b38442a8806d0c820cf42808ea50fee01bc012801902c22c9458d86170e9616b4762492f80da01ac09047f783ee1fda30bc06f0c2e26b23dbc05d0f6d102e13a840a920b023c5d448d991b22c2407a8afe91b303b40778ba6919f26bc2a989bc918b026400348bd87ea11c2091c3e702450fee282804b07f512f624a860b097915e60ec857889bb137431448a981222c5244dc0871a15223e06780e309cd220e23185da8aaf01ac02885568e3b125438e48779cae1a323bdcc391a31120e243877b090521b605785ed1b3513ee27d815a90d72664323895a908303b464248338a5a24ba3f7c0950fdd206e0bd837f1b65202e3808c97191d1fce07787f29013057c35e815a8fef0064012806b02c6067a24cc0870a8a12645e447eb847e092c01b41a7834e202409b87ea8fe711942478c768f3f04b40d9451f89ee147a3c3c7871b8a04bc09688ce8f0f20543ee81370fe11e0e4e1852d13411dae0a28151006d046616e811882eb12840ba473781da333a116c5970459029e2cb80a6800b07240024451892e1142373c4630dcd1cce2488c408e5b07f445e414d870a0532394c5e51a191c460758ca88ddf0c5c60546d9807633fa36bc19518c51b460c38af6804700bc01146c38bce22a2141c1c105050a260dd82888d7b13dc2cc41f381fa07ca35cc6670f0d1ad625388d884870cb412140238036008a359c653113515762ae84808d3303e46be427f81f209fa177c05b18b105ce250817281bf0bbc6c740d781ae037c21c843508622b0a06bc0d70d3210fc21d8ac88d332f7c2208ac081af035c5f046958bce3642347cc070051185e2f78ec484db09b411745d98bda36422dec4f70a3916ee3278eb48b6f36ac27b8eda8b6b19446d640d781ae2fa22d9c5eb0622376a081c687020508f611d89cf0bf2274211dc5f30bea2732033c21500ce0aac02280850dc608f435586990d2232f4374823a8afb33140c0450b8a46044433644a9994634e2137c29105e209ba0eec1dd076d128e2be8e5083c713dc6d5851100ba106c01983e10a3a148c0f181930302))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c06b84d30226301c2f68571059601540ae4113819a2a6a07ec153077a24aa072c5d502de02c434583850ca60a2c142827b0296301c34586530b5605643478db7065e0cb4345868f014a300c54d89850226015407e80e5071a232c39d886e81cb0e445868b9317562dcc1508067042a03944ad40fd8d161a3c1cd839101fa0a820a5c16f070a137c0f180a5082e052c3378547049e2f920f1c16f0cc6078a16bc7bd11cd098e705848882df05bc13180b1065a210c45d40e581ca180c62f4263865a05bc0b2802883bb039469241999cee3a044e640fd81c203f20b7c1dd065a1e9c0cc816f006602c40f780fc83bb0664058873f0faa0772128c39d1271052e20b814a849f093c128899684b7300c11e893b116e2482128c3ef07e625e2127c3f107e625b211dcbf5153d0666196816501620d9c0ee4153980624ac1ce88fe8297300c30740fd835a1a32058c0b1040603f20a1c5f3139103f605883810e7e1e9c544816f186e1d3c019832d035a311a058c38101fa02c40fe826281630e0405880fd86a22dc419840b1828600e40a98241016203f40a583af0b960ec4333825102ae0d2c11886530332191c2ca802f1a1e39cc2a8824f095a12fc11d825b06aa08f435d423b84a208ec12882d70ad21dba16bc2310cd1093e143844a8333054c0a580390482093c05880fd0b960e6c0ab834b0ca6048c16b819906a60d543e6865d1b8d06664098c9f03310b5e120824f02ae0d2c09286530d66048c275866f0a121ea20a5c0b10cce054c1a5838104ea0db207ec0b102a60d2c1c08667029603f211dc5690945052e0588153048208ec1d8814a84770e040a9834b0cce09041b781d50297052c0658208816302c40a1c5d3007102c60a9824f0f4e090416b826302ae051c0a183810cda19541a78afb0aa202c41a9823b0cf90d3e131815702860d3a251c99112ea26f425189be84c7054c124826313110d56414899b0a5a26fa1a9c78310590d3e33783cd03310ace1fa89a084c7054c3d382410295096e3ce8dcb0331052e1c080390296246c159415387022dbc198834e829b300c11e4039870200e4143835500730d4c0fe84e70b9e0e041a9814d09ce2dbc11886670fc60cac13186531a6e054c06580d90072138406b873682a7053433384e70d0e096c1cd8353029a2cf41c087e3014a098c19586670ca634dc2738b7102a6172427e8afb0c46154406b8a9d0d0219744b147378f121e443c68abf0f29139e0a68b9f029a0d4c1c087e3167a0cac1318b6f0ca61cdc3338d37019603642738231014a035c3cd86690f211cde0a6826306560d4c1c08b71028e1cda0a6c35303fa1e9c4988353029a24c41a9838102a6059401984fd0c8a19b2498c02906a51dbe54e89bc8e6f194c2ea899902a503f607e876e86071b6435286fb06061cdc5be42f380820bca1a9c381186e22ec498824106a50576331815d05ae044429347ad8f5a21ec29887e4955f00cc20e473b8e762242307c4df0c1d2a7e4b389450966257a1a9c32d15360d4c14c495b9d32097c1688bb88deb1bd454f46fd92b62aa225dc6fd09752ab65c68189167d2aae60188048a8f2fd44bf89a10a8e270a54fcbc716ea2ae24adcb87086e2e2a1aacc3d06a9239e02e841c85730ae41cb48c996c62be41548b7a8f7b00cc010815c8e8f034407082088e7721ec741888884df09bc1e846f58dea2adc21a8ab48deb10e45974665842a019c53d4591895e25fa22fc10509c903f61a7835100b6308a058c23d0e8d015e42d879916a9006639d88c9081e17a44738d9b00ae006437a80b101a603f422f8c48890737742c8866482a309747348ec30eb20884048805f07ba1ef20a2c8c90e76256c0a2815110b50b26048808d059108062f284d111de080422ac48308a9203e2f38091011a203c1634a999862177a4c0c1550292216a3dacec30f6a1d62418c2d313011d1e2fe8bd686631914198450b8cc613dc28543758e8e0dd441847c981ca1f22548c0eb152105be196816e82871e9c0a1400d82ae003226ec68509b912f607a84bc9133143c44c475789a21d5a35cc0330d711b7e01d86de8e3b0b5438e47c981b21f22548c047153d0bce21b82f285db0104176435f83160d7a16fc2df1661053e2d1814f12d529962f385b4903b237c40e41599b6e1e9c0ac832d14c92a16687888780ba107a129c2530a4d0ace44382b306a909a61348a84951b36ac6ad859902920ffc3c987eb006e0a741cb81bf05852a26498802882df0e140b788ba950b0a74117491b87fe356a489c2d117fd24260d58036901b196c32c891a8a57244c29589088f3b14cc406415382a6093c1208a848663192c198866c82a70d3c1aa81530f392a16035879d06a107761968c37150a07746234a85865a30dc6c7839086a703841508a84865f0cbc1a94a85875a2d0253ccdb5072d29ce1f48eac94cb39bc3f6c6510fd9142e2858daa94c7057c003474f81c20eb43a744ff89fe13524c7c3331bad207e2f58c149027207c4c785391025226608b88fa9033034407284e489ab199c44c44c389aa130c073480d903214ac406438387520e0a26dc4f715f636aa1dac4c709b6039a1d9c3b3076a039a443c159110d1dae53185130a2210043b54a6389f21d2c3b584110a2d27ce35e841b1ab509de1bf827691d7081407348878296) (q (ReplayFast.packedGroup 6 0x13242f5864f183609542f58409011a167c3c981ab09fe0ac212ac0af0bd6121c204808d09ba0954619829d0b4513762f58cb28993173c2cf864f0d161a3a238cd171d390ae60928630836f22fc0dc414f8afe053a0a3c21f065a06ac46682b9028d01fe39a81b7073601fc49d839d12420ccc1c88293072606844d8833d08e2152c33d836709921cdc4e644c9824a1cfa238c63509da0d0c108899a8613113c68841b780fe0ef449d407f8f8a01fc18483170bce11c427c8849036e26fc26e84c90a0d06de23886731242197c1cd81b689f311c433989210cbe0e6c727447180fe0c242f3868702060a14361847110aa06f46ac867688e302c43398471105223c4725892088e3302418442c785360b1a184c67312420c244df823d0cbe19f42a989b086130c2442a80b10e9623c2184c9cf00fe11c418481fd137e0a6c734897b1362140c4e6447183d211c2251c5ed097e128c3da4471939a11c40fe89cf137e2d5c4d84471939e01fc33989210f8a11344e689b1089e25ec3ac80dd128e26fa0dbc8d3136101fe27c807f036e269c4bd41b780fe1cec3a789bf036e12bc23841b7836e0fc4238c9630ba601fa0dbc88d015a39d442a407f815a1d3c4df84f9139e01fc4bd84b3111a21544bd8099036e11c203fc4f90ebe271c058807f1ab51d7e47484f98e6a02b427c86731c9224823a7c0b111e202b442a874b8ce62484725820310511cfe6b48dab13351cee2e789c68e6f33542ee46738cce19ca39ac0b111e119ce2bd83331d660ea41bd836d1b1219cc39a82751a651cd60d08095037a06d442a472981ee07dc74946a9906e04dc48642f581622f6a132c3d708ce0bd4354809c84530994114881c8e4b007c67946bb9806249233fcc030f0d05560aa874a8cd72fec33546699806259a331cdd50559095612a8247006d047e3268225023e21e232dc9630bf2259232cc0690116125c652464185a22f12241c673091510463f48482811b02340498486844308840588258829f3a0471b83e90462053a200c40108221e9230bc2370c2d187e3448d028c2f02c4451460f852625a22edc48f08c61cd224ec6c70e121274470835c8b5f0074557459f8622093412e45959ba21f922c9c031003a09622c8cb87093a2e3a136c29d04d915c62d7882c8abb191c392874a843b087474845478fd60b0a19bc667066d14ae1498ed08a2b14543f24527847a17f459c4515900e057c3c380b7118a1f72285c5f90cf91426261848689f7215c09b899e89f3266c09b885489e321ec09b882e89d71d642268d7880233a0400885da84c7098c26f43718ffe22e219bc33706e101fe1f4807e89cf05543db8514896b12d46ca423b8476270c2c8896680ff01fc73b888c80ff3afc03f44d984d63bb219ac05b04b10ba619a82e889070ccc24143f78c42121a048ca2107ed00be048808d058d009e14e80268037006c017841d12011356325812280cb319427d8064894702ac68e449b83560e5a24cc4491d2509c61388a76891b198c293864704f626b2213c39b11a509a62c9826884db164c136409b89f2026a1d8c4f715190e160588d208703072c24c4269867209a218cc091063101be02a806e84e310cc53841478066051c13843778bea396a1b7c68711e50d4e05887a106a5069e0d387d886cf0ccc40d43558c8e260428a426d866a09b21a9cdab0d7a13dc26a815a869f05ec320434b94e6356a1a4c59f1a8d0cc60e7855c8567343c159402d805a00bc2ca432f902e113c40342f392f226bc22789c8856708946b140e581ca19ba121c4cb1d2d090606e848682cb3a2c24440b1848202c4196816504850a662138884848302c445d832d02ca30dc12080e084b71364225424f849e1232124c2b312fd05c64cb852d137905be01f817082b32034335413987aa0bca072c66b0cb2196c29540b186ee02c409c824901ca0c542f382cb038236da09cc0b1049236dc07285e7062a0b2c02a813902b21ca40598df709b902c60b7861704b600a419680b11085096e058816f070a0cb407285d30b9e0a140ac86850e52096c2da861f0af20d9c3468c01103a144469782a084b736dc196832f01c105660b780b1070a082a070ca9b0532038415088de82731724072c0e50162300c09c893f124a08f445b414392ca25142278954827302c460180e5047a04e41968143073605641ce8391124206fe14985fe828702c40728c9f04b504e60588c03127a039449d858311ee197c2f9832d0cfe0e6c1c882930b0103962e280e50162300c11e8139037e0a4c0a189d1099e272a0a1c0b101ca04e40df8293065a300c11e814305ae0cc46018bb1099e248a198c4cf13990b5e4e48697123d06fe1248db7065a02c440e839701a20c1c37b82c3037e09f20a1cc03127a375c49d4139980608f409c89cf127e2e6449241398286300c11e8c0305ae04e44d1849a827324f409c886885af24ec4e789210ebe22320f1c91f1cce24e20a1cc030286247c45b893881cb172c07285d482bb36ac20b40e582de0a3c072861702dd044e0838d6109e20c82072c11302de02c407283491085056649e839d1245050e0a189ca822705bc1428db702de0a1414580e5070a02c4285811282a720ac2f9882c82270cbc1a486530f4e300c07e811302a6329c14c868c82a70b5c06b414b85ca201a089cc0301fa) (ReplayFast.packedGroup 6 0x2e0c3b8889d000a1f245bd845f0f9e34ec5c88df9023a2d8a080c01d15522e340c58b1b010a060c55681d5041206ec5ae81af041e320c333811100ca2be401d80eb010e2e2c51c83af06d22a4c43e8b8918262e3c26d8265170a11ec47d8a850b4e355a065c42d01d6182426b84c7041e0ee4343867707a218543bb830280db021c5c58a390c4200745548aad03aa021c5c58183010a01b42b984c509b6032c1e38775040e02c424240cb810e2e2c05fc573003a2aa45568b8d03162c6c3dc8c8280db00745548aad171a062c58d8c830cce04440ea806515f203ac0438b8b030602141048b5b035e2e0c3b8889d0f921c3422f8b7b1a7601b46fc8b62803b021c5c58183181e007405f851700a202c406240bf810e2e2c224801d171a021c5c5818302022c6c05883750a761e1a00ec0871716060c6078b85017e15cc0fe80cb1636145c0848085171a061c59f81eb010600740c08b8d0a0a2e1c3dc843107360ef44934109810e11245c540cb835e021c5c580bf0ae62e3c5c68183181e2e1408081bb099602c45ae8b8703962af46ad870b18b6050436a81091d2e08d40d240bf810e2e2c0c180bf1636112408040c582be056c08b8510817f060c0928b8d030e2cfc61386d700ca070c64081da8127188c26f406580ca070458d80871716060c5c6818b09322aa2032c0871716060c0428065155207841048b8d155a062c58d828309960caa032c0871716060c749804f01ee02c42658b8d00ca057c6138b1b030e2cfa043c0cb170e124404984ad0306021451c80870aca0aec1038103030a1bf405f81c50306021406580870576081c0c280bf018a1a241dc8a390126040c5c382a3182e0b0415f8b7f0df205ba15dc0cb012607860c181e11d2603dc69d80b10cfe057c58d41e183aa0b9a0c2c0870aca032c5c38491012612b40c18085147207c40818aa90dfa03cc0c281c586c221342308059096e2e14254871e830b28e404281830126032c04381f102062aa4079868907722e1c24880690582305c5b182bb057e0fea081c0f719f61b82043c0cb170e01a40498183010a082410581c503a607640eb83b916ba2e3c5c1808702061b846a482a310622dfa081cb87010a060c065820903aa2cfc0e98b5d010e075c5c181c5187e082c3a3849100d2024c2568aa90dfa03cc0c28b1b050631b469e846102062dfc38e82d3172232943028ca303c1032e04981c116360f7c06543fb96fe1c1c5bd43df8306024c749842d03822c6c0de8b5d021a021c0d78b87027f04fc5c642358a8a2e2209fc069010a18741438b8516c60f5402585050e661c2c36e8c7d0d220fec11a813e865701540e08a870072310a173caad155104e6042861c8127024c09c8b8503060214173430f88ca2112173caad0c3a2aa2049c093061e07540c181db030200cc00e878f03aa060401583c703ba1dd2049c139170a024c58d8183010a1874065c0cb1551024e19b81d5061e04e45c28af90306021451c805d0c3a05e4158809317120b9c0d7820702b60f1c195857c85cf2aa407784ad1bfa1ab46518b870dfa2a820bccaa90076017425683df07c20f743598b89170e1bf40bc8c428563017419b866703aa00dc15882e7078e02c406688990456350a1e9ca390d720f0e5c4890b170d0bbe0498b8714721474177854b08c23142187c139170a060c042861d061d0e1607784b901390c3e09c8b85061e02c457c80ef030628e4554829100762edc02f85a50d3e1aac5c68aad03162c6c6418c431132199c0d7899307090c3e0c180850c3a2aa4110c441171907fe2178b8682732be428c8b8c823f149c38140ff88d20f0a074c0b102bd033e05881608197062c5c64085820a2e2c18780ff010a2e140828b8b155204e45c34085820a2e2c0428491170d02165c68085044203fc55480cb155a062c1b48c831635032e0428aa90442137406980cf01a21da457c87110d3a1b1c0658b3f1a320e2c5ae40cb84420da408d8d4d03fe378a042c2210c92191432584dd020a2e2c06980d1019628e45c180f915f203fc3bf8aa916fe0b4c04281c9039a2d7459f8b8701d21c4434e87090efa2a841e98b890832047c230854a81d3060c19981da810b2aa401d808509ba03a457e422189f22e340828b8b04422e1428385198d622e1a283c6af0196034c28380d10efe2dfc07f8aa909ba284c15182ab054e2d8c6c78b7a84431abc06580d30a0e03443bf8b7f01fe2aa426e85190442284a361c48f1711146635780cb01a6141c068877f01fe2aa45c68105171628e4556818b1636044428d85191a1e0bbc2a58b868d5f141c0828b8b08c211942348b8918a22e12339c46108ca31445c4459f8e3e328c559454b96fe2d8c0b78cc30e01149e38487328a0f04145c5830f971e0c3c2b38b8c84430a8c15582a716c62dec02f8220861f2e3c07c8af901fe141c1878b888a0f03fc554803b020a2e2c24984dd172a04145c580d308c211a43578b8484431694110416f955205bc5b144f981f22be2187caa9007604145c58493061e13760828b8b171a110407f8aa8891308845bd40df94261c0415182a716c6037c5bd4413871a2dea008c57f002102ae055841309110dd61ba87fd107604b445644c9814a057c3c38526881332d447a42b18f32331212ac5eb0c9e132412a80350066008460d87b484ab))) (q (q (ReplayFast.packedGroup 6 0x2e3406783dd01d2021c55481110e221cc4230869f054631f409e813b0a020cf407f80bf11920b8c19081011666107a080cc030ba208ec101880481ff16945e74087819a021c067cb8d1716033c074c435170d033e0058b1b00860f0c5c540cd97162e140ff8b8b170a00140058b1b171a230435686c501de1414694801301fd00565c580ef00162c6c0218005171a03345c2843b0a0a230407f86ad00260052066cb8b0c122e345c3849100162c6c0218005019a2e3c292856712ae2aa40ca8138819b18245c68b870922002c58d8043086a19cc1c24087888e021a064c42d010a1bf43128172817f2aa45b1800510be2dfa012c00b1b56002c05f805908f20f7401240bf9b5636fa043c3dd010a014c041819518621492036c435171901560058b1b021a001422b8b85008f2af44578d28803b252c66685da80172e1c005806d1ab5002e023808715f2002c02a8b3e8017059c0648085008e021c57c88710bda01b45c2801d000a28e42928561001630645ae816f1715021e00e80bf1716021c3c540c9810a011c13e8af9017e2e2c00e80c90ae61642043c0bf17162e340368b850862011c00e8005154e2aa4388869d0e122af404340c9971a01b45c28431003a15940028d39120e1c3a05fcb8d00da2e142188047003a1594248811d01de167c25b406d971a011c0028b87017e2e2c0f98af901922e2403680bf1716111461e40c9817e115c5c540bf970e2e340238005010a10d406680bf0e3e1a840648b8901d22be438880cf155103a623c827c817f2e1c5c68435003a159400280e9155202fc57c89bb0e2103a60668047019f066c07440c9971a10d406440cd970e2e3421a8491008e00742b28085019a0f7404d8b891afa2be4077830e819b143c2808b87171a10d4248801d0aca001429f87230e4e1c2438f8aa117122bec25384190db6118457c80ef096d02fe02381f31716021413e8b8d003a15940798441017d011e023816c819710e45c640bf88c211e436184b6808f02fc554803b008e2e140d7801d000a06ec5ae80cd167e320c0678b8b02f21bf4088846108ca032a067c00508ae2e345c48065170d033600281c7019a15cc5c78d190d921b5466d854508ae2e22066c10f038e00146838b8b1552001434e82210e2102fe0238b85003a02140fb861c808f2e341f481af017e2cfc02380cd1551011e023801d000a10fc0888b4d152211845c58b89094215cc641866711421472066cd5b00a102fe00e80bf0e1e03345c340bf800a1b3468c80be819b2acc55e8b8b010f15cc5c7401d800a033421680cf02122e1400e8087035e0404230847715f2011c08884491551044638880eb1a9d0406067801d0942021427280cf1472188a043c01d019e0214043847704f9021e066808702022aa404080e8820304245c280cd019e2e1c2168af9000a1c4434e8709171a2af45c786a50df61a7c355801d094202140808b63022213942308a130e0223245bf81d90e19044630486250c322dfc5c882d5191d040606680cf000a00742508087010a016c21680b10ba2174c0b184e50062118412c82a31425015608880b113ad0076043801d00a22aa45c480cd085a00145c38101038201540438c25003b2e2406780cd085a001459f8449170e2aa400e8aa115f21c3c3668d1916ba074c005416d83822be2084c0cf08860332080c01d15f1033e0438101170a01740848111031e033a084cb3f171604045c280cd170e111c0848aa8822f1c243638423002605b2080c1011716045c59f800502de2e1a08bc087010a063c0ea80510412045c5544051822201440c880ce82df1dec399411d810a1184234827d15f1045e00281af03822d3457c40cd824a021c5c680b1118e02941a18e4906461f7c3b240bf83762d72043cb87017e2e340438b8b0a0200140428a39086a13dc08b8111019a159c5c78c3d03b20cac0c78c830a362aa457c87450412024401d8065035e2e141e98b8905620bba08bc087171602fc59f8109187a2aa2084c00512ee1b3468c810185122d72066cb8d010e2e2c21a80bf0a020014400853f03221c144bb8aa8817f2e34002808509ee34ec5c380bf1b26356c30e83ff15520a0c57c8065019711745c440bf810e2e1c69d842d171a2e2c2808005010a09f457c8091170a0ffc2238aa912ee01943828b890a7e159c20c8b8e81231ccc02384690121021e6ad8443010d003e0078540810f021c51c8092810f2e1c5c680051ab611f4203847315f22e2461e806d9552019621c801d87b2125c75c8710800b02140c18087171600745548b8d155a062c0ea8b1b1906199c0028065041e029427b87c91a0a269c41240658162021c5c5801d15522ab45c6818b1636320c3338005010a060c0ea8111017e28e406581af00da15cc5c7857716ba019457c803b01d6050447d8b8504ca2e243fd8e96819715cc2de40bf840e00e4404406d99020332002c01d15522ab45c6818b1636320c0438b8b010a001426280bf00da023c1d9406d80da2dfc00e8aa9155a07540438b8b000a131404280bf0eee2dec1678573171e15945c6818b1636320c0328af901d6018c0c18a3916ba0e045c486b9048502fe0438b8b017e001651c80850306021c5c5806515f200745548aad03aa2e340c58b1b00da2dfc0658c830cce0444104820f035e06ec1dc8b5d0202) (ReplayFast.packedGroup 6 0x2c6c00280030aca15cc5c68b8f004a011c0ca8aa900ca10e457c8aa103e61c3c5c287051bcd011e0ea800f1712002c58d80050302076c6d5811b16ba0d442a281a6804b021400a81d5004a081c0058b71163636ac33f402582f60052001c015001e2e245c3800b163600146138aa9171a019421c8af9154207cc3878b850e0a000a00ec00f1712002c58d8005007a03cc00e8073170a1a9c39084b708c2119434c8af8802b011c012800b16362cfc085800f17122e1c1ec849700d2022c0278aa100921b2438b86ab08a2114c0258b8f0a8a2d7400a81af037a2be4021809d01da02843488b7f0546084c14a8e3316f500560e981cf00162c6c085800f1712125c0458005171a03a421a8b8517160a340f9801516fe210457c404b970e003c5c483d9092e2cfc012804f08560124364871708a6160c36786ff0d5616ac550808503b201544548b7b00b2012c0368b8301022d743b981ac81030ee42f783a70cc216c2036c4ab0c0d01660d7806d00b22d72036c1af00162c6c04781bd0f862be45bf804301da027202cc005169d01565c3800f17120f6424b8b3f004a013c21580490d921c5c22985f91721012e5a1806d171501260078b89170e2cfc01283d9092e011c0058b1b021601a4045800506ba34646d08b8f16ba2e0c1438b630092012c22987190d26085c209404b810a023c3a9800f0095013e0058b1b0216003c5c483d9092e0014042870b0e1e1c5c366845306ba34646d08b8f16ba2e0c047875300970e347314047967e2e1c0078b8900162c6c0028aa9007a011c0278aa0808f2aa40658b86804b002c58d8b3f001e2e245c38497000a11840128b8508ce2be40238aa91cca012c69c804f8e1e1c4c36686a70fee1202023c00b1636042c0078b89092e001402780f704fe06bc5ae8b8d038e10c469481170d81009659f8025171611845c38085008e2be402a8aa9088a14942b9880280ab003c5c4800500ca2e32023cb3f004a2e2c230800f17122e1c24b800b1636001451c81f3037a2d740e3804716fe0154554803d01e22e3421c8073022e1a7202ac4450e52024a023c05908fe35743108c1b09be2254222819e804b11840058b1b0216003c5c48b8707b201a40458005010a11942318af9170a016434c8e2704fe06bc5ae81c7004a03d45bf82b7057a2e345bd8b631876085c6984025838e002c58d810b170e003c5c480250d92324436a8659034a0b342a28b8f03b21da42558b9105aa0b6c5bf82b716f500960e3800b163600142404015811e021416680e7094a2e4417082db08262e0a007c08315f2003c0278b8d00162c6c0428b87002a02cc230847708f22e2c0488b84802b025c5c78b8d170e002c58d808116ba04340418af9000a06bc02380251709003e04b8b8f01022d740418af9171a1134554801517162e1c21c800f035e0152007c00b163600140f98c03170a14140078abc812f025c0418af908f22e1423b8b8b08c22e340058b1b170e024608f8d66810302045c78091035e033a048c09117162e340418af901022e3c25386db170a002c58d800501762cfc0858d290d821c245598b868177020c57c8081171e06f454b408181062be40de80bb01062be42268091171600545c6800b1636001407b8479170a145c282843b107602043eb40bb81062be42268091171600545c685670926002c58d8005035e03dc2308479170a141421d80bb096e332c38f40bb81222e2c5c6808315f206bc226801501ee11e45c2843b00162c6c02584610dc2159c24981a1000a02f405d80f516fe032415b8cad167e2dec5b18217066213a42a74015955203cc00a4091810a020c57c8477094226dc04181bd15f1020e5c6800b1636020c55480eb01222d740d8835f0026115c5c2409181062aa40028b8d170e10e438886a30e0a1a74384800b1636024422b8b850a0a2b341e685408123113404180bf171e2aa45c68b870872129c00981af152e30d406f8b3e81072e345c38083170a115c5c584350199020e5c38b8d0202014c59f800b16360014282843101d2024407f80cd171e3a6c610849f0c322e42029cb8d00162c6c0028085032a020c0298b850a2e2372080c42d0892033207fc5050e1e1c142b6853e81d31b4461c8abc819b2e1c5c6800b163600145c58013035e06c45ae80c9167e037c0ef8b8f0ace033206fc0050aca03345c780cf968e00cc61840cd893a1c8c2a140c9952e30bc6d78c26817f2aa4075801480e32aa41468b7e802b2e245c680151716159c5548441000a002c58d803d137601ca00acb8d00162c6c554803d000a0214250801500e2138421680730d3a1c242218b8d170a2af45c3407180162c6c01e8005010a28e4230847708e611d457c8b85087e01cc088869f035e06c43558b5d176a35745498b7f1706037c33d8b90802b15945c6800b16362aa401e800500e21a8c38280151bd22e1200ac015010a05d2043c22300e50056554801516c6001404286090c4a134430c8b7f172203c416a8d3f0d4a1bec647830115f20a8c71340158b4a002c221815d147211ec60d4013802a2dfc0438aa9019a004c02f80050b4a1bf439882a3054e122200ac2810027021c05f8aa900162c6c00a8013019a2e2c0778043000a01c434e869f0e121aac6fe8b8901921df45c34015819a00545c5800b1636010c04a8005010a)) (q (ReplayFast.packedGroup 6 0x20540588005157e201c1a38e690f0d02e66c3882680ab007401480b10f0e00740b785950b9e17142e884c8803b02c409d816d02e601cc0a587e500aa05d43c3815f0a2a007406880d3017203ec22d801f16422c6415082a5163905d60a587e502da01cc0b987dd0696201a0a5c16d00e6201c03287f90296004c4138cf90bce20b40818cfd1555052e0b987dd00ca1fe40588005102a052c4138e01022e1fd20a5c817102a13b40b980b10f0e05b40a5417380ca07f43fc416d80ca1fe40fe813b00ca1fe4058800502da05cc0438e490fe905ce03287f90c3e05b405880050b2a0d1a0b8c44d07d21caa09dc231016200141a380b100ca1fe409281fd027505be05883470009055e1fa814f9a96167209fc5cf104e201c2e4807f0ba62dac55541218b9201fa032c0b1000a20ac0ab8827027e0ee4032814f024105b60588125027736ac3c34121816200140ab87dd02760ee4032812108c20f04169816d0422058e0b1834682db0ee4058800502ae1f7409083c105a60194230813b102a1e1c5f78163901606e20abc13b02ad04fe09d882d1056173c3f280b1000a3b5c413413b8276058c55887e4827704fc09d4163905617b409f850d104d057631783230c6605662c08dd51b8d055e2e7882c829317b428641478526177209fc82b0d2e1fd409ec3331bae04e209dc0b1000a0ee403241398b8a01fa090c3bd0ff1047e6cb84ea80cb201c413882b00ca3a8c40a4065904e20ac19e857f00ca165415c8346823b230c41a809910c1046e3a3875c811b300c0464117849a021a07ccee7012502363e58d8b0f7e173c58087d08013285c506860b1431001e2e485d30306001c08d85cf04660eb41c1831d0d0e045c1048c3f1a5a002407c8743011a34bc639826f0302017c0ad8120811b174c10e84590dea091404641178ba603f42e7868706de1a3c08b411b84660eb41d5810504121cb41b783b50b9e130c08bc417014a2efc041cc03049d001e11983ad0756001c70b874c800f060c1c1820503fa173c2b2831d0d0e0ee430485d30b92020c2f285e70c2602dc0038dab0e4a250419a826e800f23640af867f082e2c7c5938b2b000e2c8c4b9849508d212ea041c5b50c52057c33f80828013057c00440fd8ca2029452e409b9b5613dc57d80650aea16ea032cdab020600b427b8c831c8a026c0168dab190613dc08185230caa015c2928b430aa2391461e820b033a1bd4601806481ab32c4048409b94ca1752046cc031289015e27b8513011a13dc0a4881109ce314c081802d01361e3c02b8d1b01aa238a04dc4f70a22314c0a4840506e619b2046c4f70206314c40884e7187a055c0a4802d0b9e0234532880f0202300c07e8057013619b437a8645112e1a3208acea10be1040e2e581028223332416541039806040c6ad83e90331040e6ad840d016200b427b81590ad623b202bc0370f263512016c1030ca20ccc02b802d1ab6199c27b85cb056502363438694805b194427b86670666015c081808d05662d54112802d04721f9a046c1030496040c046826b0221023608a85d90bda0ccc32887ed011a00bc31085771c61045602b811c82230a1419b41038f42015c199866709ee194408d8103005a1932081c4f71ce6199c27b8523022e04546d5811b024a05fc69d8d5b1b0a015c1d883130abe0fa40888102822b36ac27b85990229046e2e581179b56046c02b81170bda047627b83330ca237744f9411b80ae045c2f385d4822f045c3338e22822f0b2402b83330cce13dc328817d1ab60174687841b006e08ac2d181158162045202bc6bd06662d542c685eb049a0b2427f8056822b13fc0ad41119c4a19bc00285390121009e0138028821f283c33b402b805631ca085c0b101bd03860188149022a0382084c1331d11040e03f8e7712f226bc6e989c8805700c4015876b0b5d031616782171bfd0066207801910d6016c062410181620e22062c0c50a2d03fe2a9868281ef00ac0a340f586fe0ba2079c37d085103a611f826881bf300c47a40cf84aa0d92066c53302e1032e21687ac819307dc10040bf855606e2050c0a1017702ec04940bd91c6242454d40bb8666171460189651bae01fa059c03f0f0a1902050cc0311fd025e1bd8d888127300c4b0409198062392045c30b058d021e1888eb307520dec0b483d11a661a240de80f903a610a410440858fca2184099887a8107283c0fd4047808e219a040c7ef036901ce197882a80e302c445c406d8d52228a032c65b0cf901662c685a880ab201c64987dc80a7399c48f404f853e218a025c64f1d91012633b863f0721011e30b891e801319fc00440258536128a008c5f3002100763c38a62802b26342b740138c9e207a007c29b07560e52005c1a11621001660187f080072e1c00a8003000a11240294005970e2aa4065800b163600f40078b89170e001418f4003800600545c3842d00a61bf2001cb8b000603cc07a807080070054002800b1636003c5c48b8715421c4c353888b1552065400181af00262be40de8b5d021a2e2c045813e800700545c3800f1712002c58d800500062e2c00e8c2715521bf401e80f3010d00760018b8b002a07545c3800f1712021451c8565003a06540818af901de11944a8842d00a500760018b8b001e2e245c3849715521bf400e4003802a2e1c0078b890016) (ReplayFast.packedGroup 6 0x3f602080d9019e193c2ea842d022603c403a869f0d561d742b9881908c219c4380811b01fa280208dc04101b2033c07241138082036406780e513cd033e06789e5009a276a072c75d0ae62064230864f0baa10b406c80410ce203944ed8a2f146a03c403a869f0d561b746b38a0900ca27dc083c11318d901962b9875d00921cbc04e8065035e0bac08d819d052103963ae85731032118416680d90aa2010433880e5020e03f607e81138ae61d74057811b11621f5207ec5730aa212b4601864f00fe03f42b689bc81fb194c07e410788c2193c2ea842d0082012433a8653059627fc4e983d501e201d434f86dd07f2300c03f80fd9d521082072c6510c9e175421680490cea0254155870110160b2c35686a10db227b43f0829913c20dfc07240d98c9e110c2ea4041850a010452a89e1088601c452b843914b9034e1688ca11339010602089e104ea000c0248a4901e22984327863b0c72102c52b842d05bd010602482750c7218fc52489e10006295c0788041086601c44ce85cb0d3a29743848abd14be34d41b68a5301a618045218d1f06b6286c641805481a727840248a4901e20bb452c40cf808200fc51740c1954a284205dcc030009012613c828d023e172c038804901b2038c06080d28093012431f80bb11c60c6a05dc11f0b9601c414680cf009203f41c38203111e02ea07ec11f0b9601240f880fc81f319c432886750ca6057c07c4049823e172431f80490226047c2e5814500e1034e14580ba8093012408381d7060e0eda024c28b023e041c0a18a53054618fc338867518060e4c02482b5056e27ec0c7819102fe0a3413c89e1145a16ac327865100060b7410a825f0b961b8c06986ab08c21cba0bfc18702fd06463278250831f19441ce8932830f172c08f417f8c9e1944329807107e6295420b85af02fe262c02a417f8c7e238c18381070c7219d431e81a9048207dc0ed82528287300c32786710cea249448f80490c1e248a083c10702fe047c31f8142820f033c08f826b0b9601c4083814585160a3405d41078c9e194433a81070182036400d84e2818318ec31c80c10b7d050e14584d881fb0a2c07e411f9806033c14585fd047a2982067c28d019d03e633f810e819f0a2c4f086250ba6028652d80a100e102ee4f08a5b014310dc52b40938a5a021e2a9811e80e3300c0388669120a2594043892b0142024c05d88ff0666133c1498d170721028605d8597014102ee043892b00e219a434b8964810f00e445c80cf107a021c4378143129e03e42cb81371c9202ec47f414380e219a4043886f007222e4067883d030e024c05d88ff1c9636f40028231028a080c4a2895f028611b20c3c0391172021c4a6886e810f01c4334818712be1a240c78093010e253c2ec89650be6050c63c4087819e00e445c883d026e2fbc7248231010e23fa0c7c1870026257a0c3c965019e00e445c80710cd217cc06d88ff1d9e154c4aa40db9b9e00b407982930f0e1cda067c0710cd207f406d809312ca00a400881fd019e259206dc96503fa00a412a81fd019f257c4a280710cd2140c4aa408d8b8a16cc295807e80e301c41c180b11172173c04980cf10de08dc046883d1dce0d1c4a78125068218cc318408d811a173c0498071016222e4067886f046e0ccc0c380db129d061e2e786850e862d546ad83e113e5036e1a381f706e1033e04685cf012602c445c895514ca253c27680db0f660c540678945049e17340008e8881b70234532894f0b9e02c445c883d01b6154474a88ef049d036e0468a65129e25944aa84ed011a02c445c8c0d1d2a15244a283e90b590236038892b12aa1e5c4af855312ca11c41de856d03420e843168d9f0782113c046407180e2061c47f865f12aa0c9406d8cb9129d061e2e788fd0125036e06d86870d2a061a06dc8ff12560e7432f8955125e061c2e788ff0cbe024c4aa8a65129e13b406d8964830f23fc2e7809310de02c476a88b8830b03b415582fe82fb3804491417984f629720a5c52f029505d6101800482e715e447541659a1e059205fc0bf068d05c635a85de82df300c4994059880a01620b6c55d02a7091c136414b8a6a13d2070c3330ca213dc6d586bd005a0384452408d811a1c7209fc08d0d6d04ee04689828257023435f4017811a005a090c08d0d2503ee0468c7080ab015452e40d389be105c11d824f177903461e08934814700ec48940738b9601fa032c06505520aac520406594520a9c51540558002283a00cc363069a2e5a002c01d003220b400285711b4a20aa00cc13f000b015403287f9134e20ac0588005105a054c00c88271dae18347408c790fca12b40b84019803a006412a802880330154058801880ab0154058800500e61e1c62580a281730fa470c40a381a217b403287f91056028c4138311058a0a4c26781530bf20482051c0d108c202c403987870fba02e400e8815104200143a88597011a3a241a38bf107ae013431a82190652344c294812a80e7007401480b90146095403940a381a202bc05c844d1ade0fa405140d180e602e606882931056034c41685cf0171034e06882931056361c7688139104d034603287f900aa205400e80d104621bbc069882706221bdc16188070ae2025445e40d380ca1fe42d9805481a3015406880650b661fe2068c0650ff2015441383111056)))) (q (q (q (ReplayFast.packedGroup 6 0x6400089d513c219440ce80a48037006403889eb086a279a00cc9ed00e2193c328801b003100ee038864f0ca2006620b8018803729dc03884370e2a000c31c863d15021344608852280331d8413840098ba601c2001c6390c7a000c00c81970a42000c00c8197033a0e1c1bf8183007e012400d806700f60194020800900022a0451e8a1d0c162a0c5528b4514d10026024807b141600245038b4501810066001806700ee0194020801b0ca2194c01d8a3b007a285c0af8019035e070451986df140500f6032801b008200ec51d82d100060124033807b00ee1944329803d00ea1a7435282850da61bec519804501660d5c33081010cfe0ee41e281af030a299c5018359037a289408681c9027606942c284f30c6d0066024807b0c9e1944329815f003206bc0e082a3013e280a01dc07700e2172c032803f0c16000c024801b00ce01ec03b807100820a1401d80750d3a1a9464586fb0bfa28fc51b82d1042a02cc1ab810107720f140c2805b001200045414003807e012400d806700f601dc03880650082193c32886530522172c00180630d3e1aac07c81af00aa37e40e0859313f60a8c677406380360104032807700ce00fc024829100e2172c001807b0ce219d432986d900ea27ec01e806f021d000e024807b00c6193c3388653030601e434e86a50df602841dc83d103ea07b452d80030c160b4453082ff1a6a0a8c52f8593092606b444d8a1e81431a9437d8231009201ec050865300060b4417f80a301860f3445540c38c9e19ac4a689388147300c03f40a18d3a322c11882f90006028403f8e3904c102861e6864f0c7218fc32983bd1b960e6c476836d1b7a247a034cc03127d016e328865302be320c0e089f5023227f201fc05b0092006c033807b00ee01c403280410142172c034803b00ea2ffc35282d30df60ef4182403b8ca600f401d803f141203644fb40698c9e194c15180a31806272c21080688147194c06f864f144e08dc4e583cd13890286142805a813f00ec6f686d880d3194c06f864f139601a404f8ed501a5027e01e8a9480d3193c6e589ca80b7194c06f80490036019c03d807700ca0104327829100060b4402d818300f21a9437d83010546300c4e5806904263b5464e405b8ce219d402d810f180614f202dc64f0ca2194c02d816102be164c0e082a3014627ea04ecc031385019e536804100ee0124148806713da01c4329800101b22752033c9ed0082276c4ee80650c7218f44e980670c820d5c41188f880ef0194020801b0c9e10b403b89eb13ba02744f2809f13b6175410a85ab14f6199437589d30e2608344f389e90922030a04fc07714d9027600d807713d610ec4f64077803601dc04e8a6f1501027600d8077085a02741428a5a813b193c00d85d50b5629d40208a3b00ca28cc53f86650dd6280c389820d0fb629f203bc437088229da032c01b0092293c4ef807b00ca01dc524819d017501de0248a0d00022942032c0650d3e1aac0248077141a062c52840778306012432786510ca605040af81af00ee27e401d88c1013a292c230888680ef060c32886530382057a032c0490c9e19443298177149601946b286d900ea01e451589f9007a060c5068a49003205040af80af110d0196024844114a10116020801b009227ac51d8a4f146601ec04f8a7e8083006c020827b14b5010613d827500920194020864f0baa10b45248a2d008a17f453040698c9e272c32886750ca621d459d8a5509160922020c06500360102022c03f0ca6182c06f82d50c9e19445ff899d046e1a9c4e589950e42195c6d884bc8083172c13d80a0803718e431e87c9003610b4022804100d228d42218a71018e01dc0bc8a3c80ef29dc31c863d087a032c54140698082006c022806901ca110c0678077020a1e0203bc0e70d3a10b44ce807681cf110c216870901d6039c5228acd148d03ae2168a31159a28ba073c7090dda10b402480c5149a2b3452540e5808a039431c863d0a4616ac6018001008a08f450c8cc714c103962d586390c7a032e69a851c80d301a431c863d0f9101a600d84430082011421685cb1a4e27c403280e480370114020864f00e217542d5806913da006c4f2843113cd006e4ed89ed0092277c038864f0ca219d420b847d08c2006c16589d301d60aac38084c109a6032c35681ef0dca039c53f82f113b901a632780410baa16ac03880490c9e194407e810700d1019613d89e0808b01942e5804481b306740374077885a0124329807500ee03640c1818b00de2832063c42d0b5601244f68a5114ee110c01f80f114e201d41ea869d0e12322c212849f150616e451e8215018d011603285ab00820124327865100e203f402289ed00d3294453b843314e2105c23e8a0514ba199413d8a3c808b01c402080490c9e194408389df13c6279c16980690862279420b847308fa11844f489d3092e011407682ab18ee074461089ee820f01c4024864f0ca219d421f843914d6293420b847d08c20b2c50082ab0692060c06540fd93b628c421c8a3481d701c4328814b17c50196032871481cb27944f389db087a277206cc04901e203ac4fc40658c7e238c32785d5085a010406c80cf009219c43ae8573103211840728a4b149a277c52880fd141a041c4fc80eb0db2330c03240fd83162762072c04101b2033c07e80e51461) (ReplayFast.packedGroup 6 0x4941a28237001223a44be89530a2101ce6018c090736385434040639806248c2f98924807b300c44985f31121005e00b80de80570ccc01e401f924a248c28189028013007c49c802b000a02c4476800901a2214a004c01f019e00a44de802b000a003402b8063132e03344bc8073077e0022015c01f1272080c006801f127226f401588cf0196265a029c54919ae19f200fc0c100a601fc00f88531112024c4138333016b345c40d4093825a06da03fc01f10a601fc4678755123e00b4061407f803e031c429401f8772024c03f8057016a265c00f80af009215dc0fb8483000a0fa4084407f812601fc4e588891c12024c03f89cb1112272434b891f0666199c2f9800d0f760e6c1d0839f161e0e4c1c8837f03420a4c00282fb0c221cdc42882af055a1774077848f0262049c1ed821b027d034e74a85d3049d03460968e4917d6247a067c1fd1271024e1de809300ae00a2049c39b073a247c1998393034200344de809318ae265a05ac0d3001a015c4cb85ed015e24e40d481a10f8202c4476861b077a247c1cd8d831b9a113414d824080ff00343e0806712f227241798031003e06846e98c0500fe13b42a689970aa203842db403180f602b200fc1e312f2034406789cb139200343e085e71ba601fc19980e1072e2a6c0588a8b003e00c40d180b4819f24e416b800d06660e4c1cd80ce81a30034022893901a603441cd839d07260ccc48f40d392f227240698997051236aa069c1a1189e0032068c05b139625e4067c3091391024e2b288ce80e7272c4bc84b30aca233c2b44063932e20cc04988528057233c015807100c6197c3d0891e80c719f42e989cb0bea01ca015c42d0f42247c32f84f7119e1f040678d5b0ed61664015833900c601fc28589c8819f26f44bc84af119e15b2065c4ed1392315c2a481a11d66247c32f8d750cfa0e6c2eb8ad319da23b2063c3b91cce247c04d80c3932e04dc00540c1816223b205fc7e9066605b420140bd9ad605ba012c1e901660e440138024816717b402240a597822eec2a28b608143035c2258070800300040b2409f80021042040c0010aa901ee00087b280f3000409140778002155a03ac0010d1d019e000827280c70004452406180022d9a02fc0011291017600083e680b700046d6405580022692022c001182901060008c1a807b000432640358002191c26a403380ae13d200bc5f317b5004629b8070801b300c019800d12e200444d78017007a0fd401a403d802226bc74089b2806b015c4c340338162236c0068971002226bc440823706820d1c31981250b3a0fa41fa8517130d00761f880088023173c4da800d00aa25c2006c017002226d42e789af003a1ec44d9803d045a173c019886d001a017c02e8060801b000443680af0bca36b420e8793008200340b883f7022100ce1168035006600843da862710ba0972020c86d0f4a107201ec22d099a3b0c3ac83fd01622a62008c001002226bc2f489b30be6005c12a8881005230544d189348023005c03180111365007600080170e72340c4d740179806005c0338910802f016c60189b50f56212c0208045007a25c4374801d130e04dc74a8bf117de3bcc45a83ef009a0fac319862f135e01c400b85c30de626cc11e85811106371c16c8611052d01be2588070803b1e8400e403d98061ec400e803d01ea1daa01ec05b180626d4022806f135e2ac444085ed007901be601884b0082261c5f782311d2a0fa400e85e9069e16a2033ce670089016e60180b111b6173c601801d135e212c02d87a1130e04dc744806587e6002202dc0451806399c4884045808a019200ec0671806007402d4067980602c446d8045126a212c0968e4b1222002e1de800b0365016e022805b00cb300c49a405b922e016c2e78c030162236c425804500b618244d780d1077a0b4c0328987026e3bcc0b140658162300c4258045135e26cc1de80d105a60bdc2bf88db00ca220411b82b9017d0196058884b008a0ef41cd88db0afe1eac1518065052617746c389ab074219ec238856d034206cc0da81350fe501961c8839506460684040834080b7011402d8c031222399c49a405b80b6300c425405b808a300c49a8c031352010460188d1008a0ccc1de839b07420e7c1c9839103420a4c3d589b30be617740d980d10c56161c2c4813502520bf42fb813e8093000460340459806012402289b30162236c1c189b50be6036a024c8810162236c0228049135e04f44d94049846e372c19f807e808b02c460188db1222016c4d78be7008a01c40818048808b0114601805b135e01944d985f31cb605244b840659806016c4d780638162236c4a688808093300c058804911b5016e2e880710002300c2e2807f00b625c42f48063182a26a2031c4b50089016e601804500ab17440388377027101462e88070808b01144684049909624447008986808b300c0228041135e321c18b85e7136617242cd85f900fd011660185cf136901060588c0311b500fe3448172807b14344d9403b87ea167200dc3550b1a163c20a80bc8033004411640018002194400d80510031006e000828f00a9006631c863d0a45000e21d8070800300042e980028003000400c8071003610e422080030076134453a4001803201c400d84390c7218f429180010ca2029450a819314ad006e00d87150ae6)) (q (ReplayFast.packedGroup 6 0x1ed2038c0490d0e008c057808b04aa17b4284896b090e038c0d484cd0386079c1cc4063823e399c0684007831e00fc0fe806300e2001c5d280970371001e0fe80070162062a038c1fd000e02c40c5803f0132065c0384099807e2e92038c18f00e1025e72480cf01320462031c0b1018e00fc0c78ba5016d00fe344803f0752025a01fc0b1002601840c780179c920d0c35d8633064618bc0ac8004800f02c400b8013002e001c1bd819700c215440c7803180c62a3c33e4017800e0dec01f80170b9e00240c78a950295005e01f80170162043c002800d089e00c40878191023a11ba01fc0b10166001c1bd80f50cbe154401f40b383fa001c1bd8017032e030c08c80cf0132063c0dc401780aa001c1bd8017016203d40c780b300e30d1c30f8046802f02c42a88197002e3b3201fc0170cf9001e038868903fa001c01f8d8902d208142b98454816f3924061403f816202ec003839b0aa2063c0cc812902ee01f4340865f1cfe157c07a817f075e132c01f4007840a01c40fe80bb000e02c40ca819b02521d4c0588013016e047400b8b0a833701c40ca8199873615440c78958832b05a402240718162063c188819500e207f4063811d037101c61888071031e39240c783470b8a0cfc0234197831e39220cac1f1078e0c34742819501ba36ba0cace85032901c60cb831d0bfa053402283cb0ba20a342d08abb178601c45e5419786220c7417b80b10146065c004836b15ea03920cbcaf501bd063e058821103fa063a0cac55f063501be06f806f021d064e2f981068057199c0154191821e173c00e800882ef004c0658045134e17a40bb418b800603e400980c7031604740dc81251b56063e101867e8317000c07c8daf000603e410184cb03160d4c2db418b817601f433f817f0e9200320bbc00901be2f6c00b8c668007004c001811d018e06d41de81a107360e740bb40038006062c06f400391de000a0c5c0131562032a001c00d0026032c0488003030f2ac406f40039b7630a42e785d30b9200240018e77014501c62198070830b10e4038417f8a6201c20bac52900e1054e1138152800f02c4003408b8bce022a055c5e90155054e13382288027004c0ba80de8293172c0514013800a004c00680090be631e42278149021d023676780f48027171400980050146043c6e9800c8027173c00b808d002603e40a988b701e9054e002833302a605f66eb80a282a70ccc094858b02a6100c4ae8034811b173c06f800502fa023407c417d8b9e0ee43458d0282f3170c05141779d3a03d20bac00d00c203e42f3805b012205d470280f482eb051400685e700b603c403e809107ca3a720b9ce49023105b6724810e825f04940978379017505966e0807082c702c4087406580ca39da0b0c3f100e1057e2678008829739240674113821e08dc0894145873617240a1c0a31c4200120a0c3bb021904b619d849a8257173c00440f3877a05ba078c5cf00ff001443f800880a3399c08c4005800a03cc028809b00fe00b407840f3825603cc657800515621b2a095ccaf016204245ed407f800a1b2c096875480a30034695805100fe04b462b81a1162200141de86ca80ff30ac00286cb1c0a03c2028c2f500a201fc095800880ff32bc11b8d4b00fd04ae00286cb00a232bc2e78ab101e501fe6578d2b046e2a5403f859d0a0a029a084c5cf129a0022028c0050d96014473380f081df17140514051800a34ac36580b100f603cc1de80050d962f6c19982a301de0e6c1d0839f0726068462b8d830ab20f0417e812b0e3604241eb86e71ae6114c45e83ef00a20022084c10906ce02ea09fcc03109d007e601801e8013300c00440d39806034a046cc0301190476601811c80db300c03640d598060352023cc03008d02166018084827b300c204413b980613c209ccc03196904d6601823a8263300c511412d98063852094cc030ef1049e60187628247300c3e9411f980624da08dcc0312d9046660189028227300c439410f9806230a086cc031259041e601897e820b300c41f41039806216207ecc03105d03e660188aa81eb300c45140f398062742078cc03124503be60187c681db300c47b40eb98062432073cc0310f50396601889281b7300c44240d9980621a206bcc030ecd03466018918819f300c43340cd980620e2065cc0310c1031e60188348187300c41b40c198062682039cc030f450016601800d00e6030c0fe89c101622f6c06380c10009031e0fa80c3980602c45ed88570186392c00280c704062702063cc0301622f6c42b80c300e6392c00280c70342197c00687cd0aa6234c33e839b0bde0e4c19c80cb09f615b4256876b109225f423589d0818f02c45ed80c3064a031c1a140cb81622f6c72480c2818f300c42b80b117b604b40028203180602c45ed885700e604d4061800d05461f1c4e08e150cbe06d44698d9f0ada0e941d187f28187300c0588bdb12463acc0d080f3000a030c3cf88568187300c49180f3000a02c45ed800d00e607f44e080c180ae38fc4cf409390ca315203fcc03133e2fbc42b40738162300c0398857174a248c5ed81f5000a243c7248211133d01ce601807313822e944918bdb1806392c0ba4073974a0bd460185650052215c039899f180605f2039cc0312460c9432f85650052215c44884f70eda001403989d11b56) (ReplayFast.packedGroup 6 0xac011801a806b174403f4033800a3a040044025800a113c03e84ed180a068473580a30b8a01ac00440218b8a016a00cc057001a00640198021000a0004014804509da009407680ef1bae0c8c72f4025806a0084002800f09de009201ac5cf00ad0086199802107260e6c02b85c502850086010833300ba00da010c1ab03420ccc00c803300020084006805710b6095c01a8d83089a02aa01bc1ab0352068400c8033001a0004010805700b2340c2e780ad0d16360c22680ab006e013c746824080b3068405880358002017c0148045000a003400c803309da003c602810d021e00d408340198002008402b801b114e015c00c823100b20004010801b0b52105403a8029008a07ac43b40758002015c00c823100b2008400d85a9082a06ac0148045000a00dc3c985cf0b8a028c0a68153037e08ba00dc6490035006605880010032015c2e7800f1b5604941a380f901be38245fb839b166e03d41ce80f8803b00740a7405780ae0024000822c80d70fd4172874108dd016e4dc80a280af003402b8163001e000400480a700ae08dc1a3814f024a14146d5811a80af0024002800f089e015c11b8d8706820a4c31a832314f1015e002844f0012003c02b8e710215015e2278dd31b0e028c71b82a908de171c0b0400f8002003c0678333000a02c406580d71bae028c13b80e1017602140738051975e172c0bf400f8002003c024ce6701b101061dd839b07260e440d0800d052619e2007c1fd001d00d619982fb1c120e6c1c882931cc200242e280a31da20012019c00101ce02c403e80330182003c022816f05f600d400482371b7a03ac199866300023824073403581de00040738033018219742fa8035008a268c0b740338002039c058807d001a016c2e784f50012154c01987af128500d627a800d0aa63a9a019c001001a039c4a183230c5e109c1c9402f82ea24540a44021804600660228028801f00a4000c0050032003c0fe8021071a00340d481a100f600040ee83b71bca180c1788e6908b600cc04d82a3005e17cc22780891b062ecc5d18b9b0ab615640b7807305fa05aa019c00f03fa000403d802780d2009673386ba80030064010838b001e07f41c681ab001a068403d80230136199c0008025020e313c06040018bda02bc2d180010fd50096010839b001a0c2400781fd003200841c5838d073606ac03d80230282009417b808101d224a42a34021801e07f404d802107220a4c14d80270012003c03d81fd003200340198005035206840118c050afe1784267844d032603743ac4033800a13b44b480c08043003400781fd06660084276816f1cce03aa017c193021a22dc08c4021804e0cb40098019071e0ccc191800d03420024002857f0682301411885a3003f33b408c4019801e01ec0138009001a00641ca8ad307260a4c14e833b000a15fc01085ed015e01040e181f709161ed458988fa8033003c00c801f0aea012200fc00f003200bc0fe81e50046007c32583970d1a0a7401a401f801e00640178027001200142bf807b001a007c0968293004100be34d87b70ae6028200fc00f00f6009c0fe801903ca0fb41cd8009003e1a341db86450c920bc42df802581460534635401f800a0ccc04f8397029a31a200cc00f03fa026c0078027001200642f680af016201040e181f70916121c47d844d025a0a4c6c380048033003c013800d00f60024012800f03fa07dc00f80190d1a191419d81810a4100961998397000a0a4c2bf80218bba39040c9401f83d6003a00cc00f03d613f4006864b001e07f40118019003e1a340138005072e0a7414d8647004202a403c40218526191c321807b0012070c0fb806b02aa01dc44c825b0106029466385d5099e17bc246401f87c6117200cc64b072e0a6c2f680af063203743db848a801f00340078019004e0024002801f00c2051474e8021089e014408640218afe247200fc027001200142bf800f003e006404e8107089e008435d833311ae0e5a010c107089e009c004857f0cbe25bc047400f803e006403a80210d16048c007401f8032182400f85ed00ea1a2c1e7802f001d007e00c8027001200142f9801f0e7a35c200fc0050be6009c0048c690aa618241ca839707360ccc340865f003d00660d08019004a35c40198004804b009400c83110166027401380091cd2183c0024025803202cc3458049010e35c200cc0270012068405980250162004c002857f012e015c00c855318ae030204bc0050aa6007c32f83251d9e023e31b84ed00ae0302012c025010f068404b402580ae0ccc05981ab0342023c0138009013201d434580050752009404380190181021e0ba80868133154c04c40b38342008404b8d710aa6015c04ccc570235025e002844f1b3e00ce6278032811702c4009400f815e07a401080b100ea17b40e1800f03f20f3c0fa83c902a204441c984bf04c60cec20088fa804f09542e78027001a025c08a80050b8a028c0a685831ba6051c04540978b8a00342e78027000a0954051814d0eb6025a045c65d0115025e2c1865d0bba0a4c04d808b823631ac276839b116618da038c5c50299009e07785cf0b5605340028583028e16ca010c049015e1a1c0a2808b0046009c01080f7043e2b4c3da81a9098500860248145004e1a1c01180f1015e022c03881710bbe2a6419d80210eba))) (q (q (ReplayFast.packedGroup 5 0x3aa00ec0110b9e002400a8003067a001c00e8021004601b4075804707ea0d14319859c80470c94733833d01b204c47294021867a04640898dbc803b004400d801500060cf40c7802d0b9e001c00e80fd01ce3804067401d8012001c11b801d0c660c9401d80ea803b002411b818f0689006e00880150006001c00d80210046173c00480310066039c11b801c80670fd40ab82370276036c2e9816480630cf4017816c8047004402a801a8043030c075802100aa0462010cd23019d006e0038003067a005400d806d018603b40db80ce803700440018007064a006c09d89430255006e72480028023004400a86bb000e000c09c8e48802b0044001833d000e005409d810902790056333857b066600440018007003603640118021002a345c6d34021800e000c00886670af6006c01180d901ce03f407285cf004203240694021866602ec1de839b1b66059c010818c8047039c072837f01762ebc010c5d302fd005605d80e7024e036c3f0818d002a0ef41e0856f0b8207341cf849301f5006e00880030036173c011401b820606dc03440118042004400d83330c12000c19e800500622a540048071068e235439b4031800e19fc098817b06fe227c7044021974a006e00d80210092033a010c003003600ac0188021000e03ac7738008804300840764031867a001c73381311c9100ae0618e670199006e015801b00090046304803d002100ae0158004805f046c09b81048057000c003818f027e0cf40368ecf0aa6003200dc15d0686000a008c0050006001c073813b0022028c0a580fd024e2fc474483470bfe0c9c194804d052639ac6e783d701b204843788297018a0b641dd4011800e000c09d80e70022033c199826b0346014405d4011800e000c09d8e48800702c400185c9000e01f405185cf00ca0022001c0df0006031c008818f031606cc2a881a11d6602340024011801a024400380df00fa00bc6dd400381f2000c2a880cb0eaa03d41998187016a001c001855100fa031c05d867f0b8206e40488095023a1d5c05c800c800f356c1f480331b56173c474802b006a001c610851e800f001c0158125006a006c058852500de15447248030800f001c01580350036004405d8101009d00460158011033a0162008c4f71c89001e0158df3006a001c05d8203026a137c27b801103da012c01c85630956053401b403989ee2bea008c0351879001e0c18007006a00e409a812500360354008856e80b305345e9404f96922f440c48c3d156d00de5f68ad1030a2fca016c173021d00ae00d8c8280472a54004401b803600b45d2401b8d7a36ac27f87a100fe02c40ad802d09ee) (ReplayFast.packedGroup 4 0x7400f8ef100e613d400d80f3036a0e840218aa31851007e0058145002a0ccc1c88293002e002400280190342133c62b867b0779007605e811e8027002c0a2801506660e4414980190342001400086790162004c0788105005e06ca00ac0b10029006e0d98ef0802b00640d080170012001400580010026001c00a801b00ce018c2a98e54803715fc5d68c05003d0066003800b000205145698e9d00260e4c1918343002b01b473381308017001c005800501620052005c00b000a005c0048001066615fc2c08159052618bc1cb839103420e6c07983bd019a2fc4009812f0365002e000810300d2009c0588013000e04e400540178116006400b8005131e03ba00bc005067a173c00ac015002d00662e7833d000a006419980bf02f9006600a8005000e005e060816f0d2e03aa00ac001002600ac09b8016802300fc001c003015a000c00c800d00ae178c2f48007002202c4087802501bd004600180570032178c2f48005001e001c0088015018205bc075811b05f60ccc0204015800600a400a8133000a015c1a18baf064605fc6eb81788023000c02b80190bc600a4003801102de243c00ac1f701750046002800703ee02ec34b890f0181000e0038003002a004400d801d0bca011401085cf00460022010c5cf0012001c06780c31dce)) (q (ReplayFast.packedGroup 2 0x400580610005002e0608011013a000c00586bb0cbe00342a984ed01260c8c029800480230044000400f801e0a8c00140018002000a005c00b00130cfc0308dcf029a0014149811702bd0006006800101e2002a000c0130016051400a833307220a4c00080170012001400c81a100ce133c2fd84610546) (ReplayFast.packedGroup 1 0x1c001808b0002000c0048011001e001427a8b811c020342002c00d0aa6001400585f301fe18b44238b2c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26035 : (runProg 6 (evenMask 217) (s26035,get4 s26035 0) p26035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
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
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s26035 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z802 80),(R Z6074 u99 99),(R u80 Z802 80),(R u80 Z802 80)⟩,Z1743,(R Z2874 u117 117)⟩,⟨⟨(R u84 Z187 84),(R (R Z5290 u109 109) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z6674 u108 108),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1969,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z367 71),Z5457,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z6985 u99 99),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2136,Z3613⟩,⟨⟨Z540,(R Z5761 u109 109),Z540,Z540⟩,⟨(R u84 Z1431 84),(R Z7581 u99 99),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2515 57),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4887 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z6266 u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1764,Z2920⟩,⟨⟨Z272,(R Z5323 u117 117),Z272,Z272⟩,⟨(R Z1072 u117 117),(R Z6760 u108 108),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u71 Z2007 71),Z3353⟩,⟨⟨(R u65 Z431 65),(R Z5501 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,Z7122,Z1232,Z1232⟩,(R (R u107 Z2238 107) u108 108),Z3696⟩,⟨⟨Z599,(R Z5786 u124 124),Z599,Z599⟩,⟨(R u63 Z1563 63),(R Z7639 u108 108),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u116 Z2598 116),Z4578⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5013 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z6450,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1836,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z309 7),(R Z5369 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,(R Z6856 u99 99),Z1121,Z1121⟩,Z2058,Z3412⟩,⟨⟨Z467,Z5653,Z467,Z467⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7220 u99 99),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2266 u43 43),Z3988⟩,⟨⟨(R u80 Z689 80),(R (R Z5848 u117 117) u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7745 u28 28),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u116 Z2693 116),(R Z4688 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5206 u124 124),Z88,Z88⟩,⟨(R Z942 u20 20),(R Z6566 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1924,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z330 71),(R Z5399 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z6891 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2078,Z3498⟩,⟨⟨Z490,(R Z5696 u124 124),Z490,Z490⟩,⟨Z1372,(R Z7354 u28 28),Z1372,Z1372⟩,(R u107 Z2434 107),Z4228⟩,⟨⟨(R u71 Z748 71),(R Z5990 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R (R Z7799 u99 99) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4860 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z806 80),Z6114,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1750,Z2878⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5301 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R Z6727 u108 108),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z1975 u110 110),(R u126 Z3306 126)⟩,⟨⟨Z387,Z5468,Z387,Z387⟩,⟨Z1210,(R Z6996 u28 28),Z1210,Z1210⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3642⟩,⟨⟨Z555,Z5768,Z555,Z555⟩,⟨(R Z1443 u124 124),(R Z7591 u28 28),(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u57 Z2525 57),Z4472⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4896 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z6354,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1790 u43 43),Z2928⟩,⟨⟨Z290,(R Z5348 u117 117),Z290,Z290⟩,⟨Z1082,(R Z6808 u28 28),Z1082,Z1082⟩,(R u71 Z2019 71),Z3372⟩,⟨⟨Z446,Z5591,Z446,Z446⟩,⟨(R u57 Z1245 57),(R (R Z7133 u28 28) u108 108),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2253,Z3729⟩,⟨⟨(R u93 Z628 93),(R (R Z5821 u109 109) u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1580 93),(R Z7698 u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2611,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5032 u109 109) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z6494 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u116 Z1863 116),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),Z5376,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R Z6864 u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2064,Z3424⟩,⟨⟨Z473,Z5665,Z473,Z473⟩,⟨Z1317,(R Z7252 u28 28),Z1317,Z1317⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4012⟩,⟨⟨(R u7 Z719 7),(R (R Z5858 u117 117) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1642 80),(R (R Z7751 u28 28) u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4714 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5245 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z6586 u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1937,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z334,(R Z5404 u117 117),Z334,Z334⟩,⟨(R u71 Z1165 71),Z6895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2082,Z3505⟩,⟨⟨Z499,(R Z5709 u109 109),Z499,Z499⟩,⟨Z1379,(R Z7508 u108 108),Z1379,Z1379⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4266⟩,⟨⟨(R u80 Z787 80),Z6006,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1712,(R (R Z7823 u99 99) u108 108),Z1712,Z1712⟩,(R u126 Z2815 126),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4864 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z810 80),Z6134,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1756,(R (R (R Z2901 u52 52) u54 54) u184 184)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5308 u117 117) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),Z6743,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u7 Z1984 7),Z3319⟩,⟨⟨(R u65 Z415 65),(R (R Z5486 u109 109) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R Z7017 u99 99),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2183 u108 108) u110 110),Z3649⟩,⟨⟨Z574,(R Z5772 u124 124),Z574,Z574⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7596 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u121 Z2547 121),Z4492⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4940,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z6374 u99 99),Z864,Z864⟩,Z1820,(R u57 Z2945 57)⟩,⟨⟨Z294,Z5356,Z294,Z294⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6832 u99 99),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2042,Z3378⟩,⟨⟨Z454,(R Z5613 u117 117),Z454,Z454⟩,⟨(R u121 Z1271 121),(R (R Z7154 u99 99) u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2257,Z3854⟩,⟨⟨Z657,(R (R Z5830 u109 109) u124 124),Z657,Z657⟩,⟨Z1585,(R Z7715 u99 99),Z1585,Z1585⟩,(R (R Z2635 u52 52) u179 179),(R (R Z4644 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R Z6518 u108 108),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1893,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z321 71),(R Z5390 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z6877,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2070,Z3430⟩,⟨⟨Z481,(R Z5680 u109 109),Z481,Z481⟩,⟨(R Z1337 u94 94),(R (R Z7274 u99 99) u108 108),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2401,(R Z4041 u124 124)⟩,⟨⟨(R u7 Z725 7),(R (R Z5869 u117 117) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),(R (R Z7759 u28 28) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u116 (R u84 Z2708 84) 116),(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5264 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z6614 u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 Z3200 126)⟩,⟨⟨(R u7 Z340 7),(R Z5410 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2093 57),Z3521⟩,⟨⟨(R Z518 u43 43),(R (R Z5730 u109 109) u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,(R Z7532 u99 99),Z1391,Z1391⟩,Z2488,Z4288⟩,⟨⟨(R u80 Z794 80),Z6026,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1724,(R Z7843 u108 108),Z1724,Z1724⟩,Z2826,(R Z4797 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),Z6166,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1760,(R u116 Z2910 116)⟩,⟨⟨Z267,Z5317,Z267,Z267⟩,⟨(R Z1049 u29 29),(R Z6754 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u7 Z1992 7),Z3325⟩,⟨⟨(R u65 Z424 65),(R Z5492 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,Z7089,Z1224,Z1224⟩,(R u107 Z2228 107),Z3665⟩,⟨⟨Z580,Z5780,Z580,Z580⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7615 u99 99),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4506 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z4989 u124 124),Z35,Z35⟩,⟨Z884,(R Z6410 u28 28),Z884,Z884⟩,Z1827,(R u121 Z2949 121)⟩,⟨⟨Z298,(R Z5361 u124 124),Z298,Z298⟩,⟨Z1108,(R (R Z6844 u28 28) u108 108),Z1108,Z1108⟩,Z2053,Z3385⟩,⟨⟨Z460,(R Z5641 u124 124),Z460,Z460⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7169 u108 108),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2261,Z3974⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5839 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1606,(R Z7729 u108 108),Z1606,Z1606⟩,(R u116 Z2646 116),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5054 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z6546 u28 28),Z915,Z915⟩,(R Z1920 u117 117),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z326 71),(R Z5394 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z6887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2074,Z3446⟩,⟨⟨Z486,Z5688,Z486,Z486⟩,⟨Z1352,(R Z7289 u108 108),Z1352,Z1352⟩,(R u63 Z2415 63),Z4082⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5966,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1672 1),(R Z7777 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2735,(R Z4743 u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5273 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z6642 u99 99),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1957,(R u63 Z3228 63)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5444,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1191,(R Z6961 u28 28),Z1191,Z1191⟩,(R u121 Z2117 121),Z3547⟩,⟨⟨(R u107 Z526 107),(R Z5741 u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1423,(R Z7557 u108 108),Z1423,Z1423⟩,(R (R Z2501 u108 108) u110 110),(R Z4308 u124 124)⟩,⟨⟨(R u80 Z798 80),Z6058,(R u80 Z798 80),(R u80 Z798 80)⟩,Z1735,(R u63 Z2836 63),(R Z4836 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4845 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z803 80),Z6082,(R u80 Z803 80),(R u80 Z803 80)⟩,Z1744,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z189,(R Z5294 u117 117),Z189,Z189⟩,⟨(R u84 Z1010 84),(R Z6698 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z1971 u110 110),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5462 u124 124),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1207 u20 20),(R Z6988 u108 108),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2140,Z3632⟩,⟨⟨Z546,(R Z5762 u109 109),Z546,Z546⟩,⟨Z1432,(R Z7588 u28 28),Z1432,Z1432⟩,(R u57 Z2518 57),Z4430⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4890 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z6270,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1787 u43 43),(R u116 Z2921 116)⟩,⟨⟨Z287,(R Z5325 u124 124),Z287,Z287⟩,⟨Z1076,(R Z6772 u99 99),Z1076,Z1076⟩,(R u71 Z2012 71),Z3355⟩,⟨⟨Z436,(R (R Z5504 u117 117) u124 124),Z436,Z436⟩,⟨Z1235,(R Z7129 u28 28),Z1235,Z1235⟩,(R (R u107 (R Z2239 u99 99) 107) u108 108),Z3725⟩,⟨⟨(R Z620 u29 29),(R Z5817 u109 109),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u63 Z1571 63),Z7677,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u116 Z2599 116),(R Z4581 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5015,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z6454 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u116 Z1856 116),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z312 7),(R Z5371 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1123 u94 94),Z6858,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2059,Z3413⟩,⟨⟨Z469,Z5656,Z469,Z469⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7223 u108 108),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2267 u43 43),Z4002⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5850 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1637,(R Z7747 u28 28),Z1637,Z1637⟩,(R u116 Z2695 116),(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z6574 u99 99),Z943,Z943⟩,Z1925,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z331 71),Z5400,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z6892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2079,Z3500⟩,⟨⟨Z491,(R Z5700 u124 124),Z491,Z491⟩,⟨Z1373,(R Z7491 u28 28),Z1373,Z1373⟩,(R (R Z2451 u109 109) u127 127),(R Z4245 u124 124)⟩,⟨⟨(R u71 Z749 71),Z5994,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z7800 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2809 126),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z807 80),Z6118,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1751,Z2888⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5304,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6735,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R Z1976 u110 110),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z5469 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z7000 u28 28),Z1212,Z1212⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3644⟩,⟨⟨Z561,Z5769,Z561,Z561⟩,⟨(R u93 Z1485 93),(R Z7592 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u121 Z2535 121),Z4474⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4899 u117 117) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z6358,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1791 u43 43),(R u57 Z2939 57)⟩,⟨⟨Z291,(R Z5350 u124 124),Z291,Z291⟩,⟨Z1088,(R Z6811 u99 99),Z1088,Z1088⟩,(R u71 Z2023 71),Z3373⟩,⟨⟨Z450,(R Z5596 u124 124),Z450,Z450⟩,⟨(R u121 Z1265 121),(R Z7136 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2254,Z3756⟩,⟨⟨(R u93 Z631 93),(R (R Z5824 u109 109) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1581 93),(R Z7701 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2613,(R (R Z4641 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5034 u109 109) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z6502,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1866 u99 99) u108 108),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z318 71),(R Z5378 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R (R Z6865 u99 99) u108 108),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2067,Z3425⟩,⟨⟨Z476,Z5666,Z476,Z476⟩,⟨Z1322,(R (R Z7253 u28 28) u108 108),Z1322,Z1322⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4030⟩,⟨⟨(R u7 Z720 7),(R Z5860 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),(R (R Z7753 u28 28) u99 99),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R Z6602 u99 99),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z335 7),Z5405,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z6896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2083,Z3506⟩,⟨⟨Z514,Z5710,Z514,Z514⟩,⟨Z1384,(R Z7515 u99 99),Z1384,Z1384⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z4274⟩,⟨⟨(R u80 Z788 80),Z6010,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1717,(R Z7824 u99 99),Z1717,Z1717⟩,(R u126 Z2816 126),(R Z4791 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4865,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z6138,Z811,Z811⟩,Z1757,(R u116 Z2905 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5310 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z6744 u108 108),Z1023,Z1023⟩,(R u7 Z1986 7),Z3321⟩,⟨⟨(R u65 Z418 65),Z5489,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R (R Z7018 u99 99) u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2185 u108 108) u110 110),Z3651⟩,⟨⟨Z575,(R Z5775 u117 117),Z575,Z575⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7601 u108 108),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u121 Z2548 121),Z4494⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4944 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z869,Z6382,Z869,Z869⟩,Z1822,(R u57 Z2946 57)⟩,⟨⟨Z295,Z5358,Z295,Z295⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6835 u108 108),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2044,Z3380⟩,⟨⟨Z456,(R Z5615 u124 124),Z456,Z456⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7155 u99 99),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2258,Z3866⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5833 u109 109) u117 117) u124 124),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1590 93),Z7722,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u116 Z2640 116),Z4654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5045 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z6534 u28 28),Z907,Z907⟩,Z1894,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z322 71),(R Z5391 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z6880 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2071,Z3441⟩,⟨⟨Z483,(R Z5684 u109 109),Z483,Z483⟩,⟨(R Z1339 u94 94),(R Z7275 u99 99),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u63 Z2404 63),(R Z4042 u124 124)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5954,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1659,(R Z7762 u28 28),Z1659,Z1659⟩,(R u116 (R u84 Z2711 84) 116),(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z5266 u124 124),Z163,Z163⟩,⟨(R u84 Z998 84),(R Z6630 u99 99),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1951,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z5413 u117 117) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z6910 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2100 57),Z3524⟩,⟨⟨(R Z519 u43 43),(R Z5734 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,(R Z7535 u108 108),Z1393,Z1393⟩,(R u80 Z2489 80),Z4290⟩,⟨⟨(R u80 Z795 80),Z6030,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1726,(R Z7845 u108 108),Z1726,Z1726⟩,(R u63 Z2827 63),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R Z6194 u28 28),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1761,Z2912⟩,⟨⟨Z268,(R Z5319 u109 109),Z268,Z268⟩,⟨(R u93 Z1051 93),Z6756,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u7 Z1993 7),Z3326⟩,⟨⟨(R u65 Z427 65),Z5494,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R Z7097 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2234 107),Z3670⟩,⟨⟨(R u80 Z583 80),(R Z5781 u124 124),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1553,Z7622,Z1553,Z1553⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4992,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z6430,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1829,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z302 7),(R Z5365 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,(R Z6847 u28 28),Z1112,Z1112⟩,Z2054,Z3386⟩,⟨⟨Z461,(R Z5645 u124 124),Z461,Z461⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7208 u99 99),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2262,Z3976⟩,⟨⟨(R u80 Z679 80),Z5840,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7742 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2652,(R Z4685 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5200 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R Z6550 u28 28),Z935,Z935⟩,(R (R Z1921 u109 109) u117 117),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z5395 u109 109) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z6888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2075,Z3447⟩,⟨⟨Z487,(R Z5689 u117 117),Z487,Z487⟩,⟨Z1358,(R Z7313 u99 99),Z1358,Z1358⟩,(R u63 Z2417 63),Z4084⟩,⟨⟨(R u71 Z742 71),Z5974,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1678 1),(R Z7779 u99 99),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4746⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5275 u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6650 u99 99),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1962,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z363 71),Z5447,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z6964 u99 99),Z1197,Z1197⟩,(R u121 Z2119 121),Z3550⟩,⟨⟨(R u107 Z529 107),(R Z5745 u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1425 84),(R Z7568 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2507,Z4342⟩,⟨⟨(R u80 Z799 80),(R Z6062 u28 28),(R u80 Z799 80),(R u80 Z799 80)⟩,Z1736,(R u63 Z2840 63),Z4838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4847 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z804 80),(R Z6086 u108 108),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1746,(R Z2876 u127 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5296 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6713,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R Z1972 u110 110),(R u126 Z3304 126)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5465 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1208 u20 20),(R Z6993 u28 28),(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2151,Z3633⟩,⟨⟨Z548,(R (R Z5764 u109 109) u117 117),Z548,Z548⟩,⟨(R u84 Z1434 84),(R Z7589 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u57 Z2521 57),Z4450⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4891,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z6274,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1788,(R u116 Z2923 116)⟩,⟨⟨Z288,Z5340,Z288,Z288⟩,⟨Z1077,(R Z6799 u99 99),Z1077,Z1077⟩,(R u71 Z2013 71),Z3357⟩,⟨⟨Z440,(R Z5506 u124 124),Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z7130 u28 28) u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R u107 (R Z2240 u99 99) 107) u108 108),Z3726⟩,⟨⟨Z621,(R Z5818 u109 109),Z621,Z621⟩,⟨(R u63 Z1572 63),Z7679,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u116 Z2602 116),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5019 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z6462,Z895,Z895⟩,Z1857,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z314 7),(R Z5374 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R Z6859 u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2061,Z3415⟩,⟨⟨Z470,(R Z5661 u124 124),Z470,Z470⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7241 u99 99),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2310,Z4004⟩,⟨⟨Z705,Z5854,Z705,Z705⟩,⟨(R u80 Z1638 80),(R (R Z7749 u28 28) u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5218 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),Z6578,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1928,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z332 71),(R Z5401 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z6893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2080,Z3501⟩,⟨⟨Z492,(R (R Z5703 u117 117) u124 124),Z492,Z492⟩,⟨Z1375,(R Z7494 u99 99),Z1375,Z1375⟩,Z2454,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z751 71),Z5998,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z7808 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2812 126),(R Z4782 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z808 80),Z6126,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1752,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5305 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6738 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z1977,Z3317⟩,⟨⟨(R u1 Z392 1),(R Z5471 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R Z7005 u108 108),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3645⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z5770 u117 117),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨(R u93 Z1487 93),(R (R Z7593 u28 28) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u121 Z2541 121),Z4476⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4901 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z6362 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1818,(R u57 Z2940 57)⟩,⟨⟨Z292,Z5353,Z292,Z292⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6814 u108 108),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2030,Z3375⟩,⟨⟨Z452,(R Z5606 u124 124),Z452,Z452⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z7148 u108 108),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2255,Z3757⟩,⟨⟨(R Z647 u109 109),(R Z5825 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u93 Z1582 93),(R Z7713 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2632,(R (R Z4642 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5036,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z6506 u99 99),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1871,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z319 71),Z5379,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z6866 u99 99),Z1129,Z1129⟩,Z2068,Z3427⟩,⟨⟨Z478,(R Z5668 u117 117),Z478,Z478⟩,⟨Z1328,(R Z7268 u108 108),Z1328,Z1328⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4034 u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z5864 u117 117) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1651 80),(R Z7754 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u116 Z2704 116),(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z6606,Z958,Z958⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z337 7),(R Z5406 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R Z6897 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2089 57),Z3517⟩,⟨⟨(R Z515 u43 43),(R Z5715 u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,(R Z7518 u108 108),Z1389,Z1389⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z4276⟩,⟨⟨(R u80 Z790 80),(R Z6014 u108 108),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1718,(R Z7826 u99 99),Z1718,Z1718⟩,(R u126 Z2818 126),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4866 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z6142 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1758,Z2907⟩,⟨⟨Z247,Z5315,Z247,Z247⟩,⟨Z1030,Z6745,Z1030,Z1030⟩,(R u7 Z1987 7),Z3322⟩,⟨⟨(R u65 Z421 65),(R Z5490 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z7019 u99 99),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2187 u110 110),Z3661⟩,⟨⟨(R u80 Z577 80),Z5776,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7613 u99 99),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R Z2556 u117 117),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4950 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z6386 u108 108),Z873,Z873⟩,Z1823,(R u57 Z2947 57)⟩,⟨⟨Z296,(R Z5359 u117 117),Z296,Z296⟩,⟨Z1103,(R (R Z6841 u28 28) u99 99),Z1103,Z1103⟩,Z2047,Z3382⟩,⟨⟨Z457,(R (R Z5630 u109 109) u124 124),Z457,Z457⟩,⟨(R u121 Z1276 121),(R Z7163 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2259,Z3868⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5835 u109 109) u124 124),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1591 93),(R Z7723 u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u116 Z2643 116),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5049 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z6538 u28 28),Z909,Z909⟩,Z1898,Z3018⟩,⟨⟨(R u71 Z324 71),(R Z5392 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z6884,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2072,Z3443⟩,⟨⟨Z484,(R (R Z5685 u109 109) u124 124),Z484,Z484⟩,⟨(R Z1340 u94 94),(R Z7283 u108 108),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u63 Z2409 63),Z4058⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5958,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z7763 u28 28) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u116 Z2713 116) u124 124),Z4739⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5270,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z6634 u99 99),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1953,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z344 7),(R Z5415 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z6913 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2102 57),Z3545⟩,⟨⟨Z522,(R Z5736 u124 124),Z522,Z522⟩,⟨Z1421,(R Z7547 u99 99),Z1421,Z1421⟩,(R u80 Z2490 80),(R Z4298 u117 117)⟩,⟨⟨(R u80 Z796 80),Z6034,(R u80 Z796 80),(R u80 Z796 80)⟩,Z1729,(R u63 Z2830 63),(R Z4811 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4885 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z6218 u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1762,Z2914⟩,⟨⟨Z269,Z5320,Z269,Z269⟩,⟨(R u93 Z1054 93),(R Z6757 u99 99),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u7 Z1995 7),Z3351⟩,⟨⟨(R u65 Z428 65),(R Z5495 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),Z7112,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R u107 (R Z2236 u99 99) 107) u108 108),Z3689⟩,⟨⟨(R u80 Z584 80),(R Z5783 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u63 Z1560 63),(R Z7623 u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5000 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z6434 u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1831,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z303 7),Z5366,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1114,(R Z6849 u99 99),Z1114,Z1114⟩,Z2055,Z3388⟩,⟨⟨Z462,(R (R Z5648 u117 117) u124 124),Z462,Z462⟩,⟨Z1288,(R Z7211 u108 108),Z1288,Z1288⟩,(R Z2263 u43 43),Z3982⟩,⟨⟨(R u80 Z680 80),(R Z5841 u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7743 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,Z2657,(R Z4686 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5201,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z6554 u28 28) u108 108),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z1922 u109 109) u117 117),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z328 71),Z5397,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2076,Z3489⟩,⟨⟨Z488,Z5690,Z488,Z488⟩,⟨Z1361,(R Z7322 u28 28),Z1361,Z1361⟩,(R Z2423 u43 43),(R Z4114 u124 124)⟩,⟨⟨(R u71 Z745 71),Z5978,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z7787 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5285 u109 109),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6654,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z1963,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z364 71),(R Z5450 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,(R Z6978 u108 108),Z1202,Z1202⟩,(R u121 (R u107 Z2123 107) 121),Z3551⟩,⟨⟨(R u107 Z535 107),(R (R Z5748 u117 117) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1426,Z7577,Z1426,Z1426⟩,(R u57 Z2509 57),Z4350⟩,⟨⟨(R u80 Z800 80),Z6066,(R u80 Z800 80),(R u80 Z800 80)⟩,Z1739,(R (R Z2872 u117 117) u127 127),Z4839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4857 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z805 80),Z6102,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1749,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5299 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6724 u99 99),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R Z1974 u110 110),(R u126 Z3305 126)⟩,⟨⟨(R u71 Z370 71),Z5466,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R Z6995 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3641⟩,⟨⟨Z550,(R (R Z5766 u109 109) u124 124),Z550,Z550⟩,⟨(R u84 Z1437 84),(R (R Z7590 u28 28) u99 99),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u57 Z2524 57),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4892 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z6350,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1789 u43 43),Z2924⟩,⟨⟨Z289,Z5347,Z289,Z289⟩,⟨Z1079,(R Z6802 u108 108),Z1079,Z1079⟩,(R u71 Z2018 71),Z3359⟩,⟨⟨Z443,Z5588,Z443,Z443⟩,⟨(R u57 Z1244 57),(R Z7132 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u107 (R Z2241 u99 99) 107),Z3727⟩,⟨⟨(R Z625 u29 29),(R (R Z5819 u109 109) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R Z7692 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2605,(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5030 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z6466 u99 99),Z897,Z897⟩,(R u116 Z1860 116),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),Z5375,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R Z6863 u99 99),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2062,Z3422⟩,⟨⟨Z472,(R Z5664 u109 109),Z472,Z472⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7244 u108 108),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2313,Z4010⟩,⟨⟨(R u7 Z716 7),(R Z5855 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 Z2698 116),(R (R Z4713 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5220 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z6582,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1931,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z333 71),Z5403,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R Z6894 u99 99),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2081,Z3503⟩,⟨⟨Z493,(R Z5705 u124 124),Z493,Z493⟩,⟨Z1377,(R Z7505 u99 99),Z1377,Z1377⟩,Z2459,(R Z4248 u124 124)⟩,⟨⟨(R u80 Z785 80),(R Z6002 u99 99),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1706 u99 99),(R Z7812 u108 108),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u126 Z2813 126),Z4787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z809 80),(R Z6130 u28 28),(R u80 Z809 80),(R u80 Z809 80)⟩,Z1755,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5307 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z6741 u99 99),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u7 Z1981 7),Z3318⟩,⟨⟨(R u1 Z398 1),(R Z5481 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z7016 u99 99),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2171,Z3647⟩,⟨⟨(R u80 Z573 80),Z5771,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u93 Z1490 93),(R Z7594 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u121 Z2542 121),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4935 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z6370,Z859,Z859⟩,Z1819,(R u57 Z2941 57)⟩,⟨⟨Z293,(R Z5355 u109 109),Z293,Z293⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6822 u99 99),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2041,Z3376⟩,⟨⟨Z453,Z5610,Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z7153 u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2256,Z3823⟩,⟨⟨Z652,(R (R Z5826 u109 109) u124 124),Z652,Z652⟩,⟨Z1584,(R (R Z7714 u99 99) u108 108),Z1584,Z1584⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4643 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5040 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z6514,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1879,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z320 71),(R Z5380 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z6874 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2069,Z3428⟩,⟨⟨Z479,(R Z5670 u124 124),Z479,Z479⟩,⟨(R Z1336 u94 94),(R Z7273 u99 99),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4036 u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5866 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1652 80),(R (R Z7755 u28 28) u108 108),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5256 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z6610,Z969,Z969⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z338 7),Z5409,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z6898,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2091 57),Z3519⟩,⟨⟨(R Z517 u43 43),(R Z5725 u109 109),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1390,(R (R Z7527 u28 28) u108 108),Z1390,Z1390⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z4286⟩,⟨⟨(R u80 Z791 80),Z6018,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1723,(R (R Z7827 u99 99) u108 108),Z1723,Z1723⟩,Z2825,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4881 u109 109) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z6150,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1759,(R u116 Z2909 116)⟩,⟨⟨Z263,Z5316,Z263,Z263⟩,⟨(R Z1044 u29 29),Z6747,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u7 Z1990 7),Z3323⟩,⟨⟨(R u65 Z422 65),Z5491,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z7043 u28 28),Z1223,Z1223⟩,(R (R Z2188 u108 108) u110 110),Z3663⟩,⟨⟨(R u80 Z578 80),(R Z5777 u124 124),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z7614 u99 99) u108 108),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2560,(R Z4505 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4964 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z6398,Z882,Z882⟩,Z1825,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z297,Z5360,Z297,Z297⟩,⟨Z1105,(R Z6843 u28 28),Z1105,Z1105⟩,Z2052,Z3384⟩,⟨⟨Z459,(R Z5636 u124 124),Z459,Z459⟩,⟨(R u121 Z1277 121),(R Z7167 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2260,Z3927⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5838,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u127 127),(R Z7727 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 Z2644 116),(R Z4665 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5052 u117 117) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R (R Z6542 u28 28) u99 99),Z910,Z910⟩,(R Z1919 u109 109),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z325 71),(R (R Z5393 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z6885,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2073,Z3445⟩,⟨⟨Z485,Z5687,Z485,Z485⟩,⟨Z1341,(R Z7287 u108 108),Z1341,Z1341⟩,(R u63 Z2411 63),Z4060⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5962,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1666 1),(R (R Z7765 u28 28) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2731,Z4741⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5272,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z6638 u99 99) u108 108),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1954,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z361 71),(R Z5441 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z6955 u108 108),Z1182,Z1182⟩,(R u121 (R u107 Z2112 107) 121),Z3546⟩,⟨⟨(R u107 Z523 107),(R Z5739 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1422 84),(R (R Z7548 u99 99) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u80 Z2500 80),(R Z4306 u124 124)⟩,⟨⟨(R u80 Z797 80),Z6046,(R u80 Z797 80),(R u80 Z797 80)⟩,Z1734,(R u63 Z2833 63),Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z6254 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1763,(R u116 Z2916 116)⟩,⟨⟨Z270,Z5322,Z270,Z270⟩,⟨(R u93 Z1060 93),Z6759,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u7 Z1996 7),Z3352⟩,⟨⟨(R u65 Z430 65),(R Z5497 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z7118 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R u107 (R Z2237 u99 99) 107) u108 108),Z3691⟩,⟨⟨(R Z596 u108 108),(R (R Z5784 u117 117) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u63 Z1562 63),(R Z7636 u99 99),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4566⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5010 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z6446,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1833,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),Z5367,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,(R Z6852 u108 108),Z1118,Z1118⟩,Z2057,Z3390⟩,⟨⟨Z465,(R Z5650 u124 124),Z465,Z465⟩,⟨Z1296,(R Z7217 u28 28),Z1296,Z1296⟩,(R Z2264 u43 43),Z3986⟩,⟨⟨Z683,(R Z5845 u124 124),Z683,Z683⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R Z7744 u28 28) u108 108),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,(R Z2665 u99 99),(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5204 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z6558 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z1923 u109 109) u117 117),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z329 71),Z5398,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z6890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2077,Z3491⟩,⟨⟨Z489,(R Z5691 u124 124),Z489,Z489⟩,⟨Z1370,(R Z7346 u99 99),Z1370,Z1370⟩,(R u107 Z2432 107),Z4226⟩,⟨⟨(R u71 Z746 71),Z5986,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z7798 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4772⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5288 u109 109) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1007 84),Z6670,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1966,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5452 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1203 u20 20),(R Z6982 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 (R u107 Z2125 107) 121),Z3611⟩,⟨⟨(R u107 Z538 107),(R Z5750 u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1428 84),(R Z7578 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z2512 57),Z4358⟩,⟨⟨(R u80 Z801 80),Z6070,(R u80 Z801 80),(R u80 Z801 80)⟩,Z1740,(R (R Z2873 u117 117) u127 127),(R Z4841 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26035 ok26035)
