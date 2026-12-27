import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33183 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5771558923) (lf 999890383721447462) (lf 90117)) (node (lf 8338730055520019054755) (lf 1026906483658768412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 116555346788436) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007251) (lf 8781505939988143390732) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 9060401206) (lf 972891875701358672) (lf 1155211)) (node (lf 130303739125901) (lf 864785693569187884) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396576851988690042896) (lf 5682227753418909384712) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3318163) (lf 792727002838073386) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1035944469373550603) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 139646433067062) (lf 16644571321) (lf 16644571321)) (node (lf 14832787659) (lf 7453223270889304653832) (lf 14832787659) (lf 14832787659)) (node (lf 3408183) (lf 972859989864153110) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186381) (lf 7113981976) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115288670369) (lf 8412670166292385923136) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 8781623031379431981064) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 7969759141945038684196) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 7969849220534656024624) (lf 1335431)) (node (lf 6912598055) (lf 1026906483658948636) (lf 6912598055) (lf 6912598055)) (node (lf 119310502125705) (lf 1144039658134208598) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147447) (lf 891795199524126742) (lf 8121147447) (lf 8121147447))) (node (node (lf 774698310208405636) (lf 864793392365174842) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3154468903) (lf 8412670155297269645356) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 855765302188163080) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 107762072485956) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 139646433148939) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 1117019159478976566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114587343) (lf 747672311913824264) (lf 17114587343) (lf 17114587343)) (node (lf 3522881) (lf 6272631663363885400096) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 109956263641112) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1116998268758081600) (lf 15235342531) (lf 15235342531)) (node (lf 8121032777) (lf 972858892768444428) (lf 8121032777) (lf 8121032777)) (node (lf 3482023) (lf 7674728330355460833316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 1116978477548142603) (lf 891820490707484740) (lf 11074084997)) (node (lf 7046733833) (lf 8486529180390187106332) (lf 7046733833) (lf 7046733833)) (node (lf 113263322349706) (lf 134702523547656) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905775325369) (lf 747685509006147616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433735) (lf 1144016568389681163) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 1116987273641803820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 7305586267904576503816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293467) (lf 828750302432985110) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346057) (lf 139647305891946) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956087) (lf 1116994970222952506) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 792708308187611144) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 7305703374689027883040) (lf 3375437) (lf 3375437))) (node (node (lf 12819095703) (lf 1035944469373550616) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1117002666804428872) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503516619794991923246) (lf 6493974566855176880140) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 7453277330577507614758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 1035922479140667403) (lf 7969930293024530235454) (lf 1630343)) (node (lf 837764100167843978) (lf 94565113970732) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 1103492969715548186) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 882795696850763812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436219409) (lf 1144019866924613643) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1035933474257109046) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 6125039683181291503624) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 8191102048734865047574) (lf 3309867) (lf 3309867))) (node (node (lf 102815008776339) (lf 94563100622872) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196232862) (lf 1144016568390074426) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1099008066820260004) (lf 7674728314962298044424) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359063) (lf 936836690403262496) (lf 3359063) (lf 3359063))) (node (node (lf 864779649745649808) (lf 139646433312792) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 927851487757353094) (lf 125351037157452) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857723101360) (lf 828755799320117260) (lf 130857723101360) (lf 130857723101360)) (node (lf 94560952975371) (lf 7969849215037097885734) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 286731) (lf 126452897726488) (lf 792726999885283370) (lf 286731)) (node (lf 827429) (lf 837755298369716252) (lf 827429) (lf 827429)) (node (lf 48933166948361) (lf 1026937270387376212) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 909804097522712588) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 126452897726518) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 8486403088396713525292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 6493884492663606050824) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 972874286468104240) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 1117009263874179083) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 116555346772022) (lf 1531963) (lf 1531963)) (node (lf 14161633435) (lf 738665112659066888) (lf 14161633435) (lf 14161633435)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803))) (node (node (lf 121506840682645) (lf 900822184887795736) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194036617376) (lf 9371900858127027437632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846502) (lf 693635715870965772) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 7305703376888051138596) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597579) (lf 954848891969896476) (lf 7969885249331675054128) (lf 1597579)) (node (lf 1035923583015338118) (lf 1144000075715411996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013001) (lf 139646433312854) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798679) (lf 82473305047062) (lf 7986798679) (lf 7986798679))) (node (node (lf 385031) (lf 102263641784378) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 9371900847131911159852) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 972858892500008968) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 936859783100235850) (lf 3326223) (lf 3326223))) (node (node (lf 47830836387863) (lf 1117018059967332363) (lf 47830836387863) (lf 47830836387863)) (node (lf 855786745484361882) (lf 1144050653250650166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376071201) (lf 7305676339897124077576) (lf 6376071201) (lf 6376071201)) (node (lf 3211591) (lf 738678306798600224) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 1035937872303685656) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 1035937872303718472) (lf 55530505150531) (lf 55530505150531)) (node (lf 13355992209000575549514) (lf 6051207673089068548108) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3539315) (lf 891802893152731172) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221601413) (lf 94561624227851) (lf 936857586492899398) (lf 13221601413)) (node (lf 58827831877675) (lf 1035913683316555804) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1103466580496564236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1121531563521802424) (lf 855771900063236128) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695919) (lf 954868679756480523) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 900822184887795766) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 8191029983444245594120) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440925) (lf 6125057705276382412822) (lf 3440925) (lf 3440925))) (node (node (lf 1261056276323049480) (lf 774704900767711256) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 106115691405487) (lf 9371900854828492554298) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 891813890416492552) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 855785095008075808) (lf 3490125) (lf 3490125))) (node (node (lf 2214846493) (lf 125351037157400) (lf 2214846493) (lf 2214846493)) (node (lf 1026930679425286276) (lf 9371972920119112007752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 6272631652368769122316) (lf 16040911055) (lf 16040911055)) (node (lf 3539325) (lf 792724800862027814) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 7674737355146901635140) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 837764093791649836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 101166076616740) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544365527102) (lf 972867689398337572) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940557) (lf 1117002667811340360) (lf 14026940557) (lf 14026940557)) (node (lf 102266595197074) (lf 109956263641142) (lf 102266595197074) (lf 102266595197074)) (node (lf 5973286937) (lf 7231844327605877866504) (lf 5973286937) (lf 5973286937)) (node (lf 3457325) (lf 828759098526138390) (lf 3457325) (lf 3457325))) (node (node (lf 6862900449933387776138) (lf 1035922479140667416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 900825484362317888) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 139646433149004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 765688909446594572) (lf 974947) (lf 974947)) (node (lf 102263641554968) (lf 7969876236634862157862) (lf 102263641554968) (lf 102263641554968))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9329000472) (lf 7674755355251759988778) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8412580074508629049372) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 9150621005030519259220) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108019663920054450) (lf 8781650055176219508748) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 42334217805837) (lf 9329000502) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 954857684640301100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 630578721601978376) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 108864000393286) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670547) (lf 126452897726550) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 126450683002934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120960373571738) (lf 828753600028393480) (lf 120960373571738) (lf 120960373571738)) (node (lf 3522875) (lf 6494019610548032061466) (lf 3522875) (lf 3522875))) (node (node (lf 121506572181645) (lf 900825483422728216) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033730115) (lf 1116998268757917760) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 765693309909024780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 8781442902787499622436) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 85767678558219) (lf 1071953475720249392) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 954848890023739420) (lf 3288653861) (lf 3288653861)) (node (lf 972888033719779464) (lf 1117018059967381604) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130791) (lf 792718206745051162) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1026922978950807610) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1116987273641639980) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 5903633718300100444168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3408153) (lf 999917874464931928) (lf 3408153) (lf 3408153))) (node (node (lf 84023517438318590189256710) (lf 1117019159478976523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 8412580091001303466042) (lf 12953559213) (lf 12953559213)) (node (lf 193520355442720) (lf 828759097586614280) (lf 193520355442720) (lf 193520355442720)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 116553870311448) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176132714901618730) (lf 6125012663782550487052) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424633) (lf 972867686445547556) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 900814488306286603) (lf 1071965575314260038) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1144000075715657756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920055308) (lf 82473305202710) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1007675) (lf 936836693356052512) (lf 1007675) (lf 1007675))) (node (node (lf 2214731789) (lf 1026926274868150283) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1035930175722176566) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 6272586614173472079880) (lf 8120901719) (lf 8120901719)) (node (lf 3244321) (lf 7969732112650693017622) (lf 3244321) (lf 3244321))) (node (node (lf 10404224882845128286218) (lf 85767678558232) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 140200686117023) (lf 8486529196882861523002) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603338648727339076) (lf 101164197412872) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244369) (lf 7969849211738563002400) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 139646433148952) (lf 4362346525) (lf 4362346525)) (node (lf 56630687899719) (lf 1117002666804592712) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773452463) (lf 8191093036038052151308) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441023) (lf 909828290939273254) (lf 3441023) (lf 3441023)))) (node (node (node (lf 109960357789828) (lf 102263909990454) (lf 936856481612562500) (lf 109960357789828)) (node (lf 1351106279510458404) (lf 9150422824656682041388) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 111063023444042) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 101166211039270) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11879587985) (lf 126452897726540) (lf 11879587985) (lf 11879587985)) (node (lf 2523172) (lf 1035937872303685686) (lf 2523172) (lf 2523172)) (node (lf 136354006204616) (lf 8191075019440519381000) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309873) (lf 7969786155846221561878) (lf 3309873) (lf 3309873))) (node (node (lf 156132798865434) (lf 102258474139672) (lf 156132798865434) (lf 156132798865434)) (node (lf 106115691421881) (lf 9150485886046581620800) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 891787499989942280) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 7453232293481722200100) (lf 3490145) (lf 3490145))) (node (node (lf 11476967587) (lf 774704904928591900) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1144039658134208588) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007699) (lf 792710507210866700) (lf 1007699) (lf 1007699)) (node (lf 109960223064088) (lf 8191246172719034187814) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1335429) (lf 139646432641035) (lf 936849889374634032) (lf 1335429)) (node (lf 1026915284114751620) (lf 9371810766343270563868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 9372062998708729348180) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 747680011448008726) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720901) (lf 139647037456438) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719403) (lf 94565114150956) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 738671711876317192) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260685) (lf 12349243496) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747794) (lf 136348502523990) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911276715) (lf 1035953265466703926) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 7453232278088559411208) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 8191120065332397817882) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615939724) (lf 1035933474257109016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 9150611986836148224064) (lf 14161584323) (lf 14161584323)) (node (lf 8121032807) (lf 882786900220870668) (lf 8121032807) (lf 8121032807)) (node (lf 3162479) (lf 936849888569327652) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483134469) (lf 1035913683047514123) (lf 972881985465417790) (lf 2483134469)) (node (lf 7046832167) (lf 1035913683047989276) (lf 7046832167) (lf 7046832167)) (node (lf 58829040083011) (lf 1144040757645885542) (lf 58829040083011) (lf 58829040083011)) (node (lf 1693419988264484952) (lf 891797398547382298) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302667) (lf 102263910383674) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 6493929528659879837704) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 7010456384819777716246) (lf 3162395) (lf 3162395))) (node (node (lf 10134634630) (lf 1144040758518464614) (lf 10134634630) (lf 10134634630)) (node (lf 1564735) (lf 8486403096093294919738) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7453277314084833198088) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 7453250305681208459296) (lf 3244363) (lf 3244363))) (node (node (lf 14966595743) (lf 7114162200) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 9371900862525073948744) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 7010528451209908797478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 954857684640038923) (lf 118759604682840) (lf 581639)) (node (lf 102816082649251) (lf 94563100704812) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 118757188919384) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 765702106538917924) (lf 1941693) (lf 1941693))) (node (node (lf 3288473609) (lf 105560230330379) (lf 3288473609) (lf 3288473609)) (node (lf 450611) (lf 105558217064502) (lf 450611) (lf 450611)) (node (lf 66526426882073) (lf 7453178234893030866952) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260711) (lf 7010510428015306260502) (lf 3260711) (lf 3260711))) (node (node (lf 10671595675) (lf 1116978477548142616) (lf 10671595675) (lf 10671595675)) (node (lf 1144019871287689390) (lf 1035930175990972474) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1603338648727093284) (lf 8191210127429340741640) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424597) (lf 7674737335355692335136) (lf 3424597) (lf 3424597))) (node (node (lf 106113677893777) (lf 1144039658134208536) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 1035944469373550668) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040730801) (lf 7010510422517748121612) (lf 16040730801) (lf 16040730801)) (node (lf 136348770959367) (lf 101166210678822) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 106507) (lf 9328754742) (lf 936857581124190278) (lf 106507)) (node (lf 97318390292645) (lf 7822284272944942678060) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 972886379418288198) (lf 16040714439) (lf 16040714439)) (node (lf 140203706269886) (lf 936839991890935846) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1204243) (lf 116557292945492) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 116553870311478) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006204616) (lf 6493992579054663139336) (lf 136354006204616) (lf 136354006204616)) (node (lf 3473717) (lf 101165136936982) (lf 3473717) (lf 3473717))) (node (node (lf 88521223397525) (lf 116553870131224) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1035933474257207360) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 8191291192222633558024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391845) (lf 747687705076613156) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 864776894657511452) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 139646433312844) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987)) (node (lf 116557292929048) (lf 936839988938145830) (lf 116557292929048) (lf 116557292929048)))))) (node (node (node (node (node (lf 155653) (lf 9328836632) (lf 828759099868315690) (lf 155653)) (node (lf 1351717) (lf 1035913683047727132) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1117009263874195540) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007219) (lf 8191246158425383026700) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 5771804683) (lf 999917871512141912) (lf 1269899)) (node (lf 103915728511141) (lf 9150449846254446313516) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 6051162634893771505672) (lf 14027448521) (lf 14027448521)) (node (lf 3449251) (lf 936842190914191402) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 116555346771979) (lf 14161191059) (lf 14161191059)) (node (lf 2031801) (lf 116554004594742) (lf 2031801) (lf 2031801)) (node (lf 14832722075) (lf 7674584199774221926408) (lf 14832722075) (lf 14832722075)) (node (lf 3424567) (lf 999881587628425238) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 136347495350296) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118384) (lf 8486457142587358347328) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941351) (lf 999873891047030792) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 8191120070829955956772) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597575) (lf 864776894657298443) (lf 7305793455477668479024) (lf 1597575)) (node (lf 6912663591) (lf 1035913683047907356) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013061) (lf 126450951569494) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523800679) (lf 936831195797913622) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907479523466) (lf 102263910137914) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228243499) (lf 8486457131592242069548) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 891794099207192584) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 936857584076980294) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 1035953265466703883) (lf 30238247673875) (lf 30238247673875)) (node (lf 855787295844221082) (lf 1144040757645852726) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587295) (lf 8781397851398063046664) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 828752502127362080) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 954873077803057176) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1144019866924957760) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757368004680) (lf 999880490532716556) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359091) (lf 7969876235535350530084) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 1116978478823964700) (lf 909834889216999492) (lf 13221568645)) (node (lf 7046832137) (lf 1026906484061798428) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 855758704245981192) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708437720) (lf 765699907515662368) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695879) (lf 900825487650652224) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1144008871808679980) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 7453160220494521352200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326235) (lf 7010483406417541988374) (lf 3326235) (lf 3326235))) (node (node (lf 48930482233353) (lf 1144050653854679160) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956063) (lf 954865381355978810) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 8781442887394336833544) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 7674638256163890004000) (lf 3391821) (lf 3391821))) (node (node (lf 14966579351) (lf 116555346771992) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1144024264971305032) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538181550126) (lf 7969714092754625363980) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441021) (lf 7674638259462424887334) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 1035922481624170540) (lf 8191291221909447508030) (lf 1122313)) (node (lf 837765199679471754) (lf 1116987273641377836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 101165808181280) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544902529118) (lf 891802896105521188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 109960223178824) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 105560230330422) (lf 3959840787) (lf 3959840787)) (node (lf 48933972287513) (lf 6493974564656153624584) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326251) (lf 747680008495218710) (lf 3326251) (lf 3326251))) (node (node (lf 10671579283) (lf 954857684640038936) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 9372062984415078187066) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 7969876220142187741192) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 8191327234213792120864) (lf 3424599) (lf 3424599))) (node (node (lf 105563922088080) (lf 7084324429206577840156) (lf 105563922088080) (lf 105563922088080)) (node (lf 8486430125394151096454) (lf 126450683002956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973613744) (lf 7453250294686092181516) (lf 15973613744) (lf 15973613744)) (node (lf 9060139032) (lf 8191210143922015158310) (lf 9060139032) (lf 9060139032))))) (node (node (node (node (lf 286739) (lf 126450682494987) (lf 855785095679164458) (lf 286739)) (node (lf 6778363941) (lf 9150422815860589019164) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 9150611997831264501844) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859795) (lf 8781559983183671934988) (lf 1859795) (lf 1859795))) (node (node (lf 24740957921293) (lf 126450682740747) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 900814490588217388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 7010393326728413020168) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 96766956208176) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1117009263874179126) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353738) (lf 8781388844198808289288) (lf 122060556353738) (lf 122060556353738)) (node (lf 3440955) (lf 6272631660065350516762) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638221) (lf 102261695397912) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 1026926274868330560) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1071983720075411622) (lf 720657313635237900) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178857) (lf 7453277329477995986980) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 954848888546885643) (lf 891809490222497840) (lf 1335443)) (node (lf 126455045701766) (lf 954848888681562140) (lf 126455045701766) (lf 126455045701766)) (node (lf 972891882211819716) (lf 1144050653250650198) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798647) (lf 738675011216506906) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 102260353220619) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1026915279752052780) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 999880490264281096) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 999910177883537482) (lf 3227927) (lf 3227927))) (node (node (lf 47832447000599) (lf 1117018061242564708) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559227) (lf 7379562422871689527354) (lf 12953559227) (lf 12953559227)) (node (lf 6376005665) (lf 7453250292487068925960) (lf 6376005665) (lf 6376005665)) (node (lf 3227975) (lf 6494001599448057430048) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 109958276907032) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 1117002666804346952) (lf 46734412161093) (lf 46734412161093)) (node (lf 13355992209000575549482) (lf 6272568601973985820684) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3252619) (lf 8191291207615796346916) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 837764092583575563) (lf 972886383511928902) (lf 11074183301)) (node (lf 58827831894059) (lf 9150620974244193681436) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 720652914447876108) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905573990584) (lf 882793497827508256) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7600842271574581133446) (lf 105562176667712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 954865381221548086) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 675614717875765256) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473693) (lf 6272631657866327261206) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 85765531074584) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 1026922976333447226) (lf 106115691405471) (lf 106115691405471)) (node (lf 1035953273856082082) (lf 936849886690279432) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539277) (lf 972878685319921696) (lf 3539277) (lf 3539277))) (node (node (lf 35736342732825) (lf 126450683002904) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670170696942895236) (lf 1035937872572366920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911023) (lf 828752500785184780) (lf 16040911023) (lf 16040911023)) (node (lf 3359103) (lf 855785095410728998) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79174032212100) (lf 1144008871808172043) (lf 7969885260326791331908) (lf 79174032212100)) (node (lf 24741897609229) (lf 7822257251347178405932) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 134702523793446) (lf 14027448519) (lf 14027448519)) (node (lf 140204310388959) (lf 90169886441508) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715081) (lf 1144024265575612488) (lf 10805715081) (lf 10805715081)) (node (lf 20669939748) (lf 954873077803057206) (lf 20669939748) (lf 20669939748)) (node (lf 8120901657) (lf 7305631303900850290696) (lf 8120901657) (lf 8120901657)) (node (lf 3522861) (lf 7231916392896497319958) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 94565113888792) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 8412616123096857378880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273482311) (lf 7674737322161552801800) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342687) (lf 828753601907441700) (lf 3342687) (lf 3342687))) (node (node (lf 2885984291) (lf 774704903586414620) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1035953265466703948) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 828759097855049740) (lf 974931) (lf 974931)) (node (lf 102258473893899) (lf 7453376409769309945894) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 8191264189316566958122) (lf 1106053)) (node (lf 125355869642914) (lf 8486367050803601473564) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745161) (lf 9371981933915436531796) (lf 57730333745161) (lf 57730333745161)) (node (lf 2040053) (lf 693636815919464470) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 136348502523958) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 94563771973676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 675621317093015560) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 114361558532176) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 126450683002891) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104749883086422042) (lf 7114244150) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122059885199514) (lf 7010510420318724866056) (lf 122059885199514) (lf 122059885199514)) (node (lf 3309887) (lf 7010528444612839030810) (lf 3309887) (lf 3309887))) (node (node (lf 6936696433977169445004) (lf 954868679756480536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033746499) (lf 1144019866924793920) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 792714907673296908) (lf 66527500755045) (lf 66527500755045)) (node (lf 3441003) (lf 855785095276511268) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 85771235803164) (lf 891817192172601406) (lf 872488965)) (node (lf 2617548809) (lf 9150539909450900865052) (lf 2617548809) (lf 2617548809)) (node (lf 972891882211819656) (lf 1144039658134257764) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114783975) (lf 101165405732890) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302673) (lf 1035930175722176523) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1144008871808516140) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 6051207670890045292552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3424537) (lf 122055723647070) (lf 3424537) (lf 3424537))) (node (node (lf 84023517546408279781031942) (lf 1117019160754192486) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 8486367067296275890234) (lf 12953559197) (lf 12953559197)) (node (lf 193520355377184) (lf 7010555456314998652936) (lf 193520355377184) (lf 193520355377184)) (node (lf 3424585) (lf 7969741125347505913888) (lf 3424585) (lf 3424585))) (node (node (lf 10805829787) (lf 5771984920) (lf 10805829787) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 8486457146985404858440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941733) (lf 6272586616372495335436) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 999889284209819684) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 94567060308012) (lf 936859785516154954) (lf 73735)) (node (lf 96218878664867) (lf 9372062967922403770396) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 87970863341600) (lf 1695823) (lf 1695823)) (node (lf 3113082) (lf 972865490375082016) (lf 3113082) (lf 3113082))) (node (node (lf 3288473613) (lf 1035933476472012864) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1116994970222805046) (lf 12953460881) (lf 12953460881)) (node (lf 5973401625) (lf 6493947543058389352456) (lf 5973401625) (lf 5973401625)) (node (lf 3277089) (lf 738672809240461334) (lf 3277089) (lf 3277089))) (node (node (lf 10404224882845061103626) (lf 1026906483658555416) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866543) (lf 1026922976736215098) (lf 140200551866543) (lf 140200551866543)) (node (lf 1603338648727339044) (lf 7305766411889671651336) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342673) (lf 8191210140623480274976) (lf 3342673) (lf 3342673))) (node (node (lf 4362346521) (lf 1035953265466703896) (lf 4362346521) (lf 4362346521)) (node (lf 56630687883331) (lf 1144024264971468872) (lf 56630687883331) (lf 56630687883331)) (node (lf 1144045712428351662) (lf 738667311682322444) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3506559) (lf 936849888703545382) (lf 3506559) (lf 3506559)))) (node (node (node (lf 109960827576454) (lf 105562176487478) (lf 972885278631592004) (lf 109960827576454)) (node (lf 1351106279510458380) (lf 9371783753541599313964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 134704671424600) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271902) (lf 882796796362391590) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14027071633) (lf 126450682920971) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 109958276907062) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360392) (lf 720650714149552136) (lf 14564360392) (lf 14564360392)) (node (lf 3375413) (lf 891813891356016662) (lf 3375413) (lf 3375413))) (node (node (lf 1279039888305635340) (lf 105557411676184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421873) (lf 954868679756578880) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 8781541966586139164680) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 7674593222366639472676) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 9150359765465805717532) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 126450951569484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007667) (lf 855785093665898508) (lf 1007667) (lf 1007667)) (node (lf 109960491499544) (lf 891803992664358950) (lf 109960491499544) (lf 109960491499544))))) (node (node (node (node (lf 1597573) (lf 774704900767711243) (lf 972878686393663536) (lf 1597573)) (node (lf 125355869642884) (lf 8412616103305648078876) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1035953265466703958) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523817079) (lf 765694409957523478) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293082253) (lf 139646432886795) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 1116987273641558060) (lf 3288719399) (lf 3288719399)) (node (lf 186922882998354) (lf 747678911131074568) (lf 186922882998354) (lf 186922882998354)) (node (lf 3293453) (lf 909831588266197054) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 136347495612427) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 125351439925302) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 7453340374375221149722) (lf 3440961) (lf 3440961))) (node (node (lf 8117414155484147122316) (lf 105560230330392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 9371972915721065496640) (lf 15235326147) (lf 15235326147)) (node (lf 7047274569) (lf 891794099475628044) (lf 7047274569) (lf 7047274569)) (node (lf 3285391) (lf 972878685588357156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 1035913685531148316) (lf 999903583229689918) (lf 4630618117)) (node (lf 7046750217) (lf 85769021210652) (lf 7046750217) (lf 7046750217)) (node (lf 12175202411205714526218) (lf 1144050653250650218) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 206716307161192) (lf 909811797056897050) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433739) (lf 1116994970222805003) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 9371972904725949218860) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 828744803935240200) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 8191048005539336503318) (lf 3195163) (lf 3195163))) (node (node (lf 10604437638) (lf 136348502524010) (lf 10604437638) (lf 10604437638)) (node (lf 35738356244535) (lf 900822187169611834) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 7674638242969750470664) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 8191120068630932701216) (lf 3260747) (lf 3260747))) (node (node (lf 10671579287) (lf 136347495530520) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1026930672914841672) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 693631315408535564) (lf 69826438324327) (lf 69826438324327)) (node (lf 3219847) (lf 765703203097755686) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 94563771711499) (lf 122058139566174) (lf 1122439)) (node (lf 6862972516324592599178) (lf 954857684640120876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 747680009770287126) (lf 7449747535) (lf 7449747535)) (node (lf 1810621) (lf 792723704303190052) (lf 1810621) (lf 1810621))) (node (node (lf 5435957257) (lf 1116998268757737479) (lf 5435957257) (lf 5435957257)) (node (lf 483379) (lf 954868679756480566) (lf 483379) (lf 483379)) (node (lf 5973385289) (lf 7674539163777948139528) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 94561624227864) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287689374) (lf 9150620990736868098106) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 125909316706469) (lf 8781505937789120135176) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 7969885240535582031904) (lf 3473749) (lf 3473749))) (node (node (lf 864779649745649808) (lf 126450951569432) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 116555346772044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906513073) (lf 7453232280287582666764) (lf 15906513073) (lf 15906513073)) (node (lf 85770966892568) (lf 1071957877524906022) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 221195) (lf 116557292929078) (lf 8191327255104513048646) (lf 221195)) (node (lf 97318390292621) (lf 864785692227010604) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 972891876976427088) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 972868788909965350) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 116557561380948) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 125351037075510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967087315) (lf 828752500516749320) (lf 14967087315) (lf 14967087315)) (node (lf 3506485) (lf 8191210135125922136086) (lf 3506485) (lf 3506485))) (node (node (lf 88521223397517) (lf 5771804696) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557171377) (lf 105560230428736) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563297027211302) (lf 936823496263729160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424613) (lf 828755800930730020) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 900805692213346332) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1144050653250650188) (lf 57730333745223) (lf 57730333745223)) (node (lf 13651140118577370775602) (lf 7305766414088694906892) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 116553869885451) (lf 8191327237512327004198) (lf 116553869885451) (lf 116553869885451)))))) (node (node (node (node (node (lf 548869) (lf 125353386082328) (lf 7453277332776530870314) (lf 548869)) (node (lf 368677) (lf 85769020948508) (lf 368677) (lf 368677)) (node (lf 44535120437257) (lf 1144030862041071700) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 8781541968785162420236) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 9328836662) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 900814488574951468) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 6124949611188743929864) (lf 14027399313) (lf 14027399313)) (node (lf 3514795) (lf 101166882127920) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 116557561544788) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 1026937269984591926) (lf 16644571321) (lf 16644571321)) (node (lf 14967005339) (lf 7969732104954111623176) (lf 14967005339) (lf 14967005339)) (node (lf 3522871) (lf 6125039693076896153626) (lf 3522871) (lf 3522871))) (node (node (lf 88521223348365) (lf 139646432886808) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 954868681233039424) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407143297191) (lf 1071931485487693832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 765702103586127908) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1204363) (lf 85767007469579) (lf 7674728336952530599984) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 85769021128732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1117019159478976598) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800663) (lf 972859992816943126) (lf 8523800663) (lf 8523800663))) (node (node (lf 774704907278172292) (lf 954865384644313146) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468971) (lf 954857686116761644) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 909808497716707336) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 999907978860281926) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 1035953267949748324) (lf 47830433718291) (lf 47830433718291)) (node (lf 855787295844155546) (lf 136347495776310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 139652943691934) (lf 6494019600652427411464) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195205) (lf 7969732118148251156512) (lf 3195205) (lf 3195205))) (node (node (lf 4228128799) (lf 109956934729752) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 9372062987713613070400) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 81373256548364) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 882795693897973796) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 1144000076319801372) (lf 936856486981271620) (lf 10000375941)) (node (lf 1333122667527847972) (lf 9150611967044938924060) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388921869) (lf 972852294557827080) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708437688) (lf 792721505279934496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433759) (lf 900825483422728203) (lf 1433759) (lf 1433759)) (node (lf 4362477613) (lf 9372062976718496792620) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 7674521149379438624776) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7969714098252183502870) (lf 3375389) (lf 3375389))) (node (node (lf 1261056276323049494) (lf 1144050653250650123) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 69823216705591) (lf 8486457139288823463994) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 855785093397463048) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 7969786161343779700768) (lf 3440973) (lf 3440973))) (node (node (lf 14966841503) (lf 1117009263874179096) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276696404162) (lf 1026930673317609544) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 110621361574202983892762670) (lf 720652913172807692) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473789) (lf 7969786164642314584102) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1677795333) (lf 94565113888779) (lf 8191327250706466537534) (lf 1677795333)) (node (lf 1417261) (lf 1144008871808253996) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 972865488697360416) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544902529086) (lf 909817294615035940) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715085) (lf 1026930675263766600) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1116998268757737526) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 828750301493461000) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375405) (lf 8781397859094644441110) (lf 3375405) (lf 3375405))) (node (node (lf 12550660251) (lf 94563771711512) (lf 12550660251) (lf 12550660251)) (node (lf 35738356162593) (lf 900825483691229248) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074083391570215076) (lf 8191237149027105013768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244383) (lf 972865487422292000) (lf 3244383) (lf 3244383))) (node (node (lf 105563922071696) (lf 7379472334386467536924) (lf 105563922071696) (lf 105563922071696)) (node (lf 1035937878814244998) (lf 7114244172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15839396016) (lf 7969759128750899150860) (lf 15839396016) (lf 15839396016)) (node (lf 3624075275) (lf 7305793449980110340134) (lf 3624075275) (lf 3624075275))))) (node (node (node (node (lf 548883) (lf 126453166161944) (lf 999900283755282474) (lf 548883)) (node (lf 125905692565667) (lf 7379562406379015110684) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 9371972926716181774420) (lf 57730333810761) (lf 57730333810761)) (node (lf 1859763) (lf 7969930265536739541004) (lf 1859763) (lf 1859763))) (node (node (lf 42333143965709) (lf 126453166161974) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 9150485875051465343020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1745107) (lf 7453115184498247565320) (lf 1745107) (lf 1745107)) (node (lf 3211529) (lf 104465953882174) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 1144030862645379156) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 1144030862041055286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060556353690) (lf 6272640657369000624136) (lf 122060556353690) (lf 122060556353690)) (node (lf 3473723) (lf 828753601236353050) (lf 3473723) (lf 3473723))) (node (node (lf 121506840682637) (lf 1116994970222805016) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 1035933474257289280) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 738671712144752652) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3228009) (lf 7969786163542802956324) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597587) (lf 954848892238331932) (lf 936845486496284720) (lf 1597587)) (node (lf 126455515504774) (lf 8412670146501176623132) (lf 126455515504774) (lf 126455515504774)) (node (lf 7969930299079227113608) (lf 9150621013826612281444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986667575) (lf 747682210471264282) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 102263910219834) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1035922479141011500) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 81372988112904) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 111060607369290) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984211) (lf 126450951569419) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685107373) (lf 7822284280641524072506) (lf 12685107373) (lf 12685107373)) (node (lf 5973352481) (lf 8191120055436793167880) (lf 5973352481) (lf 5973352481)) (node (lf 3260743) (lf 828753601639006240) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 1117002666804314136) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 1144024264971223112) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355992209000575352874) (lf 6493929530858903093260) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3375481) (lf 936838889426518052) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 999907981276201030) (lf 13221666949)) (node (lf 58827831861283) (lf 9371981903129110954012) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495239061920104460) (lf 738667312957390860) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1040507) (lf 891800697082265632) (lf 1040507) (lf 1040507))) (node (node (lf 1187857) (lf 105558888153099) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 102260353220662) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603545) (lf 8781325793804024987656) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490077) (lf 6493992586751244533782) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 900805692213133336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117051) (lf 1116994970223034426) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 972878683709308936) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 101165808025632) (lf 3178833) (lf 3178833))) (node (node (lf 2214830105) (lf 7114244120) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 9150620998433449492552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718415) (lf 7453223273088327909388) (lf 17114718415) (lf 17114718415)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900799099506311300) (lf 102263641554998) (lf 891820485338775620) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8412553061706957799468) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 101166210834470) (lf 14966989007) (lf 14966989007)) (node (lf 140204310388927) (lf 765703206050545702) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456905) (lf 9328836684) (lf 11879456905) (lf 11879456905)) (node (lf 2523186) (lf 109956934729782) (lf 2523186) (lf 2523186)) (node (lf 66526426767385) (lf 7674566185375712411656) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178801) (lf 7305703369191469744150) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 1116987273641295896) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 8486403099391829803072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 7969885227341442498568) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408225) (lf 7010510435711887654948) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 125351439925324) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 7453277316283856453644) (lf 974899) (lf 974899)) (node (lf 105562176487448) (lf 7674737338654227218470) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1138821) (lf 136348770959384) (lf 909820590197129258) (lf 1138821)) (node (lf 1026915284114751620) (lf 864776897476165660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 1117009263874359380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007269) (lf 720658413683736598) (lf 2007269) (lf 2007269))) (node (node (lf 81000833945388945089052676) (lf 136347495350283) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 1026915279751970860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 693635715602530312) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 118759605043288) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 126453166162006) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 136347495612470) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810645) (lf 7231871349203642138632) (lf 1810645) (lf 1810645)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 105558888153112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 8486529200181396406336) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 101165003014156) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 891813892295540772) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 909831590682116158) (lf 2483101701)) (node (lf 7046750245) (lf 9371900838335818137628) (lf 7046750245) (lf 7046750245)) (node (lf 972891882211803272) (lf 9372063007504822370404) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139654621749478) (lf 855768601528352794) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1433745) (lf 1035930178205564986) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8486529189186280128556) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 6124994647185017716744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490073) (lf 5903651740395191353366) (lf 3490073) (lf 3490073))) (node (node (lf 86871553228934) (lf 1144040758250029158) (lf 86871553228934) (lf 86871553228934)) (node (lf 12684992669) (lf 9150449853951027707962) (lf 12684992669) (lf 12684992669)) (node (lf 1585318751787155488) (lf 7231916385199915925512) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3162443) (lf 8191102054232423186464) (lf 3162443) (lf 3162443))) (node (node (lf 10805829783) (lf 125351037075480) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 954873079279550536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941677) (lf 7010456379322219577356) (lf 1941677) (lf 1941677)) (node (lf 3506553) (lf 1071946878650482724) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 94563100622859) (lf 999913478834339920) (lf 188423)) (node (lf 102816082665643) (lf 864785690750533676) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 90169886597156) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 87970863185952) (lf 2007277) (lf 2007277))) (node (node (lf 5435957261) (lf 1035933474257109003) (lf 5435957261) (lf 5435957261)) (node (lf 864788446912544912) (lf 1144016568389681206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 7010456377123196321800) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 6494001593950499291158) (lf 3211559) (lf 3211559))) (node (node (lf 87421711769747) (lf 1035913683047514136) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200551866527) (lf 9150611983537613340730) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134550210374361710628) (lf 7453340364479616499720) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375445) (lf 7305793446681575456800) (lf 3375445) (lf 3375445))) (node (node (lf 87045020344130017658339344) (lf 125351439925272) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 9372062992111659581512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960209) (lf 6494001588452941152268) (lf 16040960209) (lf 16040960209)) (node (lf 3539327) (lf 972878685722574886) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109960827576452) (lf 105557411676171) (lf 8781560015069509140550) (lf 109960827576452)) (node (lf 1351104630041640972) (lf 7379562415175108132908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 118759604838488) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271870) (lf 891803995617148966) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14027202705) (lf 7114162187) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 1117002666804314166) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644776148) (lf 6125057697579801018376) (lf 16644776148) (lf 16644776148)) (node (lf 3391797) (lf 972878684648833046) (lf 3391797) (lf 3391797))) (node (node (lf 156132597514252) (lf 109955995058200) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691389105) (lf 105558888251456) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 8191264170624869285896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539297) (lf 7969741127546529169444) (lf 3539297) (lf 3539297))) (node (node (lf 15235063971) (lf 9371720694350722990108) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1144040757645852748) (lf 48933703852103) (lf 48933703852103)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091)) (node (lf 9060319256) (lf 8781559997477323096102) (lf 9060319256) (lf 9060319256))))) (node (node (node (node (lf 1138823) (lf 85765531074571) (lf 999900284157935664) (lf 1138823)) (node (lf 1368103) (lf 8486403079600620503068) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 125351439925334) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121147495) (lf 101165137297430) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 864793392096739386) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1144008871808434220) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647172) (lf 792714907404861448) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 909834886801080388) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 136348770959446) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911211163) (lf 1117018059967332406) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604055) (lf 7969741112153366380552) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 8191210137324945391642) (lf 3473729) (lf 3473729))) (node (node (lf 8117414157133615890572) (lf 1116998268757737496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 909808497985142796) (lf 8121032805) (lf 8121032805)) (node (lf 3309935) (lf 101166076461092) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 85769020735499) (lf 104465953521726) (lf 9463472261)) (node (lf 3288637449) (lf 1116978477548617756) (lf 3288637449) (lf 3288637449)) (node (lf 99740291179273090748661770) (lf 675614719150833672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 206716307161176) (lf 972862191840198682) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 9150620983040286703660) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 7010438362724686807048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244315) (lf 6051252714582900473878) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 136347495776267) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 9150485882748046737466) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 7969786148149640167432) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 828759099197227040) (lf 3293515) (lf 3293515))) (node (node (lf 12819095707) (lf 139646433067032) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1035937872303800392) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324303) (lf 8781343810401557757964) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375485) (lf 828759099599880230) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 130854232637544) (lf 1237127)) (node (lf 783720904639398026) (lf 94563771793452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 972859991139221526) (lf 5302214727) (lf 5302214727)) (node (lf 134156258083004) (lf 101166076821540) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 3288604689) (lf 1116998268757737483) (lf 3288604689) (lf 3288604689)) (node (lf 417827) (lf 105558888153142) (lf 417827) (lf 417827)) (node (lf 8120901717) (lf 8191047997842755108872) (lf 8120901717) (lf 8120901717)) (node (lf 3457321) (lf 7674593214670058078230) (lf 3457321) (lf 3457321))) (node (node (lf 10537361555) (lf 864785690750451736) (lf 10537361555) (lf 10537361555)) (node (lf 9371810785588751483038) (lf 9371981919621785370682) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497435301) (lf 7305793433487435923464) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 891800694129475616) (lf 3490133) (lf 3490133))) (node (node (lf 88521290514576) (lf 1144040757645852696) (lf 88521290514576) (lf 88521290514576)) (node (lf 113812943986883) (lf 1117009263874179148) (lf 113812943986883) (lf 113812943986883)) (node (lf 15973843152) (lf 8191102043237306908684) (lf 15973843152) (lf 15973843152)) (node (lf 85763786211339) (lf 7305766428382346068006) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 352267) (lf 116553870131211) (lf 972886378143219782) (lf 352267)) (node (lf 130304007577771) (lf 8412580083304722071596) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 666609719791681544) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 999890386674237478) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1026937272601968724) (lf 10134659219) (lf 10134659219)) (node (lf 1573049) (lf 7114162230) (lf 1573049) (lf 1573049)) (node (lf 14967087307) (lf 7010501413119470108680) (lf 14967087307) (lf 14967087307)) (node (lf 3522869) (lf 891795196571336726) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 125351036895256) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 1116998268757835840) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526599) (lf 8191327221019652587528) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 7453250307880231714852) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 954848888547098652) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1026937269984608340) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 7453340366678639755276) (lf 2023669) (lf 2023669)) (node (lf 116557561364504) (lf 972868785957175334) (lf 116557561364504) (lf 116557561364504)))))) (node (node (node (node (node (lf 155659) (lf 125353654517784) (lf 7969786166841337839658) (lf 155659)) (node (lf 6778363941) (lf 1116978477548355612) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745221) (lf 8486529211176512684116) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023635) (lf 7969903243938975268876) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 125351036895243) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 8412616112101741101100) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791167120) (lf 6272523563778688778248) (lf 114912791167120) (lf 114912791167120)) (node (lf 3547567) (lf 855780696156258352) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1035944469373550646) (lf 16644571321) (lf 16644571321)) (node (lf 14966939803) (lf 8191093033839028895752) (lf 14966939803) (lf 14966939803)) (node (lf 3359035) (lf 6272613645666841002010) (lf 3359035) (lf 3359035))) (node (node (lf 103914654638229) (lf 864793387331960856) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305052832) (lf 9150539929242110165056) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720846534) (lf 675621317361451020) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424615) (lf 828759099465662500) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335435) (lf 85771235721244) (lf 7969876242132420296752) (lf 1335435)) (node (lf 95668720124038) (lf 1116978477548535836) (lf 95668720124038) (lf 95668720124038)) (node (lf 119310502109321) (lf 136347495776342) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523800631) (lf 999881590581215254) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 954865384912748602) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 9150539918246993887276) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 936830095480979464) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293455) (lf 108861584113734) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 125351439925259) (lf 30238650343447) (lf 30238650343447)) (node (lf 846779546229620890) (lf 139646433312822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6376071249) (lf 7010528434717234380808) (lf 6376071249) (lf 6376071249)) (node (lf 3162439) (lf 8191093047033168429088) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 1026930672914726936) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 109956934762568) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1071938084570775564) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7969885242734605287460) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 1144000075715018763) (lf 107764488405060) (lf 11074117765)) (node (lf 1400875) (lf 9371972895929856196636) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 81373256704012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1121531563521802424) (lf 101165808386080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695903) (lf 105558217064455) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 864793387331960886) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401685) (lf 7969669054559328321544) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 720658410730946582) (lf 3391773) (lf 3391773))) (node (node (lf 1261056275853262856) (lf 1144050654123114616) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 96111964126363120197550110) (lf 9150539925943575281722) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 882806691161735176) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 792721502327144480) (lf 3457357) (lf 3457357))) (node (node (lf 1318945) (lf 1144030862041055256) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 9150611991234194735176) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114718439) (lf 6125057699778824273932) (lf 17114718439) (lf 17114718439)) (node (lf 3506557) (lf 8191147093527231856678) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899151881) (lf 1116987273641295883) (lf 999903577860980798) (lf 4899151881)) (node (lf 26941055131685) (lf 7379535393577343860780) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 134702523777060) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902398014) (lf 936838892379308068) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1144019866924613686) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 7010483398720960593928) (lf 8120901705) (lf 8120901705)) (node (lf 3440941) (lf 6494019608349008805910) (lf 3440941) (lf 3440941))) (node (node (lf 12550627475) (lf 1026915279751708696) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 7822320312737077985344) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820014244) (lf 882780300735184904) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277151) (lf 999887085186564128) (lf 3277151) (lf 3277151))) (node (node (lf 1335331) (lf 774704902915325980) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 136347495612492) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1007735) (lf 8191120057635816423436) (lf 1007735) (lf 1007735)) (node (lf 9328574488) (lf 7674728331454972461094) (lf 9328574488) (lf 9328574488))))) (node (node (node (node (lf 548899) (lf 9060565016) (lf 8781505956480817807402) (lf 548899)) (node (lf 125905692565637) (lf 864776896133988380) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1035944469642133588) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 8191327223218675843084) (lf 1728691) (lf 1728691))) (node (node (lf 42333143932933) (lf 9060565046) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 9371846803936382615596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 8190984947447971807240) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 107764488765508) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 1144030862041055243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 125351037157430) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122060556288154) (lf 6494001586253917896712) (lf 122060556288154) (lf 122060556288154)) (node (lf 3506491) (lf 7010510430214329516058) (lf 3506491) (lf 3506491))) (node (node (lf 103914386137229) (lf 1144016568389681176) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 105560230510656) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 747678911399510028) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359083) (lf 792723701350400036) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 85770967367708) (lf 972874283515314224) (lf 1597603)) (node (lf 1035923583015338118) (lf 8486457122796149047324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 9371981942711529554020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114800375) (lf 765696608980779034) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 1026922976333217803) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 94565114232876) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 5682272789415183171592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 114359142252624) (lf 3293463) (lf 3293463))) (node (node (lf 84022336846697872777953286) (lf 126453166194790) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107357) (lf 864793388808405050) (lf 12685107357) (lf 12685107357)) (node (lf 193520355442768) (lf 765686710423339016) (lf 193520355442768) (lf 193520355442768)) (node (lf 3293511) (lf 7305658338692754096160) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 1144024264971190296) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 954873077937373256) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992207350703931434) (lf 8781325796003048243212) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3408249) (lf 8191327236412815376420) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 900814492534374444) (lf 108864000032838) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1116978477548781596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 101164466003980) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1007723) (lf 909815095591780384) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 1026926277217255488) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 1026922976333217846) (lf 12953460909) (lf 12953460909)) (node (lf 5973401673) (lf 6125012661583527231496) (lf 5973401673) (lf 5973401673)) (node (lf 3522845) (lf 828752501456273430) (lf 3522845) (lf 3522845))) (node (node (lf 10404098780955983101962) (lf 954848888546885656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117039) (lf 1144016568389910586) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731139018789) (lf 999900281473581064) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211601) (lf 7674701306558673305632) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 136347495612440) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276696404100) (lf 9371981927318366765128) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114718383) (lf 7969732107153134878732) (lf 17114718383) (lf 17114718383)) (node (lf 3408255) (lf 891813892429758502) (lf 3408255) (lf 3408255)))) (node (node (node (lf 900799099506311300) (lf 102258474139659) (lf 7969930296323065118788) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 837764095804915756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 108864000188486) (lf 16040730831) (lf 16040730831)) (node (lf 140204310257855) (lf 792724803814817830) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14026940553) (lf 125351037075467) (lf 14026940553) (lf 14026940553)) (node (lf 20669939748) (lf 1026930672914726966) (lf 20669939748) (lf 20669939748)) (node (lf 136903762026697) (lf 7969714090555602108424) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 7674638250666331865110) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305635340) (lf 1144008871808172056) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 900825485704495168) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 8191246156226359771144) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440993) (lf 7305658340891777351716) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 8486276978811053899804) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1117018059967332428) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007715) (lf 7969786150348663422988) (lf 1007715) (lf 1007715)) (node (lf 105557411430411) (lf 7969885243834116915238) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 1204357) (lf 139647037456408) (lf 855785096081817648) (lf 1204357)) (node (lf 125355399856260) (lf 9150449837458353291292) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 1144030862041235540) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007253) (lf 738672812193251350) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017446539126980612) (lf 136348770959414) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1035922479140929580) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 720657313366802440) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 122058139926622) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 7114244107) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 139646433148982) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 7305658325498614562824) (lf 1810589) (lf 1810589)) (node (lf 3375425) (lf 7674611231267590848538) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615939732) (lf 1026926274868150296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 1026926275271098432) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 855765302456598540) (lf 7047274597) (lf 7047274597)) (node (lf 3506539) (lf 909828290805055524) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630585349) (lf 1026906486276390940) (lf 936853188446388286) (lf 4630585349)) (node (lf 3288653833) (lf 1026906483659030556) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 1117019159479009382) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 882790199292624922) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 102261695397899) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1026915280154820652) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 6272568599774962565128) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522841) (lf 6125012669280108625942) (lf 3522841) (lf 3522841))) (node (node (lf 86871553228934) (lf 1144040757645852683) (lf 86871553228934) (lf 86871553228934)) (node (lf 864795044787617948) (lf 900822185827434554) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 193519952724000) (lf 7305703361494888349704) (lf 193519952724000) (lf 193519952724000)) (node (lf 3195211) (lf 747685506053357600) (lf 3195211) (lf 3195211))) (node (node (lf 12819112095) (lf 126450682920984) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 9150539933640156676168) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906676909) (lf 7305604284502109274124) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 828755801064947750) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 94567328743468) (lf 114361558171728) (lf 319495)) (node (lf 102815948431523) (lf 900814488306368556) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 16443179156) (lf 5436465223) (lf 5436465223)) (node (lf 1941725) (lf 747687708029403172) (lf 1941725) (lf 1941725))) (node (node (lf 2214731785) (lf 1035933476740448320) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 900825483422728246) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 7305604282303086018568) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 85769020735512) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 9371972912422530613306) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1603336999258325028) (lf 7969849198544423469064) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 882793494874718240) (lf 3391829) (lf 3391829))) (node (node (lf 106113677910173) (lf 1117018059967332376) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 1026937269984591948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960177) (lf 828753600296828940) (lf 16040960177) (lf 16040960177)) (node (lf 9060139019) (lf 999900283486847014) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1138699) (lf 109960223064118) (lf 7969930297422576746566) (lf 1138699)) (node (lf 1351106279510409228) (lf 864785691555921964) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 16443179112) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 909818394126663718) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7674638256168252833928) (lf 136347495530503) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578662) (lf 1144024264971190326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644776136) (lf 6272631650169745866760) (lf 16644776136) (lf 16644776136)) (node (lf 3424565) (lf 999900282413105174) (lf 3424565) (lf 3424565))) (node (node (lf 156132798865420) (lf 5100716056) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691389089) (lf 1026926274868248640) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 7969930263337716285448) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375461) (lf 8191102056431446442020) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 837755296490635292) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 136347495776332) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059)) (node (lf 9328754712) (lf 7969930279830390702118) (lf 9328754712) (lf 9328754712))))) (node (node (node (node (lf 1204359) (lf 837755296490422283) (lf 101166881767472) (lf 1204359)) (node (lf 6912532515) (lf 9150485866255372320796) (lf 6912532515) (lf 6912532515)) (node (lf 114912455614601) (lf 1117018059967332438) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147479) (lf 855766402505097238) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 864793387331960843) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 186922882998340) (lf 101165002981384) (lf 186922882998340) (lf 186922882998340)) (node (lf 3162383) (lf 936856484565352516) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747780) (lf 139647037456470) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816351084699) (lf 1144039658134208566) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913288357382309134366) (lf 8191102041038283653128) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3506497) (lf 6125057710773940551712) (lf 3506497) (lf 3506497))) (node (node (lf 1302559) (lf 1144019866924613656) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 9371981922920320254016) (lf 14161600707) (lf 14161600707)) (node (lf 7047258185) (lf 936830095749414924) (lf 7047258185) (lf 7047258185)) (node (lf 3342703) (lf 1071957877390688292) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 1071961177267748926) (lf 10000343173)) (node (lf 7046832165) (lf 1144000075715493916) (lf 7046832165) (lf 7046832165)) (node (lf 12175328513094792527882) (lf 747672313188892680) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 206716307046488) (lf 738678309751390240) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302663) (lf 1144016568994218042) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 9371981911925203976236) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 7231799291609604079624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 6125039690877872898070) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233367) (lf 136348770959466) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956091) (lf 102260353368122) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 8191147077034557440008) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 7231916398394055458848) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 116554004594712) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 109958277021768) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324271) (lf 6051252709085342334988) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391869) (lf 7305703377987562766374) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 1026915282369413164) (lf 7453367415764194721854) (lf 1368199)) (node (lf 837765199746654346) (lf 1026915279751790636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 1103475377529241626) (lf 6375989323) (lf 6375989323)) (node (lf 2089087) (lf 855774099086491684) (lf 2089087) (lf 2089087))) (node (node (lf 5436088337) (lf 1116998270033264704) (lf 5436088337) (lf 5436088337)) (node (lf 417811) (lf 1026926274868150326) (lf 417811) (lf 417811)) (node (lf 5973385241) (lf 6051252706886319079432) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 7969741119849947774998) (lf 3195179) (lf 3195179))) (node (node (lf 12550643867) (lf 900814488306286616) (lf 12550643867) (lf 12550643867)) (node (lf 1144019871287591070) (lf 1116994970223198266) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1099008066820260036) (lf 7453367386077380771848) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539285) (lf 909815092638990368) (lf 3539285) (lf 3539285))) (node (node (lf 105563922088092) (lf 136347495776280) (lf 105563922088092) (lf 105563922088092)) (node (lf 127007486189767) (lf 1144030862041055308) (lf 127007486189767) (lf 127007486189767)) (node (lf 15973843120) (lf 747674510937079820) (lf 15973843120) (lf 15973843120)) (node (lf 85771235328024) (lf 7453340380972290916390) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 614411) (lf 116557561364534) (lf 999907975907491910) (lf 614411)) (node (lf 95119232770189) (lf 8486367059599694495788) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 5534653800828964536328) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 91269398069286) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 136347495530550) (lf 16644571321) (lf 16644571321)) (node (lf 14967087259) (lf 7305649318299359805448) (lf 14967087259) (lf 14967087259)) (node (lf 3359031) (lf 8191327228716233981974) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186389) (lf 126450682740760) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557105825) (lf 954868679890862144) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526567) (lf 972852293282758664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 7674611236765148987428) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 85767678771228) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1035944469373567060) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 855760901994168332) (lf 2007267) (lf 2007267)) (node (lf 9060401176) (lf 8781623047872106397734) (lf 9060401176) (lf 9060401176)))))))
set_option maxRecDepth 524288 in
private def p33183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee435c5207805a0f32902c083037e47ca901c209213548060f791ff857a45828b3c3f722cd427e042909ea3fb0ae42e951fb80b6010403751f988ee1642352c0e503c502b635280aca2a700f402d9152a16f010485b51f78082437a8fac0f508d6032a8f9c0f523e311b40654075808601d234fc7270d1519ee056867b0d3d47be35d8728a3db0e4c8ea51eb81ea479a8f4c7290e6f1eec39b51e7810a0ab406551e181e247828f2c2d10195478e07881dca3c30e040ed46ab815a1aac09851df80be0abc06551dd8066025a353c0ad0d4e1da43ce85c2a3b70ae42c685d28d531aa405651d9895213e28ebc053027a04c28eac5a7087d474e34f80ac8f4b1f043d285faa3a304ac5a751cf809604528e6c2cf070d472e06380b3090d45660298037081601a28a3c0c5017e451a33ec011015a456433e46e18ed21b828aec08522b9472607e91c4a38f0acc2e9413980ba04e28e2c05d038604da8dfc05d01fa46fa8e1c1f10521470607e8134a37f06d409b47318e2a1cc28ded195226a461a8b4d169015946ee0f882108d431a84056515b861602b48ad814ca3730acc2ee51a1a3420dba8dbc0e705a946d631b8302a367014c067809300d246c63478696849f0c2c127519780be465a8d7c07d049d46b6162836ea3570cfc1b351a98f9e1c263e08708a27b016c01f913ca1bb016c01f90dca34f0b3c10851a58ea61c5434e43e180c211ac1ca83e0a347039c14282d4813b02040738285013946863d8871a844f0abc113519f8c76467632987af0f821efa36ec6f90f421b728cdc05d01fa04e28ccc5b90b21465e1579146a1db43b429851958c3618ea8c9d0e904620baa8c8c6210c760bdc11c8366a31f16e42ef47b18f661ec28c6c6a701591d5e3e08756a3170b6c17651898b262d4a333c6250a3a199a8c3c2db05d5461629d91838b26426a8c0c2e1068a0c3a8bfc46f019507060de8360826b01740e08134a2fb07b42ba82248daf1eac36b517b838204ea8bcc6d10d1f1eac347413b80ba04ea8bbc055015a1aac09947078f9a1c1a8bac0f303c545ce0638360a2e30bac8b7d1350c75028604080a080db00fc03646958f761a52850c5fb0ca642843d1516d8d12199a04ec04701391b7e3dd86dea2d706840b680ad012a45a634f87b90d2527be4f7820b14811a8e35180aca2cf02b41eb86a30e571eac3955165872612fc1ed406b807e01aa378c6f101591aae35587ab0d451bc635290c5025d1a0634086f0a2c70aec8b0c05f044d1afe3cd86bea2bf020404f46bb8f761aea8aec1f104c51c9e3dc8726a2b71aec8acc7bb0d41455e1b082b10715455605982d4a2a7038c03546d981fa04d2356c6ad0f361b6210dc08504351b6e34086daa2a31f3c3c8c7c10f21453e36d80ad0d021a9a10dc2b704bd084e1098019043545362138070a29702cc05a8360a293017c15d914783de089a038c05b00e1451684a8638a28701841ca83e4a283006c89fc02f042142a602190a88f97188c33286898f961a243dec7bd0ca544f6075806a86b71354559435986b603141ac47058b8e19d2343c6870e09446e88d870683f707e40fd8610a277088c76f46438c2613bc321513989361a163ae863d0d0a1ed289bc1cd0a6144d63d786f58f821bd2899c7af0c791a0e3d886830e360d9a3a6c2c306cd19ee33d874d090144c607981e0a25f07141ae912d81921492891c6530a66448c3df512ba17a00c2894c6270ccd449e0e98368a24b1c5c37fc7cd0dfd448e3e0876ca24307441b4511f8c9a199a37bc6f706d21a0c38d511d8f96446e3e686f2a2330bb485fc653217e1bda88bc47d0bb9445609582f88f4f1e9c2fd51138d921d663d98758a22318bc33a46b58d0a1ad2887c6130c6219141ba85e2a21b184c321510b8d061c0c17c51098982441e3aa87618f9a1d82882c323064a0b9412e5103a1f61842880c6c921ff1ecc37b50fd85a60b2c06550fb805600b42a550f983fe0ae412e50f78c5a134c09584c2a1eb0ccc32e50f3856e096a878c2b504b943be29790ed8f621ecc3b750eb8c2a157c32b84aca1d3189c1a082f6a1cf122c24c50e5802e00b41e350e386460c9c04281f1056e0972870c34d0645437e02d90dd81da01aa86dc65b03be07740db8382a1b30cc41958a68a1af2f742ce8bd6a1ab43546bb83f71ad943568658d7b07f635aa869c1150056085a868c32d064d433e198865ca19b02dc06381dca19710341fa8d70a19301841f0406d80b603ac03650c78e5a43163cd86aca18702f40618030a183194c3bd90bf8f661f0a85ec1f303ea184285dc06108e20f8285cc0610c8618c41f44eb18bba17941598ea588f6032a713ceb11c4e12ec75246498c62192285bc0eb216b016c03541e581fa045a0efc1e50166077a325c6130c95191e309862f0c8d42ce06281e0a163016c076806ea15f06e40ee50ad88d6018420b839507c542ae02d846b083e0f8a854c05b01de109403650a788d6107c1f050a58ca60d9c3df87c10e31428e31084eb0c7942863e687bca13f0ae412f509d83ee096a84dc63b0aa61ebc3bcc7c10ef1426613890978ca61ba43d087c4a12b1eb4849c7cd0f95424630f84d90c79423e30586070b1a161c15e8226a11b188431e508b891e124401850898c7a421e2f682eaa10b1944170833b061908be0fb82b5045d) (ReplayFast.packedGroup 6 0x185496e88b30cba4b4446a52e78d921b3c3d892e58ca6179c31e52e3920220e2970c65100f601f43de82db0e0e0c4a96fd19d0c714b7603d807d06720c441a688b2a5b70b3c2f052d985b60c4a962d2c50f1e24b432787bca5af07c412e52d580fe01f496152d3a33a18f2967d2c70d91222e44589130c5e24c426886190c7a1ebc3c892c4a10b19bc191490180f601e4964488b922618bc49884d1111617f403d807900fa240446a908d0f5e1b1c384908511664b4432e8517259d4b4603d8079065e4b3e41c92c983a205ca480c9130c5e24c426886190bfa222c48992c911660cac32e85151202122c89c52cd8f5e1d5c24d52c980f601f417092c906254b2e0e38384a5931c2c963c7b10c794b1603f807d0b66248c49692c38a7a16ba960c01704213c761ca841921913bee024915e9d773aec0d38efa9d773aec75c81af1e393aee0d681a903623aea77dc1ab03523bea95fc1b901e647c2863c055097e117c8638132a57b0a741b2918d0e260d1a814c03707e60f5c813c69f00d1408e81390290812408a813c3f307fa409a95dc1bb020a05a295cc1ad05e604ba95bc0d50076112404b410d82d2043428552b580920282959c42900e54ac62eb865ca55f11b4292457d8afa160430852ad8a961842955c379255303c40f152a78cb21772952c5190cb94a8e1d0839f0c21456e03e82a322b54a860c6915ea53f47b41e3529d86fe197294dc46b07c54a6608d851903314a5e2e68672a52b0ac4078837905a94a4e210806ea5231944852528fa17e0bba946c0b306ad4a2e0158114a5130dec32e528780661014224928580d24a0e8d88094a5030114050527f81f6053a93ec2b305a949ee0788379036e078a93cc5db0cb949de16a92758192121a939c1c506ad49c6022915ea4d3039c0239268a4df0c2c0d4814ca4db0d2c065526b856207148f95269850a0282752c1c51d49499e02783c6a4cb11dc1f44ea5857e3a92931c47707cd49861ca925f88ee432292ec2db0619496e2248094a467122c9195259805e085a92bc46b2191495617586f50e320d9a929c46b090d49460c7865ca49f03a40c8915ea49b1c1c3de524b872a4322924c395078d491e01783c8a48b184c32e52438cb21792920c4bf026548fe0b58114a45f48bc1ab523d872a0fa291dc30906ad48e62b483e8a46f011c8af5235a17a0862919c67f0de548c602090b4a45f0afc339522d871e0f5a915c46b07d10a3e01e915e85170a3c32c828aa45319c429252278ce20afc1af5225a182155a911c0e501414886023921f81d2457a90ec0e9014147d6329872106d1062e0c5818d0cb947b61cd83990c21477622d8480a3af0bac8eac2f723a71bfc37951b3807e42d28c0c7c322fb1dc4297516d81e6121a8b5c7490f8545963d19129a1fe461a86dc3eb09ed027e0228185013d434e0b581dea19719348b650b981a245aa127c07d049d1f3603f91d48f9301fc8f647c780b245f222fc45f22c91f1603c91b28f83184c85c47bf8a32436a3ddc04b21a51ee603091f48f67068c8eb47ab80f247723d3c65123011e8602582108f3f1934894479d881e432a034c05300d116c632785b08b5b193c2d645af8c9e16ba2d5c64f0b5516a632785a8829b01ec0a6409780f2025a128c07d04a1053e03d814e82a701ec0a943d780b20f5a049c079012510f603f843c87ab01641ea43db80b20f6a1ecc05907b1054603d8150844b015c112413380aa04ca098c055026104be02a812e887701fc21d409580f2025221fc07f087d198e3268662861b194418643138ca20c4a188c65106210c3e328830e8ccb193433246698c9a19a2035c05d00d51e6e3d987a68f0f1ecc3c347638f661d8a399c7b30e651c0e3d987028d671ecc359477b8f661dea3ccc7c10f7d1d0e3e087428d8f1f0436340118f5600423c6c7ab0f191dce3dc91d28e6b1ee43cc47238f721cd2390c7230e411c4639187108dfb1c8c37e46eb8e461baa367c7230d9d1ade39186b68ee31dcc3b8475d8ee61d723a4c7730e911b363b986cc8f2b1e843ca47898f421e223a3c7a10e8d1df63d0877c8cff1f3433f478f8f9a1e3a3c1c7cd0f051c5638a879e8ed71c543b547538e2a1d4a3b4c7690f391d9e3cd87668da71e6c36947258f761c92329c7c90ca51f0e3e386528f7f1efc32947a98f8a194a3d1c7c30ca517ee3d485fa8cff1e8c2fd40118cfe004290dc30b03520a8c1a35219856e0d34131422780be089a333c64d0ccd485e3188642a1f3021487c50f1810a43c2879c08521e519263098648a14f018485340a5810202922b0c6150ac1110604384408457017c115422980be08a2116c05f0459098e042826284b7021412d425d810a097212fc08504bd4276042909c84c3021413044af8c2e12ba1f1c06107c501ce02d807281470204051413780ba04da2afc6150abd159e30a85668ac718542b145658c2a159225ac617096912c630b84b0895b185c25644b38c2e12ca037c05b00dd1916309864482d3020c0b443e580c20f921f3c06107cd4856318910ca1770e7485d50b1808242c2117c05f045d1b6602e86d8a4271be4374c7a10dd14846198828c832b06d409d4193832a196c0c9409f8102039404f520f853a0b1a1f4c06107d148360dc8524a41743342925209865a0c92389c7690e251cfe38a873e8d73)) (q (ReplayFast.packedGroup 6 0xfe41ea800500d14fce305860f04014fc61968322a7df0e3c1f783d4a7db134451b53eb8a3212b2371c03d0dc54536021914ca7d311e41f14f479e8e08dc79b53e7818e02dc0f153e5816e02d433885d2a7c707ec8b053e1834e03ec09953df874a18429eec2a104494f6e02683c9079a12a421953d9821204da371c0e300dd094612886e30e2a17029ebc3c3009615929eac61127a711d49e8c3a508814f3e3d487950b514f363c786f2a797398c73484bb1c2d4f263d787790aa14f1e317910ca78b0cac32e53c38b8e4f063198672a45710c49158434a77f00fc03853bd8bee0bba9ddc53d0aa14ee62f585ed27054ca60db9328a76f196432b819925034a040cb53b58a82157a9d9c5950a76154422593b18e921dfa98ac5610abe013c98a53af81221ea43a38450a75b0ee41e08030a40f005c90353ab86820da29cdc049014922b687f82ea90e339249cd88bd10e222b43d787992753193c45c47058c661c126f0c26d1bc14e9e3178644a74b18c432253a3872619f29d0c12b1ded4e7e05d939d804e45829cdc7e72733191405e80b9010e020c303862f0a4a144a9cbc48b09354e569958530a71f1bf49c753938eba12629c8c11b03354e3e10591869c67391c719816d1b294e36176938b8dfa1edc31e5389810200540428027042e0a4a9c3c55326ef1df437c531f8662020404282cf26ed4bc616c82ec915b423426888ac9c9319449b74e439c7e05b46c64e2fa63e194a70dc6f5230d23ee29e8552914f021471788a702da390a453c081010a3642442c4dd10671f0c3d1875d25e11f9e3f383331006020401280150106046c28b819a8fcf1f9c401c08701061ff628a937c8fcf1ff443887e710fe0b6c17686fb0eba4e1444247fd9006009400a811526f2021404187fd114e0b8417686f30dfe23ec316812b1c360be2401c025002a045405d802722c202bc85a9379010a020c40188210fbe0b8417686f30df61bfc3ae93871c924e24649812b10654e26170813d0286386c17c85eb093539267208c971c2a0bcc11b8e4906ea39129c3c0af01720772401c80305b20bb437d875d111622b2709ce131b0e05b470a4e1b9c360c2c70951158c5a4452401c025002a045405c80af03ba200a9c2c48b099a126a401c2e10176009c8b082ed0df61ad43ae888b1006137c0e681491c8208ec72a538389364e06176937f8dfa1d7a94cc081004a0054041929903254df62468510a6f700540138210a6f302e40128136a6ef16d41484e2f810a020c7175375802a009c10b52d1a5a216aa9b9c6510f314d9e71a93671c914dc63848700a217442c3e8536f85b644628d8c03300d246c43d5490589ba24129b6d2f70f454dae9888498a6d3196c1c5536782da365a9b2c2af26b51f2e32685bb0f954d8e0fe81ff0c214d8630881ff064d4d7e3b68530a6bb01f414c918ca6b707bc11451e9a43a0cd48af443f88ba0e4c1ed91e9087d4d66078838105a94d5e07d86aaa6ab090c7ec5353808a039c13d80a0a6a303c49a7c1b701954d36078934b8372032a9a4c47907cd4d1e156825ca68b0ab413c934383e2096a9a0c53d0aad4cfe99480cb01060c9a99ec4450886366299dd19d2119409e81383d4a67336840a08d86a66f00cc2228094a66b012c08d45858b0a08a2999c6bf0d320252998c1a701f60532997c2b106ad4cb615882d4a6571dc43e15329810a0adc065532781f63622992c5b501411aae02a86aaa35f013c01841eb83d609ac8d7532388ca15b41eb41bb819202dc114801900dd04160dd8105026d4c860de831d056e0d5a879c31d21e50a2614492cb81ce0282962d0ff0e3524de1c281890cb924c619c92ca925b071c29849238a76154a445c48b098e126a3c1c7830eed202e245880a90731dc43e9480b898e199c24d87590fa1047e07f81688233047c00b81188e87222c36680790e8620e403d880b02e522ce19c86669117222c49b864d0f85218624684ac8e87218428b874290c301ec03f807900fa196419a832f10c222cc16d83130e1a1ba43ca82750406082c4918561125a14e42d747438e8624c430992c50cb94c7e3678174a63b1dec3c9531b8d9a240298cc5b30bc94c5e2d9865c879f184c19a85b50cb90f161e2801b079d4c561cb83c6a62744343028560a6231d743e1530f85b20d048c9d19306cd244e28a848d095d1d0e3a187af12251d0e3a189230f224b5449652f5891a12ca479c33f06211d0e48987af0f221d0c1d385b30abe14e497a474391e6244c3d7874300fe01e4227530d8e861db22d6c7bd0f1e16b2489c88b126e186c489863ca6171ea43ca85ae8733182c2b0855f009e0e641e353098f1e1b92983c5f905d94c1628d850ca273132c89c530380f601f496c53018a2e4bea97fc6cd0f851d063c78740a5fb1db429752fb82be1432875c3bd21d54be616b82eca5ef1d6424d52f580fe01f42d7892ca5e7186c31e52f18f62126c2f5863ca5df15142a180309227134448952ed891a142a8f2c2c923c94bae196865ca5d3173c06552e38dd609d296ec4cb25a54b463ca87a89017073440548d586720da2362c7070d89222e496864f111601fc03e92d1249a194c3de86cf0f1e16b42dc867525ba235428b92e2a5a324b432792c5111601ec03f807d0ca61ef436787110f1e16b42d792d50b7217dc49186750626) (q (ReplayFast.packedGroup 6 0x1ffc3fc83a7091618b424c8755079a16cc2f291a70ac2203c29c864f0cfd1f5e028812706d90f4e02886450c623cd44048fed00be24447eb43b58b66157a110c03700d20ed4392868c82530cc4167838a824f11fc3fa412580ba016c7594123824e048c33e406587f2101482040519dbe0db423e806100be017402d801f002623c4277842f074e34ec320811b00ca0494094824300a23b8a094c05f00ba386402f813d282e0e04737412580be016c00f80130236326a032cedf11e213bc030805b06da11f421783a71a7619040328125047208d400f80130236018402d8021025232746518c9906ea15c410b8ca1280a0bcc444421f8b6e433a094c01f0026046c02e805b1925049602e805b00a2332a032c01f0026046c02e823b1c52014600f80130236018403280511d4d019602f8e7e80a3007c009811b00b600840289405042e32b41198e6a80a3115c00f80130236016c0288fc3025604a409287d71112088410f83d3195a036c032867c9a773b7c26286450c3218c479a8fed1cfa23fc488c57120b523fe44488ff1222122c095910691e33b7c1b68d3b1d923b4c1fc805b07ee0fb46b386410046004c4789405079612a465648f180b63b4c1fb805f07f2348423f88f104460f444404ed380c2017c02d80671a2e35c411a823919fe469c69b4ec986da016c3228f351fda0fe41fb8d829a7721dc02e805b1a76017c7698ed71dc632d412182411daa469c7644ed380ba016c00980210446239c318940511ca085c1048ed3047632ca76fc36d08fa018402e805b1fe23b7c219910d0fe221dc79a88e302563bfa76fcff106da3b7c030805b1afa0fe483d525585b24952a00c4bb1d9140a61c790289fe30db423e806100b610cc7f84f6f9ede08f47df53fb846208cc69e5083a6ee0baa83fd2270b1d40b67688d05027a3c9276fcf35221914d676f813d1e650db629a8f3506da44327f8cff109a613a44714ff18fe2133c3ff4f35818602fc79a453586da017c8168d6f0a6a3fec11d90829dc31c941d9453580be01747f88ee106da40b490a84d30a6a1f8a7f8d02d09760db46b7805f00c23fc411d907e9adf018402e805b1afa332425d8d6ea0ab02fc058805b03a6078c678502d86da40b402e805f00b63fec68f8ee102821ffa816d10d0c623f0e488822311013cd63178524919f353409f8cba86db030c05f836d0a4a233a759cc9f1c8e04f470e4133844a1ab40994d79803e004c08d48cf9d663f0c05f80b120aa19046bc81e327fe233a6bccfc31d66016c79a93ff1af13cd602f805d1e6a40b477050559d66030c058848720a945f60f1833303b93cd609e8f34a05b01748164eb386da13bc05f80c30a4a007c009811b00b63acc655502d84763c0a759ce7d003e004c08d823b1d6539f602f801f0026046c73e4fed80c241327e1c36d098a030c05f88171f861f8c7f686450c12149481683390fa61e7a816c0bf016240ec1a287e906560c8c1c2815f03b93fb63f1836d102e030c06080bf0fda0d7c1a0852520753f0e1b688170c8213143f186271f861f4c3314fc380c2017c2dc858f101216ec4074f7386821e7c1b38f678e421f526a0c2311a811f4e8be87d290e7074c4394f2b8dea0bb276ec7f103a6230a711c13d1c4520a617690ff0edd20160e988ca86db4e9c262882906da18bc06180b1100a121c4674d3b8256238a467c05f00b6004c0108f73042e0844a0288cf1af6346c11c82cf1a75233e02f805d00ce21dc47382231ff23b74121813d1f860e04a0748058c5e017c00980210fe21f8c9ff8f73100a085c46794051ff214d6111880886db18bc30980c301620db429a81d303a21f6c24387f1018202c4030805f0046004c7b98805119e3fe483c823707e640b483882d505060a1c469c65d0a320f1a467c06100be0ffc11d8fec900b018402f805b1ad635ec68d85710b3e2024a0288048a6b030c05888c30fda019c243806100be016c6b58d7b0a6a346a3bac23919f10db605f80b103c618bc030805f00b60db446187ed00ce33ac6708cf30a6b15c42cf88d3280a233a1b6d40f0a6a1dd4390805f00b63cac6798f371ece08dc1b64f2b80be016c7958ce104720db46714f2b84863cac1b6c36d0bb20ce48884829a74e131427788289ecf017c02d8f4719e53cae11d82431e553cd602f805b1e6a33c411d8f669053500417e93fb283a071c414941b869a2296195838690532294297876d0dea506c414918710da4ff4454541ba30e1fa2452c01f0026046c101805f00b6506c1198235195920a60e387f911f221ec45281cd0c5a04ac170918710521bcc19986ff05f20ce49fd8386a83b500417e801f0026046c30980bf0162505c1bb837d03ba444428b85d50cb9506e73f8e57047e39baa0cc5170cb9505e02f805b282b3954720823b192d504e7458c9d047639baa08c88b26fe462aa07c05f00b633b4798823b1ec1441e2619107093150067b994010b6617948d3c0130042469c17e4f7380be016ca0794111a073dcc11d8d02a823017c02d82350482346aa07c05f00b635ec7fc82331f59503611b82331f0d502e2db8566a813018402f85c70b1d501e1198d7aa80b018402f94038a821632a00c0130042085a9ffc0c30162121a9fec48b1116441c87b53fb8bb24fe6888862f06ea19129fbd0b5003245829fac6910e5a) (ReplayFast.packedGroup 6 0x8d46e64d3980fe01e46de80e31a71162e2da8f6f10b216cc6d8858b042637b22c5c07b00f201fc6dc81bf1ede376c2eb82ad1c12382c12e856f004207fc3a191e708ee162a6f6c07900fe36f66e68ddb046237b26dbc47b0572032a6d8cf6f0142006401e804704ba0ab469cc07f1b6234e468082371f1534e611882331a7136c67b88fc1047a346242cc5b30b6a196403d807900fa11cc220802f00360e941ce8507043221646d98f0b01420a240718f11047a334242dc53f2615216603d80791ede098412e80b5056e0ae405083231b7a36dc6d886090aea16443a1485188ee3c723cbd10105d91e4e42a865700fe01e42da85b310ba4b543c987970f621d2422783a707620eb442c8851091a12b43f084ef10b6424443348658b6a2192a18c6530d9e05caa17c4c7093150b63048320a857082c13a530982be502247ac1ef22c123be3d48747089921562d988ef0b6a01e403e8855041623d413a930925a950a6303910ca84f0abc11654258056005c10b542386460ca419690f8a84307bc115541f8c1a1632a0ec0e901454f760f693dca81f012c08e50e387624d0286ac3f9192934ee69d90d4a0830c9c13c90e28f3b34ec6bd879d1afd34ee8208d3a97eb2f3c1d68bf4851f038c147540b93ce27b41d889e8a813123428654058a9200c28a2c61b228a198a9ffc391088610ea878c36106be0cac1934f6f83ee43c2782cf6f046e3c129f7c205041227b29e4c5b505a91c9626384d1170d0ece20084490076115c1c784d327de1ca439284df07654e2e0398071016e006c864535f8c3a14ec9e4863aa6af137426888f8a6570b64850531786ea17928ecc663212a18f28d3d32b0a6d45be10885649dbf170c1ba8ede9bb701e403f8dda8e3f0dbc29b87710e3d441e0d784bf0261332e1bb8cca992b3254202840b20f142e611d8f5c9e0b08cc7c44edf8cbe0d7a1b6c5d90b1d03061f580c30162121c060836d00c2016c7828edf1ab93c1676e8d6707da35ea76fcd6b080635c276ec3f71db90db676f840b080a0db41f5806127fe41e204bc26d012d3b7e1b680c100c242e464ad069082241b2473c5b327690db61ff83f907e603041f580c30162121c83840c186da0fac06180b10046004c64a83c70952239c02d83eb0046004c1e384a9018602c40608ede992b018402d90b91e0a3a8c64a8ca29e0b3c141b650db8dfa0bc282ac61f0c790db61b690b921b64154030805b1ad6149c6b650dba082018469d50cf87f6101c6ae50b987d64ffa82ac06100b6410486a905507ea35ea83fd07f20d6104c836507f8812102c83e507b87e60ffc1fe9072a0ab018402d90d51afd15669bb8558a0830ff41ff83f921013fc66b883ef1acd3fb68b792f08fd31fa47a3d38b23153c162548d789dfb1ebc771c6f525e134ee69d840f082241f269dd077082641e264ac4111d4d239e1fc8d3a86db0fac06180b100b60db464a88e71dbf121c65348e7992a0db41f5806100b6239c9ff8d6a9dbb0fc46b04ed38a8215826a0cd411a41239e1f580c301623254243836d00a2016c76988e71aed3b4e02d836d07d601448ec8d6107e235ea764c07b217139f610182f099cf1cdc36a4c9599ce0db41f580c30162018473e8c950826102c764805100c247649ff90689d93121c83b4c9587d601444738c949cfb0fac02883f307fe0ff473e84f720e539f61fe83ff19ce0db41f58051018602c48ec84872101339e1b683eb018602c46738d3b87fe121c7574cf18dea0bc2673c06100be39d411d8ea68b1f163c302858a999702fc05881e29943068c78248e587e641121b6c36d0822103c47283eb192b014403084f720f924462fc85ed098123fe30a931691e3186c331436d80a20db4473c4e7099e24621b6c06111ca016c1b68d6c91cb014402d83f707f20fd486d8d7e918718cca04484f8186008c2204809872610ea402c1a726ad1fd63d787ed8dea0baa3edc209230d0f4e64b8c7d02da32521b6c3eb00a213da17ac0651a91049e37b918a8183018402d8cad07ee328a028c0bf00a202c406081e31dbe017c09382f506da04f43ed84ef1186505c25483d305e21bd438c836f0586090c7a347db86da030417a813d017e014405881e3003e004c3ed47d78eae4d7a1b6c2f5024e02fc02880b103c63b7c02f805d06da3b1c11d8ebe86db017c02e801f00263b74277811b1c5208ec70c42f5824e02fc02880b103c63b7c02e805b003e004c17a8cb11dba13bc08d8c9285eb049c05f8051016203040f18edf098a0db423e806100be016c3eb812b11c6232c40284ef085e41546798ce119d60e9c79a857105e60bd447f907f19cd1f5e09380bf00a202c40f18edf0186016c3eb8cf11e6a149402d8cf300c233ac02f8ce10ae2502400f801311ce13bc3edc11b282d1f5e02888730181049e05f8051016203040f1836d0fae049c40287db025621ca3edc06100ba016c66583f719811f5e030805d08220fe477e813d1eb9049e030805b19e60fdc67540c186da049c06043d38406082410288e52816213a060cedf00a213141b6847d0c26018402d87ed0fe213bc21787ff0ff20e9c24584990eae1db429881d10fb6018402d847d085e11f406080b10046004c1e685b30bca0b5419a941880a33b7c262836d08fa018402d8023002601441e987e305b21f5c3f884ef085e)))) (q (q (ReplayFast.packedGroup 6 0x4d4460b8c010c9a1ef4849851d1f062c225cbcc0d18122ff4a38864d0c4a301c98592e30a7216e480e92a11815202e12392c7086e202c5cb84c5242a4bdc9a89311898e30a432686530dfa4bc458952f7a5ee51c42638c1ca5ef131c60d4b97848e2e5c9a8931125ee2e3c5d194c716f54c4651d8a51144a122c32694c4a5ef4d4497b83b1093e1d6c3ae877d0f8619342f794730aad4bde5f2931117f12e5e97b8b97183a30cc9888a42a5ef091c32792f6a62307443ebc51d0fae222a405c247086e202c9a8931109ba30ec5fb8c27298f19341d8848b28ed4c469a8936d18762fdc32683b12622127a9b6d3b9290d202e9638437101544e6245936c901720cc40584dd293120ce61891391839202e327880b17164c44445480b848e20cc4058c3506822c72419c64f106553161d8936aa92f14749ca5451873a11c4220480b9016302c9a8871a9017202ca288c3a90174d444059496a987193c3cc54c18856010c21952c78a2e057c963542da85a19daa5fc209297b193ca5dc53d297343042a947f585b21fd29e7c64f0a7a4f3a362c6c52605444e889888aa96f33c431e54b5810e422c25684af072e044401854b38c2e4baaa3fca4f17420744a3f4997932e2842a58c4e709d6269aa57c0c706bd52b60e88956a953006c1cb94a8a9570cc492254a98966529e07f811491d3030447454a58c3e4a82a40c64f0f464c2c87f87590a7252021aec2b7037a0d72a51c02d2943006c08d479b89161e6aa4fc33905ed527616c82eea343468431e549b89a22ff2a4cc4c7183d525e9a88c34a92b0c1c63354938bf20baaa48c62706821992a47c75d0efd52361d2948b872e157a0ffc1ff03e21582a44c4dd25a5521e31e87af290b1bd43ab935ea90717e424d5383898a4e0aa40c5f705de127410183a70ac94b3e9679438a8ff0ce459286f78dee4bc2a23c64d288d4bde98592f70f4551f62658a3aa5ef17d497b547b8a824072a3cc1d102ed51de988849ca8eb45842c7501d8c62161a80cc6f305d53cf680c8f3d0a564072a39c20918654fd626f93f4a8e314fc9854cf199e21ebaa2ccba1171e285424594589a7718bc94b479d9a761e72a37d461252d51b60e892f1258a0dbaa35c6770c124fc2a34c59d2405519e5c29351170144e62459138a8cb006c10b54638cee51862fe865ca8bf11d42f0545d89ba127aa2dc2cd05294b6696c911b230d16c629f85bb0b614b1e286860125d544e630f91388e3728c45c28c151802448430f84d1258e1c6aa2cc4dd09361d7c39086fd22424bc4571480b9016307aa2bcefd211951563af94538dfa4bc2a28c80b184d513e329930b0dfa17dc176544da1fe0bb2a25c1b3019551263d190ff25e1511e3cc87af232951162b89144a617193c985544389b613745e3544189b613745e8543f8eae1e4424c85f50b5d265e0e68996a87b127ca1dd37f05e150e60e88170a86f2ff42678bb0a86b0ae42ef543383ee0ad41315431883a163aa11c62f0ced4ffe07f811ca7ef136c26e84c717814fd626d84c713494ece26889bea75306cc0f053518c9e4d429afd30709354d4629e930aa64b1934984c61b25a546768ce863ea5f70744a1852e38c9e16b2950c4d125a54a1e0e891a6a2b706a48ad525b8b264d7a927c0db27e9489e0758072a3d30eb49d950c7835e431a86ac60d2845025e23e90d4807300e404b507f855e4fda76ec3ff1db941ee83d907ea26306ac0a950e181d24c9284ec0d524b5404e1589350a0230354943424f8546093a3e6c4610f991f2622e87c88f8f0a943e3445f80b2117a3e2c0330f893c2e28b8f0aa00b14549844fc183f208aa7c5c45527fd3e0e1a0879e9eff07149134f7d81d247a27b8c1b922613ce607292a08f57033c3d54f2186564382788c65127513736022924e9b930ad484e42818502216242ec5b510b2217405b8e0b014521762da88590882382c00d80a490b3249c47780a08b17162c42c807900fe16d42d9885d0426373242ec5b30b6a21726dec441091a0e5c2594d39888200bc1d192fb04c1216642c858b00f201f42da85b3042621746e448ef8032006c42dc25d0192110242cc5b51ede216447780c9057211041ce885a91df3dbc12e802f088211d4238885b8c9e01fc03e858f10b61d0a42ac6570ce619e4303831d0a19162e2c58dbd10aa03a407280e70b6a01fc03e88ef016a3dbc12e81f11a7123be80990110a563ce242ac8590b6a21542d980a30c9e01ec03f807900fa3c448098f1502f63ce429588ee9e230284023803d00323dbc12e82ad10ba01fc7c58d01046e3dc2785c15f0a1d36f62c58f0b016e03a4220802f003616d449380a50b6608646de4f0b8b6a028c05080190036011c22080c908d209746de4e0b8cb2195c6f6c15f1bb7143430783269b7b01ec03e85b310ba3c2c7c18f7f02f614ac790485d8412081442e485980f201f442c4db19b624c240524db1808a4bd2493c0b5016e0974432c02f0881162e03c807d0b16216643285b3124e082c13a87938dce43fc178458b80f201f432788590b1636c4101865325c61e4a6d8c07f00fa01e46f18f7d1b620a2480a803d048234aa6d8c07d00fe3df403c8de30b6a40146de80e31b6136f603c807d00fe378c050803d1b6308f4695458b90b216d403f80791ede162c05a825d03e234e40738e091bb6) (ReplayFast.packedGroup 6 0x51c42d68c070b72163a42dc0230e360dac1239451086e216c92d9311233245bc971ca5113e2290c326820b260e28128b7d31122de4d449715391a7de438a971d30b25c651c429c85b9203a29028b7ca27148a45bc4f9519990b64c4492d80230e360dac7b7824728a210dc8cc8a5113e22894521864d04160ec432987c30dd61d24138844b10670b0c41953118a2e057c9e286010a19466612384372332145c3279351258752045235199a78a18042fe85ff0a1a057c9a8947125c64664520525b80461c6c1b588ef10b205ac08e92c3086e496c9af83b128e64e4432687c30eba4c4424f539195864b1c593535f95322fe457e820b263b1934983c2d9251d4b0e123843725854b1e105949ca587193ca27525b956e30cc5f6864d0122194c3e18da30d9e1d240bb852b0899476e197815f272145be29e83b12586082c98e855690b7008c493885b088200bc806c25d055a50d242dc0c910170b548ed47258c9a024484b82748e3700ac016885a86d723bc1b5802f0b4b0e941cb916e86d711040ff90c280470cb404392c7101640341b592450a060c94193860d05ca169438d8d3b0882008c8f280cb29c60a4238dd00d29ca0d7a2d2c0b3018e110400d839722be0a4c2af821686d7169419692c710160dac9e1942d28c60ce438d864f0e4a496c51947258c9e1c94a6c8a2f0c3a4c1a392c64f1706187439292d2a40707448fa436b8b4a0cb4963880b29ca480c60b8c1514622e1430d930f0c7a0dac3db530f89a23002901d2c70b4a193c9018a351466186c983d2d309a228aa901c64f258e1694196880b29ca480c92dd46b170d480e32794d90f321ebc5c4861b0c7a1c963928b7e94330b0c2ef436b8dfa1c8419681d106d60dbc16b82c324b60baa37bc77f0f021bf43ae94db05dd169619692c710161694a1694630dee519ca3f46f7865a4b1c2d294632786193c37b8a19142e284c4fc84dd0a7e187416c863d0f5e1e942458a0e94330cb440592c70b4a50b437b8339278610dc50c864f0ca61ea43cc87210dfa1a1c3be87af240629145138a4b140e14f41d893cf0aa218ac16c9458a4070d9c161828d0406137484446f78b4a202c1969463086e1bdc50cc61525d6140c19386090c1a4a5ca4584408def519c98345a5865a4b1c40594e50b4a1bdc5278a51142a137430d863d0f5e1eb43db86f50dfe1c849878a048def4b1c19694e50dee2e84a438ba28def07449018c3b0dee2c922d2c32d10164b1ca72935f29be286450b861b09ba18f43d689f905fe0b642d28a0ea01b02d406482c908820a4400d915e8b4b424c30d864f0916147433f88f10b4a4032a72c2cf051a0a44023915f29c703a42f254df8c9e537c52986530e421bf4343930f140d53861188366a9bf193c26e92d30c36187c51f535f8c9e202ca6c935f0f861d744458b908def0d0437b436b8d9e1c840e8832d21a20c840a5833925920dac04482c3052153761d887c328e60bb43ae94db8bf21272983c64f065a53645cc930716f95366327946b865a074432987210d9e50e40bb814b01120c94148833928d54c1e3e187a907621d243be844f260e4d02901c4dd065a480c161925b296d51ae161836aa8bf16e488b535f8c9e2212983c20301120a4a92dc203051944d62dd93cea2434854262935e9017091c963832d086e202c30a925b27864c1ca3192eb0a0651ac19c91350e36517c8909471145d517ea388b82a243448432787990e3151662b782f6a26b51aca2f947f28be4f0ca2c8a49226a2812a6bc2d927195166a35833928be535c161920328b1517e123843728bd44d626e861d0b324bc489a8638a9af095c8ed8441004600b400d94d7023a13c417f84dd1d29496e405825724b55176220846908ea177292dd45d24b609e42b083a527a6110423485dca90f137430d9486a40713749dc9202a96f4ee4a5b54d7810e4eb42af8567074a083c018545da8ba3b4c0168279299b476c2205489a91a1102a40c61b2911517e98585f5290151762a085610abe083c1cb90c30881480e26e81d12341476e234945e97fb12540b3850c9017095c12a832d10160b3ca3191db17f9463e104892297fb10dc5fe918f065a202ca3182cf28ba305c60a8bdb0c9a186c90186530f321bf43d78b0905b218ec2a782eaa8bb091c21b935097fb0cb44059463059e095c12a8bfd23b7476c92d51e988fe47a25fed18f065a202c1679463086e091c9a88bfd076251cca2e8c3b164a193416c87c305de1d24a66545d876251cc9788b270c9a1f0c3ae945c97fb2fe45fb861b15fa0b6417686fd0f6e2ff431e518fa31e302458d92f10df653563ae888b1839463e40582cf048e10dc8c792e2a3b751448ed54d3a5e22beaa31c34d28c619dc28194d18c123c828edc63123b651d2a67c4690881533622782032997022414a54c98b2618ea8edc47527a645848ed525b8bca177c23491fca4071f0c3a4844b106711f42f2480b848e0cb421b880b260e20ca5cbc3b124b520ce9e1883326a22e5c60a8c0f0a7618742c99202972f4d445cb83b128ce2c94a63d2f128e71bec37e875d0ca617c424e546789ba4db25cbcbf709ba2e5a419d3c328ce20cc60454678c9e51c4a248b18a60f184c3179423248a19cc18c850127a94bde983849c97fb13745fb4b97a6da2fda405c24728a210dc4059467172e)) (q (ReplayFast.packedGroup 6 0xb64315867ea7a32a8489a8aa2a6234ddc17851b9a37217928e3d1c70bc94b0e0e991a6a1671c848d64deda8aa222a62ac4f322192f5e07890b305a92e069f7821317011fd63fa908c97030bc437e865302323152510d3811115216e17882ed0bf217b424e854f0c750dae30993c48047008c21b836b27864c446f689e710b628844f48a31145e27f4516820b0a7e527437c877d0f2a154c2d485930b7228cc5b9c62f0ce52886011836b2622279c42d843714422a945ed8b091812082c048949d0df21ba43a392c294434c4421b8a21170229e45b98adb0416024416c93d10df20baa510d451086e2f5c8c18a20a7a314f43a38795281611328c1c64f279e1e8c2dc90ff0ce618bc58592c7154d288632793c3086e301c5108c0a97af193c9e1842b279e16e433c833914324292227c62b230510ae3278bd71542301c58280910c561f0c3a4844f089a11f42154c478c56164c8cf49e78b4a51fa42dc02306d637b49e18c4710b628944f88a49140a290c1d8820b0a760b64841855690b710dc6f691990c9e1e8c42d90ff29ca279a8ccc64f289228026f6c517065e37b4a378d38988f0dac98880232332311a9d8c44f2762155a623c437188e4f441d8947325e22984a31c09129c54f46623816b15fa2a64978820b10161bf42208653005e00b400d8219023a3152623c16b156e2fb458d809125e2202c37e84410ca600b400d80a5023a311a3a2c3b101221d128ccc02306d64c4421b919927a150d61058a5ca817517c2d453d18c9e194c36786fd27a2216c9e785b90ce618bc9788afea7a3534c98b809102ee07449788adea62f4bc452f51998c9e194c37e92f12332476c9b684cb161d4c461959462944314fc3d4862f0f2a19cc2dc85a88a031874a64436b86d637b40118501144228d43268a3113d2514421b87a90f2a445c5179311145a1694220846908ea5202988c437146219343d48795222e28bc3d1877b28a214f410593cf0aa616e42ce943514652886011948b004614045108aa517b6024460b84371812082c32686530f861bac3a492c384ee20cc2264a218046522c280836b004610dca28940b0c9e4b0c32987c30f521bac3a48795222e4c44510931704164f3c2dc85dd0bbe11a4161844104ee00bc04882270b1e2f6298bc32b086e302c5eb8c07248a02443188503089a1914192847d262d288621b864f0f521e5488b93110f321f3c3e187490ca61bac510820b279e16e49e88091089a27b413b53d1a8a22f645ee901d10164f42510d4511816301c5c0880b08820e9480e8a2116094c46a28843715422a9c55193cf0c6216e42ee93110b0d502e961861b2816435e32787c30e92194c37590d70122113c226847d0856082c9e782770b721d2a215c3a70f321ebc969863b098a101c2158bb0a1af18dc5eb820b21ae52f2a05c64f0f321ebc55093918c36167431d52c38c9e1f0c3a486530dd62f7c5548c0d0122082c9e78a29889a09dc511c5b913db11f43a5c2c30bc514061b58ded00461d2c2808a2514a227c4392948b14851c96326820b07621c9452787c30f461d743bd85570bea14ec24c8a49098a4852392c64d0f861e8c3ae877b0aae17d4a3e84988a03008ca45802306d637b43a584372586193ca2884370e4a1ea43ca89ed065651ac9cb8a47148a445c3099245148214042818631064e0c94306834927c616324f6c64f0f521e543cc87cf28a210dc4f69397148e28445229117101629042208631074a161c5008a218b7252424f6c64f0f521e54a288437144e2884514880b279e445c22085b914460e9480e4725886e279c4f6940b0e494b0e6f693910c9e539c9cb92c2a9cf193c32986fd29cb476c51053919bda279c4f689f50c364e443d7863d099627aa9c8c77927214e5e1d887c30f464d443a4877b089e09ac8714ded8a2e0cbc6f6474b8046522c011874b28a210dca6f935f0122538c619864d0f861d243ae844f089a0e9c1d5847d178a10ac60e84c5272d538e10583b128e6113c17787470be61ea29afd35f17d94f7e1d193dea9bf2a6455b8ac3076219343e1875d093a122c55754d98c9a436e86d86528e97008c3a5948b8b4a5172a43c7a90f2a445aa40ced3289f163c8cb85e2a5f3080c769474b86d6008c97c4745889e1d143a587590d9e12740ba84890296143297cc64f0ca61bf4a33944f0cb6140c97c8326a89f513c327946b012238bc0a58ddb0a1a0cac1d1947f90161102a35c64f0f521e543e1875d0ca61bf421b925b222e476ca2ccbef22422faa92dc64f0ca61bf492d544f8c9e1ea43ca87c30eba194c37e8437289e216c55d8ab9222e448455a544f8c9e1ea43ca9451086e2a5454e8a9b279e445c2dc8a97286b40742ee9311874a533a92dcbf123b7082c178519994be216c52c45a5805e006c2d2480b819202dc40551178a7e16ec2d4485b87621c9632787c3279e1d242dc911708951c6e07a82d48c031c6c477885923b516b6197815f0a1a180432e436b80461c6c1b5885b0b5a1c9460b8a310c9a145c19792451802529460a4725848e10dc392931126a228b2392c247086e4d443278859010e28b45c085171a720cbc0af81990ca603240e3872106d20ce488245ad90b6008c38d836b048e1c947b7824728a210dc2d6516f8416024413a4725954a305c5ed8c0904161c922d6c64f26a2) (q (ReplayFast.packedGroup 6 0x155c16c8bf5160247a457b4bf189de244c21990dd0bc52ad63279118948f193c3d486530f2a1b3c5239117156a2902523ca4717e2495455d480ba78a4bac40552c9855e177a92dc20b115946661059306a2a3039c2f04a2380ce05222c8d0690c1216445118f6f05760c92834c32706460adc12e495b88fe14ba2d4c5a906491d16172835f064116a6123930a87f7103420383fb20d114063a280230a2a140430b93c50b6616d4802864f0b5227cc522820b0f4622b416c8a068b531d1401185150a02185c9e285b50c9e45442d487a314c60b6410488ac8b53008c280874522a210dc10585a90c9e1e8c4ad88aca2a3123428a850d0c2e4f142d985b502962ae45f78091163a1e5e16c879702e91d1628080230c2e14549e285b3200a496c3a2861b22a246623a2c48d0a2a14340b28617278a23bc2d985b5200a291c2ce8744a4b71404011925b0c2e14549e285b30b6a1234286814b0c9e186c32986cf2892454452f925515f52ad65f592551569496e24685150a1a059430b93c511de16cc2da814b0c9e496c29e8437259216a4532862128d14b2654e859d02e516a632787a90a7a024410585a8a4b72fc49c08abaa3b7145424684ad12260e5c5bbc04d079123be1a688ee8a03008c28a8b770a01422697589e78b66279a6dfc09125912e6696987a30bda51325bbc5b313ce16cca59450196ee14f4011900523b6123428a85010c9e10dc5cc8a27142e27cc10587a30f521dec2d49341074e112425684c5234e36c60e989589733008c2468515200a2ff45bb853d23b6140421b925b16fa2a0c048820b27620e9c6d884b303be267408a81cd226a36fa5bbc023200a476c24685150a1a14043278ab9173229140a58bef13eb024497d49efa6224d023d8c61b259d1406011900523b62ddc32787a30ef61ec487f8515091a4c2428084c5095a0e9c2689341041627aa280c501264a422410589ef278627d2984c64f27da4c949699089148e18749e189ee96ef476c21b80230c9e123428a850d0296496c5bb87a3279e1dec2dc9309095a4e461d3820926814c2626290910ce6186496950918f461ec42629309133e42445c94b7796ee29f49c0c7c301224b6e3668174a4b7008c32787c30d9a123428a850d029650e253fc0c914fd49560488174a3b716d401191858a2a52ca8c1c7c30d9a50e28a8c53d28d144d628a848d2267013c890c04b096516962d985a4a1af16cc2ee50878c12163283fc20504e1382e3d18dd1a1fe34e610282ea988f16d496d4b9786824952551d11722a2113a516c5b50bb928a686093ba8e5f1da43974a23a2c216424b7c66328be14ba493c6fd210d21768b0858c8e8f2a3c55f91e915391d16523817313e9180630e92d2889f16ec311866288570b643d29132840f081c84d427394ca2acc095896e82e7082ca5e4023886e008c32a86570b6a16cca28827302e64f0c1d188550c0210ac4f48a2d145e27f4519820b0a7a113a300caa51812303c5848c15041618ac8c2442b8856460c605442b8c9e4f0c21593cf0b7219cc30c90d71546311c52d417384e6008c2d9885d0b6a196432b84370c021d1460b8bdb0c9a28c455280911812082c3d487c30dd21d1c3668275089a091c6ed814b02e614ac1098dd08e8b008c2da860104e61d142d98a2d0b6a27a4105864f0f4643fca4e89fc8b531ba43a3879504ee113451185a88e8b1d14327802304e616cc21b8927172e082c514820b15f2303616c864f251d2e5e32794510b6616d432c843715522a9c3cc9351279e4f4438082470b7240742c7860d043a296c19082d90c4e527a493c64f0f4643fc9788b048e8b09cc011864f0b6616d421b8927172e082c3a28a2981221ea49e786e90e8e28a23a2d451086e1d145ef4b978b6a16cc493864f15521e6452ac7af2721249ea288437181a2a843a2c61b21ad1c96076907e84e7008c2d985b50cae195421b872527860e8c42a82730e8a290c5128a4f172e29223a2d46717ee30c43a28ac084e7008c2da872510aa195c32a83a304e6249c2d9843728ce29149cb8a2690ab195c7058d3908ea2152493d3c30b6a10dca3389f3157a382c123947091df213c2da8659010e19e4a1684750b9e249c06543a38c5e508c69d867308824f4c1d1850d06361842139c16b0c9e008c39285b310ba16d432c8657086e1f0c3d186cd21fe23bc13991db29a5256e16c8afe91df4f0c98b9351279e091c2dc8ddb285a19cc0a5834d0c5e05c452a92f10396256a392c0230b6616d421b860111de44845288a4313e21c9451251218b6616d489094df0416518ca6c8bf8a24330cc32694d50f852e069c0849e91df008c2d985b50c022e0489a9121004616d4300885d0cb2195c139c0910c9e2ff43d48e2f0dd2052c6ed82471ede23bc1398275023a08c46c75135a242008c2d9913524b6082c32790daa4b7193c21b87a90f861e8c3ca875d21fe445ca339458a26b16cc92d5121a24251ac01185b50c9e1e8c87f92f114b1448601185b5226a193c2d987a321fe1f0c3ae946722422ae289ac43728aa44d4a35c64f0f521df410490e2a26b16d454b91351539515632785b30b6a2aeca438ab4a72f193c9cb52338a3a198a300c6570c02382a53fc0b708d20b542f14a7b82ca0d5428686070ced29563278a8314fe295453d92f10c4214fc16c9232a817) (ReplayFast.packedGroup 6 0x1e8c87f8a9908fe42444b592c713012a6654c92c715f92b661978af3176a2a2ca808519041617c432e949d10aa1bcc28d8761177e43dc4d54a79a6123ddc327919914f253f423f93c7098a376a53cc64f0f861e8c3a490ff0ef62b6423f83ad08964d0421b820b14f2496e28c815f26f94666a50864f2332057c7bb87a3065e1a9428c848d200a144428d852123b61104262802f272a41a40e982d724b6257a8ccca7523322b5aa7ec64f0f4643fca7e87990e3213a40e9939511ab146c46a942295b329dc9638ad8aa072beca448a94aa032bcc8cc8a8aa9430cbca6c94a0a9ff43fc5d154a1a78e13bc3525309892e1a96197815f0a2e4c2491193010a2241a4290852305ce1104a5086a4a9fb26d44b092c712ed53ee2f291f7085d53e695183e8a183193c86090e2a44700640159222a9ef0af49f154f58abe013c10854eba9d62ebc26989a290ab145c0af88550a1d53ce32787c2a9e318f484a8664a9df042409c496f8eda1f3c4b750b383a642cc32954ed83a64e52a75c4cf09d226faa74c4f30c95488e08d922292df189428e896ea613057c28b832f2611539e28d83392845539691180490335538e2b0855f227f013c89f83c6a9bf4c3428854d982be469a984c60f092a41a400c9308a9ab0b147b954d3816e1492950c7990f9e198a8d3c34d2541376e3cc876d02be145c19791a70a5e071c28d81991bb6216428754d18c9a193c61d4f778a2e3ddaa64c473088152ce2e684830bb94db6272936ca5bb187c96e54a98a3619daa4fc5b31da5522e3048674a9130b64705548783a60dbaa3ec51b23d151c61d3946f8b66159a97cc5b325f143be877863ca447065c911819aa8d7006401783c6a8d34b4c2f5936aa5874b3c37e92c305d5518e2cc85a11765517e310861d160d516627589c6a613046c9845455858a0d9aa26c4e716cd2ff605c8bfca7ef122c9b553ed842215829e8d2fb06414f3e9fb8f53138a134c60153bb8a3a4ff29d8cfd51a9a08dc80d53978c36188430e8b22a70311cc23a8b72a6bf13dc256530d88e61492984c32f0d4a0c8c0db8196a0cb0c8c192808525f5418e4b684d315614186041808506493d4e27584d109ce26927a7cf4f20c614b47a94f4f8a52149c7a74f519ea241842959064a5f70b941738030a5cf020c040819aa5430c9419180850c124a82972d4d123d14b8e1a683848d4b065c352819aa59f1edc97252c38be617b496952a1869a441419282b90ce9495619090f90c2147a61a68676a3070e5c220516b8c364e3289bc61505ca15143085117a2d6112a84dc4d109ce2f0a848c4e925854226986852e9eef0cbc47f4e0f83b20e1a706c5b32489370e30384a1221936fe2c6858919e311e48644bfd818a07148824bf98c424a825f8d0bd04212e8e102949c97331e6438c836e8faf131c3eb4a518a82158a4fac51d226d27c65cc85e70be64e323f6c61d25bd1ec684d87af0bee1fb23a3c5ed21051d16678863e8747008c28a848d0a1a052c80285010c2e1d141d1880b0e8e0cac92285b325c61ec432687c30d9a4d7c92a896b11df07340b847b197e22fe23a3c0230c2e14543a2880b0746401428087470a2a1234286814b0f6229444f88a150c9a1e6438c91ad03a6255a3d8c7b10c9a1f0c366943902e207344cd47b197462b0c619820b13ea50e23a2c0230a021d1428a848d0a1a059430b93c511de16d40a590050f622fdc61d8a4f158219349c047b18a2a123428681650c2e4f1447785b30b6a40143d892e297eb082c86d47b18a2a123428681650c2e4f1447785b30b6a052c21b87b1098a134425683a717ca2fc432687c30d9a1d240b8852d08951ec630b8515278a16cc2da87b1264a2fc65618c330122082c0ba89f58d921b3c87f86530be60bba3d8cbf90c9a512457e47458046401428085150c2e1d143a387b1101716d497547b18a2a1234286814b0f6230c45fb8a4f17422b04592820b1b7e0b6445686c88f634f0c4058a4313e21ec4524480b8a2a1234286814b10151ec6105853b0b26187484d47478b6642223a2c5010046401428a848d0a1a052c3d887451876293c5d0864d23051d161968515091a14340b28bfd200a1d1c2628913095a01341cb84410192430c12b87448e8f1d1c9928a508e8f1d1c9928ba28e8f052c3a347b1804614048028515091a14340a587b117ee30ec5278ba1158219344fa47b1804614042468515200a14340a587b109a228ec405c80b287205d45bd80911501202e36486cf21fe194c2f982ec8f63008c280848d0a2a4014286814b10160e5c9cd8441016e11a49d487b114a2285430d8bf08f631454246850d02961ec45bd8a811746024432690911c1a383c2958dc28f634c943d892e71b7e2b0a405c4ad1016193430d909117e32fc4528864d25a52fc631e87af0d8e1ec49698dbf0c9a2b0a3d8c7b117f12ad62d984692911291e9bb8922916713442738bbe90172e8c61d8a510e8f074497381708a933ddc11d8d068a03140401186170a2a0e8c0118515200a1404246850d2952514422080c908ea1d1c80e858f0a9245823a3c023091a1454286850128a24014a54844108d211d486b8bf10c2e202c2da8659086e123428a850d02964014523853d0c9e1d1c3278ab50f7a4d449e782d705b2424c12385bb064222cc58847478e8e082c3d1877b115a))))) (q (q (q (ReplayFast.packedGroup 6 0x32a409e8e24aa7b0b3c14a553b856e098a9afc51926bd54b6246935e91a70aec1144285850a234c2d9952d008e08442a2855eaa730afc2e9415582aa065c0da810e94e729cc5624805897e2012a9bcb6306762ca2a9ac33f06d154ce70d9454850b026c46985b3050a159aa98c3f11ad954be1839058aa5b234ca3750c38a2e12540ae90c32a3b532428850c38a2e50dc286844102ba430aa8ac1590a19386e70d8718850b0a14a9154c1a9825472a82c7f515ed18065e98bcf0c9e18045ea540d840a4b62698cd3119f650347b554eba30e5452a20c48d286d091610282448f97136ca2087cb17994b2ea75833f2a0a4b2aa95c205230d4b2e5c3833f168d0426084861094e730ec1248b6291a7012446992cb11a629cc98c5145951a166c55e4abfa72e4b4a539c04924390d6e1ad8ac48fdb1fb45399517158216ec55e4a738c9a451434486628fdb29cc5628abf0ca21fb2a89c0b5016e174a698d5131a6154862469520aa5311b424348d391a60a1404d85b32a45549e2e985e2aa47548c2f24fc79a6e12fc65c4d3f9a7e3f1c1218d1e9a7f08e411d8d3eaa4b0af41145523890e11bc2ef54f18c3653c2a90c5170a220564292847b08da178a334c525018a174a331c6630cd2188c5ad833f1739476630d91d8aa3f074ca8d551d966a0d145724f49a06e14b47a4551b88fe14da469c04911a5546619f911f23520c42a8bc64d0c364b7aa8acb5f0b762d6aa89c23d04623442469c3350b6618542b0854311a55446211950f85fa192aa86c90d098e247a4cac9931329542e6a89509a03e08dc7ec55078a32422c0188111095d541626d8b3caa070cfc1a08accaa03137456554eba89a2dc426d8b86a89b1374a26430d867e0c324c7c33b131d4fd69fa94ea9a633ef4a068d30a9fb0ba48f654d9809a046a596cb2d068a2b6aa60c341067e2b4a381c7030fa1528608081030c21520e9368fbd047634c2a1bc5170a1550160f1819297db2fb4a48534181360662936c23904863442851c34924d926568518b869327264c265899309ca2652987c4770865488e26e930e93272dfc26c8992a1472e44266899c86b70d6c54744ed89c213b44df508396d22b5c09589909f3f10cca6090b49f2f057c2884f7784ba0ae415685e2986b02d4059835e983b3dec7cf85a71f2d305e326864f182d2fe61a083668d071a0c846480f8762203a5bdc34d070e175c33a4b278c122bf617e8644953f005408d92e692770cbc1aa81570645203e1d78baa88970d4c2e78674840f146425740238046112c7bb82071862203c2688c1c901f3ddc2258023040e30c455b8b1b0f3708143fa474789a213ac4e4444f89ba526a103c2071eee008c32787990f5e529458790a31391081e327844f0f36081a011c02305ce0b94307844b153e2bf428c8747098a12bc2568113127622cc27583b7101e204497d493b927e24ec4ef803109d20edc5e8474780462a7c3a382d7271a187c3108b128e8f2a7c2258ac10e8e53445fa4747953e112c560820b15fa146401182e50c1e3ddc197815f260214448d385210e8e044c180821918d22fd257ed43700452b0e26884eb12c92a7e011864f0f370b5c88c47478a3236f2215c7470aa505ce2a394048047081c2158173065e057c191833900451a9626884dd153d008e28b815f0c36432c28d80228b23420c9a0442b889e081e0af832f0646185c246900515fa19bc5bd41738d4a113c10384dd02e62b0c5fc8b2682e71a9457e8489089e1374327853d0b2205cc2158a648b23167422742078d4a305c29e8aa9089e2c34310859d040d113e352844b1eee53443cd8c352446183c30682e50f321f3c58e862718620cbc0af85172602144428d844f0cc630b42dc94510b21488e3cd844b1eee1a94a688c350f321f3c197815f06460ce43338c1e8f37112c3cd9222a86f1a943078afca727074c8fa522388961a94a689223154d1a9619794d90d494df610292c2a6ef0384240536184164b0a984c5c72786177c93585dc885718842154bf984161fd23cdc79b164a2b0461382d90416131c24582eb17ee1bec1d893928f37112c5fc864f0a7a1e8c87f877b2612082c558879b14c54c262258bf921c6527457f4bf988964c249b0820b154a2a7c52d864f17f14d8696184d1180230345815309954e3054327922384164c1c58551dba6fe12728ccd48f21c5447627993c6a1ef0bf49d3479b85b218b43cd444b88960cbc0af851715fa183c246922320d142463bd876ea1130b9c8344ddb89be30263d191190eb2520a5fecf8317db4474a4e4bdb8a7a16aa56cc20915b12dee9b090688047008c2874afd8a2e057c19793010a222ff49864a298c9e28a256cd49d26ee23ea54cc0eb03392a0637a86b094f3088c2bc48ada22211eca11444b865e5364225485588fe4602414c20b251d112ea508f772612112c42a8bed16362f14604847f05b2401460e851b099e20a4297485588964c24a508f770c9e2154a81847f115a14640af848d1bb6144426291da915b50dc6ed4855950e5224577444ba61252847bb8613065e29e456c88ad212217c4540847f075a057c28b865d10aa146c352848d0a2210dc8ed844b098a4222540cbdb15fa2a6480286f317ca146c3b090f7137122b65c28b7b15022b8c802847f04160b645c7851b115a133c3b7852ea123) (ReplayFast.packedGroup 6 0x17445f8907128622fc6b792f30f5e1d5c30d87e9018602fc29280b100ba016c48988f90ffe54fc0ee8f47093605ac244882e9adf45e44a1c8bf0fd2030c05f8525024a250c88689189287018402e89078a3a389a45fc7e9024a247c40b84d3221a250c82a87af0eae222c489890c8fd3049400f80130fd2247c6bc8907022a22fc8868942917f247c06180bf0a4a187c7a39005117d241e26988168fd3007c00987e9023520fe4838fd68fd3030c05f85252aca45ac6b78051091a1454286805d0fd248fc41f956302f23bfc409813d1ec51fa66b7862509a2123428a850d00ba3bfc00f8013022a4c040bc8f63027a1fa28b5c051091a246491f882f22f20b6c8b5523f803e004c91f5565818602fc2928125003e004cab3923f091a147441782db22d65592ab3d1792acb4434a9b55359ece54d2ab1c4d310254216304860702be4c041979084a097416482585711fa94e3619d938c905f20bc98088a8aabb057c1978322a88b11f4623488f8f32193c4474fc39016008a092c1251f8645e626884eb0ffd3f0e30c863d0f5e1bd4a2292f10fc63f0c8bc544591021ffc16c9178a71b0b6c187517989d64e32422c4d120aa1ed435a87af0dea05148c581cd117e4c044224fc38be65292260c48b09813cd62ba9444920f01741798ef6824b557409288931232241c02e801f0026204c08d84f502563892427c0d703aa45e403441258c0e02fc058801f002601443178f351f86190408d913b024a07744279436aac30fcc838550d818223aa89dc8170a3a1ffa7e1c62f2a6618c402f801f002644ec47c8fc302361ffc26f8e7aa277017c02e851d2ac2543489d8934aabb557479a86070a2a213c285556180c2017c28e84bf097224d41118fee91d7238c28e88eaaabb017c02e89190606557476b88930256204aaaec3031026017402d955d1976557e11d8ef8aabb24640958892aaa7146487a5543877a0ed2a9bc9430a3a2462a99c8810a3a2262a98c65105b619fa966d2cd0c71000e25f80028f230b8419d82f68ef31de43c8892317b6080c123828caa5b16d416785dea6af1ebc3ab90e6a57b16cc927c3bd2769241e9ab84c7120d409e22b924e9f2f145c7cb403981a600e24f3c5b713cd2d863268b6090c31454430412380aa048a378c0550de124de19989368f67069495e400d880a00dc0344003827a493c1fc90c50f6600340019026907314bc41c911eaa4301348728116859b0d341c382cd234d545e2a390c8a9d718bc33982bf2845538687294d8a8c700fc03745d18c66174433a545b8b6651069848704a80b03cc8bf52e98b9a4ba29e6c5cd01954d16159934ca5fb0d441a780caa5c70cac97152cb83a214c28e3d1c70bb9026e04d945aa4ef020c0438510a28b41ec6b195311afd445e0418081015e02e4a02509b8c0e1824087507fa4f21e72801c0e301413dee2a183bb0abd2a3e2c1861094e70cfc4b849e78a8a08342b041ff83fe098a142c285125b0cd4aa248e9aa6e2e923e8d34504c602d406482b9090e178a3e5c5452a991c5e7d88d7f04663ff22bcc293052a0b24131435b8a3a4602142c28511ce0d6c28b954714e50d6eaab828484e30924138428580460a142bc835b2136400a2bcc285098a145c2bc8861279d15e632680232a8e0a1426285b30c2a41fc47487d10af21f2c401848d07760f0ca838545125a0cfc7bd856113ce1c5c85e94412126186428d911e8f974b2c54787cb168d42ce05991552a4541fe7a982848b570924a9593cd0b552a3e19f8787840a54ca142c28500462d84547878715892a3e0118b6126fa2a3c8ce47878f0e2d8a5b0c6510c9e2d82801cb6314ff0814331c65122c9123e1dd848f09650a1614295470a2e198c4738a7393ce1234a208511037e5484aa58524925b42cc4c646638cc60a1428b952c8cc7008c32682852a8e145c1d393250af21f442468663067e3dec38c87170e12424c4f394410a22146c0a5892c93cf460c23a8a7e925b0c3c2f6911e8cc72cf45a0847f125a10dc3cc8663288124b659e8b4108fe445a3e8cb3515061e1e10291648ccb091c92e46638a364bf2300c083010a0c9a2bcd14514e22a0c55e8ac1067e188c29f85bb0cca1f3c3e887d50dea1e1c390918729c215e2142c60129a2008caa386530dd60a145d28ac514e60b1483f42858c025344aa387a321fe1e643e79557004616cc4f38399050a159c10194370a3653ac33142858b660e644f395470c0253443cc87cf2aae008c28b8285227e15842a183c7009a50dc28d86630b72554c3cc876d24ee4a9c496819c9ef70cfca2a49e7aa8e279a6f0d0031bc23dea803d5130bc53e0604395429bdf07141914a8f8b422a3a300d5570c0237962d995529b9f373c8038def04d63e326e7cdcf04ce09b46f24dcf9b9e09a47c04885808201c23f6c0af01760b52300d5472a9616ccaab95590732008ca1b851b110a1fb42d086008fdb1fb43a2c2050e8922163269517110a518aaadc5250a1d55662d28440aa970324aa555578b66239c89f8ed2aaab010c0385553aa465546a8985dea2ab03148aa527781ea49daaa7d51324f955362d98560aa9702dc16a509d80764272a7ac1f104c107ce30681f329e942661249098a58300ac9605549809e157aaa3c3332a8b16cc30a9418aa870e5c01855419f3609046a6553f9ca6)) (q (ReplayFast.packedGroup 6 0x21469480871ad235cc2d3893f28f624ba9eac02f005a0ba29d5c5b524894e8628c939d866623fa215c59d08554d5e196934504ae4f429a2c03102ce4192959c0e722bd0b7e16f82eca50b03ac8fd5261869a21c234fc69f0ae5495606d800ca48f510c5d848f18b7223c2920c4eb138148fe10589d68ff30d043fc52119f9217728f8c4850bc947362e585dea37b08248de4a798c5629e28bcc5b321ae3fd42ef46dd8bd2509c2ef42458dba09128b5c1b903664b9289dc31f0a0a4952885c617066a4a92884c34d070542e600c9246a0eb0aec9f1442b841210aa826c5b70ac140ce07581dc9f9311ec9a24def837e37ba6a0cfc91a8234227e4cfc9046e08cc7c74fc99ef208f47e44cc180a6330216ec2dd05d9330602a80591981407e32b86590331008601780270042006419793d0a007185c28a865c9feb2dcc93591109fd7195c32d829090e71464439403d807a400a7b3c20914d93d8e02684ac9eb7439c24591089ea303fc081850c9e9f14642594f47810a0ae4a024f35a06615c47e54b33973e2ccc1a28ae09e5f09ac22388169dff0ae413147918c56088c3c84ef788d60f9a77acef11f3a407c1188fd89de33bc411f82351f793bc67c382391ed53b1e97e86769d730eb42a84eaf9ece4eaa753cea71fd615b47fa4ea78ae215bc83a4e2d9c5a366a736ce291b1d38f600d806e9c73368471e816d1ca538b6726816d1c7138a6716816d1c81389e104820514bd38860208bf0914f24ac1058868906f20dc42f826b114d36ce9ce80ca9af308dc6ef4287850e084a467c8cf028604f477a4d3d9a7a050c09e8ef09a7b34f465c405d9af2050c02e4d3d827e34f26bccd05027e32ca6b7c0fb0261332e199819884b74d8c12d4cb19d5e0fe47534c51834604f44274a9d827a38a254bc2a7054639b254ac1a51d710f8620b83e095230e4c22e83d6950b00cc0344a77a5a6188430f8aec94d311a48c14a13812225b248cc01712310c3e170830e92c3070c09d4943809e00c41dd887a926b01f403d8db2923f156c43d427384e6024458089bd02562fa248cc02d07912436017802d29f9241e7e782f3206523ae07792b291c7010410b821111ab16dc2af48cb92aa074c50948bf9e9e3d420fbc1f7056a4582454c8f5008202d485a489d845a031409d4899807e046a449cc0709ba30b2447c471073a0fa2444c397299121de2da92108f63490c1c345e9857a08b2215c7b10bd210aa3d8c7b10c75214e2e38586902f2a4c43b8a9b10a6215c2cc859d0b422a5c54a8a8511ce16cc1d383bd28822a4440b8a9c88ab1154240487b809e086243bca9314b221ec5488877153a18bc57e896128224ff4a3e8a6890ef21ec43b8a909103474ca4e487b90f613bc90a8643152e181c302859721d62a5243dca8510f6166c90a8a9690f72a1443d8a9714b222042d9859f152922064b0812b05b2184c429885728822a7447c8881068a29dc53493c5094a167c4738a9491030d0447c487b8b362a1243bc51d27fa25821d2c60b0a1a14441d294c890671d7c3ab87210eda0dbc419853690e7422c256486d86560c941c381b32809211619891cc907f4f1c2628799272a1c6446a482f8b6a4f1240bc4cb26ae4bca409c063290654223ffc5750ade413a3fcc62722161e7a3f8c25500451fa61c9845d00b201fc0d386a90e7e10ea3f1c1fb045519fe1f4802f045515ee077805b038a47c22b9c45d07260f5225ec41724c1049620484472509030e0d79240818310a40779528817f15ec25e82fa80a31454a04401380261ffc0288919016313ac4f840518026030447187ff01860494028851b0cee1fa445f93a71996505c28d81d3119647a444088a905b2194488c40618a2e491202ec13d1da1004e0618013278e017426895628027004c0618061016204ac09280510a3619dc19c862d05b20be47718700816303043f884ef1bda1fe2030c4c500bb004c316805d29ae204a02fc33929510176009812b00be017402d83031976557c76b40138026146c2b940138182030c092801f004215cc3f1801300c219cc8f4887705d221b405884ef282221ea058c4f50c2e145424693d50a1501863f188730ae602c405f81e30cfe018402d8817097e42e467548178ae602c405f81e30cfe017402d8cb104763b1a33fc06100be017475f84bf1e5d004e33f8125002647a4436401389a602fc058805d00b6007c00981e32a7e045408d881703a6401444e481780c2017440b467f89a61fa433f48179d8a12fc7ad467f8cfe224a3f4c125221919fe30f8f468ae71f8c028889309a6415444787ae81871fa42b9882f102e030a25ec4bd0cfd205e8da85728187131482a87ad212618dc06180bf0a4a222441f84f5102e04ac24688449113131406180bf0a4a2264030805f0a3a47648268fd70b723cd42c78888907f017c28e883f0ccd22fe00f801309de046a2b9c573105f247c3269449110115ce45f882f0fd20494030805f00ba241c31682d9025603044a180510a3a23ac277890d0916222c6288e211c321d5433f85390ae6163449a4943905e241c09580c3017e149402e953706063bda483c8932a66014245fc7e9003e004c08d88bf2a6e13bca8648bf905e030c05f852500a20c0c45f48f98c4a442c33348bf80ba4e84449482f902644ec02847e98fd2030c05f852500c2) (q (ReplayFast.packedGroup 6 0x210c09888df03a2386c1b74131927e194498f909910d102362b88d728017002c04680bd017602e400e80af1b66500c22f86310c661cf444b88bd29a20b8488c408d811a002c09880bb015e0054042802701060b542d98cfd10e20dcc19382110c1a1582098c08d0b8a0214041813110e248241a690d106ea20dc3048645126504c600585b70b8a02f405d80d315fa18bc09885d3106e35a2069c081010a225c49982ff0c56088c06982d924120cb419c829305ee080c44043cb8dea5272069c0bb01720d5c0138229112e237c45e893306763cd2046c5c5001602343b3877507960d340694775810202142db877481a70054013821101a643dc43443cb8fb2023400580bd017602e4040808501060d7c8789539106e0cac3048d6912660f2c3228377253208e441d8c8919a605b467147d9811a002c05d802722c2117e05d80b9010a020ca0187650c6643c2069c081010a02b664380ad1906099c64440ad84d209ac67c408d8016021c0408077010a020c67e85c5011a1f6444b893f11be117c4139379117a223419d8cd51a4e322c6aa8d33197a092c12680d308ba0e4c0d380fb0fd202b433e86bf011e053a413c0bb010a020c192873d0cb2209a22fc00b127e193c46f8897017602140138083126608a422f88bd06520c9430686590ac22036101930688bf223419d85711a25023600585c519fa02ec013808d101a08a446b8821114222342b8845f1a252086042808306520c94307865b24ed023600585c50176009c04688ed0c5e20842a0885c9043508c28d9379278e131488880bb002a009c04182290b66179423e88911172208490490d527d922e648e88b90a5e1dc4a79491da412008a448c89108fa131494348918c9e30f461f8c4305e62242476c00b017a02ec40685d310f316cc2ef4837817602f42e98027045221e4a20480d817620da046c00b0b8a02ec184880d111a023441bc5b3106d02360468879125d223604280831a52354c66b48798ae20f2a41bc5410c621634413c8f51da520369d38cfd05f91fde2da8775865a0a423b3c0bb017221c41ab47658c12507a39ec58f010a020c19490d5210d1cee00a8025022a02e409b8081010621e447688270fee04ac709472f8102020c0c980871cca3a742a788371b391b7e040933d010202147338e831b3e3cbc74f400b8016171605780152169117e04280831a1a0c2c667443f8eea33d2005c00b282e02e40128015004e10fc1e58571111a203409b821708be04ac11a8cb2879702ec05e85d30176009c11480871a3202141e5443f8176009c1148087010a10fc2e28d1907970f2c691856d125d171632f80b9010e00940428571124a223422f81370b3e20340958cb719863334150845d0726169c2e2872f2645117e2b88914887f10fc2b88925122a15c444680b9010e020401281370b3e20340958c7f198611741c983d70e561d4411c8cb90bb2331406a8445090110fe01280b90176009c114843f026e32d221fc0bb004e08a40438d1908ba02046428083199e0214686865f00b201dc07d81a7087e347c3388d1305460c2c0a986bf015a034c06a8d0f0bb2346a21fc083199e069c0438d19072611740148015097e147c3b2872b07aa0fac1f883c91a2904c605d8027045202e401281310c5e24cc09b891d0ae215b465a8d23097e19ac68f41318c1202ec01382290172021404190f106520234448892f128222e42b883451a2502369bc80bb004e08a405e80850ba6023409883cb0ae2223449c834511690f2e68685a71a4504c669385a71ab5023605d80270452021c6aa8cc31a323a9c179888c801702ec05c8085010633dc005808d0c1243c2046c00b19ee02ec05c80850106023430690f0811b02ec013885c8117190c1e6400b99ee15a4a0b8059010e020403b8029002a0214041892b26f204c40918ebb011a32bc63f8cb71992330c151846307260f2c662800b0f9210ec6668447281232fc21183c880170a8c185873d0e761cfc37086bf0d5244c40a8808b0016093a1e5c05901aa459a0f5c72b07ad02369bc81310ad202040128085010602346478cdd1a5a0c2c15183cb0e521b7c35d81eb2662341c0b591cf19550f2e0438d7507261174014801507ae0fac1f883c91ac902362b4808700520054042808308c612fc0468cd91a560c2c151843f07b60f641c783eb1abe200c1e5443f8106021c66c80851a56020464687290dbe1aec0f593311a0205ac3dd8ca4811b15a4040808308be1ca435d843f011a320418580fb226110fe22f872d0ece431425f8463035a02140418cd101f64f848f783450a3d02362b4845f0e56118c0d6805900ee020c151808d0d46034c06a8cd319b64e7c1b641318ad2021c0408077010a020c6458d5519aa349c0918cbd011a3562091c0bd01721492046c1a701f60e4c22e84bf218e117c21f87290e5a1aec39b90c52262053c21d813104960934046808f024524ae49582ff19fb51d4438492b99ee251c4958015004e225ca3e88df28ea22f410b8345041233f2a3ec3411a8951d604280832885482604280832411510e1958324a3df02140418cd1196e34b4692c45f23de44c267bc5c70176009ca3a4c87990e33dc1368d249aa70c2c6a954178176009c8b08d17002a505aa20cd730ade345aa0bc235042e33faa04c0bd01764f1c90a85d29ad3) (ReplayFast.packedGroup 6 0x32ae11d8da48b8332ac6c78cd118fa36942e08da51956334e11c8d8e99a33694655823b1b1d333e9b1826281b3037406c8ccd9b161c9463e4cab816603148b0801903de42d463e8cab1b19332625f83d8998b23d46c64cc38906477a65fd0b518f932f62958da29913367c6448d8a996f465c6c6472596ae369485b8d8d047e1c946c94caf883e38f48554b579b1e369416385c196ae364a099c569056a36441578d93057a369c02a829726ba1da42e180c9018a197c33085251b45002615a8d9100fa0abc6c982bd1b4e015414b80e108b61aa435087150d7617042e185a70cc236746d185071b124c9c1858152800f001c0048132995709046d24109826e041c0844c9586ea3dfa647c0eb1b1603bc6cf8c8d884232262968da0990f002c6d24c8180b603b40654c7f834a0a743b942a380fa0a8c3514c7785360a846c991eb1b2131ce237922898cf47b48d74c5787da366402183eb00e1310e1eb8c418ae2369261fcd8d047e364a61ec0ed1b2608fc6d24735a19202dc037457b88c615ec6d146ef87023652128c2a504a115ee22e84571b3a367c043857a8ddb363c163c2391b490a7e1fb8243047e31f46c690b71b160a7c991838d072636742958c3c853f1bb439a823f1b1a090c63e90b71b1608e46c791491b2e0694070829f058e099422b80590e561a8c03e86ee8e6b090c11c823f18fa363c6c690b72292362c1b28d968ddf3dbc6c846ed8ada0fdc14f84570dde1bb4395873526460f642e1838d072614746ce8c3da992368a5c9c46527a6369a5aecda516af08d48fb8d8c969f51549628d38966714b42938f269663090c11e8fb096472ccc5ae833b16452b7e58f8b9b06762d5a568cad115be0d145984ad186820cfc5674a9f96660d0419f8ad0931f22044c7899e910322044c24a739e9633940a08ec091d35304474497392e60cfc1a0950092e71374596491d8282050c70a48a1865a2282485c90b04d6099c6d6490b9b5209a476648d78a2e545245cc91d11ae185c16788b911320b3c4854947871e4c8a4a0c01b07c524e600c915e924b31cc309861709e9247648e89249267033c8d8411d808a047221ec44308aa169c3a78737087924be02783cc9257013408e445588861152492c8d7059e184ca4a8617266a242a48ec2cf0c260c1c1208c769217184c1838c5691af235c30a94250c260b3c1838c770482319a46bc01705a20b3c46b490588f20fa247ec59d184923b62658bba91af42d445c48bda34a120245cc613060e310245ac8b11f3a3f641198d50916322c411d823519f522c67b582411a21228686881bd0641224644888a1191208e464248a18476090c6ea48919be235e4648488da906542a440ca7312e521fe475824a90c7217442fcf1f0476337a42ec241046a338200ec01d019520ee0dc81e28263504c0988cad046e39fa21fc10b02d104c609882391935092e6a0883b049610fa42dc0ef28c5214e5868b4906762e22421cb4f162e0cec5c9483b9a8208fc12082351a1d20de23691cb0a4920b61998118904f0fe41f68d669027100c83b480781da01ca3f4d4db22311f0600a80270f8112f62a085c7278618cc25e85868fbf105c2af47d98c16181c429424d812205da005c803049a002c0408025002a020c08d81930fb21f7c9b6882c8fb31fa400588070fb2241432787990f8644643d187af0eba0b6487f885b10fd201e041824d01020054012811b1c72002c31b84f48fd31fa400589050b66193c3e191190f461d742fc82d921fe0bc41018567074e127443f47e993e2002a3ecc80709ca23f2126c0b9015e078c0ee824d017202bc0f1931f004e005410887d91e22002c3f482050b3a459445847e99e22527c0058599040a459445a47d9801616742cc885f293e218a3e0c211293d1b7e7578f82801702e405780250016200c36f87c10fb2077428b8333153d1f6640a88031216137c04080830fb2064c72981cd10851f664018025002a046a3e0c8151006242c26f80b9015e009400a88df03c6074c08d8e528dbf200c27a44bd91ce16cc25e85dc803b02f405c80870106556a005c00b017a00a400e83e8826308ec1218e6e803b02f4014800b2192002c05e801d010200a40128015010a009c0418775274a117c3e092170fce0c9c832841d1e3a046c306837706ea064c39d81310422158c36f47758c622bf2397c26b04d2396a36fc6df0e5d1cf619586008dcf1824306858688bf0cac43840d387fe3252005c00b08be034a2e2ce431c55117e9cc82fd10e2007405c80bd015e02ec6d98015010a009c0419475069a43c4304864506ea04c4108824b8476090c1208f688263020400a8085004e0a2c3ba821681a704c4069824b117a093698f80228497034c98f800b127e090412185c481a724fc005823b00a602f405d80b9003a02bc043808100ee021404188df1b66225c06988bd26f20d5c19d8fb91e1e37647ef8ed91fba093412580cf0066069c07d845d2745034e005845f003a02e405e80af017636cc042808321a20bfc3b288132792034a22fc01d017202f405780bb1b660b5417f88128263002c11d8241026222f437380bd017602e400e80af002a009c6d982ff10263dac9e482d5042e034c22f92088dcf51d41a688970672251c16c862723ad04c60058241048604c22e2c86904e309c489486e68263)))) (q (q (ReplayFast.packedGroup 6 0x365c179812f018500361638d930156361c0d780011b3612fc0048d89002203e42e082b3062a00348bb80a705e6362c6cb837901e20d5c0ad81da801b00246c4802b00fa00346c840a7858e364c15983150156361c0d780011b3612fc00880f90d5645dc09e8d9505e631f46438d96801b059c13140098002366c0558d8700aa004403d81a70012363c0538d9301be03642b4800d1b4612fc23186a90e6233241ed83eb071e366411b955518f9003605380df001202ac0a5909b0002366c006845d1b3a2e4c2c6400d868e369c0068d970ce2029c6c981ed0b8203640558d87034e01ec02a801101f21a8435d83610612054a006c0a71b2600246c780ab1b0e0bcc00640a7868e369c0048d8f0156361c0d3807b0002366c00880f9003e00942e082b3062a029c0658c8101e203d463e8d8b1b3e04f422b8d95100a1bc46d182f3192a365a053c3471b4e02ac6c381a700f600046cd80550022114c23a847b08de1aa46ce8da31b3e1cc405340df868e369c0558d87034e01ec0008d9b00aa00446c980d905361aa439880df08ea11ec2378d9d1b46367c053c393097e029c1ea40df8002366c0558d870b820d1c6d38d9303da037c0048d8f05e6365c2bd8da3097e009400f80cb01b2069c008807b00aa0a6c354876b2a26197c28f457b804a007c9f280ca853702ac6c380091b1e037c1798d971b2607b41a38da70002366c00f80250b82114c23180cb27ca368a06fcd9303da00246c780011b3600346cb80df0af6161a06fcd93001a365c06c83471b4e02ac6c381a700f600046cd801101f2007c0129177097e368c9f28ea4801b07b406c80091b1e00ac2e1800d01be0a6c6c845c38002366c00f80250b82114c22b80cb1b3e03bc2c3c23718f907b61a38da70012363c0558d87034e03e415f82b91b2e364418581ed02a50d1e0048d8f0b0a0d1c0008d9b0012363c0558d87034e03e415682b11b22365c18582f30f8e1b5435d8152868f00046cd80091b1e15d40558d8701f2007c01285c1068e033406d80d9029a032c6cf8d9305e611b42348d971b2a368c6ce8375247634921a3c0091b1e0d1c2c2c2c71b250d1e0558d870012363c1a38d9505e6365c0008d9b08ca069c008807b00aa46343b485750b823b7a1a3c0011b3611940558d87034e004403d80550d521cc48c686db0012363c2ba80f90de20894163800f03d2364c1eb8d8d07d6019c8588c7c829b00046cd80ab1b0e03e400f80250b82033406d80cb1b3e11b42348da3218e3672004c009005608aa06fc0ab1b0e01ec0d380f9002201548c687130d421aec3d98347029a362c1b190d2801b02ac6c3807b034e03e40088055231a1c4c35086bb24de0c2c90d816b0f660d8c0ef8d8a801302ac000814b00120af40544009a1361b9c2c3860b021d00060048d8f0002037a004c00118fa00ac1138584800300342b480010156361c01587251b16068c3568d9705e6363c2e19161083e00246cf46ad8b86003400f80250b820f7c6478da501960ac415d8cd31b25170e01680170e6911c60558d87003e00942e08470801b00b400683e888e349ac07a8d9723be0bcc6c7400d8156361c00880f9005a00ac064845308ee11c423582291b4636746cf8d8f035e01fc06d800d0d560f946c386ad01bd00362358d9f01b602ac6c3805508a611dc6d181af002211c46ce807f0ee61a2c000802d025612e41f28da1083210846cc800d18f900060558d8700aa004407c802d0002114c23b847108d6368c6ce8d9f035e01fc06d86a922ee1d4c25c8da10b860f941f5841908aa36622e1c00108ee368c0558d8708a606bc2358d9f01b603e400884711b3a01fc8bb8055231a1da423c8da70ad214742e14001805a43243578c7d0d82363c0008585849e364a000c02b0b82000415785848d83037c357c725083e108464446ad8e4a10846558d8a800302ac6c38055002203e4016800105660abc15882ad1b4e363c6cb8d91035a01f436086a301b6367c864841d1b4a15bc9ee86db083e1abc63e9339257104be35693dc800302ac6c3801101f2007c01285c101961ee464080cd01e2367c63e8d8b027a068c09786f1218a00043488cd48b0b335c2c28da68dc30abc05446c18dae48e49ee424f848636920f6c6c10e261b840f682f3049e0b1490d4c57846e32fa621cda5151f170411c823b1b26320463e4315803e00942e080cd01b6032c2378d9e85370c2413140ab8b8204ea008c011052e02a60159160814f0fe462b8c7c806b15fc5474011852e007c012802b0b82363c14d82a11b26364400891e504b900466c782a11b220a5c01582630552369c23a8d9d08f2366c1c9847b1b46007c63b8d9f0542364414d8d93054e365c05580a9014e03e40168017004a0c2497d831d062a362489886bd0e5641046c681e9002200d463e8c57188531de1548da70b8211bc63b4cd986be197c2e14cd788b611942308d9f1b36367404387b899ab01a42088da48ddf116c15586a283d736646cd838f08ae016404383eb01b617042398cd51b4e1bbc6c58cd700b603b464091df23ce0ac46c78d911b2e15d40d281eb0545335e23e842e8ddf170407886ef03c53356239847d0b820acc640842e990f0afc02d85c101da0dd464393cd06bd3346159917e999b03bc0394cab827e368206fccab18f9036e06d80df1999) (ReplayFast.packedGroup 6 0xb8447c46df83a21b7a56ec1d309be14c2547c53b14f1037e23780de950317641c34a738b36088c7f948f191e2178a4d2c48d226a48d2151c3310545268e469822f064109de048909704ed13b614a828b065a3bfa26ac9a309aa13b24d1c9a309b213945d749a39346132c4d2490ba422179236bc6d7121636aa4c7cf492071261e9ea92a29283088c491c12b05f51616095858491c707dc467c22d05760c82440d3111245217e1ac903890bb3cb476b813d1a211b863708676900b449417b47c98c42467a3e3c34d0dc247a23dcc2090ed11ece19591088f4b194417087a48ed7115c24047698f52194c3be86fd277a154a39ac4c703751cc619f86668e4b43f406147158426085c2da91c28e2719c40e2847b0a491bc6338847b2a711bb629d86290bf51b861c283831f9219d236dc169037e142a36bc08912163b2c1368ee68dab02241348de08d874a8c86446c1857649ca35dc0e501451abe91786768d5b012c023819a8d5702bc05c81e08d4347f4a9c83208b870cc40d745c19b8a111c7ab4587808a487a2c2c14515024bc22bdd2a307c915462ce8bc88a93540c56e451f807603440b69333029d11c62da93b6887b0714382443b887610f442f85490a56340a21ec85d048208d468f852b1a3510ee21d8f291f6614ac7d6443b887610f41198f370a56400221eccf30a56360a21dd4071ff10f6e1a688ac87af16d416785e4873b0ec42a843938b6a17921c6c02d00360452163c4eb058d0d1e26e9240862b021c239934a815302a46f88dd304ce37a2184c65907050b1e26984df18050ad615a89c5098e273a15fce951c3a050464f42b589ba4eca151c2cf07050a7e6be8d810cc2355a14dc8cf14e50946137921305d5093e1de84b10c160ed2112c6050c0e43aa0f6c5b92a5907ae37a92f9230d07a628c84af08463d3a0edc0a1032506ee24583b1093106be2da900282a737bc986414da15247dc2f24133838a1492097c32f0c2e4a9206fc2bf269d036e08c8eb281b322044c78341068a261a061c333070d02ae01f9292800b116406a8445029e1b0c35f873f0d3210ec0028094815302a4804826b1f1d02a613682691f09029e90e801b299d016e0248f808007035c001400d87fe3a8a000c00d0002093c63e400d9b2600346d240118b4e0942007c1f7232e0a4a006c00118fa08ec1208cb71b1d00260fd82288003170402d8da5001600046d38009002200346c982b30b92032a006c0110002369c6d2800b00b617040068d9f08de003a006c0110002369c6d2800b00b6170437682bd001a032a008cda5016a03b46c980111b1e08fc66240119b4a02dc05a800b151d00266d2800b0022363c00480b5016e2a3a004cda5002200046d3800b0e4a362c02d85c10dda364c00382b31b3e0024065401f808642d2008c0010bd2369a007c0cb057a334a000cda50016016c000800f0ad215bc2b68d8f1b3608bc6c880111b3e036c22d80a71b1a01040f7935b006202d41c68395073a007c6cc8d9d07d610f2053cc3d1b4a003c2b4856d1b3600446cf856f1b1e1c946c58c8d003f01bc0dd8940802303bc657400f96ae003c6d29427284230fa007c0111b3611946d2800f1b3e42a46cc83f1071e0f5c39580590b721c946c580010b82163c00f81371b0e465c0fb91490346364c6c88d9701b20a8a00fc5b90022163c6d2800f1b3e007c077800b0b82330c61f401f801e33346cf400f8022366c6d2829f1b26201c0538da10022366c6d2829f1b260fdc06d87251b16109c6cc800f0a561cac6d1875103d6007a053c7250a5a362a00fc4551b39004600887251b1611dc6d1846b0a56367a008cda50016016c00080111b2608e411f8d8f1b1a01040f78031072a0e8447140119b4a002c2e080ed23be2d746c7400f88ae0fb4916400d8e4a362c004c47b1979001e07a8cd0800300046cd80091b12001c231845d014e368a003c0a91b1e001c6d180011b36003c06d80d9001a367c6c980c908e20acc1568da71b2215d49ee8ce701bd003e0558d870152363c0038da30012362400f8025001e068c0d68d8b1b2e1c9463e8011046e364c9a6837927cd004605a80c9241a0d3c0ae93a8801f02a46c7800f1b2e004415885848023030c0558d870152363c6ca800f1b2e00046cd80071b46015400885c10d521c5462082c71b2632541ba8cd91b4d003e0558d870152363c0038da305e604bc0078da708f602a46c780251885003e09780a91b1e001c6d180091b1200046cd80ab1b0e0154008801f0aea030c351872b0dae0b1c1128d93001e07a490283d71b1a367c1fc91f718f904be0978d93016a02a46c7801718ad04be0548d8f0002366c0558d8700aa004415982ad1b4e36442ba807d229e4f72054c0071b4602a415a8d91057a369c03e8011055e364c06c80ab1b0e015415d8d97035a1aa439f80df801236240008d9b0a0e1f246ce40c3800e368c0048d8900fe029e2838d9c801b007c01285c1019a036c065846d1b3d001e01580071b1e458c6cb80071b1e1b846c980d90156361c0d7802b045604cc8b040078156361c00382f30186365a003c2c71b2600046cd800d1b4e15d405380ab1b0e06bc25f801101f20534003917681870b1c6c980011b3600346d38575014e146c2e08d9506ea0d7c5b98304814f00046cd80ab1b0e03e415682b11b22)) (q (ReplayFast.packedGroup 6 0x123c1d894a5174d2f06086850e977f2eac39a8bc0976b082429d82d928164062545c2631dfe0adc33a494186620e2a172c64d0c9e0b945e948b3814a4e6c02284b285cb0b943278bb50be628845df480f865e5062247cbb7101e2f1a172c2e51c2a193c459894117a218bc24749419166193c4d582e5122613142f985e7259e1a1c5e2863315e62efc4a08bca91670b9448984c511662a2a5e2c48f1c292a2e3278bc517a214541728913098a185c70a880b26c22a2a247c013091a145425988030c2e123c1e1913725f600c4308816707490b966ad82e5098a22ce31788b30c9e17cc5b78d5313553176173811485cb004c28a848d0c2e3854256804d18ca0cbc0af900524b633541cb82e518b9319645981df0c9e26ac5df8cab09a631926adc0131ab61454401848d0c2e385427b84ad009a0e5c97d8e2b065e057c8028c5d19a938ae27b8a471166193c0ef8cab18c9356e28a848d1c2a3e5c288816709ee32f262ec01320ca0c9c3379362873b0e74a4781ba948f356c5234c5b869a1c12459ce15069a1c1462e8e151912193c45986130c5e1f8c4b08bbf17962bcc4d582230256316a61fc0eb049522ce3278bd10026317429185210a3638541a69475065643f41c381c70c9e2efc4598c3e98bb38549728105069a508c3278bbf17a222cc57984f7135604ac62e4d539aa60bb270dc4f712253856328864f1675384e2f385f12599383e7d78d7d04663fea5bdc32b16f64f126a7cce51a9e14ac6a54df1a18a409a6f4ce6f193a08cc72d4dd58a2a4bd26e2c2331da9218e4318f2919e608cc79b4db989a63b126dbc335051936ce32790a49b63134461f4dab895253626d4c23d1a390c7e0ec934084b7184418f825a8f8f0cac1a690610f8d369e2908050999f4bf43704bcd999e30b42cf8bcc999f166c2cb8bc6812f025c6bd956120f1163630686090c1e1634a7b86e6904f0adc6674097812e209c6b84da5a8e60bb42f985f928ed2fb62dc8bec9b4744346d0c6050ac5367e302860709de43aa6ced1d305f5366e2a281ef0ac1000e82d904f08c6413c7a690571df2000c6a84d99838a4f041ac4d978106512a6cac0af00dd364e1338dca9b2319cc1b0481387e2204a6c7d07320fa0fb4840446580f201fc6dc43d988ca0f626c6c32d064117062e08f5e99f3187c67c42c7a11612ca15ac2c70569362ea1982909b1318446c3c495092600c2495d40f125615926c1c047042d3606326865116c5328665081a1034e3afa650cca11d6d2a560a08f32835306a40d381a3035a3c220d4ca95034206a47614a95952a3ad26bcc1671aeb12540874beb810a36da5ecc1bd063610fa5d4cba917b20ebc5f545558a7608242aa4d73869a35be19583209ad3423484a94909acb0e8c66d45e1a0ba1ffc7ec44e588f61782266cd65099a260c265897a899b13342728b149acb25e458184d916151cbe39780009abf19d47e48676853301f414c86a29ab73d4c26989ac9aab51cc1764d2d8b6e34b44f393ac948f3d4c4e784e91781282e304860d0b11281e2cb8a468fb71964a4f82830bc907ae19a832d141628f40f5941114651cce2ca853b1d7115562cb855483d70cd41968a0b0ca207ac52284158ca61bf43ed41eb866a289c1988a17065a282c32d8d5b0e421bf438881eb074a052c9c68a0683d70cd40f58a4b1aaa0cc450b832d141628f4aa18a1f0b36133c1e8847f230e0dbca8d823d0ede1ccc20a4d5b866a0cb450586510ca5355619883351b62285a0f5c335065a282c51e8659249e287c2678a2703d61db44ad851b0a3a4f0c5294805900a0da26a9c6f500bd35069c693710f21288e2748a228a6318742cc863a80bf1db438c81d3224e017c29844ed99b213b2649c13f192534b6696855e9a6716742d08b6a9a5b4bbc10785669a57194419d91f49a53395464b82431c89349e21f910302d134960e893949a3f074c0e68a10970b2e0c2dd8b84941b25340e98a0c9a334dfc1774adf85fe2232568cad115bd344ea338bc69a1f052c9824ccf8c12180c3078cce9a0f041c09a4d038db61442680c3450ccd33ee1a2879e99f3188430d8b1699ef418488240df81e6037a639c1c518e533d63129232904f0fdc4134ce78666383a671c59d2379337622d937699af00ac66b409b8666026a461c8c30e09331611b93549013117440445ff883a33122bdc5ff0af5247e0fa891e950b033c5424877859e21da669c5b519a5336e28a92ec90b710a442d493580f224d266cc0e91df51f460f887d099af005c86148c391864c2266ac5192969334e198953c99a30cac8d34a7b8a4629ea664c5b3290116b628b85ac873f0e541cf84b2998b11ac8b64cc38656419220bc41724a532fe025912a997b045408c804d10c1251e0d38d6e8d4f0fc44a341b1836219843534cb7890616cc2e483df29010bd617a90488af71814306857a82e7044c0888172995f0aec11646c1a7861b043824cab995607340e98a14995752b44cd4c958e2a0a5238fc1d10e3d20e628e8838991f145c7e14c8d8b6a442a644c60f0c0e47a42828f20859b0cac1664c8784524d942a2856098fb177c2ee919718ef0f842c74c5785a6310e2d991f0988304ac47c4c3fa1da415261ec521252d300e2da82cf0e2a54f25c9c63128f6500c9008ed296bb10d491e843296af06e490548f9868a) (q (ReplayFast.packedGroup 6 0x5c1e18f811ef61854005855f0c16181456c44ed93ce13b42b34ff982223d3a7facfb31f3d3f7e61985e49fbb08a4a9292c89f9324142174fc3816a457a7dcc63d0d0b1ebc37a94930d092d263288b488d0b1a1424c4b4389a22d0a7d9c9050bb93ec60e888ca9f5f53241d14f97a46e0a427c2c47d26313e0600585670ac23da61e18eca83e718340f94f63910a55542b34e9582323a520f9c1f30ac13d7e094800b01bf54b41eb80df05453d4628e92ca9e9b02dc06381e09e9743eca504f49a73600f421a4f2588da17725cccd870a2523c6326879922462e643e7847d058623c25cac59d0b322e549488b509a3f347c78fc59d09d63c9268fc63d0f6a1dc42ce8f251a3e14da47ec8fd0a3a3c7a47ec51d11f9224e2ce863721de16644494f478b322e5210ac02f003608527a2c64d1e5d3cce23785d9090a365c1c34efd8b3a3bf23fec6510ff93cbe2ce94a51e3d3c962cc89d28dcb16742cc86e49e3f166460d4f0f80a211cc7714efd8b3230ba47ec6370b2623f2665c1d70666145c0ac8cca868f16641a34ee9895e108c2594ccba502332a771c48d0a2a3b3e68180ff0a2136f616985e49b73002c68991cd0195369e05994d29b0735141208f9298070cc46014d1989d613442ce89c899c7185c246861083d3002c715839282e7182c0b981e8979b2f3423e8c2121dd30fe9e48cd49867120c24280ca984313742ce949a980f19642ef4bcd8c362f325cdc59d17352f3630f859d18412f1e6ad85dc976314940df8510974f163c2c484772a2d2da61468d83052115462d08550966f3d8c2574b318c6e16842ce924695b332fc2594a778b920f7c2c74a55838a032a4d3d187258a46aa4d2c2e524062daa476c64d0c9e30ca3fec64f16a51e3e2458d1909351dee28e84d123b11b96a338c0689b335fc38b8b31044e40ba1edc30320b10c061ed877b0dca4c9426c83010de64bc226cc4d913111b963bd83db0f1e1b947718a548f1f0f6c3bd8efd25e51dee1ed80b117921884172859d233d1b964768bb08b5f195c2ef43db81622bdc5778ce315910c061a290930e0e1e7c28d830f02960142058cba701620c0431786170b5e0cac1a6947507b6112c8888705045a145453d85c3134a2dec9588c3f019516be5d380b1060216bc372821310e218bc61e82751a26123430b93c70ef6171c382910f20ea21fa3bdc515091a185c3f18d27049614449df8dbc8dcb2e9c2e183008b5f2e9c6468023174e185c18080b10c5e32344388213091a30f413a8f1f1a264efc12590750e0a1f8a189d36304c10c0687b80b084eb148ca1181bd00a102c605889a7178e09d41a6870517a22bd45e68ad884eb269c53b8a1f06022a3459e8bc7174e2eac7878bd105b6024429e824904ea1dec37283130f1e052c2d784370ff929de4d38301151a2cf45e38ba717562f447878af504921dec28c82e10626052c2468da70a22460c9af477b8a7a1c2c386877b0dd21e542ab942b088e16ba180c3010161283670a890a934f10ac4d349f18c2e554a4d3cecf13e10c062e18ba6816302c418089ac8daf32340114301816210ac4d340b181621b5c0b581df174e0c040e68a0c86030c0436b4a0d89ee145453d8b6881630b94058936f16790c060e5816b03be291c18044d989b22cda36bc6d71dd2077c5068301860213dc7a546d78dae291c5d38c8d05ca29dc32987990dfa1ebc84692c7151929de172933b178d1b5e52382e514ee2bd22c2c1cd09a61612056c6d7028202b23bbc7770f1e2f6a5b4c99116d2420c09d8db89dd3287c275894c9d9f52c45e34cbd9ea232f275eceff052137e60ce8049051137de0ec81d717d6057ca214cdf80ba337c79281411d79337e02e8cde86f30de46af4df59bf237dc22284431be937de82184491bed37e66fc9053088e411265dcee91d9e08f465d4f1f8c5e0ccc28c86171e9e3cbc78f819c9e5f3d3c48c90b906661464973861703b23cbc0cd8f330c5e14846cb8eb50ba23cde48682e925593cce3178ec72702336a797c62f1e3f012478f4f298ece3ad2793c30307153c7e48683c89a7b34f47a24f11a7aa1b0a787c20b15193c2629086789df30d34a3a80c319ce075c8428eaf0ce93b9e07380a2858f165c8c7401380260b1a5f5c01317d5365e0098d96999f004c6674d89802636226c3c0131b0d1f1e00987c6997f004c65f4d5f8026357a696c0131a59330e0098cc282e7004c0b940df8026037a370c0130dc1242e009890a862b004c18a472580261c9202dc01300b5319e0098c66800f004c0034edf80264d5a76cc01326893b2e00992ee803b004c00e4ec780263b1a762c01328b53b0e0098ff49d83004c8bc49438026250a439c01310e53aee0098f469d6f004c9e84eb580264bf2758c01328093abe00992e89d4f004c7e4486d802621b2752c01321453a8e00995069d3f004c97d4e9d80264192741c013275939be00993289ccb004c8f34e4580264d32721c013267d38e600990129c57004c8f24e1580264afa6adc01324d5354e00991f29a27004c87e4cd580263ac2065c013019500c6009803098cb004c8474bd38b6a230a3c2c78514f12f16a1d888a975f072c1b74ba7a23a2e9a249c50f0926533a5d3cba7176e0b94a528bae977f50748a880a2974f344c9e78ba705ca1e8c9b587590bd64b4c5df4ba785ca) (ReplayFast.packedGroup 6 0x584065463d868e33e431e87b70e421eb4526885f03a21f6c1b4485fa8ce2e223d6ccf9060205cc31e87ad2126002c696802d13ce005c3ed94f1223e16e428d8d8710be178c2d794cf0a15217e0058d2d002e279c6c3802d1c56058c22085128fb716642ce479ba93e080c47383a70fb60b0c3cd8ab71ebe41023edc5b50fb6172c4b98c071b151f6e31b82ff11ce279c2da81ff22c20a443ed90a911191e6e3cd899309ba269c5a1479b99f24bcc7dc87b50ee21fd47a846e7801634b4016801713ce16d419882cf2a5a457c14891fd1dfe36e4752816119851b061d1850e892b002c696802d0882125232ac5b5001638ac75785de8b3b2a7c59145938c0616322c4c6e70b1e07dc45044679432217a127c593139105ce23381730602093c01186c106af1e84797424f860205cc1ab84670c2e18dc32a859d0b66550c1de824f29661b7430686050a8a51bc262830503be53e42c485a129f6129c21492c102723acc8008ffb24da46822cec65502e6167431b830503be3fec6318f2e8cab0c040b9835708ce195478f879a8cab185c00585b32a860ef462b94b30c1a18142a2946f1d6a3b1c33a94f90caa42bca7d865b15011e6e0b983570c6e1e6c18192e30f6645ac8f1479b8f422ef224cc4851b79119e0b98467068e168401185990f35119e1808467140205cc52f8c4301ce126252fca0102e6028c24cc34702e6168431e87af06020d5c23385b3296618dcaac82ff0b324b4c24c864f18e2313c2238bf2892b125429181630a2528061ab800b0602119c2d994b318ae3ad430a8a0119a24f140b284ff1d5e19e2500c173068e16642d0879b8f364b4a3d0c6510c9e46243cd45eba5a617ac310861d28be2804a628b188b4318742d046c18b66002c28c9543077a2b643058ff91d95119e0b986e486af0d5c18086c1049e131423346c18d8205cc77e46c186ae05cc1809325098a093c7a2459d8b3a3d1a127d543077a093c2a287a128dd19562d9858995b208421abc35708cf05cc23344cb82ce4222233cabf0b3230e21abc34702e70c04265846714be008c32a93c30e0a07142e3863300161b041ab8589056205cc2f14a5f8602119c95e8d1914f9124e30a90f482b330cc0ac849311ad151e181838288cf297c26580230602002c2338ec50c66171c38286c11b320d5c2c4858f0562151c2f18c212862429c31b82ff2761119e52f84cb00462d8453e89930d4a0b1423390a494bf0c0432a8a5f0b66002c265802314ca32dc6658db8956f1374a2c4a7d8996008c67c8b6125a5195600586331186171c38283510caa0d3c61985e31a260f7c53b87d920e9299605a80b3016e07641b0872494bf132c0118b6118422ef24b9c5b30a82163c3ef85e288cf25cc26e88528363119c0d84a198b3a2b42500c59d15f5269661985e289970c040058a01257a3b14473949f074e080c4d284cb298e303455244cb94ca296c52e84cb264926964d282d917461bf46aa8c170ca526964d289fd140a27fc32792dc934b28645848af90c9e269250cd47305e128065008a1914be167455b8a7d29860b6438087190f5e464419c83410e0a2aea52fca01143216745a994489433167452f4a018c6e286417f821306022e5c2628b5914022e8c10286fd18d2194a500c2130b3a389c57d8a010122372a5cbd2cf0dfa2e8c5cb4bbda5a618845cb4a1994321674a448b538ca2193c50d8c5b16a5286650c864f1c4e436a5cbce2725852d66a0e8f489637167458f4a1b8b3a23b250cc59d16351e6e328864f16b1168630f8621162112663ab87990932193c60743018b420c0417294a50b322ef22a8cf970519138675a953886030c0427085510a32286c30b880a8603168427085510a32286c00583010a8216dc4f38ad9209a3dec1018ea3098a1fd43cd4551943615442d08541209a18dc1018a19148e1fd250cc2e5294a2bb2478c0e50521203650c95228f370b948b28ac88aa313842d08a1b11e215442d08a1b05ca20343cd48f181620c044fd8af70b862b5c0e888f116cf146c6b24a879dc6244a50dc63700162a1c76282850b42527c10188e7074e286c172930694370b9452b89fb15d2269613b93af05863e122a8c0b10aa234cc1a0859d134a286a543c5a116ce0b9485f859d17462a1a5b3c5a10b3a2bba575c32d0b6a3adc14882c906bd2866074829081a7034c76e8d5d080635aa3cdd52d0b920f5c66980e9090d126624c94688d0b046400044e18f36002c762949f0406286427085a116ce2ee45758c7705b2410c5cb44e18f362864a4f820311ce002c76285b30d0a13842658c7d289a2bb45f68bc2a08708e437986ff21d11a163cd949f0406239c1d3800b1d8a1684a82861b0d0a4bca820c7f516193d4656d89fd1ea22c0a24cc5f109313d7e67c863d0f5e1d5c87387f5162d28668138a1898ef52745754bbb86063d7a5b5cc770bb92cc61b083869433555c3cdc79b0b4202c23cdcb3119f21e6c2da859d0b422f245dd8aef20822dac31e87b70e422862820d52d0b721dea813d1b51ebd1e6e2ce85a115de1e6c5434d6980162f4a5fcc0f31b2d28666b485b914322fe280cc1bf1a25404e48292650ce54026023804b033940162a09403072a36fa800c59913313fee2cc8fb08d131a2467a4c398c9a193c61c437186e21972526c59914993e062d991c695b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2604646936d1611217e104949c9077072c5d782f1047a05223d6c00f0f59209ea6187ae8fe301cc37193bf15311f7e0488b788223044c0888eca8f5b193c8ce47a187e63542373c0b11771076e09d8105233602cc0da81da82ab04e409d810702a90496067812482c300940b046e5869a3ca218fc331063d1b56079883a8d0702c45e4446580f611922f5c319104d16760c484a70231162618e913a8b07193c968457fa8ea21b2092c03b024913761578c8683570b0c36a40dd81ba31fa002c1ab000912464108ed888cf482476f4393a0c23ada1abc35703a2265a1abca1103a6254a08fcee30882031c08f8f0e86030d541a98e42854b399419042578166332a0d7c13b22f606d41c241738c9e5122086c4dd09a22c0a02bc46d08de364201ac2d91701004630f8621161d003e01a81730b6a442c007803502e616d4180801100ae52cc0868f7b077a05641f494fa821b003c0d7835680af003c0b9801107ae00d42da83010016015c6968f7b077a056400b849104ae0b248fb91a3085e0a94a2883e924ca1454063810d0a190a9613c801708ce031c5754257877a3dec2f19513216a3f22008c1730c6e2eec1808485001e00d40b985b50c6e002c17f80110dba06bc1ab8d2d2a86005c30290b5111a176433a8d5b0ce5004601a81730b6a004412b81af0c6e0bfc008800f28420e4a02bc00f00ad0046180800f006a00441618159035e28645ca41e98b6a46120acc3bd28dd004600781730b6a004460384ed00af3d1477e4011801e4e5c23e81730b6a0a5466c946f1a3d003e0b9801107ae00d42da8301249e35a430b863705fe003c19a851903d2172c0ac8a1906b2015a0acc03502e616d4097800e80af4ac40ac400f82e600441eb863705fe00d42da8301249e35a40d78a1906b2003c02b85cb02b2095e141900282b316d492190170bd61a0a02bd03707ae0fac00585e3289e40fc16482d1234609e48cb83df08b6032c6f9900b1f96067c03c80d5054a015c11d867b1a8a1124222841b28a2417a007c17300220f5c6b481af06b200d42da8301249e286431b82ff1f26162401a800f0b9645842bf858303f2338a007c17300220f5c6b481af06b200d42da8301249e286431b82ff1f2605cc00883d71ad206bc1ac863705fe00d42da8301249e28642f182d1001e05642c441af82e60cb40d7803483d305cc2da80110bb9079e307860927c6282a008c173006a32340f48301090a00d40b985b5249e004419882cf2a5a1fc400c915f180500460f48301006a05cc2da924f1ad215a4132863705fe28641ac82570592176481f80111f96163c20f823b1a8900460fb9161201600bc0f394cf206a11840084589846a3f2a12bc1e902e635a41ac80350b6a0c049278a190c6e0bfc242901704ae162432d8c070b721b9c262859d042e07bc341c2391f9516761df804b0969162691b85b50aa21c540fb859c84af07a40b98d6906b200d42da8301249e286431b82ff202e08fc7c941e9806a05cc81386d702e60c0424180350c6e002c17f81e90592176471585890fbe107c50587db116907a619684850b6a493c2a881f704ae07a410b859d808222320f4c5b5090a1eb42a84013822a00c41db8012806b07a40b98301001600d4696858d805a335a1c9c3590b3216747e583478472405a01ac6e50c6e05cc01a83d705fe0c0400583471a5a279c00b839305a2089c85a82b50b190e4e1c98172868f30840b987a105860d1c2dc8d69006a0f5c42f8a1929e22c6c3418b9a90bf05cc0f487a11172323a3efc1f722c207e445047a182e600d41c945eb83ee45840f7828c868f00d4516817282b3178c00581731c560b246b4856907ae09940fb916103f200bc0f388a1088228641ac9037206a40fc805845b002100d60b98637177605cc0ac89e70602002c696863705fe00d41158017090a0d1c85a858d89ea353411d8fd488cf0b9c3ed403593ce18542da854111ce527c3ef90a90b1a319423385d9006a2232233c5b518f905660b9863717760c04241847d02e607a40058159068e217c715846711261e842f5485f82b20d1c31b82ff10be22a410192c2915317a4778489392760d5430485a10cee146c449485f82e61ab62da85de88cf4e5c77e88fd1125056631b82ff0602120c0b9800b1ad2056471585d918421ab48cb943114161f6c23346ad82e635a431b82ff06021ab450c835908ce10a46c146ad8b12107420f954082b305cc6b4830103d2002c35685cb0a2e056428d8bcc8fe33bfc5b446e79432286ca78933b16351ab661085b5066a18dc17f885f0dce35a43568a1906b2405c1218d448d5b1b9c2d78483090a16d4356821703de50c480d82431a991ab619a80190d5a40245b487f11b2d217e14687ad83ee3bc23cdc6210c3a2c62373c41f1152163a24ac0d9207107a60b98301092a02cc05b848503d1125624a81730602003c1a3863702e60c0424a848307ae0bfc42f400f890603242da85c914ee178c95391611272003a32ac165173118f619885b51f2e21da24ac173060218f437384950ca91b9e31e81730b6a002c46186e48c7b05cc180800b0f5a34b408c863d02c20b9c8bd8d788c7b05cc3d683010dce002c69680170c7a457c3cd47ad8f5a18dc1828c2110bf13d474a47db9c5609e445047ada04e05ca0b0c32d005a005c75b8e9d04aa) (ReplayFast.packedGroup 6 0x95e28a8cbd122504a6575800f025218dc12b85b5059e4c7c04d854706a23abca96425788562bac12b810d001e04a401185c70ffa1e6c8cf425795d6003c094825706a2008c43883330c6e113c3198c3d0b41113e215844e8b433ad468981d91e4d113e2d0810d001e04a40118a6c84af008c43886370a8e19d42fe833304ae145c5cd4129825210ac0868aeb089e043453786211c4e198c5674a6f821a29b68cf8a6f14d9113e1a686370e0a33443cd844f0c2e0d34a3a832b02ca14548018b9b06060c22227c44f0c721ebc37a937d262d2fb69a3839294db19445364aeb801e0434a2388ed885623b457541298c6e21dc669830302520a8c86680e51cdd13ae26884eb13992f7e6f785248dcf0ec41d686e6977f176c1c345478666151a5ded27904952a962208a87a7aa4f7a051cee7283a401c05149e986665062495c51502ce24ea41dc64d0c9e30a23e5c48b2a61044630581111e9d1a96543891310c20e5c08f463fa94224aa2f6cc171ba913967358e8b047a32b226ac525255e1392086c10d2a8e1d12147c46f23f9043631f800f293e0434a2f828f1612127e327919e851f527c3a2849f19a60a3c16787cb1075127e086863f293e1f2c115800f093e28bc4f48223040a3de224fc63f0b66527c3e5822b021a003ca238aa509aa17b4262949f0b661d1431f800f0c2a553462b946f093e52cc30686050dca0f0467e86750cee43e475786a5015206fc0dc82050bb22ef42e244d58bda18fc26a4aa5977e2f7c51a8aa91842304a2f6c7cb0e8a17b4669828f293e1d14167883b845618dc5f645eda93e18fc086945f001e18e43d786f51746530c552449f98ae3beca37410d893e18fc41d810c893f003ca38849f0f5e18e42f68b80893f1d5c24f4c39a3b64bc2610c223040a02446e3463f82b218fa607c0ed052918fe31f87450c6e334c43b82cf0dc607dc5f6c3031a6118fe007949f0c7e308453785e70c3a303a537c63b0f5e1bd469c85f3233d18fe3a285b326fa003c31f87af17da29bc9b990d9200529be007863f0f6a1dc44ad851b001e4df48ce864f0ca235945374c2189ce0b943e48a56982f0e3408f4c0f8f92139c5784bf385ca311463c83f918f52fbe32d829497db0b948ce4bdd837e032a5dfc0a32a262efa4fac4d313e92f3645a90df1de92f2611d8fc49787025c21780b0977b4a7c98c90dd16b92eee89e843295872b0c8314bb9a2a647dc1484baf88de11b433c4b9b9a264ac478448fb9e0a345c1188d368eef1ddc47d4b99a84e030a2e8d36315150d3e1a785d08f0b16d405a82c9056e15423bcc5970a7a1de43c24b97a2f604ec0da8844972b52646054b79956202445f34b69984e131c60a4b59898e2c2a5a9c0f5090d2d0e7b8890a94e70f445394b2f8586532a596c1631ae9123e9878b5c875f0ebc2474b23954e2f740488a3291a7388c65348c38452234c4614b1b8cd6336a57cc33b14e12b8e328864f16bd086e84f821b0ce9235e290850a8b0f148c46b43e9a4e2161c05b83e8953b1cbc72c484383a6210a4cbccb11959210e4ce81cd142d0c9e190835f064206f41934783953a2562209c4131959001607d80048aef0324a5745538a7615dc3c18552902730544cb8b468a93210c2a483452a062cba1fdc64d25410fbe40983fb07de41c41fa906c9027363c409906f07ee41aa1f7c40107de41e21d7cae3075e302a575c7c9163d214e4298b2d067e0d0456543af87560ebc5f74ae3875a0ebc5ee4ad98a1a144c32b945c9273384c49c4a9d83a2267253cc1d1132110b67d8899887d30fa42164a478a3a309a516d4df0a190aa653c82a8855f0abc9f143d3948e0f4a29ad02d046614d2209ca9d1ca9103e3ce9249080f103c5168413080e10346b048e5a28a41ec86788e492ab088c4aa4ad19c5a0f4c1f9800115a205b471b4ad19c960fcc7264abf993208c464d440f945a103c20484011af5103e6b3840f20e128b65168abf080610146bf4abf9aee102c8404ab78a320f12523c5c5046639b206fc0df0251282e5058a46953f034c1c44a0b9ea6282a54ccfd502823b5a540cd1707de345253eca7d0ade15c48284a7d9f9e15b47ed408d811a345c2b68d2294f329e468d84091fcd29e620784011a2929867f78fe907da3fda52fcf651afe04f47804a4d99e22daa516d07320de10446b1425d85960dd412e8d6e9437089c8b18386943328649fd8d05046e3e3250ccfc51b523dd24a9ce7b046e3a2206fd31f01bd02362b7808c855334747f484051fed0a9e4a98d1c85430a8415482a7201d2846811823712a73fa41f98fee81a702d406281dc812f034c04b48e5a0f63fc217ac95305ea10442018d4685eb3544202904680cb0bd403288e51a95282e27484cf139d2816931934916e528064e781cd1479265e1248aa680cb01941f68d46932703248b94973a0a23f6c2b8905c92a7415c6a5840b208924ee24687ad072e144249cd3b925bd23f622184491c0d230e15e86748beb17d424e4293810a020414948b98a7e16ec53c48a98b6a4e22450c6091dfe17ac33a4893a596343ca1c486d8a2a202a3d6c48d2a3a01423a2c83b0f5a1d14268897a9077003c3dbc6211fd91eb62758745801e1eb4a2b87b70e8a29823dbc00f0f5a515c4c08ae30c7e1edc39087b50d6a1ebc37a886d10762812436c7ad28ae)) (q (ReplayFast.packedGroup 6 0x1d360e887210d9e0dbc5979478824f185c3c8812710da2d6a093c74d0eb62e74590833b1496074409348118ca2194c38886630406429492e82c3048e2a723adc75b16b62044419879091f70cc42a84833869a0f5ca96846f2a71204653687908fa70954148475b8eb61e423a6c791125a1d323d2cc3307ad1d363a68c2c8def4bc40e68c708beb193c61b42ef85de1bdc37d85570eba17d23c8cabd164230dc32794888eb7170c608941118491d3610486628a3f193c2c185f722310d9e47d8a1886a3081454d42e18a3a1f4c67a41bb89de13144e68811138606ec23e842309060d444dc836705c227844cd874d0a3e344c1d8898113aa0d1447385b3076a262c2ef860d06561a820ddc1bb13c21d6c170899a8eb719341eb8981291225aa0ddc4ef1386273426281bb13360f5c4c0896b05b21e3a1a8c4ef138627342458351187226021a8c9b9084611f406380b3018a13bc4e189cd102213141d889d511ce51bc1da89db0c0a4d6c3ad8c210bb206ec649899b1d8e0d444c081bf0186088c9108957023239b23adc8111d820d6c4f042e1837627843a689cd098a0b8423e851f068226023a6c4ef138627342628df285c306ec4f084ef138627343a690d705c11d362dc8cf50f9e1d5c44542e193aa0ec44dc41bb90220b841b381bb0b8e173c2e6874d13aa4c642d98c810eb60e9c2178d4d07420ed23adc74d13aa16cc1b184ef1386273424584c50c26439c9b58833188a203c655474d8376171c4ed84ef1386273426289b90ddb14ec2cb839c837713bc4e18811139a13147608e07037626e21b3c4ef138620444e684c5090a26e47578ec11c0e06ee0dd89d485c318bc27789c3139a122c26280b319260da40e281bd06aa2dcc9e1898b188a26044ed82e10c5a0d9c21189b9298a27541da853921410d9e31682e10672122c3a68367074e1c6439087a50dda14e41da89d486d3148c33b436786c60da41b38cab058611c42f2474d8b8e276c26290e70ebe1c843aa86ff0eb61df419c874d06aa262c3c889808e9b171c4ed88111d5e1d34621855513a9381e262911106722dcc28d87570eda1d7c390852f08fa178c16193f906ce266a6f9c48b0c9a4daa52ac46d14a936de305860d021d2a762da8db68e5f1cbc54e4dc580324a2a6e0c7251b7f07640654dbd8412249a55cc4f72a8613d2493c20515711e7e3298927233d1c0e31382f70e061e7a6cec2d9044636745d14db98a8218c46df88f501920af4864947a9b5b4ed44288b92848b088c5d182c50489137e26f948500bd1cc6a9a873097f30cac1a685e50bbe0e1c6688baf0b9e2fe26d4c2030219367e1628d9895db0b94a248aec9b3308141384d95802a36526c8c6fd2315363e10784669b17282caa182b4841b083c10680309a6f35147e5823b20792ad62d98ab50bba4f4c23a91830769345e69b8d8b1ae208e468b4d8b848608dc7f94d37a05634dc11d8fbe9aff16cca468d7e9b07211419888f09aff1104a6484750cf135e6a2883b50a86533c2174d7780b201fc22e86a29aeb195c47585e4913306740cc80ff113135a605a80b701de3562465c1cd11953566886862f2a4d355e8108fe1046e355a550c2051541355602780490af1097e011825e9a9b3ecc2174bdba7d24a6c2ee4bad880e4a6c4724741804653d2228cbad07e2102c67540898762438c10183d72a5a21dc669847d0b72091c0448bdb0e8211426a3c15f2832180c86847e987621fa2699c20521b533fe78890c899f3011c7be922121c2506265cc1c3021132ce05a928c8ed70fb43b54069806e01a492a80d71e61325e09c813b002e02cc85a48fb9972325c659823111f612ec65a4cb399fe12ec6594c979e0a08f411b9400992706dc0dc9422923b54fc48e8c93192d303e6078eed1dde36b41d98eea981f04fc6074ce9a546404a65cccf909763b346e28cb8981f3d0c6e08f3f07663d025d6cf5507fe33a24aac1f70495252e2ec8ec28dcf25544a546838b6a303a0d9c0b10d061b9c5d6419b833a06cc0cd4d2383ee509c1454d1f9fc6356411d9066981f454c60780729a37472c0b492af0a25346605a92749a1f435caa7931899f323ec7c44cd7995e17a488843e787ce0f9405b8e3c9997498c9a486728f7f1efc9b44cbda47e25b2658c47b23f1118e7e784631fad136e5b88b87173a2e4426d8ba482230ef4088855e98d331a41c248f191e215420d9c1b32551321e2d98615253931fe4478cda8f1f08143c74c7d8a7e160a63dd0690cb614422bdc57b2286157a63ccf69022121ee10c887b224131de1d39224912713144494c71a20205da634d1e30705318e28e86250c9a525c49890ca8e5f0004397826d1d01316e3269496873f0e341cf4c4f938a07345194c458ca2193c4c54ba98a7648925a4c64d16910d6e326835a89b7136c31183d10a3a3d6a450c54d17520ec44504b3396663eaa523ca4718751da6326820b0ed130a60df92ae93eb1dc44fa4c21818a031c2e94b9ba2ae0e12575c6e50ce92b3e07f94d8951f00bca324a6f842604a2536c303054512761d8849c927704a43a248a1875a2eca41cc20b0122374a373c54d0dcd1eb62cb8a8e8f3707f445046558a2a24ea31ec5150f5916266cf8642862f0c5c2c444ed8b6e13b20d8c2ab036117f6167863c8b4302e432a451f8c4a20e2227c1a10a3d) (q (ReplayFast.packedGroup 6 0x15406a807918d63f640ea8119030e062495840fb80b63f3401c801e80db04b476b80e500b63f346eb80591e5a03ec7ea8a991a2239c40368fd907d6106c0d692ab1f9506b67e784bb0016015406a8079035a149c7eb8ea71fb629f4377872b07b107567ed8a7d036103ee07280591e5a4aa407280591e5a04b476b8c6b0072016c7e6914d1a2239c493d8fcb035a01546eb80d503ba05ac0bc89371e1a03ec0ea8fd708b2456c7db82ad04fa097a0eac0d500f200e44288fcf08ae456c7db82ad17d60c547ed8fd1055645a499b41a5a84613d2096c059032a3cb2084c0fd1b5503967ec803900b63f3400f948281c72a648df8e7080d3035445e809480b700e402d83eb080a01cc688405b9bae112402c8f2d00b6038c03480b924f60394954406980b23cb4034844901aa042413288bd256d042602c8f2d00d2112406a810902d622f484e410980b23cb4034844901aa12043a980591e5a2f5c1bf8c6b24f63f2c688805300f2478c0cf81b50d522a641558e711fb6167495840e59f96020c04294751e1a3edc18588a281c7262c02dc05b007e39c2066c6b1029101a622d84591fb63a9c7eb40598072016468891b31ce1016e01c90b480b3018c0e38e712336217201ccb21007227844cd8fd3089e3cb402d80591f9a0334688858100d200dc345868d0d721a540848f0d01c64274427812d1bad038e0718dd71ce2011401c810101ca0452084c0591f9a27844cd844f019a160468880690d161c8c7e9850704b5038e02c8fcd13c2266c22780cd0b023444034868b0e463cb47e989db04b50336072844f1e5a00e405980e31bae03340b68f0d1ce210fc01f8c5c819b01647e6899b1fa6038c6eb80e50072113c796805b213a1a4c35c80cd1a0e2f6476b927f1e1903364cd8fd301c6375c02c8fcd213a1a6436980ed1f7a039401c844f1e5a016c3068609019a02cc6358fcb07120d9450781d502123b5c09589f881cb01647e6844f1e5a27844cd8fd302d6039478681a501da038c7de8dd70076112484e869d0ea633747ed87131f960e241b2829d118e2d94764852d08ae3f542108fce834b0394786816b00b23f3401c844f1e5a016c4f0899b1fa634442c08069006e4044345884f1bae1ae4096c0e71f7a0d947e58d07020f053c07d8ed681cb05ac02c8fcd13363f4c0728d110b02404422a40e582d601647e6844f1e5a27844cd8fd3019a03b40718fbd1bae112484e812d0d361a74340875319ba3f6c3898fcb06ca483a02cc0591a2203947ea8e71084e4efa072c44f072d016e0d281a31f96341c76b4059889e3cb44cd8fd300b214b47ea4059889e3cb40838ed70346018c2c080530072266c7e980cd10a23f3c22b805901ce3ef4072868f05323edc0fe85eb00fe01ec7e88f0d0216016a2f5c03900c6113c79688511f9e01640738fbd00a6041c76b81a313363f4c22b80cd0b02039434782991f6e1a5c2f58fca81cb018c072469780c6113c79688511f9e01640738fbd13363f4c22b858100a6037434580e4820f00e408391c48b03113c01c860d0c1202cc635810910b915f69d384f4889f02d405b80eb1a2202bc72289b8825b00e430686090c1e02d4635826504d204b212dcf8b1fa104b612d8fb681cb34444f08a85089e375a01cc0391faa04b46eb80e5072f0e5c796412d8d2e02bc05b8b21016a15f47968e451f7a04b468889e10b022a7449946978d2e2c822c0c12d1a2200e454c8e7101661b622bec0391faa0e5e4cd852d1fa504b601c8fd513363f4c075852d1e5900e6590899b1fa603340968fcf0afa375c35e80eb1e5a00e47e6844900761dac3a787370d2a160201cc6bd0afa375c4cd8fd30086109c01c84451fa20e5c1e384a91ce100e635e80ed1f7a15f46eb899b1fa604b47e7845713c203343688f6b117a00e2368c6bd084e03b459089e11336369c058855d0bc91af62be8dd7025a3f3c59080b7016a02bc68880591e5a391435e8d311e5a266c7e9845713c2033445e80af016e02d47228fbd006603343d5809504ca09a40b58fb703be4d0c3d9920c8d7b2c842be8dd70d2f266c7e984451fa211244448fcc80b3375c6888033133627840e3898101ee275434b86bd0da21ce41618a850d1601e44cd8fd308ae01640668581088a3f442838f0d02da06840ea81510ee60cf49484581819a02544048a4a8afb038c073898a825b04b422acdd701c6113e073888c825b2c844288fcd13c2266c7e980cd089216047de80f101da3cb4688875123ba3f6c096888f08aa3f42096cfcd13363f4c2248fd9164202cc635857d1b4e4e9c282800f1e1a2f9c9ec8aff089e04b476b47518ea21a3c55e8e708b032c844cd8c6b016e0b0c2c084211119160693186c30b02178a590c99b1fa63f5c2958f2d01d603c44c5498180c6071c4f080b30d1e260255ec06313c202cc54286d910b92a76132826d04d23dac96b8fb693c3266c7e980b707d627847ea840107ea3f349258fce9497276c7e849e193363f4c05b89e11fb2100c78e8fcc93c3266c7e98fcf07ee3f624c5c98b1f79276e0b685071e19275642e91c91ce126e69aa8fbc93032a144c0885c933703d47de80ef1317331468849818db239c24b5cd9b23fd232e1818c6890db39ac65682331cfd10b6465842c8f234fcc6c3475b8e8a2e84592833b16bd17d659085f52891) (ReplayFast.packedGroup 6 0x4b6263864d2271049606380b7017a335208ec0c7016e032405e8c3e807b00f444c4117865609541a483248213088c0194107a63247dc2d983b529f60e846a6404f809e0f24277892e81fb28f41e88a1e81f3552c8aa8e6481cb182c2ad84b281c7488c5b440dda76a3b4c5c9804f2491035e3028afc819f30cc715931881432a54670409f8586269a04ac20512cd024e116863327c501ae48293d529f101a6034806b1b0a08f47da406b848608fc6854069a062350c1208f9080b717d4474805480b31ffc4b940559e6a40f2029c0b9037e36dc0184045863a54ea019c0331ce100de22b844907da01a2019c0a1020e00cc7968189030e44f46359279111900ce7ec80a1006e01146eb810702d603947e6809f07d600cc0298fcf071e038c7ea885b1a222a143e2868b04ca1c9c9918fdb0bb2024c7de40539bae05ac1f5803318da107420f8fd51a222a14294868b1fae1ae42838f0d034205440a782e3223101160838045014100e65c68597171500de029803900aa03f40358037022e012c45a403781ca3f3401c805500d6344401b8fd1013e0fac019816b00b2375c54280cf088e4a0a02cc05500b23f547e880a1013e10747e7845d1fb200e40358d1101ca3f3401981851e5a035c814809514f9016602c8dd700a6015402d80a100b2375c022c04521c23734635925080b703f408e40599fb200e4029805500d6039404f8d111f9a3f441c883eb00660494067844702d608842a78f6b0096079202aced71fa201540718fd480ab028404f83eb0066216c20e8d111f9e015402c85731bae1cb444688b5218a016c04e40558142027c20e8fcf08ba216c6888fd900aa01fc0728fcd07d6014c25f8fd708da03740b580f91e5a15f490640f988da00dc7e7800b00aa00cc01c80d7034631448ac90290d1629f435c877318e60a5c7e580cb067a06fc9988f0c81bb028404f841d1f9e117442d8fd900fe0fac01c80f90d161c9c5488a7d18e63f2c8578f2d01ba06b2071c4c500a6038a07ccd1100662a1444688b5013a375a072c0a1013e014c21180e480b705f402d40e59faa038e32582b4814302847ea80e3013e3f4c2968bbb1e59038e7e980a11faa14b479680e31fae014c23b920d0c8e0ad2071c0a11faa149c7e940a19fa600e407180a1020e00cc0728fcd00a600e40b590111bae063c0be8191015613d2072cf2d01f203940848ed681cb027c2138d1107d600cc07281a302d6014c35f927f159e3c3207cc09f084e013479683eb00a600e408b93ff01f203f47868ca1025a1afc0a7816d1df6375a096cd11006603963488a851bae039444640e39fa6027c1f58053006600e40718fcd009a109c20c8d111f9e04b4857811703ca3f5c07c8ed7097e37c4883412d9a2200cc0b5818502f2375c7868a850d161ae46d5810901f23b5c0d3814e81c7038c89e8d1081c7014c08c803302d60614071412794f22532083c0530231038e8088dd6815711c4922409f813e014c9fa8fd4813f014c279406d8b66435c9d3847b274a471a029c0ab1f9e038c1ca806d1fa6027c7ea80530a4e497c7eb40e3813e2182055c09f1faa01b47e983f500a602ac57640539fb2002c04f8fd500da3f4c01c8861077a038c20d810700a60f7c29685271e5a3f5c0dc81e322fa48343198cce80a73f647ea803316ba123c02980c71fae1b6425c8ed6820f19242478c7e81c73f6404f8fd500663f3c055864b001e273a055c4b709763f5c8e48ed6814346cc688409f89523f340368fd3092e00cc05083eb01563f3c1c7809f020e344401b80e324a9041e01c91b2813f12a47e680390892375c04f804524e23cb40b5817d1e1a041c85a8d10820f068401992550d161ae42958fd72392041a055c4ef09523f347ec80ab088651447e840ab8066003c4dd40a189523f340368fd3092e00cc01c80a11f9e02ac85d8d111fa2101401b925508860e4407140a189523f34253806d1fa60fb405040e39dc21a32050c0330072268427b84491bae011493883cf014101b601c80e300da040ea948cda80db01b4430806d1f9a038c42d84ef1a223f641208f6b1fa200cc635800f1376111c67c8dd681c7533c0718fd510b63444036803908d2121c7ec82411ed6012c6bc925881c701b4262886080db00e420b80e3084a12a404a806c81c700e420b84a9090e11bc036cfd90c96163c53e800f024d016e4a38f0c80b31a7c54240539396093c4e7403380b23cb40818d1101c601b46eb81031a22033c029807900b63f4c02c8f2d007200cc0ee90af033e06dc0da8fd71f963b5c09683eb083a108c7e784631f9a12fc1c783d50e561a8c155829d1fb606b62ec8fbc806700cc096c0591e5a016c7e9812d0bfe3f6c7ec800b00da375c0818d11019e014c03c805b1fa601647968a7d111a49ec7e581b11fae1b541658e14825b016c7e980591e5a11bc8b640338206016c7e9841d084600cc04ac5d91119024e134826d1f6e1d047b5403380b63f4c7e68fcf1fb205ac0368dd70206344401980cf1fb61a9c3948695012a024c223826511623f446bc8215299d040e02c8f2d227a39c207dc119022a040c25640e5a4d222d202dc05b00db0164796809f1ce1016e02d8fcd025a01b406380fb1a222a6478e8dd700b23cb403681b91fae03ec0968ed700b63f346888a991ce212a40db8fcb01ca)))) (q (q (ReplayFast.packedGroup 6 0x2c444e58aed083e019c2718519273a0e2460d44e395da2f8c4e58bff09c60eac65494e11ac51566104855887df16ecaaa83e707dd16ee3ce9143080d15a66578b988963092c65780c2844b084c96082252669103e83087e687372a3c497922a80d3145c03440ad816a02dc24282d32a4d01a61cd910d0c5e181c2b48333273a0544a3083cf0426008c01d83dd1f3e176c2ea8483081e48342588431049601a495a822f0b76373c05480ad0b2e27222ddcab30b762aba258d0b500361104a1b440f8666030c657824b215200f48d984b087bb44349ce83cf04260ccca30862f0c0e00ec207802f00360f7411590b516ba17fe2ed824a881f223c9329436873715a42ff839b0bfe006c0388569005e00a457691431dee21cc207439b803601c4017822b15da0ccc309839b273a2a3c83f824a8737006c038851911ca0f141cd83d9228255322ffc61d0c9615a457683e50bfe14649fa8333100e555437183c9083e01cc9df8071110a03bc1bb8caf003229840c9822321e6373c52e461d8ad22bb41f285ff0a32195c30e931324ce2eb230ec56915da0f942ff8ab711c917fe199939d0fe223941e28b77122504d6325837706ea2864a129335026a2472154cef70551053e2ce8caf045a509c0a745eda84a4cd22f5c76914ad102619893aa854f0a9c540840907fa3f922f0c12b182623e45a245ab868a29aa2ceccaf284e0e0a2c0d1530082300a1d0d215059e334c1d09153143115f6a1083e5059e28446638d7d097e35b21cfc39f219115ce71c8d5e8ab3081455544eb89d6193c215800f0e8e0434101879e8a9f0dbc4f691228a6b37a455f823d046e395a296cd3f1e05149e64991748997303c74440a181423afa25cc22312f112d625a84b8846b132c11a82331a5d132e7dd82411a1912e64a481d112b912d60e981cd13c5127e16485cf0bbd125e16c8bfd06823dcc1188702891f194c91286fd27790d6e267835a89030b648ea92f088e342d48a593c7060511a6622944912e1118e9c08440866f163419b445d801e18ea170c1ad09ed092629d885f0412165c9c3409f813e26aa093d0a50cc6194c16182030e221994146409f88ba0b9412485b9013e118c2da8127016226bc2dd89a9242a54b42ee84c5132211f494380611299049e12485b908ba1fcc76090d7135e16ec4d488e707c251ea04fc463049216e422e87f3065a0cd41988aed1312264404f83f51d82049c39889ae813f0cb44c483311322196412485b90a9a082405889af013e177a124c249016226bc170899105ca1e643e7949112e90b8612480b1135e118c16783310b6a0fd422e89750ef226a490a83d7098a11f41708aec88c7118c4af424995da09244d782e50d11118e172948912e909263f98ec50492257c1ec899108ba0b9441f892d024d0f664f385b307b1092622e862f0fe63b144d4853f1d8217342d98265049226442d5898917f247a480c8cd084930d8c13287f31d8a26a429f845d05ca20fc2c181270492008c4c4445d935a003c3f9845d135e02c476289a90c3a127a22ec00f104e4652228c48b285d0a5e228829681af035c2af41fd8c8a037c0fe417d8e7a05f222dd4211a45116623983a280af031c02b445789d2547a22ac0f32a51113e0318534881f0fac20744438c9a1a2202bc0c900ad00ee0578a64806f00ec01b441f900e339c039441b8b660f5220bc3f5082e106617290da882f16cc7b18203040a527c2b08a570dba151445a83d905f90fd657782d905ca44621efc2d9263a08c487443d591ce527c5c983951b710a3e13c85df051e17920b0c3d513ce0b3c98f85b707b2310c696952d07ae11bc4f380df263e16dc18194ab09c2005c23782cf066221140b08f391d790f66a9683d708de34648e5916d06ca211490c883306c10f561eb80df0b6e239c18183e117250f264428682874350841178876872f0ddc6578ce11a3a04fc64d91c119690e4625283c4822316cc0888284871f0cb416487d2843f185410f4389875a167c104855910bd0dfe90a85b311ce2e4c20c83951b723b4a1b2c331059e20341eb42159b525272006c997042a205c222800d194d0cf65318af915050b8e5bc8a3c8533003c2fa42979eba3d5c1f98cf284fb148423a8cda84db082c33141ad89de09b40d682970b6a185c13e429789de09b410181590412275a13ec51525d6198c4c641ad84da13bc4ef84ef04da0a5c65e89d704fa193c29e8c7712b206b46ea838d05e218f437d814b25b50a5e277826d04fa256440a84c50b66550c0ac92bd077a18342a289df0c9e041c806847d09061214943899d02fa17b213ecc8d09de09b440a8269197a198c36b898c84db003c262826d12f618844e688270c7109b621584c50c3e18e43d786f504da39f40ac426d8f6e25f2134c5b3022103ee9d080fb098a4f1c1de8a0a81f7131425a84ad01f6182c2d993d684b7173475785231d8d093e246839884433a943a242159d5a3aa42088ca483fb1814a7141e5aa9215820f1c6db1c65077611a8c8483ab374c6ef8233192106d638d85dc8363150c2b241ad9376284c4ac41a7869622920d1c02b0995016617f8058834329f42f0418f83e240320c3c209040a2aea0c2d48b06510256104809482fb3a946b7416d9b7a3e720aacba503a2294a02cc03300b217d20a8d19b29de05520a7c333153d) (ReplayFast.packedGroup 6 0x18141da83b918ae3fd405280fb0dba01744168119044a23fc0c482cf108a297c69e823904860e5a052c0fb09a6029207dc139172e4b02052c483076a42b462b85b303ca1b7407d82cf237605f405240fb8b66345c2ef84b7097614b461092ae814b11a416180a51b3250444b140a5a822270a04ec13f009a02741e29207027253641cd80a5005e0e54115824b00ba0b3c04a93ca814b192c09f809d078a01341cd920729b204e41e68019009208ac669824b00ba0e0404a886302764f2c1f0926507cd027609f804d014a03ec0a693f51a32472c77b822d02a20274a12821326ea4cd41678141123a04d44a984551d62355c888829f198e34742be82f315ed050609f9425266a34641168ef727ea027c5088ca8813b192c02680a501f6053477b8d19045a054409f93f507420d9c1c082d302822eb404e809e82a3192c09f94a3151e23941f4809e829b192c05280fb027e4434304839b245610c401794a303b6092c02e837b06ea0b3c9a380950642053209dc4d91a0a08ec7ba40fb827204ec016922b2395029609f804d086a0544082919b0272065407d8b970056005c01682a9014a08ac1f282a682a310d409f804d27ea101c1eb83f5042608240a88fa30b2e22820a8d3f5013e0fd41048ed11f4604ac2f581b2827f095c0a8813e8283389c04a84d3028105461d982570a320ccc325910d1b861824302863128c2081c59b815122a6555400f90dd227a0edc0578ce7203e15a47518471063a08020a8c2570766443430286312a9a1464199861307ba42e40a8822b177a16ea1eec257076644343188dc3040e14649e383dd07fa12c40bc81d714590ff612b85190666184c93c43dd84ae1464886863108661b5c1ee41518c96095c1d9910d0c0a18c4aa683330a32054485c809f07ea08ac12583810412337a1d9c2570a320ccc1d99429095a1574a30910c8767095c646821280bb017432542578766095a0edd21503b50f9e2948b3287a702540e693ee87671454a1483ab0caa12b21d5c505166e529c25742a982320aa41d58bb31bda2bc21d5c06709ae32a2154c09f136e25fc4e082d9075613245c041dd9d4a0c8a0eac1d503ba320c11d8dc683bb09040ee41eda462368a0edc22d019219fa0bbc1b92065053633184688287133c269809e828304ac2278cc6827f50a49f540fb82722e5c00b81da813b40b4034d1b304263894734812b1c4d013690a809d00d20534026820301f6088c05094250272084ca1087bb293a326c73d8e190df205043c489c903da1eb207dc13f161d02862c08212813b053402682130b02192c034814d009a1eec4e594250272508402ec91d070204c2026c14d013a013403482a907a603ec0508a3916222f8c60d92f104121bec36693c719a602b455691b3012201740bb40a1829a02845878209027f165c44040a181f602848d990dd1ad10286111864b00d203ec6e2822b013a05341e982a9027e0ecc050413f80ba050c68e813f1969050e031823d028628641c0844e828705040a18ebf07023b5207dc64b00d202740a682a901f60ddc1f3837d07020ff451b8be10002024455582950cae10221fec597041239aa1f3ca3916222f8c60d82090002385c72f809105e62ab422d8e5681f701a404e814d07a60aa41f38c1b041203ea1f3c069013a05341e982a901f61564104845b161e088c7208e7b027e38621e9c951139626cc4e4859719a620e44b242a9a2f604148cd8139032a258464b802b002e00b4a11822b19860f4c50489ff147228dc51f822304120d147b6414da21a1814aa6864b05524b0409c942104060134886860500d2162408c93c70b660ed40a6838d05860e0448e89511366259441d8276871b046409842a9809a443430480690b12046404e83310b6e0b3c98c8b97263e34b4a96829109060ae459680ce813b01a404e822b055208b204ec069071a027491b922107cd0fa648e83810a690e36034838d19b2012477d92b307cf02d405b8d58871b454c026806907190ece1c0824a871b0e34915801b256614d21c6c38d07d10aa600c8fc2854f000410982a71cae39a473385c51cc2398c1d986e6854f4fbc71382231c5108c61178fc1195e35ba07dce3f1cd204fc70b404d95da107c118897b0c56088c24080fb009a0f9c8a182a8809b08c44bd841f0c56088c24080fb15da013415393bf199a100207dc33912f6335c1178fc113a235bc1a28468809b08c4034897b25e21be43c4877d083e18ac111848115da166c1d385551392013466b89d111722732026d55512f62bb47fe804d19360ff473a404d86720e3408c84ab009a03ec08a89d101fe0d14661846884632bb4033841f0b3601a43258231099637141158d21044627fc27481cd071233bc35883810dea39f450c44cb80ce166c656423195da201caaa86e300e64efc44283e7192e333405a80eb045a132c200823109d239a2200ce791cf61004739441f95da01a451c89cb16224bc437d86b50713073451140698c96485403489cb083e2bb4033838906ea0ddc1f78ef7199a138c25888e5191a27c42c8c55d0425107e034921517c62c4416c8333083d0e2690a806916220b641998be30712107e20f8bff05de306c28b8e0c85df08241d882ee883f4434303921500d22c4416c8915191a146413484ad183615641d3859118450e26034921517c6)) (q (ReplayFast.packedGroup 6 0x1ba438e91ac814f017c053807900fa206c0bd82050f2609ba0bdc0a7003a208c02f82c5103505be16c807900fa0b14102825080bf01ec03c817b0f2e05bc02f92e111820cb400e88e102f6240411286c9121e1d64445892080bf0574317817b25c2184c00e858b0302145497588ab113e2404363846909a6017a0c0c17b003a21d443e89010d921d64445888282f74b84053881f065a089400e80a7104605bc423815d0c5e20ac26f87dc82df007403d807d02de06040bd88b711b223cc98d870e82f705bc0c19303003a227c0c0864d02f5060e0b78181003a01fc03e870d0e1e1e5436692d50b621d0c0c18901113d060e00e8183120223420c1c07b00fa16dc0c14181814e01ec03f807d103e20f40c085b50e1a1e5496a85b1106a1d0c0c1ced304064b620c0c0a7003a01ec03e881f11e6208a0b7c16f065a05740538181107a4eac2da8515120624043638917098e25ba0c0c0a7065a19340ae807f00fa05ec41888250a3a4eac2da8aa304ca1d0c263896f0eae50fc39a83a711ce20d20bdd2ff120105be32680a7003a01ec03c8e2f104505760538841003a237448086cf127a193c32940a7814e2254053815d10ce029c0b581eb00fe01f449e93512a8a24a20aec01d014e23740ed88bb06761e1a053c01d03da008c05382a700f601fc03c835902ba095c460886f06823c6c6fe8181030601fc03e88ff115e4d4445b415d80f6227c47088750f4e1c443ea8d011199029e03d80a70a3605ec0ae889f10ea1e9c8d48cfa82bb07b4053851b02f6062c153835902ba141c0b7807b00f201f4a8c833f25b2188c3138db50406082c3a182811da6221a0c5c07b00fa0804425417b83da0a9c470886b118205ec38c8709260505ee16294871031057615381ed031607b403d807d02ba2134a06889e82bb0a9c053850700f601f40ae835910de0d04789415d80f601f419f83591e25029e03e815d040e029c03c8de702f63cec12b889f03a61faa12bc1ed054e081c03e825700f6503212bc07b00fa2134425820110d5081e153820704ae098428e88aa84c30a9c103825700f601f4188871104bf1934329425780f601f44608651249a0c42103c2a703da0a7c28e818b90d6095c460415d814e0a9c0f6861300f2372484f835d04be03140ae8509062618c409b888f0e86062c1038261055237642ba8dfa8553198447088c10676226a130ce011c0a36bc25f85488317145c14081812489029e0f680a704be09840648864814f01ec03e8f1900f601f449a81ed014e3c5c309852b1e0e162c0c542a78c2618bc153938115490a9e0f6862f00f601fc03e82a704363c52153c1ed054e184c0c081830b161972153c62f00fe01e403e821b1bc50a7e4668921067e22aa103cddd1c2215d470142019092189ca8c416f913e21bca6a88c0822f01e403e942a803b080400e816f022e184c103858b13d21f72132c5170a2a20aa103c32b0b16400c3fd807b00f205d43648759111620020b7c613040e162c4f4816f108e20c49dd881c82df01ec03c81cd02de1b243ac888b0dee220a103c1170656184c10382258b16400a103c07910fa162c37b89e91055045e112807925c2207c43786f70fd5007610388410a2e24f400e88bb26061c343ca92d5273a24a200ec2071082145c199820100f601fc011815f022e0c7c41786c10c0631846f784730039081e10089450c9a01ec03c8e2e840301ec03c820104ca22ec981870f0d9a081c0ba8840840f099445d93030e1a1e54103892925aa24f2103c3330c2a081a132c32b069a322448d82651082057c84293010b0e0c9433a8beb1bee0b32132c07b00f2162c8018909222605d2100c62f00f601fc10082250b160a7c13282a7023221bc8f4836b09fe13f471d42a78c2614549e2886e84cb08041128265053e01ec981870f0d9a23bc3f2429f84ca162c03c86f7053e1fac98194ff0e150a7e317807b00fe0cac8f4836b200613fc27e81191c75099612b881f069a20743ee88310c5a04ac6ce87050e85095e98182db1ba21c2a112c6130666081e2c594188403162c30989e90402206c1989003103a20ac3ee8207103e4bc488d9302840f18bc8f4851b27fa20c2100c07b04021454a55836b0fc2212c36288ee840301ec03c81750d921d6487f804d098a4bc417685f9093621f20f6c517079d076e13280228367115c8488732832b462c2344189944e07445be417d943e2bd45b886df17a905464698e50829b470c14a41418212225a09ac2ff0bea37d40848afe815b16d41678d82814b24ec0ef8307014200cc791823319c902864218782812b194c88c86fd05b60bc41028a7080d3171c4d2405d83ae030a026d21500ba4f1c0268073100e3334803404d814a4f1c02e91530142334c026809509a6325c0568068814b01742d993c726263d8c0569230812b01748a980a5278e02b48d99231026a334c04a813f0276165c735413b92fe277409d8968827f25f44ec896702771934a444135803e07b2052c05d199a0fbc04f409da0fa3fbc11d8d6c80bb04fc04e85b3221a4c4c30281e5076a0174a3583d90421017604e910d0c0a0ed41d385b303ca4c4c1018609278e04fc02683b918ae3fd424180a500ba04d48dd817d08d2461c37d86f50eba439c4b789c6826b058404e405d8c96013409f809d278e16cc989910d0c12) (q (ReplayFast.packedGroup 6 0x6d409a804704d20a9c242825b15d50a9e5a9813084d316cc2af86050626556407f856726f6015487b826883ff27fc50789eb03fe28e2023c5b30abe1814189955901fe159c8a0901326f64b0476580470c2a182c1798539040606d498c85dd085e025c16185b915da0b9415386770a2650dc19c81bd1a260c141888ad7240627ea153c5dd0b720c4c2b982c302ae0c7c407819302960a9a18fc30505ca0c445748a5704ee27ea188c223017f18a416c949d0df21bcc3c486ff017d0c165788a1d28da2db2153c2a706220c145448d9916710c4653a8d9916550c1617283051592522453343059a82367c52b42a796762bcc5e58d4116dd06d62d982a70abe18140da42a7808642a486f9318836b18542b3855f0c1638820d0d1fb00ea158a0a0c1b50bbd04d62d98d9b01fe3f72082c17f09e903fe3e08ec480ab43dc17f874502fe16cc36e85f500aa181c30283b5247a0684335831080ab43dc3a285b30dba0bfc2fa814101fe0c140bf86750cee16e42e7852318664c640738c81026a2d741d383b9078248f42628055020a2b8c3ad8c7d27ee204a082c6770b6619d42e785231866242c0bf80231d3e041414382a727fe4352082c105026e4f640158c7a860b16cc36e874502fe0bfc2fa8141060a32cc011809a860b1d140bf85b3265a177c7bf8eaf037a143c28b809a84d305fc27893cf04d2003ca9742698b6642cc0bf93cf09e20e647628ccb0c2a09a433a86770b9e146c182931901ce32045f9879d176e2bb45d5848b230223f49b5430588fa19dc28d93cf0136203c571918084d342cc9e784f1067209a405a83050bbe1bc4188d43701350c16161871b19022fcc3ce90a516e109a6996952283630eec0d8417f82fe05649bd830502fe0564aa1860b0622042c30a826903be4b041798e21060e1d1409c8286826b1d1409a40f58bb203d433a86730562200c52a417f8b663dec182831308820c440bf8515091a144466d84f7075505fe2d98f7b0a3223fc18f817f0c79039e93480e7256a159a18fc3111c350c4e2e68f25252d0c4608590f684cb0bfc2fa80ff006609941e8822315e909966378ef3120e2bd457f826510a90c1630295430c6616cc7bd8bdb0ac207942af862f02161d142fa880320060c1401881ef05fe51fc58d81a0860b24ac19b410b8b6627c418283bb0216181c30486050ac2063c6b98515200618f418892c10db50b862d982e082170c1418985b313e20eec30a831f1d8a1454801863d187a4f1418886db02c6344c08586a50056177c2f2855b0b9e08a443f431f810633444384313877a16cc12743118b6653341b98d7e82170eec31e851519c630f408591830db50c162d989f10c2a14542468dd5278a3b3c2d2811e85e7012c5f842ef94aa3352170c8852aaa1592166c21312750ace1eb8eb12a590aa63cf85e70be645c2153c6150c7d007600e867c8547007433d429f803a1aa2143ceb300f50a0682387a1209d09f61d8820905de17dc2fc8557291e1272137c0ff0be9099658a84cf15e9098623d920c84af15dc09942518b2e154a0fec5b303f9091653491c6846f082c9c3949c846b10f49e142258c5e4f0c2e38ba6842b121ca948d3a840f13cc4724201800e3b0a0ffc59b048907b68cc873483b745aca0d41cb93ce16cc0ff8eff0592177a0d5c59f297d065e6f081ab04d63e1a0c5c18b046e090c7fe418b979240ba0c1c23b0486176476a4181a77e3a620bdcd211ae215d46c2416f841230c20aec62f060604a20abc5210a46344a094ccfd0c0e0e141c180f102520b2c6bf815d0cf2144c2e68d96825318cc2ce80330c5e055c15182130252088c2fa415d8a4239120abc63307060e14317815d0bea2c7458a85970412055c80182871f39057607881c70c6610ac5878b191b6213442cc89390a362c1433c805104fa0acc6cb4157978a2c2a07fc1091629029e2da80610aa102862368bdc80ff0ccc1a58157034e065c0cc9353288501ee03f807b133a170c4ef864f12da1e8c87f8ba3130501fe4e289df0c9e1e8c3ac888b139d01ee4ef864f0ca61bf403d807e81370c1c03e407f856a13d41b18983060a31d4a24407d8232077c0508e4680f70b8424685151226218432a8b3701fe04540af819480f3305c08c407786ee077a02fc5b3040655342a2856726263f748068235084e3d8a00ec01d00be188430d807680bf017c22e801c80ef017c00e80770856226c4438ec50a621d0a02fc05f0f5e029c38486c700f210ac00e4079803a01dc03d807f00f201f40ae8175106a145c0af858b278a31242d6860318c2317c239955d10b2088413f809a82bb4c0c45740a7814e05740b7817b003a04342d9818104fe0d920c0c6150b664f140c1818108c9060e27e83a2830316cc00e800f0c2a4f1403f80790a0638220bdc01d001e043403b807b00f2315c696923702ce36ea0b7c01d059e18dc03b8ef90a8e0a141a4834b0f49057600e85b3022e05740c7810c82bb0074007807f00fa405208bc5a51f5d029e3d7870926061bd400e821510dd017e3a2801d82de00740bd88c90fde029c02f884d02ba01ec03c81750d921b2c35986e9022e23442c48389118905ee00e816f0fde029c03d807902ea1b243ac9385119905be0b780a700be01e43f086f7109105be10282c5014e01e403e826f02f6072c0b787e482f7) (ReplayFast.packedGroup 6 0x942db852300864134149828d0c0a0c4c7154049838602cc4f385b7209a159c2bc85431aaa3bec0c88052804b00240b085b70cb60cd40e58025293e41342b3860b0c0a01240678cd905160b442ec809d017209a2067c5b7004a413430281610cb6527c2b3860b0092490c1688523013b49dc12d4049808e031c236811d09a9011e1228bb0804b16dc14185e50bbe11b401285410cd200942a08042804b16dc14185e508da177c32d801f0c2a235453480250c2219ac5d84025804a083c4f38d86804b16dc14185df066a179432d89e7004a02ec09185c7100649dc114940f0c1623548548130803f007c2db860d0ac20a0c921846d0c1e196c46a8a691762177c3898705008700240b090f7005b1d14132401f803e010c76285b713ce1834004879b0ac2058430a802d17720124306874505fa0ba4023807b02022ae415f40498b6e127c304831302c243dc69680cf0e8a0bfc08081b9050d010e00489e7004a0ba200fc60d11aa00240b08615225e369c021801f005a0bf430686090c8a00240b08ab91b160a6c24a402d8c1a182465c4009820a0024016809d0c1a012204ec32d13ce37bc5ef92af08ee11ec66489a2808706e413092af21ad00b60048105065a279c2db8da70086048c6968017005a0b9c2c6915f092237bc1c782ee80870cb40828009008603f42db8059017a027207ec7650b1e11ec5ef409d801204146d395290b6e01640638cd480b3369ca9491c680870cb42db84770a4a2f7c05c86090c1a0b9c69688d5200a15ea004c105065a05842db80090ac22354021804900b240143048631013a0e548648cf124ae03242f18279064d027617f8033065a18042c785c90fb602744468239250a42a479e409d8302223202cc009008601242db8561020a0cb40b0857b0e8a016404e8f7b01fa0a3c593832081fb0bfc27893cf209617d204ec32d0b6e07942b0828f072501660b08043020a15dca9c8c350aee121c86b404993ce08ac2db81e511aa0cb44f3916303ee0c841c983950b25010e00488d5077216dc0f285610746041419689e702c2010c6c785a10f0a0d7a021c3a31e15002602c860d00124fc4196860102ce34b2004c1050c1a150402c815b02c218142a186150c16363412a800900922bf4021404982c21d12021c16107ca0cb42db85f508ce083c2b383a700860f0c02484db09e24f3c14a82c31c1e08843ce847d0e3e03f404e422195da14745ea415b8c1a01649f8832d0c021814082815b1a5a31e462a828480b304140b085770c1a1504302861529f21504082832d0c1a1a84300860502c216dc2ef82d109ba088457e805884d702840df8cd4820b041430a880b0c1a181413593f109fe19da135c5b70c0a0cb4306860104d230f42a085430c1624b41aa86f11c562b6498c8167041a13b2134c5df0cea2f1c33941058b6e127c4f3916111aa04142e38b6a820b16dc24f89e722c20cb4801816121ee1d1417f85f5020a04241348b0b0c9e3022134c109164909962fa820328420bfc01982230cc62b4a100c5511dfe00648af814c83ff0c0c3df41d5991a05fa0dac1192829062e1a082d90e421bf43439192826b0d043268653214a1a1c1ef4117962205cc61140ff823a3e0205fcdff1bb208ec645405f817e43dc02f40bf971203fc05f8b8317122e1431183fa81ff14745bf40bf8eea017e3a28b8680ab18b409586ff0ec24454a7384c2808f4e9c00683d905f9003605f8745026a03fc0bf8105022e01540068339017e011c1d3813502fe062c3ab90e7036a2b6c52d805f1611062e08b800d067202fc3a281350e32062c0dac2230066069687b82fe831743dc531945515c9045e05f874501fe43dc2fa4055817e03fc09a874521ee015202fc2c51b65015617f826e801b02fc02381b50b6607cc09a80ff02fe18540c58023022e20849cd80550af654841cc946b21ca42cc80681370642196c285851b168609943178c6710c60754125820100be2bb400681fe80bf03fc09a80bf0316045c02a85b30af6011c0bf90e5216604dc1cc81f328d64034190865b0a16146c132882100462d0c3a28105036a18540d2805e84cb1d1413241a5a1ca51aca90939b074e18bc3088c670a72218c0ea824b040200340d28a03145e2924316848b0c9e4caa0d2c62907a229cc7ad89fc801b07444cb800d0b361f7a02fc18b022e01542d9817f073207cc023946b201a0c8432d850b0a36439405f90b3026e03fc2bd80232736208409a8745020a06d430a82e504ca18bc888861118ce16e429c81d504960b0c18f805f04d629d469289e480ab02fc07f85b3296601520c5c0ff026a02fc0da90f70e8a0bfc2fa8d3700661d6c19e822315ca367c5694105898a4f1c17f8269006502fe02385b302fe02fc317910d223a0c4c2118c570dca069498c8cfd02ad02fe08280bf0b6652cc02380ff247a06d409a817f16ba0a9c00785f5056a02742b685711ffe34742ec818a83073b6c65a856d03063b92153c2b507b509a62fa822316b22c5205fc17f04d206d409a80ff0b6615ec57693cf09e2027415382e5001e17d45468af50ae215ac2b68205017d0a9e02381b5026a05fc153426981fe05fc1f5911d279e13c4181826920b10a9e89f871684d3003c2cd85f484b70c4c0658eaf0bbe0ac433a40478b66159c2af860526f6185430582f30626))))) (q (q (q (ReplayFast.packedGroup 6 0x28ea05fd2f10df61d7424d80bf0916273205fc2d917020ec42c28be481472c4c1048bc4813b28c44e18c010b0a2c22049c08d0125025e0ef8cab0232314c10490da812736941d88bf680c30184046c0110e8901f629d853f186101b65928ded184d0186030862f00d501863178061181618bc60f848b163a0b6431985f50c3230c4327853f28a617ea030c0610c5e18cc12485f480c318bc31985f50a7601845858b150b2e0e7457f406189d618bc071862f00c201ae012800c80c3193c31786330bea2e54104859729750166307843f27aa5472023c04f069a0cac02c91e9008e45ac1a6832b009e232a02cc04f069a0cac02c8df70cea011e023854680b30d348b5832b1195013e02786130c5e47a46498c890f8e0d348888df701a6024c0bb83810656103c00182b30426092a027c00300c20164027926308aa02c491380970c5e013430990b9078a24642508f36809f013403080590c5e184c66b8871274e0ddc88888ad00d601b485b8a8f009e10bc2e78e1480db18bc1bc8c93049603ac7574061a8460ddc9d340598e0a0ddc9d240539bc2065c6c98dea8093084c0b64047870204a2016c34d0afe506c0ed8eba802313ac007802d0856004402387fd25bd011e1a68821065618dc181815d0dc100b6007801f0c6e0ad427a863707b5007e28a821f021500160ef8c4a8007000c00680050b660dfc00f90d7237211ec2e9401f8b66007c029804d08460dfc001800d000a4abc61085df0586157c30580c11af207cc2a281bf18f614e42418049031e080c0cf8133083a18544f480a316ae162408c89610dba0fac31b854d005a104c02381b50b4600043c5878d01a21c9c02c823b0542328c6bb8ca480b339dc5488e74808f104c02c823b030604f4720402d837611a48c38d990de604ec4b2802d12c5007e001800d000a007c0238631106e343a023c01f000a000c00685b3221a36b468792af018a30840a0401f809a13cc00f8003001a00142d98da72a460dec801401f800a000c00685b30c8a4e9403686070c0a11b42af81fd0a2a011a002c053000a03ec03e400580a616cc030837f0dba007c00180e70b1200141b58c870926046403e92c1011a027432280330c0e1b9c55a81e2813b16cc30a9288811b0014046407d80c2014c02685b30ace108c03e408d80a616cc1b5806106fe1b742c4804d098a000c006801f013a02fc0468ded0bc102fe05f896f0dea5214565952b14b502fe56a94111619027602985b306d60dfc36e8003003e045c0468acd14fe2972046c5b30c2a4a240844005800616cc0f9805300c20dfc026801f05a6003432d800500924dec689808d1d4a0594191408d800a014c030837f009a000c006804904062d8486d400580c2120c002807d800616cc029801f00c25534302864505964d640268567084e0dfc36e843a800b0184241801f00a616cc1bf86dd0b1201342628003001a080c8fb92c1020e4cd41d38005252a0dd4759943d006612e409d400580a616cc30a89e90b660184241801f00a6031c001818f03e635bc1bf8107074e1624960933523ee080c86b847508f2114c36e80e707d6013426282c3219a05a400281bb08d23664a1e8962800b05440d48cc1000a000454b80d505461114755852b1c9d001668f80bf26ce38d474d80051c3d01860308ab519b50186029805b89e6013202cc08d02f5014e2d980d700a6007c001954b05fa192c2118b5280a71dd400f800321ae0034aa740498b66159c21191c6803f007c021c04d2a1d007e00185b30bca1854475801f0846159c473855f26f64504960860b0c0a07d465f8fdd0261007e1bf8003001a3792001c0030c0a058457e4003803e16dc2b08003050605842f285df08de106c87b8d190ba5007e2db856100060a0c2f288d502c25442001c049008600240b085b70ac223541d3820313ce014c87b8afd07720d6430386311fba016486b8905003e471c56c8f4d2576000c21388bf0a92214c263943c80072bf42198641000600ca02cc5b702c22354004804300925444029c1e50c2a093c98a90e5078e0374486862f1a36435c98c80ff0a2630840b440498b6e0584024946115f9012646a84a502c2543a021c5b700c1000e001823b1a9d00b631487ca804b007c00489e702c216dc3a282ff004a50cc115896b044e458c47393c30bc623a4534903b201640fc81a85a7148d0096021820f02c2002417f8745003e279c2db8615005a0d64474903d001624b46c38025009208340298cb7156a144c28581630cb638ac0e58c430aa1014e2a0816105fe014c0d08d3680a70bfc81e803305a20d1a024cf7b00f900961ac805b0c6a261c012402d8012058400f93c3005a010e0b0800905fe1d1400f89e7293e4134115860b0c0a150c01286770d5e06f456c4025806617d41ac88e900b640f4482856f207d007e00489e700a6070c0df80c70172010c012801f0b6e0274706806109f6012410780cf00b234b403c810e819f18542a086311b1102760b087450086014c49681610012279c0628263038a031c012801f0c2a027406782290c6a0bfca7c805a819f279c2db88e719b20f84148916106d90276021805302c200244f380c5038a06e4059809d11ce527c47482ff22c234dc8fd8427131d027602180530b6e031c8e34053808616dc29292af0249010e25e80090396) (ReplayFast.packedGroup 6 0x17c1338039041207b202ec1b700ba00b4954405d8b6a01742f240cb8b6a325202ec1b722ea00b6008802d01120cc403d84f9279e0f2402e811900ce32a202ec3310b6a004401693cf09f20f24094807b0112058455b82a100ce358a008c2cf0b6a1794167805d01e6004202ec2cf005a29b402e80cb03fe0572065c9932296121a02ec02d059e16d41a683652a461f440748cd2805b54b406582cf0b6a1794198931f059e16d4241848509c2211402e88f10402095401691fc80bb0cc4094805d031a3aec7f540cb832e16d424c952d0b964c7c1eb848301960b3c19882011d4a069c7998a0d03ba0e8c307851281270d6c044406d804a007c327800f191a0d8c3d4877d16ce14f406b80890126133c03640d7803e0094007864f0f521df406b84c529da06b206bc01f27222182051c64f0f321f3c3e187710ca61c8411282650312099c1368cf50cce316c28e836f0b7a0d0c26780a30a65024e13681bb01ce037475c406d8f861dc49ca895b0311007e00f806d04c2043414a80d70125003e007810a832f003c0cb410f801e043a03ec00f00f9012600780488137003c04d42b9801e2c8a143c00f050d01ee007807a8313003c0c44095801e0252159c00f05c505560078154855f003c2fa42a9801e36f2153c00f06a10a8e0078c4e8543003c1d7429d801e280214dc00f1b010a6600788a6852b003ca684291801e225a147c00f11b50a0e00788de8503003c5a64279801e2cd2137c00f153509b60078be684cf003c5be4265801e23da131c00f13e509860078ba0849f003c553424d801e2a0a124c00f1589091600788688453003c5d24225801e2fea110c00f16c5087e0078c2a841f003c594420d801e30620fec00f168107ee0078ad283eb003c5a341eb801e298a0f3c00f142d078e0078a5282df003c558410d801e30ea073c00f1479025e0078a328127003c592406d801e024c60a806d003e53440b0810b29ba2fda049c5c300db003c592800f003e2b04a689488803f003c04680971742007c007806d18290236007816f0216023404980e716be461c37c86f30efa1c1c16385f50c664f0c3828b2506720c3c0a58515091a144405f94c881cf003c04b8ba1069a1c142fa82491649025e007808d149e2c9497886fb0d9a074404b8ac1049a2fda04bc00f011a039c1b18097004a042a073c00f164a039c0f4800f011a293c560817f0a2a003c16c810b1052082c96385ef0df21bec246877d0d9a1dc42ab83a711262182073c00f011a293c0e88b5f1a562c92046c00f011a039c6468c14811b003c0468c1501cf003c0c18b5f05b62884613408d801e2b040c18b5f127e0444136810a804307dc1158caf004100461818940801f00440868203001e0aa2008c2cd011a004400788ec8023039c046801109d61d1400791950f6a1dc449d81e3108a02b40e3915d0a6e0ae4a2241e38662452c3c2915d0bf900463a2931f002218dc0f185b9188e120c2428ea514d9078e49d82030856003c8ca87af0dea1deca4e8b0e81cf0b34073874483ab0c0c0194193877616cc526418f87e20ffc68a82391a6905ee31782250e0a4f0c2e382bb02c6063c3ec847702f5011614880450325042e03d81d5021507861a6944283ab07540cbc16b032d07560ea802316a907564938662832f07ac2da8196839704c4121823f229232620e1c65717dd00e65c781c317162dd432781c500721ee20e2c53d0c9e06ec31881c5041248920e2c3b1075a017c32180888387000c0ddc745172104460ea8110817f02fc54341b9817e3d2a0dac0bf130d06a605f8ce8834302fc67f419f817e17420cbc0bf2831064605f82ae831f02fc0f3418b817e0dc20c1c0bf191d060605f8b7a82fb02fc693417b817e1b0a0bbc0bf18cd05b605f890c82cb02fc18b4163817e41d20aec0bf105d056e05f87e282a302fc9444141817e4f1209ec0bf03f504ee05f93e2826702fc93c412f817e42f2094c0bf0cb9049e05f8610824b436ca248e26824718b4491411da86a2c3a087c2db16c5042e58e8c1f0b0a2912083c4d318b504061048aa081ff022417a828108d60e7a07ed1971b3607dc8b08211016a23ea07dc2d32aa103c639e887081d746ac133830c80231d14537808909ce24ec1018011085603ac3fa8b1e81d724ec101842b25e61ebc37a94b7293a170c58240e7817e0ccc2da941880cb019404440e3867e049a070c0bf101503760e88d25081a448a067d4850ed902fe05f80ce81ab15c414c40cf924a184c30b82b4817f184c18140b181e2078204fc9f50df50226044809f017e033c1ea83f4813f02c406a8bcf15e2027c5b682e501af062c329409f813e016c044409f81aa2bc40588bcf017e2bb404f80d7188204bc59c40d781aa2bc42c28a1c81ab022400183f50b2e0b943dc40b18112000c05840bf8cb2195c04480bf019f082420c40bf9c1a0fd2044c0bf0112003c17287c9082d02fe215808881470a7407082a281132bd404482e5217e0b6469c8a8c8113022459e82e526dd02265e88009016202245ea8b710146057c28b86c10a360b943cc87cf1f062bd2051cbd10012022405883f517560b943d187590fd22edc6b2851b02f902261fa8bab0b862edc1d780890efe1e043ae86fd25ed02767c788071a11024e05180930139028e04e8097009a131405180bf1bda)) (q (ReplayFast.packedGroup 6 0x3b4013890b005e00ac03481a9026e2f0c9ed90b902c2035a009c01300d20054225822c802b004c034822f0c12005432c88ce802b004c03486dc8027060c00a832d00260d5403591cb00f2176407a86790c1237ba03cc32d0b6a0d5400480b300d2177c2a885b9048e01f4a11807880fb16e4034866b0c8601e6157801f00fa160a035c01306aa01160308368802b004c0358015008a196c53d4045818a011496b824a80d7004c1aa85d90cf2176c05c82690c1202cc062806a802b004c1aa80b3018a02e400a85db0bb209a433c860900d702841948f2101f100560098355002a18bc88680c1284501161aa80c519ee06fca16401580260d5406280450cb633dc0df8015285901168e58429084a008c0ed83550166031405c8015008a19dc05083290c1e12b404d40458c0e12b4030401583b6031496b80dc8027005405d85cf08960d4c88886070c0a018436b801f0a2a346404080e12a863ba40358c07058201140d18259007e004a035c5cf06a619e488882ad030a084c15482ff0a0e3072022c44b0c0a0184aa186d70a2a038430385cf06a64444160825910f6029200ac069002a30cc044808100d616d408280e10106548c2ef80f301d203bc2dc87f70386091c101804500f20abc00f800f0b2a1dda03cc203011201a4317910d2846498c0c1839100f213fc042404581c216d4a9180e90386080c3fb8247065a05342ef85b901de03cc082808900d219b402e9321063244345028085014e011403cc09900f1029e48c81768133026463e8a40813302f43bb4085811205ac04283c515a206e48e74085894e129456840839aa617644a5805d0cf102061a6804728362ebc689406ba1ee01aa03cca251486292450a81b312ad01ae00a8c33011201a4157801f001a003c2ca82a92979005602c801500d6007c0b9829080d718bc88684291b290166082832d11510056042808303c21c6c00a400b80160abc00f800f048a0a4429f8236802b0054013824b04060864001801f181a0a42027c2e90a96049a01ec21310c621b41e98c990476395a014c06b0c5e000c0348c3d0152016405380ab0c8602fc014858d0a2e01e4040804f1a260ccc2b482130e4a00f475a84850bc603dc33880990f2250da040d0f700d501e600a88710236445a014c06b015618bc32180a7000601e408580150052020400588710d560f34756873b0002111c750410b80d618bc05580bf187a042c2428eaf22223ad487b410b82ae02fc03580ab02c2042c2f1867121ee013c3d8410b817e01ac3178c3d0bae042c888416199aa126487b4157817e01ac05580a70c5e30f433b94eb17821d9c08586571fbd02fe035862f0a4630f405c80b31d8e43da055c06b0c5e4434034806b0c5e016461e8003015602fc88887670216178c66b821310fd042e689932e817f01a4035862f09e612340538cdb0ce202ac2e78c3d1006000c28a851102fa370487b40af827a230a055c06b04ea02aa053c62f017e118a02cc06b0c5e01a405780a700b206d494d40a780d6029c16790f6814f02bc03584850152029c19890f680b302bc02c806b0006022410a83c501de081a05ec18f1a2d02be03583d721ed0166035862f000601a4646848d0a2a09d40be83a50a1a016467140aba23a01aa054c06b0c5e30f4042819f04362a2c24685b504a602a4a11852309f638ac9229243010a18bc6198c54815301ac317821b151602140f88afd0c5e30f475a8cd301d20f5a046c2db05b207ea035c06b001e08240078069055e281c007885f230e07ea043c30309ee282c7cd40698b8e0234382808724c208d41a78069069a18cc9e185e308da2e9c0d087d902c5021e2e3808d10f21ab404685c70bc6042c01380150432002c05e80af010e02040428083011a171c24385af180e02a442b8245242a149c0558423096a1702094d44903d5042e0468705046a171c10981a50216269415d8ef48217069404493a50552003c109859f1f39023631985c7011a4fe457e408d85861c1419c808d003e193c93090a5050502369e18157011a2f4c76285c70e0a4f0c6ad800f056218cc11a85211902084c15491b70216086c00f800f13de007c1d3842f28a20c1c60e410b803e193c3828339030604a417f8f991b9611244f7408d858608d49e1808902163b140ab85211c5605ec00782a90e0a0ce4046864f02c209bc0948271030607f20b0c3ad13dd042e2e380af017a121c2ee800b017a02bc38285b50b661b9487b801f001e0a64a5e405d83d20584016832d0b6a0174085828d05920c9c12b860f06360e8c2894161865a16d402e810b051a0b4414981968217017419c802d0406007c004864f02c2042a0c6c47f0111058619685b51a8d042e00781292182058206bc2ff050d017602e810b04f60c740c68009065a066428c802d0672007c00782c30c9e429406b419786aa018412d418d8012042c16882c3003e193c18c832d067200b42da8129031a02240cb81a729660c020d3c02d0c9e04a40078799214a165c3e78229055e199c0e241978012003ca5f801e831b007c004800f075a28a42cf800e821700240858089001e06ac00f416180be480c04b4129831247d4133410d818e17244d2410b803e0024007853d063a0adc0428247003e160c2dc85e30b5e121452a86c081bb0bfc77a404584fe085c025804481af) (q (ReplayFast.packedGroup 6 0x4ec658406f8e7a0cac0368bdf0b9229dc0868f6f06420dd460e404ba8a214042c98152805b00b414d808d1c15012600e800d00220aa41098086803b00542d9800d0022527c95e804911ce15040f280fd258240145b580d70c0e17248c1801c805b00340088015049205bc01692bd0b66527c0a1820312de0f2c0f5402d801a0044007864d0ca61bf442f81ea803b14546814015805a0054006801d00de4dec960804b00c20452037c015001a05642d981b107ca002c06e82af00de34cc0b7406f8102282c03782a709ee3e9a037cd330492011c0c6852f0eda1dbc37a876312220bb200ec097002a002c00685b3012a0ef41e181f32a9a151407d8fdd00de548c45a825d0039025e00a800d0b6602541de891f05c2035c00ec015001a002c2d98095077a012407d9523001a16cc7bd8515091a0074643815125760a1a04acdd500190056006800b052a0044157800f002a165c15740318062059c00e406d818a44b2023c51d02dd00360058047013a0a6c006802d0129011e08c804709ea0ad47298c59054644e414e4047801a00b435d800d005a1a1427a82b518b2302415c400d808e025c036800d0ca21ef438393730e320b6c005866301360834075824e8137198c32887c30eba1ef438393730e320b6c0058451043e03ac0b740978016026c04e81f501420882006c00d008f002c114864d00be1f0c3ae888b007100360058047013a00340fa820d05b60cfc04b8b4f049d025e005820d067e2042006c00b008e027404b85b5066a028c1d8800d001d028e14d822501c607f204bc0470016027414d83a7012e4a3c331810f014304b41404097840651bc1544047801601b404b80471a6617cc05084c70f1d011e0058249008e1f5c0b740a18c9a087a04bc06d049e025c005820d0c9a1e6438c81d1235901b60058009053601b49b781f480db002c004829b0f461d64724888b0501017602e80a1015e352a02ec0b31aa1007628894c90a19002600e80e1052a017400480a30c1e4fc40a580e90ca61b3c03694390071028e14a801d01c2002405180e9812e04b407340a38f861dc432986cf00da028c07792cb03a2146c07440ef9812017a051c0a3007103a61d181710296144a051c135099901b632987210f7a424c28e8cf50b7201b44ca81d10a9d01b6692913900bd007600f8295001201b4051801d03cd038614a9449041d037614d80d78a2a050206ac00b200d02f63909486813b0024011409983ae36fa004c009001e007c29e851702be0cbc02e83230c1e144421b85a880eb3a6404c8e8f22863a4405080af193e3a4c07780748133022c0428e931dee3a4203ec09d1f5a02a47d4405380a63d647b080a119d9014e02980a9015e33ca029cceb014a3d72021c6310a82164c6e18126805700ac0218631001644346e184a514d2144461485150a1500ae1d3807d01320efc00790a9001602f466c80530056084c247864d189a08940f18091049100ae008802a80a70824007402b80160bfc0158217116a089c0fb828b00a60a54094402b85fe077c01540bd813214642418423001629a448984a31762142a04cc07d011e003a03ec043257a3464a4f90a900fa23d40c9858f0bb22b7a03ec043257a012466c91cb0b66527c1e190a9001600b410892c103de075411c823b03262dac95781370bb234fc4488fc70565010e02182af0132010c15783bd00f9010e02180c10179034628e82d902561fe2060c099011e045c001800b185e274c620858516a21b5c52040bf8b2e2c3a05ec0030176010e2118042817702640478b18816702a482b40b18a3a050c965408987da0222057c3f7011102ae1f9808881530fe404440a7880a0222052c411011102861ff808880cf019c04440998b360222047c59f0111022e2018088810b0fc4044408388160222040c3d1011101fe00c8d54804f000c013406b83ae01fa01dc00b007501a622f840e80c3000c08840598016549a024c00b050900762da805d00160cb432986fd0d9e446486d82df05ba17dc16b820327e236343a6814b048e007c147822902e205d428f930b0392034404785bd0b7e10e400e402b8056371409c8286808f098c0e8824c808b509c60388e2805300a4475804c80533334214950e802b003c29d82a92971002e005802880270a5c044400d80060092005c013001616d407080590bba17942e68e2b06aa1454022400b8016003403086090c0e004c28a8d65002a29ec337866b0bc64a9c07682a4801701a4009800d0c5e01840bf800b0c0e14546b2801514f619ac2f18d13284e01aa00ac45911ad0036034800d002a012432b80470301012617e864500920abc03ec597001d005622580130626179403e87ed22aa320403480150c1e02bc03e800d21ee01aa03ec0130bca112c1a68cd123d20b4ca3a826a80d7084c17f88b4802b01a40d48013002a3ddc6b9800d042601a446190f705520bfc7ca8f9d01aa00ca013c02f0032022c85c4015804e112c0098069045a003400a867323d24a5c33b835500d6179464082fd00f3084c45a406b801a084c034844b045a175c17e8ef4802b003422580270026008c00a8355069a19c42f180b12a963204017802b003201a40d4813717864f6c85c83cd0c86035a00ac67500d6196400a406b805e006419081651d39005600985e5001a112c19582d522aa) (ReplayFast.packedGroup 6 0x1934001802b004a2f845fa8a928057193457d8bf514b1009e52d85ab1551005603184e50396090472d400d8cb2196c006400f8702034c47a8130801b0014003804d031605441b594ab248a0df42798007023200340078469039a34a2007c069000e0464098800f002a1394121823f19310056a108213258207bc74193b4801f04c40fb8e8b193a3a1c74082410616396c71892c1228e05a2006c007001a001c08c82d925e21bcc37f800f1456253c091821d0261003e00292f10df61d7437986ff05b2001c08c804d0c8213149dc849b0912122c5048131043a04ec0ad82f7069e0d1451f400d93fa27dca0889fe800f170c002804d09de003c68c8005002a0134277800d004e003c1f080430426164c07895550c82128409d858f0062001c125400f800a003402684ef002a555432084a1001e00b403b838101a601a4015813b049500b6002800b004e0034026800f000a13bc254802d2176214466d402d800a5554021805304260f4c016813f011e3ea468480a91f5900b60338c98804f0034007802700763364016403b87ae009e002804d09de00348a180152aaa1904250800f004e02e4018802b008e0b0c1c08053000600ea023c027018a00c406380588063001402684ef2395009e002800d009a13bcaaa84a5004e0dac11885910bfe001402684ef001a0054252836b0b220cac8a195550c8212840078031058647841ba8053008e00ee1e9803b00f9011e1dd83c3226e2fb2018c005009a0034252836b0b2208c4002804d09de0034aaa824a80574b040978942804f0014006804d09de005432084a10012009c48c802a805b0014026800d094a0cc400185b5059e032c0ae807e802b0074002804d09de00342548074801b001402684ef001a4efc03888eb00e6201c9c58019016a02dc00a84b318ca016200ac005009a13bc00688071ae90036002804d09de003c00686050c62190406f80130cae196c2af859d00f1004e02380fe801b001402684ef0c8a0034195801306f60cc40018c07042621fc15e848d0275004e0278048801b1454002800f009a13bc00680312176012c1cf400d800a491400a800d000a0134277800f073e002468c8b5302ba1754109802d04950036002804d09de003c06490cd08d611bc009802d0b1e00240ae804704260f4c0068d08802b00140079245002a433402e8057177d0176002804d002a13bc027c0312176012e23b8cda802b001402684ef002a0122016c005045a04ec305901c802b002c002804d09de34648e5916d16a62cc2007c005009a13bc1998519001e00b432087f1002a031c03591cb00930684018c031009201848384049809e020c0428d6a806300c4052808b015e3572018c0311ace02246b84015800a01342778519066600b43f88641001e0054025805d0092018404480a71ae1018683c80ab1af50126002804d09de00b4320804880bb359c83880a9009241b2025c005002a01342778519066600b43f88641001e012c02780a5015e01246ae4051827a286a027cd61047609041218fe71f42465c812404b800a01342778519066600b43f880150c82020c042808b1ad6012636b90bb036a497c66d40158dae001400580150a320ccc02684ef1a3204cc1b080c2802b002c00a4047800a000c01dc0c10175005600780151ba900c605380a920d900b60028519001e191430384b302260ccca30802d03ae0e141c581bd05120662016c00506664e9c0168b9b01be008a016c0050a32003c322860709664e9c00a400f800a14641999245000a00b400785190666013425492e709de4eac36b803b256a067401885e30b92172c04c403194d2040a016c005000600b2007c005001e0134254851906660e046fc402d800a013427790b91232003c32084a10dae00ae0b6804e801f001402684ef274a450c9d38519066612a43f880df0056003c09986d729ca34640e08308801f0174007904e805735446a4802b00b90096002862d02560b6402684c51e561ac4380814512620be200fd485019900769d28004802335147c9823d202d003e0529048801b3ea40558fa48013000c002c005004a0022002c011000a099c0088005001a00e41418009001608a4030801f003900160068515091a003c459800b0022007c01682250492087c0aa81e3028606340488005250d00b6007801f005a193432986cf01260acca3c80e6805b1934007801f0f321db40168011001e194c390801f235a06340c4402d82de02c4131401f801a145424692770012550c0ac85450a8603948998031023d003e0068515091a49dc0308009808e002c008800900f60124326800f0016074c0168107003d011e024864d001e01ec0258ac3008e53b2025c07b001e012432686530e42074c8d6800e8093002c070402da726003e008800b045200b40048279001e193420a402d801e004400582290c9a0934016809d04f24e3c329402d8022003c133800b045200440f3824d0c9a00e422185b9005a11f4105874b04ed00b600881e7049a004401c851d0c9a448c0e4828f039e110c31290cb055602443e18749089a118414f873f275e0ea432986eb0f9a45ba00fc21f067e0a0200ec18d012500460058010802b123428a817903b20144288806d062900460068011002a007402482a9042600b4195801f0096336c0368515091a2ec403786090c1a)))) (q (q (ReplayFast.packedGroup 5 0x1c01189c7161a28d42c28c04801b0e9c0158035000a006c0218003001600f40fb8023001a001c08c8015070e02b4007802d0d76397c39780268087010c01ec01b0046003401e860f03ee00546b74043800a010c00d8023001a001c08c804d098a222c00a94110ebe0e1c23486b70dfa071c007814909ca09041784043800a006c011800d007a183c24481f7002a0c840018042802b001c01181192292005427281cb1939010e002804d098a126c3af8d91008500f60028023009a006c320805101a604ea01ac005003607dc011800d009a19041ba91970322509c244860f14a20c8401a8005009a1314167803d05e21bec3ae849a807b08241028048806b001c00582cf169200b486d402b800a001c00d8023023200ac1c08003059e00f2015c00700460e32014c02b00090096002804d098a389c01a802c804700140018029004600940924023800a001c0148003005a002c0118b610cc629aca448aca80530014001800707ae54b401482cf008e17b49008130808f001416783d70052255443b402d800e0402012c0050be617c49c1804c8037012c0028025000e04640298e91009a0074027801b008e002c09084bf1d2e369c5ab8e4701b6109c91880df005a0f4c72e404b800a013401280070232013c02b80330096011c24584c509361d7c35b8e1d028e06bc09c823306624b0472e4057803a053a029c005009a007401280070232013c00d8421193e3a64121823b1d0a509c019404f800a011c025848b003a002c02684c509361d543af90930ec21bf40ca832b0b3a00cc97893b912fe261467a851d0aea1302025c0070016012c4e38025008e046428e8e9700da007400389c112f208b4084404b808e009400381190016012c74b851d146a1614586404b800e00740128119001601b45ab822d1c8e07340254047800a009400381190006037c10985591cb9006e023955511d601cc0388e8f1d2602dc00d808907c63a42025c01d004a001c4fe8109145d012655594111ecd011e0338c9e80872cfc13e8b4a8077474456a403187c60192016c0051b421912015c00700b5009600293a50006002c199804d098a191406f861900560094016803b008600c463189dc80870014003804d098a318c4e3403b800a000c005804d098a318c4ec4031800a013426286ec805b001c4b289bf13a2045c4e4864d04160ec45d44025800a037c9d280030b3a084c01281170212047405f8f9c804b00149d2859d0066037c0018213000e00947138f9d178a2c1c58285710ade0942015c00b00562fa44de8025160100ae0028007274a000c326802b136226dc4d989b512ee122c5da402b800a) (q (ReplayFast.packedGroup 4 0x1c00488b5045a08ac0648d19005e42e40184007801a001c01f90df0025001e000800d11d6454c00380ed003217740268517008d006632b8659009d001e0008007001a004c00c822b1de9004e47580d52169001e00491530082084c8fb83350e2900060068001006e001c00e800d000200dc01584a9094e004a015c009001600040158eb3008a084c2da9185007a00b47464045916a00ac759800b003a32bca1385e9284208ac00881f9008a00f2000c00900010126657942728420042000c01d0056046472380010092165c74c400580aa0012000c001085901469d38004809f00040cd404d800249f2025ccd7000901260008356808f0f3c0024043a9d2001201ec00101b100e63178004806f13bc00240358002017a016c00106b100ae00081de805300044cf402780022662012c00115c1008e0008ae6803700045cf401580022b1a007c001007100363258004800f55549df8dd480070bf4000c005009a1314000800705b2000ca1e82eb001e1bf412f4007800e000e00282030002000c0238024800f0014011800700020134262943d05e2003c4bc89fd013e2c0a000c01500160014014804d001a108464b88eb22a6001c01181190002000c1eb81870426385c7338e6304e600da00ac005009a0034475864d00060f5c092400f8016) (ReplayFast.packedGroup 3 0x340098037000e00ac008c00d002600dc008800f006a0014005c00b0045001600684c5000a00a4013804b0211001616c862d091604ac4458f2b0eaa1c0400282fb0446006a008c013000e000401680110073074c028800d002600dc01c81171bda304a01cc2d9000e0004315822302122014a13942100420cec01d8cba8023002c4ee8109195e509ca108021007a0042016c02d0063002c4c2402d801a00dc017802d098a007a017c00b1619007e0e9888b178a007c3af823d017900b658b8b0312f600e426f402b8c9a1474007811700322c0c6ed897a8033088c1a080490065004e00080090026084c64680428027))) (q (ReplayFast.packedGroup 2 0x848498761006613042ba8cf50015001e009801b001a00dc0088019000e270408b80d1007100660068037098a00bc4bc864d29d9004600d800d098a007c08b800712f6033c56e4007800e0064008401f8036007c24b8010803f0034262801f00620034262801f0c9a003424584c5001225f4a6289768037) (q (ReplayFast.packedGroup 1 0x22745e64001803a00040068013006e006c003800f006a002c16c93fd004e001408482230cbe008401e87028017003426280250c52504444580150eaa) (ReplayFast.packedGroup 0 0x18009000204e4a128017003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33183 : (runProg 6 (evenMask 217) (s33183,get4 s33183 0) p33183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h20 h26 h28 h30 h46 h48 h54 h64 h76 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33183 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4015 u76 76) u107 107),(R Z7630 u116 116),(R u1 Z4 1)⟩,⟨Z859,(R Z4960 u91 91),Z859,Z859⟩,⟨Z1829,(R (R Z5757 u107 107) u117 117),Z1829,Z1829⟩,⟨(R u121 Z2952 121),Z7008,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4334 u91 91) u107 107),(R Z7844 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5243 u117 117),Z1112,Z1112⟩,⟨(R Z2053 u56 56),Z6715,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3326,(R Z7107 u10 10),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4571,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5463 u91 91) u102 102),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3574,(R Z7288 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z686,(R (R (R Z4809 u76 76) u91 91) u117 117),Z686,Z686⟩,⟨Z1649,Z5611,Z1649,Z1649⟩,⟨Z2656,Z6880,Z2656,Z2656⟩,⟨Z3783,Z7508,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,Z7701,(R u65 Z26 65)⟩,⟨(R u20 Z924 20),(R Z5006 u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1853,(R Z5806 u107 107),Z1853,Z1853⟩,⟨(R u57 Z3022 57),(R Z7046 u10 10),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4372,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),Z5271,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z6739 u10 10),Z2164,Z2164⟩,⟨Z3384,(R (R Z7150 u10 10) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4619 u107 107),Z493,Z493⟩,⟨(R Z1495 u125 125),(R Z5501 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2441 109),(R Z6816 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3619,Z7399,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4838 u76 76) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5648 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2686 20),(R Z6897 u10 10),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3830,Z7541,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z986 20),Z5042,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5990 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3107,(R Z7069 u10 10),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z328 71),Z4419,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,(R Z5308 u117 117),Z1177,Z1177⟩,⟨Z2210,Z6757,Z2210,Z2210⟩,⟨Z3447,(R Z7192 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z555,(R Z4720 u117 117),Z555,Z555⟩,⟨Z1560,(R Z5540 u102 102),Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z6837 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,Z7437,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z748 71),(R Z4863 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,(R Z5678 u107 107),Z1754,Z1754⟩,⟨(R Z2848 u56 56),Z6935,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3875,Z7582,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4235,Z7787,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5218 u91 91) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z6270,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,(R Z7087 u10 10),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z344 7),Z4467,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5438 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z6780,Z2256,Z2256⟩,⟨Z3524,Z7224,Z3524,Z3524⟩⟩,⟨⟨Z637,(R (R Z4773 u76 76) u102 102),Z637,Z637⟩,⟨(R Z1605 u91 91),(R Z5583 u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2608 u116 116),Z6858,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3716,(R Z7481 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z4900 u76 76) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1813 u107 107),(R (R Z5719 u102 102) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6972 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R Z3983 u76 76),Z7601,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4030 u76 76),(R Z7641 u116 116),(R u1 Z13 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4970 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1833,(R Z5775 u117 117),Z1833,Z1833⟩,⟨(R u121 Z2957 121),(R Z7025 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R Z4350 u91 91),Z247,Z247⟩,⟨Z1118,Z5253,Z1118,Z1118⟩,⟨Z2083,Z6720,Z2083,Z2083⟩,⟨Z3341,(R Z7124 u10 10),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),Z4583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5469 u91 91) u117 117),Z1447,Z1447⟩,⟨(R u109 Z2339 109),(R Z6804 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩,⟨⟨Z691,(R Z4814 u76 76),Z691,Z691⟩,⟨(R Z1657 u128 128),Z5616,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2661 u116 116),(R Z6885 u10 10),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3789,Z7515,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,Z7714,(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5011 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1862,(R (R Z5813 u107 107) u117 117),Z1862,Z1862⟩,⟨(R u57 Z3032 57),(R (R Z7051 u10 10) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4386 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),Z5276,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z6744 u10 10),Z2177,Z2177⟩,⟨Z3390,(R Z7158 u10 10),Z3390,Z3390⟩⟩,⟨⟨Z500,Z4687,Z500,Z500⟩,⟨(R Z1499 u125 125),(R Z5508 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 Z2461 48),Z6822,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3644,(R Z7409 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4844 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5658 u102 102),Z1718,Z1718⟩,⟨(R Z2740 u54 54),Z6903,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3841,(R Z7550 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4195 u91 91),(R Z7749 u28 28),(R u65 Z68 65)⟩,⟨Z1032,(R Z5047 u117 117),Z1032,Z1032⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨(R Z3121 u116 116),(R Z7073 u10 10),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4431,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),(R Z5419 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,Z6761,Z2244,Z2244⟩,⟨Z3454,Z7202,Z3454,Z3454⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4734 u76 76),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1581,Z5550,Z1581,Z1581⟩,⟨(R u121 Z2548 121),(R Z6841 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7444 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4870 u76 76) u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R Z1761 u102 102),Z5697,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2857 120),Z6947,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3879,(R Z7586 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,Z4248,Z7798,Z163⟩,⟨Z1079,(R Z5224 u102 102),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z6363 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3235 u64 64),(R Z7091 u10 10),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4506,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5443 u91 91) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u48 Z2260 48),Z6785,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3531,(R Z7238 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z646,(R Z4779 u76 76),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,⟨Z3756,Z7490,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R (R Z5724 u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2939 57),(R Z6980 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3994 u76 76),Z7608,(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u76 76) u117 117),Z7673,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4985,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1837,Z5781,Z1837,Z1837⟩,⟨(R (R u121 Z2964 121) u125 125),Z7035,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z267,(R (R Z4356 u91 91) u117 117),Z267,Z267⟩,⟨Z1126,(R Z5258 u102 102),Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z6729 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7130 u10 10) u28 28),Z3355,Z3355⟩⟩,⟨⟨Z473,(R Z4602 u107 107),Z473,Z473⟩,⟨(R Z1471 u30 30),(R (R Z5476 u91 91) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6808 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3596,Z7332,Z3596,Z3596⟩⟩,⟨⟨Z696,(R Z4826 u76 76),Z696,Z696⟩,⟨(R u1 Z1666 1),(R Z5623 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z6889 u10 10),Z2665,Z2665⟩,⟨Z3803,Z7521,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4087 u107 107),(R Z7732 u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z971 20),(R Z5017 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1868 u116 116),(R Z5858 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3046 121),(R Z7057 u10 10),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4400,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5283 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z6749,Z2186,Z2186⟩,⟨Z3433,(R Z7167 u10 10),Z3433,Z3433⟩⟩,⟨⟨Z515,Z4703,Z515,Z515⟩,⟨(R u126 Z1541 126),Z5515,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6829 u28 28),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3651,Z7418,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4849 u76 76) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨Z2745,Z6919,Z2745,Z2745⟩,⟨Z3860,(R Z7562 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,Z4207,(R Z7753 u28 28),Z88⟩,⟨Z1046,(R Z5053 u117 117),Z1046,Z1046⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6103 u10 10),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7077 u10 10),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4447,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1224 120),(R Z5426 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2248 48),Z6767,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3471,Z7211,Z3471,Z3471⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4742 u76 76) u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1589,Z5572,Z1589,Z1589⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6846 u28 28) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3691,Z7457,Z3691,Z3691⟩⟩,⟨⟨(R u48 Z774 48),(R (R Z4875 u76 76) u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1773,(R Z5703 u117 117),Z1773,Z1773⟩,⟨Z2869,Z6956,Z2869,Z2869⟩,⟨Z3883,(R Z7591 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4316 u91 91),(R Z7810 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5233,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z6547 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,(R (R Z7097 u10 10) u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z368 71),(R Z4534 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z5449 u91 91),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6790,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3550,Z7244,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z4799 u76 76) u91 91),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1633,Z5596,Z1633,Z1633⟩,⟨Z2623,(R Z6867 u116 116),Z2623,Z2623⟩,⟨Z3762,Z7495,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z843 65),(R Z4933 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5742 u102 102),Z1821,Z1821⟩,⟨(R u57 Z2943 57),(R Z6990 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4002 u76 76),Z7615,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4047 u76 76),(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4990,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,Z5788,Z1846,Z1846⟩,⟨Z3018,(R Z7040 u10 10),Z3018,Z3018⟩⟩,⟨⟨Z284,(R Z4366 u91 91),Z284,Z284⟩,⟨(R u7 Z1132 7),(R (R Z5264 u102 102) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6734 u10 10),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3376,(R (R (R Z7135 u10 10) u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4614 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1484,(R Z5494 u91 91),Z1484,Z1484⟩,⟨(R u126 Z2393 126),Z6812,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3615,Z7340,Z3615,Z3615⟩⟩,⟨⟨Z702,(R Z4833 u76 76),Z702,Z702⟩,⟨(R u65 Z1694 65),Z5641,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2675 20),(R Z6893 u10 10),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3818,(R Z7526 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4103,(R Z7737 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),(R Z5024 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1877,(R Z5865 u117 117),Z1877,Z1877⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7061 u10 10),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4408 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6753,Z2196,Z2196⟩,⟨Z3441,Z7179,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4708,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨Z2507,Z6833,Z2507,Z2507⟩,⟨Z3665,Z7428,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z5671,Z1741,Z1741⟩,⟨Z2825,Z6926,Z2825,Z2825⟩,⟨Z3866,Z7569,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4215,(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R Z5211 u91 91) u102 102),Z1060,Z1060⟩,⟨(R u7 Z1986 7),(R Z6155 u10 10),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),(R Z7083 u10 10),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4455 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5432 u91 91) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2252,Z6773,Z2252,Z2252⟩,⟨Z3503,Z7218,Z3503,Z3503⟩⟩,⟨⟨(R u109 Z629 109),(R Z4749 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1601 u91 91),(R Z5577 u117 117),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6853,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3710,Z7469,Z3710,Z3710⟩⟩,⟨⟨Z798,(R Z4893 u76 76),Z798,Z798⟩,⟨Z1790,(R Z5712 u102 102),Z1790,Z1790⟩,⟨(R u120 Z2914 120),Z6962,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3966,(R (R Z7595 u28 28) u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4328 u91 91) u102 102),(R Z7825 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5237,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6639,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7102 u10 10),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4554 u107 107),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R Z5454 u91 91) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6795,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3568,(R (R Z7255 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z679,(R (R Z4803 u76 76) u91 91),Z679,Z679⟩,⟨Z1640,(R Z5603 u102 102),Z1640,Z1640⟩,⟨Z2635,Z6875,Z2635,Z2635⟩,⟨Z3776,(R Z7499 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z4953 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5749 u102 102) u117 117),Z1825,Z1825⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4010 u76 76),(R Z7625 u116 116),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4016 u76 76) u107 107),(R Z7633 u28 28),(R u1 Z5 1)⟩,⟨Z864,(R Z4961 u91 91),Z864,Z864⟩,⟨Z1830,(R Z5759 u107 107),Z1830,Z1830⟩,⟨(R u121 Z2953 121),Z7019,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4335 u91 91) u107 107),(R Z7849 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,Z5245,Z1113,Z1113⟩,⟨(R u120 Z2062 120),Z6717,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3333,(R Z7113 u10 10),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5464 u91 91) u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2330 109),Z6801,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3575,(R Z7290 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z687,(R (R Z4811 u76 76) u91 91),Z687,Z687⟩,⟨(R Z1654 u128 128),Z5612,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2657,(R Z6881 u116 116),Z2657,Z2657⟩,⟨Z3784,Z7509,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4071,Z7705,(R u65 Z27 65)⟩,⟨(R u20 Z926 20),(R Z5007 u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1855,(R (R Z5807 u107 107) u117 117),Z1855,Z1855⟩,⟨(R u57 Z3029 57),(R Z7048 u10 10),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4380 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1143 7),Z5272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6741 u10 10),Z2171,Z2171⟩,⟨Z3385,(R Z7153 u10 10),Z3385,Z3385⟩⟩,⟨⟨Z496,Z4675,Z496,Z496⟩,⟨(R Z1496 u125 125),(R Z5502 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2443 109),Z6817,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3620,(R Z7401 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z4839 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5649 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2687 u56 56),(R Z6898 u10 10),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3833,Z7542,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R Z7742 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z989 20),(R Z5043 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,Z5995,Z1925,Z1925⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7070 u10 10),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4422,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5309 u117 117),Z1182,Z1182⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨Z3449,Z7193,Z3449,Z3449⟩⟩,⟨⟨Z564,Z4730,Z564,Z564⟩,⟨Z1563,(R Z5542 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z6838,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,Z7439,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4864 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5679 u107 107),Z1758,Z1758⟩,⟨(R Z2850 u56 56),Z6942,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3876,Z7583,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4236,Z7788,Z141⟩,⟨(R Z1075 u117 117),(R Z5220 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),(R Z6311 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3232 u64 64),(R Z7088 u10 10),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4478 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R (R Z5439 u91 91) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2257,Z6782,Z2257,Z2257⟩,⟨Z3525,(R Z7225 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u109 Z638 109),(R Z4774 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1606,Z5586,Z1606,Z1606⟩,⟨(R Z2610 u116 116),Z6859,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3719,Z7483,Z3719,Z3719⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4924,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1814,(R (R Z5720 u102 102) u107 107),Z1814,Z1814⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6976,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨(R (R Z3990 u76 76) u91 91),Z7602,(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4031 u76 76),(R Z7643 u28 28),(R u1 Z15 1)⟩,⟨(R u26 Z882 26),Z4977,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1834,Z5777,Z1834,Z1834⟩,⟨(R u121 Z2961 121),Z7026,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z261,(R Z4351 u91 91),Z261,Z261⟩,⟨Z1123,(R Z5254 u117 117),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z6722,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,(R (R Z7126 u10 10) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5471 u91 91),Z1461,Z1461⟩,⟨(R (R u109 Z2342 109) u125 125),Z6805,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3593,Z7308,Z3593,Z3593⟩⟩,⟨⟨Z692,(R (R Z4822 u76 76) u117 117),Z692,Z692⟩,⟨(R Z1658 u128 128),(R Z5619 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2662 u116 116),(R Z6886 u10 10),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3793,Z7516,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4083,(R Z7716 u116 116),(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5012 u107 107),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1865 u116 116),(R Z5816 u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z3033 57),(R Z7054 u10 10),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4387 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5279 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R Z6745 u10 10),Z2180,Z2180⟩,⟨Z3425,(R Z7160 u10 10),Z3425,Z3425⟩⟩,⟨⟨Z503,Z4688,Z503,Z503⟩,⟨(R u126 Z1530 126),Z5509,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2463 48),Z6823,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4845 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R Z5661 u102 102),Z1723,Z1723⟩,⟨(R Z2741 u54 54),Z6905,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3854,Z7558,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R Z7750 u28 28),(R u65 Z69 65)⟩,⟨Z1038,Z5049,Z1038,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),Z6043,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7074 u10 10),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4434 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1217 120),(R Z5421 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2245,(R Z6762 u116 116),Z2245,Z2245⟩,⟨Z3455,Z7203,Z3455,Z3455⟩⟩,⟨⟨Z599,(R (R Z4736 u76 76) u91 91),Z599,Z599⟩,⟨Z1582,(R Z5553 u107 107),Z1582,Z1582⟩,⟨(R Z2556 u117 117),(R Z6843 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3679,(R Z7449 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z770,(R (R Z4871 u76 76) u107 107),Z770,Z770⟩,⟨Z1762,(R Z5698 u117 117),Z1762,Z1762⟩,⟨(R u120 Z2858 120),(R Z6949 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3880,(R Z7588 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4251,Z7799,(R (R Z188 u76 76) u84 84)⟩,⟨Z1082,Z5225,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z6410 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3254,(R (R Z7093 u10 10) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z365 71),Z4510,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5444 u91 91),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2261 48),Z6786,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3534,Z7240,Z3534,Z3534⟩⟩,⟨⟨Z652,(R (R Z4780 u76 76) u117 117),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),Z5592,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2616,Z6864,Z2616,Z2616⟩,⟨Z3757,(R Z7491 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z817 1),(R Z4928 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z5738 u102 102),Z1818,Z1818⟩,⟨(R u57 Z2940 57),(R Z6982 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3995 u76 76),Z7612,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),Z7675,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4986,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1838,Z5782,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7037 u10 10),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z268,(R Z4362 u91 91),Z268,Z268⟩,⟨Z1127,(R (R Z5259 u102 102) u107 107),Z1127,Z1127⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6731 u10 10),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3372,(R (R Z7132 u10 10) u28 28),Z3372,Z3372⟩⟩,⟨⟨Z484,(R Z4603 u107 107),Z484,Z484⟩,⟨(R Z1472 u30 30),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6809,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3611,Z7334,Z3611,Z3611⟩⟩,⟨⟨Z699,(R Z4828 u76 76),Z699,Z699⟩,⟨(R u1 Z1672 1),(R Z5624 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6890 u10 10),Z2668,Z2668⟩,⟨Z3805,(R Z7522 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4088 u107 107),(R Z7734 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),Z5019,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1869 u116 116),(R Z5859 u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z3055 121),(R (R Z7058 u10 10) u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4403,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5284 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6750,Z2187,Z2187⟩,⟨Z3434,(R (R Z7170 u10 10) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z519,Z4704,Z519,Z519⟩,⟨(R u126 Z1542 126),Z5516,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6830,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3654,Z7419,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1734,Z5667,Z1734,Z1734⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6920,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3861,(R Z7564 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4210 u102 102),(R Z7754 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,Z5056,Z1050,Z1050⟩,⟨Z1977,(R Z6111 u10 10),Z1977,Z1977⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7078 u10 10),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4450,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1228 120),(R Z5429 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2249 48),Z6768,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3472,(R Z7213 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z625 u45 45),(R Z4745 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1594,(R Z5573 u117 117),Z1594,Z1594⟩,⟨(R (R Z2582 u54 54) u58 58),Z6849,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3696,Z7458,Z3696,Z3696⟩⟩,⟨⟨(R u48 Z777 48),(R Z4889 u76 76),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1779,(R Z5704 u117 117),Z1779,Z1779⟩,⟨(R Z2877 u117 117),(R Z6957 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3885,(R Z7592 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4318 u91 91),(R Z7813 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5234,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6554 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7099 u10 10),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4535 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R Z5450 u91 91) u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6791 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3563,(R Z7250 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4800 u76 76) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1634,(R Z5598 u102 102),Z1634,Z1634⟩,⟨Z2629,Z6868,Z2629,Z2629⟩,⟨Z3763,Z7496,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z5743 u102 102) u117 117),Z1822,Z1822⟩,⟨(R u57 Z2944 57),(R Z6992 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4004 u76 76),(R Z7616 u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R Z7693 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4996,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5802 u107 107),Z1848,Z1848⟩,⟨(R u57 Z3019 57),(R Z7041 u10 10),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z287,(R Z4367 u91 91),Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5266 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z6735 u10 10),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3378,(R Z7139 u10 10),Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4615 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1485,(R (R Z5495 u91 91) u117 117),Z1485,Z1485⟩,⟨Z2401,Z6813,Z2401,Z2401⟩,⟨Z3616,Z7364,Z3616,Z3616⟩⟩,⟨⟨Z703,(R (R Z4834 u76 76) u117 117),Z703,Z703⟩,⟨(R u65 Z1695 65),Z5642,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2676 20),(R Z6894 u10 10),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3823,(R Z7527 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R Z7738 u28 28),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),(R (R Z5025 u107 107) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1893 u45 45),(R Z5871 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7062 u10 10),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4415,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5302,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6754 u28 28),Z2198,Z2198⟩,⟨Z3443,Z7185,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4714 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1554,(R Z5528 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6834,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,Z7431,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4857 u76 76) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R Z5674 u107 107),Z1746,Z1746⟩,⟨Z2836,(R Z6930 u116 116),Z2836,Z2836⟩,⟨Z3868,(R Z7576 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4219 u107 107),(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z5212 u91 91),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6183,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3209 126),(R Z7084 u10 10),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4461,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5433 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2253 48),Z6774,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩,⟨⟨Z631,(R (R Z4769 u76 76) u91 91),Z631,Z631⟩,⟨(R Z1602 u91 91),Z5579,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2596,Z6855,Z2596,Z2596⟩,⟨Z3712,Z7470,Z3712,Z3712⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4894 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,(R (R Z5713 u102 102) u117 117),Z1791,Z1791⟩,⟨(R u120 Z2920 120),Z6965,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z3974 u76 76),(R Z7596 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4330 u91 91),Z7827,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5238 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6675,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7103 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R Z4556 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R (R Z5458 u91 91) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2322 109),(R Z6796 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3569,Z7262,Z3569,Z3569⟩⟩,⟨⟨Z680,(R (R (R Z4804 u76 76) u91 91) u107 107),Z680,Z680⟩,⟨Z1643,(R (R Z5604 u102 102) u117 117),Z1643,Z1643⟩,⟨Z2639,(R Z6876 u116 116),Z2639,Z2639⟩,⟨Z3778,(R Z7502 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R Z4954 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5752 u102 102),Z1826,Z1826⟩,⟨(R (R u57 Z2948 57) u58 58),Z7002,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4011 u76 76),Z7627,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4026 u76 76),Z7637,(R u1 Z7 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z4962 u91 91) u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1831,(R Z5760 u107 107),Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z7021,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4336 u91 91) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5247 u102 102),Z1114,Z1114⟩,⟨(R u120 Z2075 120),Z6718,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3337,(R (R Z7118 u10 10) u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5467 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2334 109),Z6802,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3579,Z7294,Z3579,Z3579⟩⟩,⟨⟨Z689,(R (R Z4812 u76 76) u91 91),Z689,Z689⟩,⟨(R Z1655 u128 128),(R Z5613 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2658,(R Z6883 u116 116),Z2658,Z2658⟩,⟨Z3786,(R Z7510 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4079 u102 102),Z7707,(R u65 Z28 65)⟩,⟨Z943,(R (R Z5008 u102 102) u117 117),Z943,Z943⟩,⟨Z1857,(R Z5809 u107 107),Z1857,Z1857⟩,⟨(R u57 Z3030 57),(R Z7049 u10 10),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4382,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1145 7),(R Z5273 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2173,(R Z6742 u10 10),Z2173,Z2173⟩,⟨Z3386,(R Z7155 u10 10),Z3386,Z3386⟩⟩,⟨⟨Z497,Z4676,Z497,Z497⟩,⟨(R Z1497 u125 125),(R (R Z5504 u91 91) u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6818,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3633,Z7407,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4840 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5652,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,(R (R Z6899 u10 10) u116 116),Z2732,Z2732⟩,⟨Z3835,(R Z7544 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4118,(R Z7743 u28 28),(R u65 Z66 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5045,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1928,Z6015,Z1928,Z1928⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7071 u10 10),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4423,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1193 20),Z5312,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3451,Z7198,Z3451,Z3451⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4731,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1566,Z5546,Z1566,Z1566⟩,⟨(R u121 Z2542 121),(R Z6839 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,Z7440,Z3674,Z3674⟩⟩,⟨⟨(R u71 Z751 71),(R Z4866 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u102 102),(R Z5694 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2851,(R Z6944 u116 116),Z2851,Z2851⟩,⟨Z3877,Z7584,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4239 u117 117),Z7791,(R u20 Z155 20)⟩,⟨Z1076,(R Z5221 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6335,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3233 u64 64),(R Z7089 u10 10),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4490,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R Z5441 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z6783 u28 28),Z2258,Z2258⟩,⟨Z3527,Z7226,Z3527,Z3527⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4775 u76 76) u107 107),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1614,(R Z5587 u102 102),Z1614,Z1614⟩,⟨Z2611,Z6860,Z2611,Z2611⟩,⟨Z3753,(R Z7484 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4925,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1815 u107 107),(R (R (R Z5721 u102 102) u107 107) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6978,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨(R (R Z3991 u76 76) u91 91),Z7605,(R (R Z3991 u76 76) u91 91),(R (R Z3991 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u76 76),(R Z7649 u28 28),(R u1 Z16 1)⟩,⟨Z897,Z4979,Z897,Z897⟩,⟨Z1835,Z5778,Z1835,Z1835⟩,⟨(R u121 Z2962 121),Z7027,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z262,(R Z4352 u91 91),Z262,Z262⟩,⟨Z1124,Z5256,Z1124,Z1124⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6725,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3352,(R (R Z7128 u10 10) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),Z4586,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R Z5472 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6806,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3594,(R Z7322 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z693,(R Z4824 u76 76),Z693,Z693⟩,⟨Z1659,(R Z5620 u107 107),Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z6887 u10 10),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3795,Z7518,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R Z7725 u116 116),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5015,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1866,Z5855,Z1866,Z1866⟩,⟨(R u57 Z3034 57),(R Z7055 u10 10),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4388 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z5280 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,(R (R Z6746 u10 10) u116 116),Z2183,Z2183⟩,⟨Z3427,(R (R Z7161 u10 10) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z509,(R Z4695 u117 117),Z509,Z509⟩,⟨(R u126 Z1535 126),Z5511,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2472 48),Z6826,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3647,(R Z7413 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z4847 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R Z5662 u102 102),Z1724,Z1724⟩,⟨(R Z2743 u54 54),Z6906,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3858,(R Z7559 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R Z7751 u28 28),(R u65 Z70 65)⟩,⟨Z1041,Z5050,Z1041,Z1041⟩,⟨(R (R Z1948 u46 46) u54 54),Z6047,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7075 u10 10),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z334,(R Z4435 u107 107),Z334,Z334⟩,⟨Z1222,(R (R Z5422 u91 91) u107 107),Z1222,Z1222⟩,⟨Z2246,Z6763,Z2246,Z2246⟩,⟨Z3456,Z7204,Z3456,Z3456⟩⟩,⟨⟨Z620,(R Z4739 u76 76),Z620,Z620⟩,⟨Z1583,(R Z5557 u107 107),Z1583,Z1583⟩,⟨Z2560,(R Z6844 u28 28),Z2560,Z2560⟩,⟨Z3689,(R (R Z7451 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u48 Z771 48),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1763 u102 102),Z5700,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2859 120),Z6953,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3881,(R Z7589 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4314 u91 91),(R Z7801 u116 116),(R Z189 u76 76)⟩,⟨Z1088,Z5229,Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z6411 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3255,(R Z7095 u10 10),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4520 u102 102) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z5445 u91 91) u107 107),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,Z6788,Z2262,Z2262⟩,⟨Z3545,Z7241,Z3545,Z3545⟩⟩,⟨⟨Z654,(R Z4782 u76 76),Z654,Z654⟩,⟨(R (R Z1631 u28 28) u64 64),Z5593,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2619,Z6865,Z2619,Z2619⟩,⟨Z3759,Z7492,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R (R Z5739 u102 102) u117 117),Z1819,Z1819⟩,⟨(R u57 Z2941 57),Z6986,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3998 u76 76),Z7613,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4044 u76 76),(R Z7676 u116 116),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z4987 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1843,(R Z5784 u117 117),Z1843,Z1843⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7038 u10 10),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z269,(R Z4363 u91 91),Z269,Z269⟩,⟨Z1128,(R Z5262 u102 102),Z1128,Z1128⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6732 u10 10),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3373,(R (R Z7133 u10 10) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4604 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1475,(R (R Z5479 u91 91) u107 107),Z1475,Z1475⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6810,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩,⟨⟨Z700,(R (R Z4829 u76 76) u107 107),Z700,Z700⟩,⟨(R u65 Z1689 65),Z5638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R (R Z6891 u10 10) u28 28),Z2669,Z2669⟩,⟨Z3806,(R Z7524 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R Z7735 u28 28),(R u1 Z38 1)⟩,⟨(R u20 Z974 20),Z5020,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1870 u116 116),Z5862,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7059 u10 10),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z321 71),Z4404,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5298,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z6751,Z2188,Z2188⟩,⟨Z3437,Z7173,Z3437,Z3437⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4706,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1546 126),Z5519,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6831,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3661,Z7420,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4853 u76 76) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,(R Z5668 u117 117),Z1735,Z1735⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6923,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3863,(R Z7566 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4211 u102 102),(R Z7760 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R Z5209 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R Z6115 u10 10),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R (R Z7080 u10 10) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4451,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1229 u84 84),(R Z5430 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z6770,Z2250,Z2250⟩,⟨Z3500,Z7216,Z3500,Z3500⟩⟩,⟨⟨Z626,(R Z4746 u76 76),Z626,Z626⟩,⟨Z1595,Z5575,Z1595,Z1595⟩,⟨(R Z2584 u58 58),Z6850,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3707,Z7461,Z3707,Z3707⟩⟩,⟨⟨Z779,(R (R Z4890 u76 76) u117 117),Z779,Z779⟩,⟨Z1787,Z5707,Z1787,Z1787⟩,⟨(R u120 Z2907 120),Z6960,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3886,(R Z7593 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4319 u91 91),Z7822,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5235,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z6555 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7100 u10 10),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4539 u102 102) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,(R Z5452 u91 91),Z1361,Z1361⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6793,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3564,(R Z7253 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R (R Z4801 u76 76) u91 91),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1637,(R (R Z5599 u102 102) u107 107),Z1637,Z1637⟩,⟨Z2632,Z6871,Z2632,Z2632⟩,⟨Z3764,Z7497,Z3764,Z3764⟩⟩,⟨⟨(R u65 Z847 65),Z4936,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5746 u102 102),Z1823,Z1823⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7622,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4063 u91 91),(R Z7694 u28 28),(R u65 Z24 65)⟩,⟨Z917,Z4997,Z917,Z917⟩,⟨Z1849,(R (R Z5803 u107 107) u117 117),Z1849,Z1849⟩,⟨(R u57 Z3020 57),(R (R Z7043 u10 10) u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z4370,Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5267 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z6737 u10 10),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3380,(R Z7146 u10 10),Z3380,Z3380⟩⟩,⟨⟨(R Z491 u90 90),(R Z4616 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1487,(R Z5497 u91 91),Z1487,Z1487⟩,⟨(R u48 Z2407 48),Z6814,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3617,Z7367,Z3617,Z3617⟩⟩,⟨⟨Z704,(R Z4836 u76 76),Z704,Z704⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2681 20),(R Z6895 u10 10),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3824,(R (R Z7529 u28 28) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4107 u117 117),(R (R Z7739 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),(R Z5027 u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1894,Z5963,Z1894,Z1894⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7064 u10 10),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4416,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5305,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,Z6755,Z2204,Z2204⟩,⟨Z3445,Z7188,Z3445,Z3445⟩⟩,⟨⟨Z551,(R Z4715 u117 117),Z551,Z551⟩,⟨Z1555,Z5530,Z1555,Z1555⟩,⟨(R u57 Z2512 57),Z6835,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,(R Z7434 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4858 u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z5675 u107 107),Z1752,Z1752⟩,⟨Z2839,Z6931,Z2839,Z2839⟩,⟨Z3873,(R Z7578 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),(R (R Z5213 u91 91) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z6219,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7085 u10 10) u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4463,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5434 u91 91) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u48 Z2254 48),Z6776,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3512,Z7222,Z3512,Z3512⟩⟩,⟨⟨(R u109 Z632 109),(R Z4771 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1603,Z5580,Z1603,Z1603⟩,⟨Z2605,Z6856,Z2605,Z2605⟩,⟨Z3713,(R Z7472 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4897 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1792,(R Z5715 u102 102),Z1792,Z1792⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6968,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨(R Z3975 u76 76),Z7598,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4331 u91 91),(R Z7828 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z5241,Z1106,Z1106⟩,⟨Z2030,(R Z6713 u10 10),Z2030,Z2030⟩,⟨Z3319,(R Z7104 u10 10),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4568,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5460 u91 91) u102 102) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2323 109),Z6797,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3570,(R Z7276 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z683,(R (R Z4807 u76 76) u91 91),Z683,Z683⟩,⟨Z1644,(R Z5606 u102 102),Z1644,Z1644⟩,⟨Z2651,Z6878,Z2651,Z2651⟩,⟨Z3780,Z7506,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R Z4956 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5755 u107 107),Z1827,Z1827⟩,⟨(R u121 Z2949 121),Z7003,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4012 u76 76),(R Z7628 u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4028 u76 76),Z7639,(R u1 Z12 1)⟩,⟨(R u20 Z877 20),(R Z4964 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1832,Z5774,Z1832,Z1832⟩,⟨(R u121 Z2956 121),Z7023,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4347 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z5252,Z1115,Z1115⟩,⟨(R (R Z2078 u102 102) u112 112),Z6719,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3339,(R Z7119 u10 10),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5468 u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2336 109),Z6803,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3589,Z7295,Z3589,Z3589⟩⟩,⟨⟨Z690,(R Z4813 u76 76),Z690,Z690⟩,⟨(R Z1656 u128 128),Z5615,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2660 u116 116),(R Z6884 u10 10),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3787,(R Z7512 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4080 u102 102),Z7708,(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5010 u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1859,(R (R Z5812 u107 107) u117 117),Z1859,Z1859⟩,⟨(R u57 Z3031 57),(R Z7050 u10 10),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4384,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5275,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,(R Z6743 u10 10),Z2175,Z2175⟩,⟨Z3388,(R (R Z7156 u10 10) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z499,(R Z4679 u117 117),Z499,Z499⟩,⟨(R Z1498 u125 125),(R (R Z5505 u91 91) u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u48 Z2459 48),Z6820,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3642,Z7408,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4843 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5654 u102 102) u107 107),Z1712,Z1712⟩,⟨Z2735,(R Z6900 u10 10),Z2735,Z2735⟩,⟨Z3837,Z7548,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R (R Z7746 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨Z1931,(R Z6031 u10 10),Z1931,Z1931⟩,⟨(R Z3120 u128 128),(R (R Z7072 u10 10) u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4425 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),(R Z5418 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2243 48),Z6760,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3452,(R Z7200 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4732,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1574,Z5549,Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R Z6840 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z7442 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z758,(R Z4867 u76 76),Z758,Z758⟩,⟨(R Z1760 u102 102),Z5696,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2856 120),Z6946,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3878,Z7585,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4247,(R Z7794 u116 116),(R u20 Z161 20)⟩,⟨Z1077,Z5223,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6362 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3234 u64 64),(R Z7090 u10 10),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5442 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2259 48),Z6784,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3530,Z7227,Z3530,Z3530⟩⟩,⟨⟨(R u109 Z644 109),(R Z4778 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5588,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z6861 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3754,(R Z7486 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z811,(R Z4926 u102 102),Z811,Z811⟩,⟨(R Z1816 u107 107),(R (R Z5723 u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2938 57),Z6979,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z3992 u76 76) u91 91),Z7607,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4034 u76 76) u117 117),Z7659,(R u1 Z17 1)⟩,⟨Z909,(R Z4982 u107 107),Z909,Z909⟩,⟨Z1836,(R Z5779 u117 117),Z1836,Z1836⟩,⟨(R u121 Z2963 121),Z7031,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z265,(R (R Z4354 u91 91) u117 117),Z265,Z265⟩,⟨Z1125,Z5257,Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z6728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7129 u10 10) u28 28),Z3353,Z3353⟩⟩,⟨⟨Z436,Z4587,Z436,Z436⟩,⟨(R Z1470 u30 30),(R (R Z5475 u91 91) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6807,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3595,Z7323,Z3595,Z3595⟩⟩,⟨⟨Z695,(R Z4825 u76 76),Z695,Z695⟩,⟨(R u1 Z1663 1),(R (R Z5621 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),(R Z6888 u10 10),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3801,(R Z7520 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u107 107),(R Z7728 u116 116),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z5016,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1867 u116 116),Z5856,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3045 121),(R Z7056 u10 10),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4399,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6748,Z2185,Z2185⟩,⟨Z3428,(R (R Z7165 u10 10) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z514,(R Z4696 u117 117),Z514,Z514⟩,⟨(R u126 Z1536 126),(R Z5512 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6827 u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3649,Z7416,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z4848 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5663 u107 107),Z1726,Z1726⟩,⟨(R Z2744 u54 54),Z6916,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3859,Z7561,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R (R Z7752 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z1044,(R Z5052 u117 117),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6063 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7076 u10 10),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4446,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R Z5425 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2247 48),Z6766,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3458,(R Z7205 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z621 u45 45),(R Z4741 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1588,(R Z5558 u107 107),Z1588,Z1588⟩,⟨Z2576,(R Z6845 u28 28),Z2576,Z2576⟩,⟨Z3690,Z7456,Z3690,Z3690⟩⟩,⟨⟨(R u48 Z773 48),(R (R Z4874 u76 76) u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R Z1764 u102 102),Z5701,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2860 120),Z6955,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3882,(R Z7590 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4315 u91 91),Z7808,(R Z190 u84 84)⟩,⟨(R Z1097 u30 30),(R Z5231 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),(R Z6543 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3256,(R Z7096 u10 10),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z367 71),(R Z4531 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z5448 u91 91),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨Z2282,Z6789,Z2282,Z2282⟩,⟨Z3547,Z7243,Z3547,Z3547⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R Z4783 u76 76),(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5594 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6866,Z2620,Z2620⟩,⟨Z3760,Z7494,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),Z4932,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5741 u102 102),Z1820,Z1820⟩,⟨(R u57 Z2942 57),Z6988,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3999 u76 76),Z7614,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u76 76),(R Z7688 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4989,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,(R Z5785 u117 117),Z1845,Z1845⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7039 u10 10),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z270,(R Z4364 u91 91),Z270,Z270⟩,⟨Z1129,(R Z5263 u102 102),Z1129,Z1129⟩,⟨Z2136,(R Z6733 u10 10),Z2136,Z2136⟩,⟨Z3375,(R (R Z7134 u10 10) u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4607 u107 107) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1481,(R (R Z5480 u91 91) u107 107),Z1481,Z1481⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6811,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3614,Z7338,Z3614,Z3614⟩⟩,⟨⟨Z701,(R Z4832 u76 76),Z701,Z701⟩,⟨(R u65 Z1692 65),(R Z5639 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2670 20),(R Z6892 u10 10),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3808,(R Z7525 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R Z7736 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z976 20),(R Z5023 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,(R Z5864 u117 117),Z1871,Z1871⟩,⟨Z3071,(R Z7060 u10 10),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R Z4407 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5299 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6752,Z2194,Z2194⟩,⟨Z3439,Z7175,Z3439,Z3439⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4707,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1547 u90 90),(R Z5523 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6832,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3663,(R Z7421 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4854 u76 76) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,Z5670,Z1740,Z1740⟩,⟨(R u126 Z2816 126),Z6925,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,(R Z7568 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4212 u102 102),(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z5210 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R (R Z6130 u10 10) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3207 126),(R Z7082 u10 10),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4452,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5431 u91 91),Z1235,Z1235⟩,⟨Z2251,Z6772,Z2251,Z2251⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z628,(R (R Z4747 u76 76) u117 117),Z628,Z628⟩,⟨(R Z1600 u91 91),Z5576,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6852,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,(R Z7466 u116 116),Z3708,Z3708⟩⟩,⟨⟨Z787,(R Z4892 u76 76),Z787,Z787⟩,⟨Z1788,(R Z5711 u102 102),Z1788,Z1788⟩,⟨(R u120 Z2908 120),(R Z6961 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z3915 u91 91),(R Z7594 u28 28),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R Z4322 u91 91),Z7823,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5236 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7101 u10 10),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z386,(R Z4545 u102 102),Z386,Z386⟩,⟨(R Z1363 u28 28),(R Z5453 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6794,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3566,(R Z7254 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z4802 u76 76) u91 91) u102 102),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1638,(R Z5602 u102 102),Z1638,Z1638⟩,⟨Z2634,Z6874,Z2634,Z2634⟩,⟨Z3775,Z7498,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z4952 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z5748 u102 102) u117 117),Z1824,Z1824⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4008 u76 76) u102 102),Z7623,(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4067,(R (R Z7695 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z921 20),Z5000,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1851,(R Z5805 u107 107),Z1851,Z1851⟩,⟨(R u57 Z3021 57),(R Z7044 u10 10),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4371,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R Z6738 u10 10) u28 28),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3382,(R Z7147 u10 10),Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4618 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1490,(R Z5498 u91 91),Z1490,Z1490⟩,⟨(R Z2427 u45 45),Z6815,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3618,Z7398,Z3618,Z3618⟩⟩,⟨⟨Z705,(R Z4837 u76 76),Z705,Z705⟩,⟨(R u65 Z1700 65),Z5646,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2682 20),(R Z6896 u10 10),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3825,(R Z7530 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R Z7740 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z983 20),(R Z5028 u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1897 u45 45),Z5979,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7068 u10 10),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4418,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5306,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6756,Z2207,Z2207⟩,⟨Z3446,Z7189,Z3446,Z3446⟩⟩,⟨⟨Z553,(R Z4716 u117 117),Z553,Z553⟩,⟨Z1557,(R (R Z5533 u102 102) u107 107),Z1557,Z1557⟩,⟨(R u57 Z2518 57),Z6836,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7436,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4859 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R (R Z5676 u107 107) u117 117),Z1753,Z1753⟩,⟨Z2840,Z6932,Z2840,Z2840⟩,⟨Z3874,Z7581,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4232,Z7770,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5216 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z6246,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3211,(R Z7086 u10 10),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z343 7),Z4464,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5437 u91 91),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 Z2255 48),Z6779,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3519,Z7223,Z3519,Z3519⟩⟩,⟨⟨(R u109 Z635 109),(R Z4772 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1604 u91 91),(R Z5582 u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2607 u116 116),Z6857,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3715,(R Z7477 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4899 u76 76) u117 117),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1797,(R Z5716 u102 102),Z1797,Z1797⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6969 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z3976 u76 76),Z7599,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4332 u91 91),(R Z7830 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨(R u48 Z2041 48),Z6714,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3321,(R (R Z7105 u10 10) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5462 u91 91) u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u109 Z2325 109),Z6799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3572,Z7287,Z3572,Z3572⟩⟩,⟨⟨Z684,(R (R Z4808 u76 76) u91 91),Z684,Z684⟩,⟨Z1646,(R Z5608 u107 107),Z1646,Z1646⟩,⟨Z2652,(R Z6879 u116 116),Z2652,Z2652⟩,⟨Z3782,Z7507,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4957 u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R Z5756 u107 107),Z1828,Z1828⟩,⟨(R u121 Z2951 121),(R Z7007 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7629,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33183 ok33183)
