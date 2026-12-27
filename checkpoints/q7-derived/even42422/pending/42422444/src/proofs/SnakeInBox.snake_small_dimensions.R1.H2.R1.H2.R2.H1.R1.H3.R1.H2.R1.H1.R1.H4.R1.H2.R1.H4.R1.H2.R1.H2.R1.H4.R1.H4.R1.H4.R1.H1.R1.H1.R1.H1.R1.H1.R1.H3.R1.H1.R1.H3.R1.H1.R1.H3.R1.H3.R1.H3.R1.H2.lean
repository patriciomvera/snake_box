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
private def s25576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102263910137914) (lf 57349) (lf 57349)) (node (lf 6778363941) (lf 9371972912422530613306) (lf 6778363941) (lf 6778363941)) (node (lf 936859236700815496) (lf 7453178237092054122508) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140204310388927) (lf 891813892429758502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 221195) (lf 126450951569419) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 9150611997831264501844) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 972867689398337572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244337) (lf 999903583229689918) (lf 3244337) (lf 3244337))) (node (node (lf 1812127763) (lf 1144040757645852696) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 6124994647185017716744) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 7453250300183650320406) (lf 6913040483) (lf 6913040483)) (lf 3228009)) (node (node (lf 103914386186381) (lf 1035922479409578028) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 7453277314084833198088) (lf 15235342531) (lf 15235342531)) (node (lf 17114718439) (lf 855785095008075808) (lf 17114718439) (lf 17114718439)) (lf 85770967105564))) (node (node (node (lf 1138823) (lf 105558217064459) (lf 1138823) (lf 1138823)) (node (lf 126455515504774) (lf 9150539929242110165056) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 855760901994168332) (lf 1695823) (lf 1695823)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913))) (node (node (lf 95118293082253) (lf 85769020735512) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 1144039658134257764) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 96766956208176) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522875) (lf 111063023288394) (lf 3522875) (lf 3522875))) (node (node (lf 116558232961156) (lf 954848888547278876) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 7010456377123196321800) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 7674755344256643710998) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 4228128799) (lf 105560230330422) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 8191210127429340741640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023669) (lf 8781559994178788212768) (lf 2023669) (lf 2023669)) (lf 85769020735499))) (node (node (node (lf 4630618117) (lf 1144024265575612488) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1035937872303718472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 891795199524126742) (lf 14966972619) (lf 14966972619)) (node (lf 3293463) (lf 909828291207708714) (lf 3293463) (lf 3293463))) (node (node (lf 1302667) (lf 102259682131992) (lf 1302667) (lf 1302667)) (node (lf 450611) (lf 1103500667773452336) (lf 450611) (lf 450611)) (node (lf 136354006204616) (lf 111060607369290) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260743) (lf 972881980096708670) (lf 3260743) (lf 3260743))) (node (node (lf 18143619768329) (lf 9371981903129110954012) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019321196232862) (lf 720650714149552136) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365720846534) (lf 7674611231267590848538) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 136348770959367)) (node (node (lf 14966841503) (lf 1117009263874179126) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8191264170624869285896) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147495) (lf 828759099465662500) (lf 8121147495) (lf 8121147495)) (lf 1026915282369413164))) (node (node (node (lf 1122439) (lf 1117009264881107028) (lf 1122439) (lf 1122439)) (node (lf 3020251149) (lf 7114244172) (lf 3020251149) (lf 3020251149)) (node (lf 1745107) (lf 765699907515662368) (lf 1745107) (lf 1745107)) (node (lf 3244321) (lf 7453367408067613327408) (lf 3244321) (lf 3244321))) (node (node (lf 3288473609) (lf 125351037075480) (lf 3288473609) (lf 3288473609)) (node (lf 16644571321) (lf 693635715602530312) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 6125057705276382412822) (lf 14832803997) (lf 14832803997)) (node (lf 3424597) (lf 972891875701358672) (lf 3424597) (lf 3424597))) (node (node (lf 102815008776339) (lf 8486403088396713525292) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288670369) (lf 7231871349203642138632) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181262891) (lf 828753601639006240) (lf 7181262891) (lf 7181262891)) (lf 116557292929048)) (node (node (lf 1335331) (lf 7379562422871689527354) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 765693309909024780) (lf 48933703852041) (lf 48933703852041)) (node (lf 206716307161176) (lf 936838889426518052) (lf 206716307161176) (lf 206716307161176)) (lf 5771804683)))) (node (node (node (node (lf 548869) (lf 102260353220619) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 9372062984415078187066) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 7453223273088327909388) (lf 1663051) (lf 1663051)) (node (lf 140204243271870) (lf 999900283486847014) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269899) (lf 1144040758250029158) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1144030862041235540) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 101166211039270) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424565) (lf 909834889216999492) (lf 3424565) (lf 3424565))) (node (node (lf 14161191059) (lf 864776894657511452) (lf 14161191059) (lf 14161191059)) (node (lf 846779546229620890) (lf 7010438362724686807048) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789603) (lf 7453277321781414592534) (lf 15369789603) (lf 15369789603)) (lf 3309933)) (node (node (lf 121506840682645) (lf 864793387331960886) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 792708308187611144) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718383) (lf 999900283084193824) (lf 17114718383) (lf 17114718383)) (lf 864776894657298443))) (node (node (node (lf 1204363) (lf 1026926274868150283) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 1116998268757917760) (lf 7046750245) (lf 7046750245)) (node (lf 7449747535) (lf 8781541968785162420236) (lf 7449747535) (lf 7449747535)) (node (lf 3244301) (lf 7674755353052736733222) (lf 3244301) (lf 3244301))) (node (node (lf 774704907479523466) (lf 94563771711512) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 1103492968507588616) (lf 1450033) (lf 1450033)) (node (lf 5973385241) (lf 111063023648842) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 118759604682840) (lf 3350935) (lf 3350935))) (node (node (lf 47830433718291) (lf 1116978477548535836) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691405487) (lf 8191047997842755108872) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 8191327228716233981974) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 4228112407) (lf 109958276907062) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 7674728314962298044424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 999887085186564128) (lf 2023651) (lf 2023651)) (lf 1144000076319801372))) (node (node (node (lf 13221568645) (lf 9328836684) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 1117002666804428872) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 999881590581215254) (lf 16040845519) (lf 16040845519)) (node (lf 3195163) (lf 7453376411968333201450) (lf 3195163) (lf 3195163))) (node (node (lf 1433735) (lf 105558888153112) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 666609719791681544) (lf 12550824083) (lf 12550824083)) (node (lf 14832787659) (lf 122055723647070) (lf 14832787659) (lf 14832787659)) (node (lf 3162443) (lf 891820485338775620) (lf 3162443) (lf 3162443))) (node (node (lf 1261056276323049494) (lf 94563100704812) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 175926223028256) (lf 828752500516749320) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 7453340374375221149722) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 94560952975371)) (node (node (lf 2214830105) (lf 7114244150) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874311) (lf 8191291192222633558024) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523800663) (lf 792723701350400036) (lf 8523800663) (lf 8523800663)) (lf 1144008871808172043))) (node (node (node (lf 1122313) (lf 1144030862041055243) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 1117018059967332428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 882793497827508256) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 7969885249331675054128) (lf 3260711) (lf 3260711))) (node (node (lf 5436219409) (lf 1035944469373550616) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 792714907404861448) (lf 16644571321) (lf 16644571321)) (node (lf 17114587343) (lf 7969732112650693017622) (lf 17114587343) (lf 17114587343)) (lf 3244383)) (node (node (lf 6862900449933387776138) (lf 94563771973676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 869299194036617376) (lf 7969741112153366380552) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 876621) (lf 7969741125347505913888) (lf 876621) (lf 876621)) (lf 5771558923)) (node (node (lf 11208532131) (lf 8486367067296275890234) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 882786900220870668) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905708437688) (lf 828755801064947750) (lf 136905708437688) (lf 136905708437688)) (lf 126453166161974)))) (node (node (node (node (lf 548883) (lf 102261695397899) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 105558888251456) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 7453232280287582666764) (lf 113263322349706) (lf 113263322349706)) (node (lf 3195139) (lf 7453340380972290916390) (lf 3195139) (lf 3195139))) (node (node (lf 24740957921293) (lf 139646433312779) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 1144039658134208598) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 936839991890935846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3359031) (lf 936857586492899398) (lf 3359031) (lf 3359031))) (node (node (lf 12013756563) (lf 85769020948508) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 7674521149379438624776) (lf 12685107357) (lf 12685107357)) (node (lf 7047258149) (lf 891813891356016662) (lf 7047258149) (lf 7047258149)) (lf 3342703)) (node (node (lf 121506572181645) (lf 1035930175722176566) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 909828288926007304) (lf 125908377215173) (lf 125908377215173)) (node (lf 1949872) (lf 7969849211738563002400) (lf 1949872) (lf 1949872)) (lf 954848888546885643))) (node (node (node (lf 1597587) (lf 1116998269764829248) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 9371972915721065496640) (lf 3288637449) (lf 3288637449)) (node (lf 6375989319) (lf 8781650055176219508748) (lf 6375989319) (lf 6375989319)) (node (lf 3162383) (lf 7969930279830390702118) (lf 3162383) (lf 3162383))) (node (node (lf 385031) (lf 102258474139672) (lf 385031) (lf 385031)) (node (lf 11879702701) (lf 1103492969447112726) (lf 11879702701) (lf 11879702701)) (node (lf 5973286937) (lf 909831588266197054) (lf 5973286937) (lf 5973286937)) (node (lf 3473729) (lf 7453376422963449479230) (lf 3473729) (lf 3473729))) (node (node (lf 47832446984211) (lf 1035913683047989276) (lf 47832446984211) (lf 47832446984211)) (node (lf 140200686117023) (lf 6493974564656153624584) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214755541699262988326) (lf 6272613645666841002010) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3416479)) (node (node (lf 10805829783) (lf 5771984950) (lf 10805829783) (lf 10805829783)) (node (lf 127007486189767) (lf 7453376393276635529224) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859763) (lf 7305658340891777351716) (lf 1859763) (lf 1859763)) (lf 837764092583575563))) (node (node (node (lf 11074183301) (lf 136347495530507) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 116554004594764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465225) (lf 765696608980779034) (lf 5436465225) (lf 5436465225)) (node (lf 3326235) (lf 855785096081817648) (lf 3326235) (lf 3326235))) (node (node (lf 1695919) (lf 1116998268757737496) (lf 1695919) (lf 1695919)) (node (lf 20669939748) (lf 6051162634893771505672) (lf 20669939748) (lf 20669939748)) (node (lf 14161633435) (lf 7453178242589612261398) (lf 14161633435) (lf 14161633435)) (node (lf 3293515) (lf 909835983359918150) (lf 3293515) (lf 3293515))) (node (node (lf 10404098780955983101962) (lf 94565113970732) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421881) (lf 7674584199774221926408) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032807) (lf 909811794104107034) (lf 8121032807) (lf 8121032807)) (lf 9328574488)) (node (node (lf 106113677910173) (lf 125351439925302) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259986953) (lf 8781623031379431981064) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986667575) (lf 972878685588357156) (lf 7986667575) (lf 7986667575)) (lf 105562176487478))) (node (node (node (lf 79174032212100) (lf 136348502523990) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 136347495776332) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922882998340) (lf 972865490375082016) (lf 186922882998340) (lf 186922882998340)) (node (lf 3244331) (lf 909823888732012592) (lf 3244331) (lf 3244331))) (node (node (lf 14026940557) (lf 125351037157400) (lf 14026940557) (lf 14026940557)) (node (lf 1414164371814629402) (lf 909808497716707336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376071201) (lf 7010510428015306260502) (lf 6376071201) (lf 6376071201)) (lf 3408225)) (node (node (lf 156132798865434) (lf 1116987273641558060) (lf 156132798865434) (lf 156132798865434)) (node (lf 5033730115) (lf 6494019600652427411464) (lf 5033730115) (lf 5033730115)) (node (lf 630829) (lf 8191120068630932701216) (lf 630829) (lf 630829)) (lf 126453166161944)) (node (node (lf 11476983971) (lf 1035930175722324026) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 972858892768444428) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810621) (lf 7305703377987562766374) (lf 1810621) (lf 1810621)) (lf 136348770959414)))) (node (node (node (node (lf 1138821) (lf 1144016568994218042) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1116998268757835840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7453277316283856453644) (lf 42336231399437) (lf 42336231399437)) (node (lf 3449251) (lf 7453367402570055188518) (lf 3449251) (lf 3449251))) (node (node (lf 80999653353768227677749252) (lf 85765531074584) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1035953265735155812) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603545) (lf 909820593149919274) (lf 48934106603545) (lf 48934106603545)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670533) (lf 8486367050803601473564) (lf 117108525670533) (lf 117108525670533)) (node (lf 864795044787617948) (lf 8781325793804024987656) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 134155788370116) (lf 101165136936982) (lf 134155788370116) (lf 134155788370116)) (lf 3506547)) (node (node (lf 8117414155484147122316) (lf 954868679756480566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 101164197412872) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974931) (lf 891800694129475616) (lf 974931) (lf 974931)) (lf 85771235803164))) (node (node (node (lf 872488965) (lf 1144019866924613643) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1144019866924957760) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 747680011448008726) (lf 14027448519) (lf 14027448519)) (node (lf 3293455) (lf 8781623047872106397734) (lf 3293455) (lf 3293455))) (node (node (lf 1187975) (lf 125351036895256) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 134702523777060) (lf 11879686289) (lf 11879686289)) (node (lf 136354006204616) (lf 999907978860281926) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195205) (lf 909831585313407038) (lf 3195205) (lf 3195205))) (node (node (lf 86871553228934) (lf 1026906484061798428) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287689390) (lf 7453205256490795139080) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407143526567) (lf 828753601236353050) (lf 131407143526567) (lf 131407143526567)) (lf 3441023)) (node (node (lf 12819095707) (lf 136347495530550) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 891787499989942280) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007269) (lf 8191102056431446442020) (lf 2007269) (lf 2007269)) (lf 94567060308012))) (node (node (node (lf 73735) (lf 116557561380948) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 1117009263874179148) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 891797398547382298) (lf 14027399313) (lf 14027399313)) (node (lf 3490077) (lf 101166881767472) (lf 3490077) (lf 3490077))) (node (node (lf 2214731789) (lf 109956934729752) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 7010393326728413020168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960373571738) (lf 7010483406417541988374) (lf 120960373571738) (lf 120960373571738)) (node (lf 3244369) (lf 8191327255104513048646) (lf 3244369) (lf 3244369))) (node (node (lf 10671595675) (lf 864785691555921964) (lf 10671595675) (lf 10671595675)) (node (lf 106115691323553) (lf 6272640657369000624136) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121032777) (lf 7969732118148251156512) (lf 8121032777) (lf 8121032777)) (lf 105562176487448)) (node (node (lf 105563922088092) (lf 1144040757645852726) (lf 105563922088092) (lf 105563922088092)) (node (lf 57730333745221) (lf 693635715870965772) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654621749478) (lf 7674728330355460833316) (lf 139654621749478) (lf 139654621749478)) (lf 116557292929078))) (node (node (node (lf 109960827576454) (lf 139646433148939) (lf 109960827576454) (lf 109960827576454)) (node (lf 846773498580123788) (lf 116555346788436) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307415701) (lf 855774099086491684) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440941) (lf 891817192172601406) (lf 3440941) (lf 3440941))) (node (node (lf 11879587985) (lf 139646433148952) (lf 11879587985) (lf 11879587985)) (node (lf 103916399583387) (lf 81372988112904) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520355442720) (lf 7969741119849947774998) (lf 193520355442720) (lf 193520355442720)) (lf 3539297)) (node (node (lf 88521223397525) (lf 1035922479141011500) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 8191120055436793167880) (lf 14161584323) (lf 14161584323)) (node (lf 13503516619794991923246) (lf 7453277327278972731424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136348770959384)) (node (node (lf 15235113123) (lf 8486457139288823463994) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 6493929530858903093260) (lf 119310502109321) (lf 119310502109321)) (node (lf 1720444884563640414) (lf 8191147093527231856678) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 864793387331960843))))) (node (node (node (node (node (lf 90117) (lf 954865384644313146) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 9150620990736868098106) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 693631315408535564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140204310257855) (lf 909828290939273254) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 352267) (lf 126453166194790) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 9150621005030519259220) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 90169886441508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309873) (lf 104465953521726) (lf 3309873) (lf 3309873))) (node (node (lf 10134659219) (lf 136347495776280) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 6272568599774962565128) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181492323) (lf 828759098526138390) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 121506572230797) (lf 9150620983040286703660) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 7674638242969750470664) (lf 14161633475) (lf 14161633475)) (node (lf 16040911055) (lf 891813892027105312) (lf 16040911055) (lf 16040911055)) (lf 85765531074571))) (node (node (node (lf 1204359) (lf 105562176667712) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 9371900858127027437632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 8781505939988143390732) (lf 5436465227) (lf 5436465227)) (node (lf 3260681) (lf 7969885243834116915238) (lf 3260681) (lf 3260681))) (node (node (lf 6346382602072256233604) (lf 1116978477548142616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 1117019159479009382) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 104465953882174) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211583) (lf 999913478834339920) (lf 3211583) (lf 3211583))) (node (node (lf 954848892909928580) (lf 1026906483658948636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216705591) (lf 7305604282303086018568) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273482311) (lf 8191264178321450680342) (lf 57731273482311) (lf 57731273482311)) (lf 3424633)) (node (node (lf 2080595991) (lf 1116998268757737526) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696404100) (lf 8781505937789120135176) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007267) (lf 936836690403262496) (lf 2007267) (lf 2007267)) (lf 1116978478555529244))) (node (node (node (lf 9463472261) (lf 116553870311435) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 109958276939848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 909809598033641494) (lf 16040714443) (lf 16040714443)) (node (lf 3408153) (lf 7453340383171314171946) (lf 3408153) (lf 3408153))) (node (node (lf 1433739) (lf 102261695397912) (lf 1433739) (lf 1433739)) (node (lf 483379) (lf 134704671424600) (lf 483379) (lf 483379)) (node (lf 14967087315) (lf 1071967771921596490) (lf 14967087315) (lf 14967087315)) (node (lf 3293511) (lf 999903577860980798) (lf 3293511) (lf 3293511))) (node (node (lf 48930482233367) (lf 1116978477548781596) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 6125057697579801018376) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 8191120065332397817882) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85770966892568)) (node (node (lf 8191210140627843104918) (lf 1144030862041055286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 909801898499457032) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147479) (lf 7305703376888051138596) (lf 8121147479) (lf 8121147479)) (lf 94567328989228))) (node (node (node (lf 1237127) (lf 1117009263874179083) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 136347495612492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 792721505279934496) (lf 14295916691) (lf 14295916691)) (node (lf 3277089) (lf 7674728336952530599984) (lf 3277089) (lf 3277089))) (node (node (lf 5435957257) (lf 7114162200) (lf 5435957257) (lf 5435957257)) (node (lf 16644571321) (lf 720657313366802440) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 6493992586751244533782) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 999917871512141912) (lf 3490133) (lf 3490133))) (node (node (lf 10671579283) (lf 900814490588217388) (lf 10671579283) (lf 10671579283)) (node (lf 869299194305118384) (lf 7305658325498614562824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076604459) (lf 7305658338692754096160) (lf 61030076604459) (lf 61030076604459)) (lf 116553869885451)) (node (node (lf 2617548835) (lf 7822284280641524072506) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 792714907673296908) (lf 57729796874249) (lf 57729796874249)) (node (lf 206716307046488) (lf 8191327236412815376420) (lf 206716307046488) (lf 206716307046488)) (lf 9328836662)))) (node (node (node (node (lf 155659) (lf 102263910219834) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 900825483691229248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175202411205714526218) (lf 738667311682322444) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140204243140798) (lf 101166210678822) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1400971) (lf 1144040758518464614) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1035953265466703958) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 882796796362391590) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473717) (lf 936856486981271620) (lf 3473717) (lf 3473717))) (node (node (lf 10403111059) (lf 85767007682588) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 7231799291609604079624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1035953273856082082) (lf 7674638250666331865110) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162479)) (node (node (lf 103914654638221) (lf 954865381221548086) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 855785093397463048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144045712428351662) (lf 101165808025632) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 85767007469579))) (node (node (node (lf 1335435) (lf 1035933476472012864) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 1144019866924793920) (lf 3288653833) (lf 3288653833)) (node (lf 5302214727) (lf 7674755338759085572108) (lf 5302214727) (lf 5302214727)) (node (lf 3260685) (lf 7969903258232626429990) (lf 3260685) (lf 3260685))) (node (node (lf 253969) (lf 1026915279751708696) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 1103500665089097736) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 114361558532176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375425) (lf 122058139566174) (lf 3375425) (lf 3375425))) (node (node (lf 30238650343447) (lf 1144000075715411996) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405471) (lf 6051252706886319079432) (lf 106115691405471) (lf 106115691405471)) (node (lf 56631493189671) (lf 972859989864153110) (lf 56631493189671) (lf 56631493189671)) (lf 3539321)) (node (node (lf 6375596055) (lf 1117002666804314166) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 7969876220142187741192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 6494001601647080685604) (lf 2023635) (lf 2023635)) (lf 1144000075715018763))) (node (node (node (lf 10000375941) (lf 126452897726540) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 1026930673317609544) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 82473305047062) (lf 1712209) (lf 1712209)) (node (lf 3244315) (lf 7674755355251759988778) (lf 3244315) (lf 3244315))) (node (node (lf 1695879) (lf 1026926274868150296) (lf 1695879) (lf 1695879)) (node (lf 102266595197074) (lf 5534653800828964536328) (lf 102266595197074) (lf 102266595197074)) (node (lf 14832722075) (lf 5903651740395191353366) (lf 14832722075) (lf 14832722075)) (node (lf 3195211) (lf 7969930296323065118788) (lf 3195211) (lf 3195211))) (node (node (lf 1261056276323049480) (lf 954857684640120876) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 1441187619047604256) (lf 7010501413119470108680) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500755045) (lf 8191210137324945391642) (lf 66527500755045) (lf 66527500755045)) (lf 94567328481304)) (node (node (lf 4362346525) (lf 136347495612470) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 936823496263729160) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800631) (lf 855785095276511268) (lf 8523800631) (lf 8523800631)) (lf 102263641554998))) (node (node (node (lf 1677795333) (lf 126452897726550) (lf 1677795333) (lf 1677795333)) (node (lf 97318390292645) (lf 1144039658134208588) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 891800697082265632) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3309863) (lf 891809490222497840) (lf 3309863) (lf 3309863))) (node (node (lf 9731940489) (lf 116555346771992) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 101165002981384) (lf 1531963) (lf 1531963)) (node (lf 17114587295) (lf 738672809240461334) (lf 17114587295) (lf 17114587295)) (lf 3277151)) (node (node (lf 1286173) (lf 1026915279751970860) (lf 1286173) (lf 1286173)) (node (lf 869298094524989600) (lf 8191102041038283653128) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 876589) (lf 8191102054232423186464) (lf 876589) (lf 876589)) (lf 9328836632)) (node (node (lf 11476967587) (lf 864793390150582330) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 891794099475628044) (lf 119310502125765) (lf 119310502125765)) (node (lf 1121531563521802424) (lf 7010528451209908797478) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 9329000502)))) (node (node (node (node (lf 548899) (lf 102263910383674) (lf 548899) (lf 548899)) (node (lf 6912532515) (lf 1026926274868248640) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921925) (lf 8191102043237306908684) (lf 44535388921925) (lf 44535388921925)) (node (lf 3219847) (lf 7969849215037097885734) (lf 3219847) (lf 3219847))) (node (node (lf 42333143965709) (lf 139647305891946) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449600047) (lf 126450951569494) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 972868788909965350) (lf 1777753) (lf 1777753)) (node (lf 3408183) (lf 972886383511928902) (lf 3408183) (lf 3408183))) (node (node (lf 14161240211) (lf 837755298369716252) (lf 14161240211) (lf 14161240211)) (node (lf 12953559213) (lf 7969669054559328321544) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 909828289865531414) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 6936696433977169445004) (lf 1116994970222805046) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853765) (lf 936849886690279432) (lf 117111478853765) (lf 117111478853765)) (node (lf 15973613744) (lf 8191210140623480274976) (lf 15973613744) (lf 15973613744)) (lf 954848892238331932))) (node (node (node (lf 1597603) (lf 1116998268757737483) (lf 1597603) (lf 1597603)) (node (lf 7046832165) (lf 9150620994035402981440) (lf 7046832165) (lf 7046832165)) (node (lf 7449731143) (lf 693636815919464470) (lf 7449731143) (lf 7449731143)) (node (lf 3211535) (lf 936839988938145830) (lf 3211535) (lf 3211535))) (node (node (lf 647215) (lf 105557411676184) (lf 647215) (lf 647215)) (node (lf 12953460911) (lf 1103475377529241626) (lf 12953460911) (lf 12953460911)) (node (lf 8120901657) (lf 909834886801080388) (lf 8120901657) (lf 8120901657)) (node (lf 3506497) (lf 7969885257028256448574) (lf 3506497) (lf 3506497))) (node (node (lf 84022336846697872777953286) (lf 1116978477548617756) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 828750301493461000) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118569510) (lf 7010483408616565243930) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359103)) (node (node (lf 12819112095) (lf 125351037075510) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 7674737322161552801800) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1728691) (lf 7453232293481722200100) (lf 1728691) (lf 1728691)) (lf 837764098019508268))) (node (node (node (lf 13221666949) (lf 136348770959436) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 1026937269984591948) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436448841) (lf 101165405732890) (lf 5436448841) (lf 5436448841)) (node (lf 3375389) (lf 909828291610361904) (lf 3375389) (lf 3375389))) (node (node (lf 7600842271574581133446) (lf 1144019866924613656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2523172) (lf 6124949611188743929864) (lf 2523172) (lf 2523172)) (node (lf 122060556353738) (lf 8191048005539336503318) (lf 122060556353738) (lf 122060556353738)) (node (lf 3342667) (lf 8781560015069509140550) (lf 3342667) (lf 3342667))) (node (node (lf 10404224882845128286218) (lf 837764093791649836) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 106115691421873) (lf 7969732104954111623176) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274569) (lf 8781559990880253329434) (lf 7047274569) (lf 7047274569)) (lf 102263641554968)) (node (node (lf 106113677893777) (lf 1117018059967332406) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852101) (lf 999873891047030792) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114800375) (lf 101166076461092) (lf 17114800375) (lf 17114800375)) (lf 105557411676171))) (node (node (node (lf 900799099506311300) (lf 136347495612427) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 139646433312844) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 87970863185952) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260715) (lf 936845486496284720) (lf 3260715) (lf 3260715))) (node (node (lf 10805715081) (lf 126450683002904) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371814563866) (lf 936830095480979464) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376005665) (lf 7305658333195195957270) (lf 6376005665) (lf 6376005665)) (lf 3440993)) (node (node (lf 1279039888305635340) (lf 1144008871808434220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 7010528434717234380808) (lf 5033746499) (lf 5033746499)) (node (lf 1639368545190641708) (lf 828759099197227040) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 9060565016)) (node (node (lf 12013854883) (lf 102261695545402) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125705) (lf 999880490532716556) (lf 119310502125705) (lf 119310502125705)) (node (lf 16376365244) (lf 7453277330577507614758) (lf 16376365244) (lf 16376365244)) (lf 139647037456438)))) (node (node (node (node (lf 1204357) (lf 1144016568389681163) (lf 1204357) (lf 1204357)) (node (lf 95668720124038) (lf 1144019866924712000) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 909828289194442764) (lf 44535388872717) (lf 44535388872717)) (node (lf 3514795) (lf 7674728331454972461094) (lf 3514795) (lf 3514795))) (node (node (lf 81000833945388945089052676) (lf 85767678558232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 9150621013826612281444) (lf 16040468655) (lf 16040468655)) (node (lf 5973401673) (lf 936842190914191402) (lf 5973401673) (lf 5973401673)) (node (lf 3440955) (lf 936859785516154954) (lf 3440955) (lf 3440955))) (node (node (lf 85771907383428) (lf 864776897476165660) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 6125012661583527231496) (lf 1564735) (lf 1564735)) (node (lf 134155788370084) (lf 7453340372176197894166) (lf 134155788370084) (lf 134155788370084)) (lf 3539315)) (node (node (lf 1302559) (lf 105558888153142) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 7305766411889671651336) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974899) (lf 7674755349754201849888) (lf 974899) (lf 974899)) (lf 1026906483658555403))) (node (node (node (lf 2483101701) (lf 109960223178824) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 9372062987713613070400) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966989007) (lf 765694409957523478) (lf 14966989007) (lf 14966989007)) (node (lf 3326223) (lf 999890383721447462) (lf 3326223) (lf 3326223))) (node (node (lf 1302673) (lf 7113981976) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 1103500666968145956) (lf 12953460881) (lf 12953460881)) (node (lf 14564360392) (lf 108861584113734) (lf 14564360392) (lf 14564360392)) (node (lf 3162439) (lf 7969930293024530235454) (lf 3162439) (lf 3162439))) (node (node (lf 86871553228934) (lf 9150611967044938924060) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287689374) (lf 7674566185375712411656) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135805726941383) (lf 7010510430214329516058) (lf 135805726941383) (lf 135805726941383)) (lf 3506559)) (node (node (lf 14966579355) (lf 116554004594742) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 8781541966586139164680) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007253) (lf 747687705076613156) (lf 2007253) (lf 2007253)) (lf 94567328743468))) (node (node (node (lf 188423) (lf 1035944471588290644) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1144030862041055308) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791167120) (lf 909811797056897050) (lf 114912791167120) (lf 114912791167120)) (node (lf 3522845) (lf 7453340386469849055280) (lf 3522845) (lf 3522845))) (node (node (lf 3288473613) (lf 109958276907032) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 7453115184498247565320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122059885199514) (lf 7453205264187376533526) (lf 122059885199514) (lf 122059885199514)) (node (lf 3342673) (lf 972886378143219782) (lf 3342673) (lf 3342673))) (node (node (lf 102814874558611) (lf 864785692227010604) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171377) (lf 6494001586253917896712) (lf 106115557171377) (lf 106115557171377)) (node (lf 13282196222757368004680) (lf 8191093047033168429088) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 109960223064088)) (node (node (lf 864779649745649808) (lf 136347495776310) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166948361) (lf 720657313635237900) (lf 48933166948361) (lf 48933166948361)) (node (lf 2039929) (lf 891802893152731172) (lf 2039929) (lf 2039929)) (lf 116553870131211))) (node (node (node (lf 109960827576452) (lf 1035953267949748324) (lf 109960827576452) (lf 109960827576452)) (node (lf 846771849111306380) (lf 1117009263874195540) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 891802896105521188) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457325) (lf 909831590682116158) (lf 3457325) (lf 3457325))) (node (node (lf 14027071633) (lf 1035953265466703896) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276715) (lf 5682272789415183171592) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585318751787155488) (lf 8191102048734865047574) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3457381)) (node (node (lf 88521223397517) (lf 1116987273641639980) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 828759097586614280) (lf 15235326147) (lf 15235326147)) (node (lf 13503584176538449985582) (lf 7674638256163890004000) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 139647037456408)) (node (node (lf 1351717) (lf 9371900854828492554298) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 7453160222693544607756) (lf 119311039013001) (lf 119311039013001)) (node (lf 1720444884563640382) (lf 792724800862027814) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 864793392365174842))))) (node (node (node (node (node (lf 155653) (lf 954865384912748602) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 9371981919621785370682) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819656) (lf 6493974566855176880140) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773386943) (lf 936849888703545382) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 614411) (lf 1117019160485757030) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 9371981933915436531796) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 765703206050545702) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375413) (lf 1071961177267748926) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 139646433312792) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221082) (lf 6493929528659879837704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 7231916392896497319958) (lf 15504023779) (lf 15504023779)) (lf 3441003)) (node (node (lf 88521223348365) (lf 1116987273641803820) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 7969786148149640167432) (lf 15235375299) (lf 15235375299)) (node (lf 16040911023) (lf 909828290536620064) (lf 16040911023) (lf 16040911023)) (lf 837755296490422283))) (node (node (node (lf 1335431) (lf 105558888153099) (lf 1335431) (lf 1335431)) (node (lf 3288653861) (lf 1026926274868330560) (lf 3288653861) (lf 3288653861)) (node (lf 5436465223) (lf 7453376395475658784780) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 8191246172719034187814) (lf 3178765) (lf 3178765))) (node (node (lf 702640716170477700) (lf 94563100622872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 1144050653250650218) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 107764488765508) (lf 5973385289) (lf 5973385289)) (node (lf 3277119) (lf 114361558171728) (lf 3277119) (lf 3277119))) (node (node (lf 116558702747780) (lf 1035913683047907356) (lf 116558702747780) (lf 116558702747780)) (node (lf 96111964126363120197550110) (lf 7453178234893030866952) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 909809595080851478) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 4228112411) (lf 1144019866924613686) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 7305793433487435923464) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007251) (lf 8191327234213792120864) (lf 2007251) (lf 2007251)) (lf 1116978477548142603))) (node (node (node (lf 10000343173) (lf 116557561364556) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 954873077937373256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 936831195797913622) (lf 14966972615) (lf 14966972615)) (node (lf 3490073) (lf 8781505956480817807402) (lf 3490073) (lf 3490073))) (node (node (lf 1695883) (lf 1144016568389681176) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 16443179112) (lf 3959873587) (lf 3959873587)) (node (lf 14967087307) (lf 114359142252624) (lf 14967087307) (lf 14967087307)) (node (lf 3342663) (lf 7674737355146901635140) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346057) (lf 1144000075715657756) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356162593) (lf 6272631650169745866760) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 7453277323980437848090) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85763786211339)) (node (node (lf 1318945) (lf 125351037157430) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 8781559980984648679432) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 7453277329477995986980) (lf 8121147447) (lf 8121147447)) (lf 1116987273641295883))) (node (node (node (lf 1368199) (lf 1117009265149542484) (lf 1368199) (lf 1368199)) (node (lf 3288702989) (lf 1035953265466703948) (lf 3288702989) (lf 3288702989)) (node (lf 1728707) (lf 101165808386080) (lf 1728707) (lf 1728707)) (node (lf 3211559) (lf 7969876242132420296752) (lf 3211559) (lf 3211559))) (node (node (lf 3288604689) (lf 136347495530520) (lf 3288604689) (lf 3288604689)) (node (lf 2031801) (lf 738671711876317192) (lf 2031801) (lf 2031801)) (node (lf 8523604055) (lf 828752501456273430) (lf 8523604055) (lf 8523604055)) (lf 3539285)) (node (node (lf 12550660251) (lf 9150485875051465343020) (lf 12550660251) (lf 12550660251)) (node (lf 869299194305118368) (lf 7453232278088559411208) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13355938164155175485482) (lf 7453232291282698944544) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 116557561364504)) (node (node (lf 2885984291) (lf 864793388808405050) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 101165003014156) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905775325369) (lf 972867686445547556) (lf 136905775325369) (lf 136905775325369)) (lf 125351036895243)))) (node (node (node (node (lf 286731) (lf 1026922976333217803) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 9150485886046581620800) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 828753600296828940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203706269886) (lf 1071957877524906022) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1663115) (lf 136347495776267) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 125351439925334) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 891803995617148966) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506485) (lf 107764488405060) (lf 3506485) (lf 3506485))) (node (node (lf 12013723795) (lf 954848888547098652) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 7305586267904576503816) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 7969786155846221561878) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 121506840682637) (lf 102260353220662) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 882806691161735176) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040730801) (lf 7453340377673756033056) (lf 16040730801) (lf 16040730801)) (lf 85771235721244))) (node (node (node (lf 1597579) (lf 1035933476740448320) (lf 1597579) (lf 1597579)) (node (lf 7046832167) (lf 8486529200181396406336) (lf 7046832167) (lf 7046832167)) (node (lf 6375989323) (lf 909804097522712588) (lf 6375989323) (lf 6375989323)) (node (lf 3293453) (lf 909818391173873702) (lf 3293453) (lf 3293453))) (node (node (lf 385041) (lf 94565113888792) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 1103466580496564236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865689) (lf 118759605043288) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408193) (lf 130854232637544) (lf 3408193) (lf 3408193))) (node (node (lf 47830836387863) (lf 954848890023739420) (lf 47830836387863) (lf 47830836387863)) (node (lf 140200686117051) (lf 6125039683181291503624) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808136231) (lf 999881587628425238) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 6375858207) (lf 1144024264971190326) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 8191237149027105013768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 828753601907441700) (lf 2023603) (lf 2023603)) (lf 94561624227851))) (node (node (node (lf 11074117765) (lf 126450682920971) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 1035937872572366920) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535523156041) (lf 738675011216506906) (lf 44535523156041) (lf 44535523156041)) (node (lf 3277083) (lf 7969903260431649685546) (lf 3277083) (lf 3277083))) (node (node (lf 1433759) (lf 1035933474257109016) (lf 1433759) (lf 1433759)) (node (lf 20669939748) (lf 5682227753418909384712) (lf 20669939748) (lf 20669939748)) (node (lf 14967005339) (lf 6125012669280108625942) (lf 14967005339) (lf 14967005339)) (node (lf 3244363) (lf 936856481612562500) (lf 3244363) (lf 3244363))) (node (node (lf 1269787) (lf 94563771793452) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 7305649318299359805448) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047274597) (lf 7674755346455666966554) (lf 7047274597) (lf 7047274597)) (lf 9060139032)) (node (node (lf 4362346521) (lf 139646433148982) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745223) (lf 8191327221019652587528) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798679) (lf 891813892295540772) (lf 7986798679) (lf 7986798679)) (lf 102258474139659))) (node (node (node (lf 4899151881) (lf 126453166162006) (lf 4899151881) (lf 4899151881)) (node (lf 95119232770189) (lf 126450951569484) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922882998354) (lf 909815095591780384) (lf 186922882998354) (lf 186922882998354)) (node (lf 3162411) (lf 7674755358550294872112) (lf 3162411) (lf 3162411))) (node (node (lf 10805715085) (lf 1117009263874179096) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 855765302188163080) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943691934) (lf 6494001593950499291158) (lf 139652943691934) (lf 139652943691934)) (lf 3318163)) (node (node (lf 18143888236557) (lf 1035922479140929580) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 747672311913824264) (lf 1597507) (lf 1597507)) (node (lf 827469) (lf 747685506053357600) (lf 827469) (lf 827469)) (lf 125353386082328)) (node (node (lf 12013838499) (lf 9150449853951027707962) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 909808497985142796) (lf 110514274869385) (lf 110514274869385)) (node (lf 1121531563521802424) (lf 7453250308979743342630) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136348502523958)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222805003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1035933474257207360) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921869) (lf 7453250294686092181516) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227907) (lf 8191210143922015158310) (lf 3227907) (lf 3227907))) (node (node (lf 42333143932933) (lf 1144050653854679160) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702699) (lf 1117019159478976598) (lf 11879702699) (lf 11879702699)) (node (lf 5973401685) (lf 999890386674237478) (lf 5973401685) (lf 5973401685)) (node (lf 3424567) (lf 999907981276201030) (lf 3424567) (lf 3424567))) (node (node (lf 7748434236364146507923) (lf 864776896133988380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 8191029983444245594120) (lf 12953559197) (lf 12953559197)) (node (lf 13134550210374361710628) (lf 972878684648833046) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359091)) (node (node (lf 8117288054694580748428) (lf 1144016568389681206) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907571875973) (lf 972878683709308936) (lf 125907571875973) (lf 125907571875973)) (node (lf 15973613744) (lf 7674737335355692335136) (lf 15973613744) (lf 15973613744)) (lf 85770967367708))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 9371981922920320254016) (lf 7046733833) (lf 7046733833)) (node (lf 7449862223) (lf 720658413683736598) (lf 7449862223) (lf 7449862223)) (node (lf 3244303) (lf 8191327237512327004198) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723245044590002182) (lf 5100716056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 1103492969715548186) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426767385) (lf 936856484565352516) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522881) (lf 7674755366246876266558) (lf 3522881) (lf 3522881))) (node (node (lf 84023517438318590189256710) (lf 1144000075715493916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551866527) (lf 7010483398720960593928) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 7453205266386399789082) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3383707)) (node (node (lf 14966595743) (lf 126450682921014) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 7969885227341442498568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108019663920054450) (lf 7674593222366639472676) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 864785690750451723))) (node (node (node (lf 13221798021) (lf 139646433067019) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 1035944469373550668) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396576851988690042896) (lf 855768601528352794) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3391773) (lf 936849889374634032) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 109956263641112) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 6272523563778688778248) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556353690) (lf 6125039690877872898070) (lf 122060556353690) (lf 122060556353690)) (node (lf 3178833) (lf 7969930297422576746566) (lf 3178833) (lf 3178833))) (node (node (lf 10404224882845061103626) (lf 837764095804915756) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 8191093033839028895752) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032805) (lf 6125057710773940551712) (lf 8121032805) (lf 8121032805)) (lf 102258473893899)) (node (node (lf 864779649745649808) (lf 1144039658134208566) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729796874309) (lf 1071931485487693832) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130791) (lf 1071957877390688292) (lf 16712130791) (lf 16712130791)) (lf 109960223064118))) (node (node (node (lf 900799099506311300) (lf 136348770959446) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123812) (lf 1144050653250650188) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237829) (lf 747687708029403172) (lf 121510599237829) (lf 121510599237829)) (node (lf 3309867) (lf 972874283515314224) (lf 3309867) (lf 3309867))) (node (node (lf 11879456905) (lf 7114244120) (lf 11879456905) (lf 11879456905)) (node (lf 1414162721943142426) (lf 972858892500008968) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973352481) (lf 7453232285785140805654) (lf 5973352481) (lf 5973352481)) (lf 3490145)) (node (node (lf 156132597514252) (lf 954857686116761644) (lf 156132597514252) (lf 156132597514252)) (node (lf 13356277955) (lf 7305676339897124077576) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 7231916398394055458848) (lf 1957999) (lf 1957999)) (lf 9329000472)) (node (node (lf 15235080355) (lf 1116994970222952506) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013061) (lf 81373256548364) (lf 119311039013061) (lf 119311039013061)) (node (lf 2089087) (lf 7674638259462424887334) (lf 2089087) (lf 2089087)) (lf 139646432886795)))) (node (node (node (node (lf 1335429) (lf 900825487650652224) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 954868679890862144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448781) (lf 7305766414088694906892) (lf 5436448781) (lf 5436448781)) (node (lf 3178761) (lf 7969876236634862157862) (lf 3178761) (lf 3178761))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 9371981942711529554020) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 909823891684802608) (lf 8120901719) (lf 8120901719)) (node (lf 3473723) (lf 972888582535184458) (lf 3473723) (lf 3473723))) (node (node (lf 954848892909928580) (lf 9150449837458353291292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 6272586614173472079880) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 8191210135125922136086) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 2214846491) (lf 1026926274868150326) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 7453340364479616499720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 679987) (lf 8191264183819008819232) (lf 679987) (lf 679987)) (lf 1026906486276390940))) (node (node (node (lf 4630585349) (lf 1026930675263766600) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 109956934762568) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 101165137297430) (lf 16040730831) (lf 16040730831)) (node (lf 3227927) (lf 7453277332776530870314) (lf 3227927) (lf 3227927))) (node (node (lf 1433745) (lf 139646432886808) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 134702523793446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644776148) (lf 936859783100235850) (lf 16644776148) (lf 16644776148)) (node (lf 3211591) (lf 8191291221909447508030) (lf 3211591) (lf 3211591))) (node (node (lf 10134634630) (lf 1035913683316555804) (lf 10134634630) (lf 10134634630)) (node (lf 9371810785588751483038) (lf 7969714090555602108424) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135805726941351) (lf 7453232287984164061210) (lf 135805726941351) (lf 135805726941351)) (lf 3539327)) (node (node (lf 12819095703) (lf 1026937269984591926) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 7674755336560062316552) (lf 1646665) (lf 1646665)) (node (lf 2023543) (lf 828755800930730020) (lf 2023543) (lf 2023543)) (lf 94563771711499))) (node (node (node (lf 319495) (lf 116555346771979) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 125351037157452) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 738678309751390240) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 7969849220534656024624) (lf 3178785) (lf 3178785))) (node (node (lf 5435957261) (lf 1117002666804314136) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 8190984947447971807240) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810645) (lf 7969714098252183502870) (lf 1810645) (lf 1810645)) (node (lf 3375445) (lf 999907975907491910) (lf 3375445) (lf 3375445))) (node (node (lf 10537361555) (lf 8486367059599694495788) (lf 10537361555) (lf 10537361555)) (node (lf 106115557171361) (lf 828753600028393480) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960547) (lf 738678306798600224) (lf 7449960547) (lf 7449960547)) (lf 9060319256)) (node (node (lf 105563922088080) (lf 139646433312822) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729259970569) (lf 738671712144752652) (lf 57729259970569) (lf 57729259970569)) (node (lf 1693419988264484952) (lf 909817291662245924) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 116557561364534))) (node (node (node (lf 1138699) (lf 1117018059967332363) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 8486529211176512684116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834406084) (lf 909817294615035940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801))) (node (node (lf 14027202705) (lf 125351439925272) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276699) (lf 5903633718300100444168) (lf 105015911276699) (lf 105015911276699)) (node (lf 193519952724000) (lf 747680008495218710) (lf 193519952724000) (lf 193519952724000)) (lf 3457383)) (node (node (lf 86322065875085) (lf 1026915280154820652) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 7010555456314998652936) (lf 13624729795) (lf 13624729795)) (node (lf 13503584176538181550126) (lf 7969786161343779700768) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 139646432641035)) (node (node (lf 368677) (lf 1144016568389910586) (lf 368677) (lf 368677)) (node (lf 972891882211819716) (lf 8781325796003048243212) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1720444884563509310) (lf 855785095410728998) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 900822189115768890))))) (node (node (node (node (node (lf 286725) (lf 102263641784378) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 1116994970223198266) (lf 94569074278532) (lf 94569074278532)) (node (lf 972891882211803272) (lf 7453205258689818394636) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140204243271902) (lf 972878685722574886) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1155211) (lf 1117019160754192486) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1117009263874359380) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 792724803814817830) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391797) (lf 891820490707484740) (lf 3391797) (lf 3391797))) (node (node (lf 12013707411) (lf 8412490002516081475612) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844155546) (lf 828744803935240200) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15369789635) (lf 7305703369191469744150) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 103914654638229) (lf 1144008871808679980) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 8191147077034557440008) (lf 1613893) (lf 1613893)) (node (lf 17114718415) (lf 972878685319921696) (lf 17114718415) (lf 17114718415)) (lf 837755301926486044))) (node (node (node (lf 1597575) (lf 1026926277217255488) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 105560230510656) (lf 2617548809) (lf 2617548809)) (node (lf 6376005711) (lf 8191246158425383026700) (lf 6376005711) (lf 6376005711)) (node (lf 3195149) (lf 891803992664358950) (lf 3195149) (lf 3195149))) (node (node (lf 774698310208405636) (lf 954857684640038936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 134702523547656) (lf 16040583343) (lf 16040583343)) (node (lf 8120901717) (lf 108864000393286) (lf 8120901717) (lf 8120901717)) (node (lf 3309887) (lf 999917876880851032) (lf 3309887) (lf 3309887))) (node (node (lf 30238247673875) (lf 85769021128732) (lf 30238247673875) (lf 30238247673875)) (node (lf 96114251527134608856825886) (lf 7674539163777948139528) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616103) (lf 8781559988681230073878) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 6375596059) (lf 109956263641142) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 7453367386077380771848) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007219) (lf 972865487422292000) (lf 2007219) (lf 2007219)) (lf 1116978478823964700))) (node (node (node (lf 11074084997) (lf 5771984907) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 109958277021768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 972859992816943126) (lf 16040714439) (lf 16040714439)) (node (lf 3162395) (lf 7453367404769078444074) (lf 3162395) (lf 3162395))) (node (node (lf 1302663) (lf 954868679756480536) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 1103492972131467326) (lf 12550824099) (lf 12550824099)) (node (lf 14967087259) (lf 999917874464931928) (lf 14967087259) (lf 14967087259)) (node (lf 3457353) (lf 7969885260326791331908) (lf 3457353) (lf 3457353))) (node (node (lf 48930482233353) (lf 864785690750533676) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028272) (lf 6493992579054663139336) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 909828290133966874) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85771235328024)) (node (node (lf 35736342732825) (lf 126450683002934) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 7969930263337716285448) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523800679) (lf 7969786163542802956324) (lf 8523800679) (lf 8523800679)) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 1144030862645379156) (lf 1630343) (lf 1630343)) (node (lf 3020201997) (lf 125351439925324) (lf 3020201997) (lf 3020201997)) (node (lf 1728659) (lf 855771900063236128) (lf 1728659) (lf 1728659)) (node (lf 3227943) (lf 7453376415266868084784) (lf 3227943) (lf 3227943))) (node (node (lf 5436088337) (lf 116554004594712) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 747678911131074568) (lf 16644571321) (lf 16644571321)) (node (lf 12913288357382309134366) (lf 7453223278585886048278) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3359063)) (node (node (lf 12550627475) (lf 954857684640301100) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305052832) (lf 7674593206973476683784) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 876645) (lf 7674593220167616217120) (lf 876645) (lf 876645)) (lf 9060401176)) (node (node (lf 2886000675) (lf 8412580091001303466042) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485877828) (lf 855765302456598540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905708437720) (lf 999889284209819684) (lf 136905708437720) (lf 136905708437720)) (lf 126452897726518)))) (node (node (node (node (lf 286739) (lf 1035930178205564986) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 954868679756578880) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 7010510422517748121612) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3187075) (lf 7305766428382346068006) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 136348770959466) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1117018059967332438) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 909818394126663718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522869) (lf 909835988728627270) (lf 3522869) (lf 3522869))) (node (node (lf 14161207443) (lf 85767678771228) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 7453160220494521352200) (lf 12685107373) (lf 12685107373)) (node (lf 7047258181) (lf 855785094336987158) (lf 7047258181) (lf 7047258181)) (lf 3309935)) (node (node (lf 103914386137229) (lf 1026922976333217846) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182403) (lf 891813890416492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 1949904) (lf 7674701306558673305632) (lf 1949904) (lf 1949904)) (lf 954848891969896476))) (node (node (node (lf 1335443) (lf 105560230330379) (lf 1335443) (lf 1335443)) (node (lf 7046750217) (lf 1026926275271098432) (lf 7046750217) (lf 7046750217)) (node (lf 7449731147) (lf 8781559983183671934988) (lf 7449731147) (lf 7449731147)) (node (lf 3326221) (lf 8781559997477323096102) (lf 3326221) (lf 3326221))) (node (node (lf 385035) (lf 1116987273641295896) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 16443179156) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901705) (lf 12349243496) (lf 8120901705) (lf 8120901705)) (node (lf 3440961) (lf 7453367415764194721854) (lf 3440961) (lf 3440961))) (node (node (lf 47832447000599) (lf 1026906483659030556) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117039) (lf 6272613635771236352008) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798886) (lf 6125039693076896153626) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 10805829787) (lf 116553870311478) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 882780300735184904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 7010510435711887654948) (lf 1859795) (lf 1859795)) (lf 94567328563244))) (node (node (node (lf 13221601413) (lf 9329000524) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 9372062992111659581512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465229) (lf 747682210471264282) (lf 5436465229) (lf 5436465229)) (node (lf 3293467) (lf 909820590197129258) (lf 3293467) (lf 3293467))) (node (node (lf 1695903) (lf 105560230330392) (lf 1695903) (lf 1695903)) (node (lf 2523186) (lf 5903588682303826657288) (lf 2523186) (lf 2523186)) (node (lf 14966939803) (lf 7010456384819777716246) (lf 14966939803) (lf 14966939803)) (node (lf 3260747) (lf 972885278631592004) (lf 3260747) (lf 3260747))) (node (node (lf 85231410240267290920763402) (lf 1026915279751790636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 7453223270889304653832) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755017) (lf 8191264180520473935898) (lf 66527500755017) (lf 66527500755017)) (lf 3624075275)) (node (node (lf 87045020344130017658339344) (lf 1035953265466703926) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964745) (lf 972852293282758664) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798647) (lf 909828290805055524) (lf 7986798647) (lf 7986798647)) (lf 102263909990454))) (node (node (node (lf 79791760533807327459983364) (lf 7114244107) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915728511141) (lf 1117019159478976588) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647172) (lf 936836693356052512) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195179) (lf 7969903263730184568880) (lf 3195179) (lf 3195179))) (node (node (lf 11879456909) (lf 1144030862041055256) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629418) (lf 891794099207192584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376071249) (lf 828753600967917590) (lf 6376071249) (lf 6376071249)) (lf 3342687)) (node (node (lf 1279039888305635340) (lf 94565114150956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4765294659) (lf 8781397851398063046664) (lf 4765294659) (lf 4765294659)) (node (lf 827437) (lf 7453250305681208459296) (lf 827437) (lf 827437)) (lf 126452897726488)) (node (node (lf 15235063971) (lf 900822187169611834) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013063) (lf 936830095749414924) (lf 119311039013063) (lf 119311039013063)) (node (lf 136905573990584) (lf 828759099599880230) (lf 136905573990584) (lf 136905573990584)) (lf 136347495350283)))) (node (node (node (node (lf 1106053) (lf 1116994971498381370) (lf 1106053) (lf 1106053)) (node (lf 6912663591) (lf 105560230428736) (lf 6912663591) (lf 6912663591)) (node (lf 5167996997) (lf 8191120057635816423436) (lf 5167996997) (lf 5167996997)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163))) (node (node (lf 42334217805837) (lf 1144050654123114616) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 136347495776342) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 91269398069286) (lf 66526426882133) (lf 66526426882133)) (node (lf 3359035) (lf 108864000032838) (lf 3359035) (lf 3359035))) (node (node (lf 117108525670547) (lf 8412580074508629049372) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 675614717875765256) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 999900282413105174) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 8117414157133615939724) (lf 105558217064502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377182341) (lf 999900281473581064) (lf 125908377182341) (lf 125908377182341)) (node (lf 1704112) (lf 7969885240535582031904) (lf 1704112) (lf 1704112)) (lf 85767678558219))) (node (node (node (lf 1089541) (lf 1144019867529101376) (lf 1089541) (lf 1089541)) (node (lf 7046832137) (lf 1116998268758081600) (lf 7046832137) (lf 7046832137)) (node (lf 14027448523) (lf 738672812193251350) (lf 14027448523) (lf 14027448523)) (node (lf 3260687) (lf 972868785957175334) (lf 3260687) (lf 3260687))) (node (node (lf 1187979) (lf 5771804696) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 1103492970118201376) (lf 12953460909) (lf 12953460909)) (node (lf 136903762026697) (lf 936857584076980294) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 8191264200311683235902) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 8486529180390187106332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299262110) (lf 7305631303900850290696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526599) (lf 7453223280784909303834) (lf 131407143526599) (lf 131407143526599)) (lf 3408255)) (node (node (lf 10671579287) (lf 7114162230) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 8191246156226359771144) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040053) (lf 7969741127546529169444) (lf 2040053) (lf 2040053)) (lf 900814492534374444))) (node (node (node (lf 1105927) (lf 116557292945492) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 116555346772044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448521) (lf 882790199292624922) (lf 14027448521) (lf 14027448521)) (node (lf 3440925) (lf 999900284157935664) (lf 3440925) (lf 3440925))) (node (node (lf 1140957193) (lf 954873077803057176) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 6493884492663606050824) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060556288154) (lf 828750302432985110) (lf 122060556288154) (lf 122060556288154)) (node (lf 3211601) (lf 936857581124190278) (lf 3211601) (lf 3211601))) (node (node (lf 102815008792731) (lf 7379562415175108132908) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389089) (lf 738665112659066888) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258185) (lf 7453223284083444187168) (lf 7047258185) (lf 7047258185)) (lf 102263909990424)) (node (node (lf 88521290514576) (lf 1117019159478976566) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120437257) (lf 675621317361451020) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114783975) (lf 7453340379872779288612) (lf 17114783975) (lf 17114783975)) (lf 9328754742))) (node (node (node (lf 109960357789828) (lf 139647037456470) (lf 109960357789828) (lf 109960357789828)) (node (lf 792728653582860428) (lf 1026937269984608340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237781) (lf 792723704303190052) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326251) (lf 882809992917844030) (lf 3326251) (lf 3326251))) (node (node (lf 14026940553) (lf 136347495612440) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559979) (lf 999880490264281096) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520355442768) (lf 7674593214670058078230) (lf 193520355442768) (lf 193520355442768)) (lf 3514795)) (node (node (lf 156132798865420) (lf 1026915279752052780) (lf 156132798865420) (lf 156132798865420)) (node (lf 13624713411) (lf 7453250292487068925960) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 7305703374689027883040) (lf 69826438324327) (lf 69826438324327)) (lf 136348502523928)) (node (node (lf 12013887651) (lf 954865381355978810) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 1071938084570775564) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438225983) (lf 7969786164642314584102) (lf 69826438225983) (lf 69826438225983)) (lf 864793392096739386)))) (node (node (node (node (lf 1597573) (lf 105558217064455) (lf 1597573) (lf 1597573)) (node (lf 126455045701766) (lf 954868681233039424) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167947789) (lf 7453340366678639755276) (lf 5167947789) (lf 5167947789)) (node (lf 3211529) (lf 7453376409769309945894) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017453136398098442) (lf 1035913683047514136) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 1117018059967381604) (lf 12819226795) (lf 12819226795)) (node (lf 5973401625) (lf 972874286468104240) (lf 5973401625) (lf 5973401625)) (node (lf 3506491) (lf 999910180299456586) (lf 3506491) (lf 3506491))) (node (node (lf 116558702747794) (lf 9150485866255372320796) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956091) (lf 6493947543058389352456) (lf 69823350956091) (lf 69823350956091)) (node (lf 134155788124324) (lf 891795196571336726) (lf 134155788124324) (lf 134155788124324)) (lf 3375481)) (node (node (lf 2214846487) (lf 1035933474257109046) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 7969849198544423469064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1666396739890462770) (lf 909815092638990368) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035913685531148316))) (node (node (node (lf 2483134469) (lf 1035937874518523976) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 1026930672914759752) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 855766402505097238) (lf 13893198023) (lf 13893198023)) (node (lf 3277079) (lf 855785095679164458) (lf 3277079) (lf 3277079))) (node (node (lf 1695889) (lf 864793387331960856) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1103492970789290026) (lf 1466419) (lf 1466419)) (node (lf 16644776136) (lf 999910177883537482) (lf 16644776136) (lf 16644776136)) (node (lf 3227975) (lf 8191327250706466537534) (lf 3227975) (lf 3227975))) (node (node (lf 10604437638) (lf 9150620974244193681436) (lf 10604437638) (lf 10604437638)) (node (lf 1144019871287591070) (lf 8191075019440519381000) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 131407143297191) (lf 7453250302382673575962) (lf 131407143297191) (lf 131407143297191)) (lf 9060139019)) (node (node (lf 14966579351) (lf 116555346772022) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 7969903241739952013320) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523817079) (lf 7453250307880231714852) (lf 8523817079) (lf 8523817079)) (lf 94567328825388))) (node (node (node (lf 581639) (lf 116557561544788) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 126450683002956) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 747685509006147616) (lf 5839167571) (lf 5839167571)) (node (lf 3211553) (lf 7305793455477668479024) (lf 3211553) (lf 3211553))) (node (node (lf 2214731785) (lf 5771984920) (lf 2214731785) (lf 2214731785)) (node (lf 1573049) (lf 675621317093015560) (lf 1573049) (lf 1573049)) (node (lf 1810589) (lf 720658410730946582) (lf 1810589) (lf 1810589)) (node (lf 3391829) (lf 1071967769371410506) (lf 3391829) (lf 3391829))) (node (node (lf 12550643867) (lf 900814488574951468) (lf 12550643867) (lf 12550643867)) (node (lf 106115557105825) (lf 7010510420318724866056) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960491) (lf 6494001599448057430048) (lf 7449960491) (lf 7449960491)) (lf 9328754712)) (node (node (lf 105563922071696) (lf 1144050653250650166) (lf 105563922071696) (lf 105563922071696)) (node (lf 57730333810761) (lf 747678911399510028) (lf 57730333810761) (lf 57730333810761)) (node (lf 206716307161192) (lf 8191291207615796346916) (lf 206716307161192) (lf 206716307161192)) (lf 9060401206))) (node (node (node (lf 106507) (lf 1117018061242564708) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1026937270387376212) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 936838892379308068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 1204243) (lf 126450951569432) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 6051207670890045292552) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 8781397859094644441110) (lf 1859683) (lf 1859683)) (lf 3178857)) (node (node (lf 103914386186389) (lf 9150611975841031946284) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 7305703361494888349704) (lf 14161600707) (lf 14161600707)) (node (lf 110621361574202983892762670) (lf 792721502327144480) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 774704900767711243)) (node (node (lf 827429) (lf 8486529196882861523002) (lf 827429) (lf 827429)) (node (lf 7969930299079227113608) (lf 6272586616372495335436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140204310388959) (lf 882806693175001126) (lf 140204310388959) (lf 140204310388959)) (lf 102259682131979))))))
set_option maxRecDepth 524288 in
private def p25576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb54684822b161d1a9e37686a6a0d3394c1158b90a0cf380c16a8d128da71aa436946478e5a191a832c0310741418e04481bb209141860f4905f854a3e7a82ec1b101a53e4607a8f909f570f247d54fc39f86091a77ac08b1de9416e150858aa0b3018402380748c6f18dc05a505780863c1282ac04300c23e4a829c0471e0941461b082dea09f011c793504d80863c9a7c6c05d1f19412e07e843901a5412607e90478876034a7d7cfaf01393bc609d801b1de101ee024807a8c631aec30e460f816a183c31850459f321af2821c16b03a940a61b99028a0830d840ee503f81fa40ea81ec6bd0d971cbc365503b81160a5406950398572034a81bc0f903ad40d61b081d49f4b02d47d2813493e315dc4f8503380ca0a5c0695031848e003c0a7502f8072027231cc0b50c721bb4387857ca05b0a842a3858a8c7718ec05a44c188f21302815c059028204d2814c563081d409e31880b48e2f1cc438b859ea04b04bc4fe502380a2046a810c2b706cd407e1768324a03b033c05d845a8d4b1c34352501b84b20af27c6c1010346020c17682d5029e3fe431e864a8c23005405a8f8d0c21406637686749f2f022c7cb50178206404a80ac29b0b1504f6031813ca027018c0df813aa01b018c081900ca02307ac13c500f82063f22806c1b102751b1635486c4a0171a9c376864ea0133f64803cf6b1f9d3ebe7d780b4a00b07ac10350038c6602d2800cfe1069d3ffe2ed82e49ffb016406b809900de3fee31086289ff30404099424185da09027c2c0651f093fde04182409feb0aac1a74ff3863e0d1a7f8c7370d331cc434c46618c7a19827f7c70d0ce53fb60308feb808a3bc2792c061008a3c927f4c2b7040d3f9e36d86a90c5d0ece033843906ea0eca7f2c6750dda18b27f1c0ef04e20af27dac08701de09c47da4fe18e461aba10dc29704353f7e05d80c71f4d3f760318fdb820604f27c2c2971f091bce37984f89fb316fc2ef4f319e6208941664fd78c7a19c2391c7250e453f5631c80b48dbf1cc436f4fd385860b3a7e8c5c909ca17f27e7c2c305993f36162832305e13e2e0768f8a8e671cd43998f6c9f9710f40694fad81d63eb27e4c063037a04e27e3c35701e607527dcc2c31f713f161218fc3816a3e34337466d8e5a19b27e0c1e70a5a0862333c71d0ccd3efe0de813e9f7b1984310c71d0c4104fe031813e9f77016c05a8fa5026d3ee61668f5905e11a5e39a86969f6f3dac2ef40a7810e029a313c72f0c4d3ed602680a29f671cbc3374fb1833a05b405a809b1f5f18c439686249f5b021c02180a28c6b18d405a4fab816a0eac31a86bf8e3a1afa7d4c373091a0eba7d3c04500e11a0e34180b48c7b1c7431e4fa58c7a1c7431a46838c6e3c4c09946178c2e1a0a7d1c04d040d3e2e04381851f15184e02d86129f430a8c7cfc06504353e76386864c9f37021c0524f998e5e19227cbc1eb04ad1aee39686ba9f1b1cbc319465d868610840e780b51f1a19727cac0bb0579184e08080b50c66184c32481509f2703ac0384669820604e231fc63f0e1a19a2108c08b042119ae30b866a9f23010c03847038e621c0a7c7c66b016a185c31c4211853e094a104c209003a08427c6c72d0c613e2e02580a29f1302ec05e83409f0f01941518f8583d2086a7c1c06100ed3e0677785dc9eff019c1ba83b69efb007c7bdc033040d3de602480729de303cc038433b8b7e3bc219cc33b019a0ce27bbc5810c113d667ac869683eb07cc0fa85b49eeb085c67c45e78b6e12dc2f34f7388da186e37185e10c361ca27b8c5bb0be53dbe0e484f89edb16fc2fe4f6b8e421a1e39886869ed31c842f046198e46186435783468dab0aa41a3460f8c1e1b5422a4f6781f6076a7b2c1c1067a03442764f639e1e00d27b0c5cb0bf93d7e0e683488d571aac348c7350d213d760e583488d131a241a486190d5d3d6e3998f598e6a1a127abc44b0b1d3d5609782da9ea7195c370c7250dc13d462e986088c8b186c3224f4f8b6e179a7a6c6190d2a0b6a7a5c48f1e931b74373c7350dcd3d1e1828307058e09427a2cf3d0b693d0e32b8f418e4a1a2279fc2bb0566034a79ec02f0062142a79dc1f90542094279cc5d1093e04bc2484f37862a17ca79ac29d04a13cce27b86f38e461c9437945198b721462798c5cb06420b62797c45f08d53cb600d803107353cae1828309011607ac14f82509e530cb41824f2780c23c9607a80709e473c8c5e383c917693c8e78c8bcb079a2eca790c11b005e083278fc30f06113c7618985f29e3702fc06781d69e330f7c1e38bb89e2f019c1d94001801200140008425078e12241d481351e2b1b04789c70d0c7d3c4606280cb00693c3e0f681ef0b693c36033843f07653c2e03385e70baa0eea784c0f31e0f06c40ea4cc78b1e165c14d8cb98892034a624ccc71892122465c45ed8baa17b2782c0f31e0701840384f01820604720efc0b9018e076a0ecc1df017607622f7c5b70bdd17ae2db85d30bd53bfe06681da9dfb018407a80749df706d40eb4ef98872019c1f4837507693bde030843907e20ed2039c06101ee0fdc0394ef58542094a779c1f1049d3bc62ef85fb8bf63bbe38f8eed8e6a1cca775c5c309461782774c5af0b56151c2a082a504353b9e2e285e09dcb0b1418e82ee844707c414e822287cf126c22983a507cd) (q (ReplayFast.packedGroup 6 0x33d402d81431c560fe41f98e191c3e010420d84250e5d001e14080e520aa304412e816d1f8e36cc023819d0106323c8078f831fbe3c0c67a80bd01ee016c714900b0132001c02082431c323ecc1f69003084a387a805c101033a189431586470cc6053c0e782eb1ffb0d0c19b4feb8c4a191c0a84fe581e2029a7edc3e31c593f1e01f81e51f8302647f282429f633ea47d7cb65046e38b27d4cfed191d0dee1bd83790b69062e0c5818d0be53e9e21484549e770b6479ac6910d093c860228f029e331bd427b4f0d81f6116a785c103204539c61178e709dfb0ef425f40a5809606140524e49848e3ecc351473582d60762309c1a70c251cc61458e488e5f01fc7d7472d81b23ec232fc28b0cbd090604182408e4b0214814471d80be3f02216c42d1f511c6e03f8ffc8e3316dc785471580a23c82389c06720951c460cf902a8e1f01fc817470b87c23c62037c05900dd053e040814e813b01fc04e42438106090a0a8c08102a1055604081548757017c1d5409980fe0262206c08508190ea602f83a8875f017c1d743ad80be0eb20a9c08102a5086602e8218826f016c09b413580b604d2099c05b0265102e042840a813701fc04d409f80fe027a123c083048d103e042840e848b020c122470780c63e9a34ac7250d2919563988654802b1c7400a47018e3a1c0237bc72d204d1b26396870a8d6f1cb436446b58d6e1ad2350c6b70d411a3e35b868e8cb71adc32d46f58dee1bd2371c6f70dc5196637b86588dfb1c4c38346fb8e261bf2363c7130d8d1bbe38986fa8c2b1cd430a46a98d521c42376c6a90ddd1b6e35486da8ae71bb42b9470d8dda1c3a375c70d0dd5198e38686628d731cbc35c459f8e36167a384c7190b3d185638a859e8ae71c242b940158c2a0052779c2ed034a0a2c1924e5b853e0cb412b421b80ca086a721c1b31f8d19d62ea85e68cdf022c79d466181163cd22f6c5b70bd9146e2dc851a88230234208421f80ca087a10ec06504390886032822084af022c12b424f8116093a128c08b04a1094e04582528c67022c77942558116095223fc5bb08fd0ed603383b480f3018403c40a3810e028a054c087015104ee031813a8a3f16e428f451d8b721472241c5bb090511f62dd847c890316ec240407580c201d22f4c5b70bd105a60448168876f019c1db43b980ce0ee2111c5d51e9d02d61be8f0c80ef011c77e407380ca088a038c07700e2384472d8d491c860174141808103ce04e46c6819d01ca198460f825d02da090c33786750e5e1bb4319862d016a026401b8039008201cc5ce46619cb61984838466980c619a2038c07700e23f7464e4ef1a0f637b233dc68b0c9b1c4c33d407180e201dc778864c9f2708ac5924ef180c63f6c1158af08c9b018c7ed8c8e8c9319240e74195862609d209cc1b1027d01c603b806300e2065409c8c9c832b040c64e407180ee19340388eb0832706542f8819282733f7c09c4eb1845a393a038ce470cc201c4757c22d1aa101c614281e71c9a018c112813901763f7c038804718f9393607f81030cbe392e636816d17d9392604182ed048e19d4376862d0cbe001404c4e4780c606c47784d0184ba096c604465f81060694176900b029d19361428ded1a7a020c0d282ed0c9a35940728661182209740b682450cea1bb4316864f20dd192604186630cbe1c3439786730c9240c2330c04300c63e4a326c063036204e40818c8e80ef19343308e111cb635247218d1b00ba0a0c04081a303ce34046c680e520aa307c12e816d048619bc33a872f0dda18cc31680b5013200dc02080739d5e018403b807307da3ad42128eb09a0308948298dd68cc319846a28df31c7a34240d2867f85da040414781e7128d198614290551fd6017433f8d3f1a02305406d82251b7e011c8298d6f068a05b433081431c9a0204030807100ee03dc1fc83f31c96391c724841b008210947d84661834a3e8c33081ce8cff0a1404181e70cfe33445fd81a505da036c12e82470cea1bb4316864f203e336c0b6906f813200140a7501fa0a60894673467f83ce020c142906f203e300469a80db04ba0d14121866f0e5e19fc156501f85aa06a40f38083050a0bb4123866f0e5e1a8c80f8343068a0b7c6c2506fa0de089478280471a6d41be0d481e7050a41ae1768ff98202251a7f5c28500c237b469e8cf51822020c0d282ed0202097412286750dda193c0a7816d1aca3fac6474fa3834a017416a8ff88c9b193483c40a5810e03b40524947810241da326c94720d637cc6f68d3d19ea020c17681a5020205541768083050a19343868673048e09140f081e504b23e8c6d9506ba0d641bc1478081034a41fc17681e7048e19bc39786a3203e41a41a182dea0ff41ec71e507d850a0ab24a3c94720f10eee03383baa0f708ac5bb50799c22396c838c22b1739251e4a38d3d20df2c941158d44928f41c404081a520de0694040828f128e38f468482ed03ce040483bc15520173fbc1234947851e251c1a1822b201541d60da84eca0db3c6c276500b834a02045bb8b0f05da407c080900b02a9251e836822b16ee2b6c176825d1312251c839c30f060d41b614781a5010208ac1558b77161e0bb4080906ca0e341c469e82d519a141c604081a520d641be6f98ded19ea304414282ed02020974836c155048a3fbe7f7864ca0d7) (ReplayFast.packedGroup 6 0x19cc31e86a51f46399c7838b0e8eaf1d5c7f68cb08eaf0a240f382ed048e19c4339863d0d4a3e8c3ab8f0906c2399c65447579fda310a11dc0070512079c11d8c111a7a1d5c617cb9d05da091c3398f9d02a51d5e0038d450ead304611d80070512079c0008c11173a2b6c1768f8d048e2c3c3398af103621a940c28e6c982308ec00390570eaf307c7c68bfb048b1c1c5f6423b8002001c14481e70106017411d82451a7a1d5c5ce8adb05da021c12386711f6618f48018fa308422c3c03180d3037e2f042138435177a2f162c68bc48eaf0a240f387571822307a3abc16b1f61091611d816b000e0a240f3808300ba09145ce8adb05da069404382470ce23ecc31e90031f461084587806320b90916003828903ce020c02e800100c2415c60f82ed034a091c3388fb30c7a400c7d1842117f606c478480d30eae0d7c183423b82d6001c000824504762e7456d82ed089a09cc612c307118508ee69e829b0512079c041805d047636cc60f8c2f1c960bb402282471f66400c2198c2507e201d211dc29b0512079c02e8db3047630aa6d9c16b05623eb269ec1a5033a3632608ce4b05da1c1c1238bfb0ce218f47d1444d82d63eb4051804b15e109160008eff055e0d8460d8fad172108ee0418c1f185e0bb40d284291f85001e0008d3d1bda00fc5b28db31822001c1228e891aca38a41468e2f033a035c01c844d0c3a187c3238627013208ec0a94e29800234f401f8b651b6630440038e891aca067412280d7007201640408e9b01fa38a47ed806f0c3a187c37b86271d5f113c04d4e9b9bda000469e803f16ca36cc60880071d12359474d819d048a0a6406b8039057a09647c98099001e3faa74dc3551c053a2600080071ce303e4737c3590ae706cc0ee444d80de163471683e31c5109160b5816d1aca03e42b94007807e2d946d98c1101ae00e46f68d3d0002384414582ed048a394c312861d013201bc12c83bd1fb638a422680fd1aca001c1a186a3857a19b6068845a889b00fc5b28ded1c220a2c6d98c1101ae091401c8d3d1ca618740378625013209646478fdb1c520ef40d280590102000407c844d01a2108415e86370d4a399a226c0f908b5091669e8e11034a37b4176828b007e2d946d98c1101ae00e402c8081000205ac0b68d65191e03e4336806f077a1a8c73782bd04b209147d99019200618b4210870f089a116c7144e6f9a7a3044000816d1aca0d8470146a381f2384406686a31cdb399c0ea46a39c220694176828b0d463e647d98e6c8cdb38440d282ed05161874323866d1cdb091c00781549ccf0d0c1b08ef3201a419a6d9c03f16ca00040778e671be636ca733c2351c59398600b8f9a9ca70bb414586470cda371400782469c83012c7cd4e3d81de37ce0268cb89b8b0bb40d2814e8ae70d64288c1b303a900fe69e80011a8a3ea46b28e03182203640b680f51bda37cc708835505320af46e28259182203646f6803f1f820264146862d1c5e16347168e29083a14442b94df385163f046e2d04f1b6535e672182bd062e09ea6a2d04d0001342619580d29a030a640e09048997309c40534c1983823062324cffd039d001e0ce8648800300047298001000e390264ec445077530661538cb8806f11141dc40078002351c00381e70506306412e82432032036c041805d000234040ce816d204e3f547c9803700822e447448f791d36109474783ed1f0530660008ef118352e061ba8071888a3c5a000c0711ce23abc6f98e3d1d622e0460c8df3051235146bc816d01b23f046e2808100ba011c64e900f1a123c0c7c180f71cda00040a18e6f07f20fcc7308e6700823f1a000c0471e0603dc73680bd1f063f7c06c816d033a402c83c80411cc20fe41f68e6f0002399a83cc0990136096420d820704123984017839102413f1e20d84250e593f0612f8fc69d633ac45c04f938072035c7e04eb186ae06cc07981dc9d5f39c40038f931d5e41e475850998836026a83cc28303ce08b484c8005033a30b412e816d20f2090a84ccc2d204f03940b6825d1f813e4e00382831ce201c48138d3f180234d412e80db1f26414c7218d3702d63f1a813c0711a02409c6b740079a7a001c6f64e71a0aa3bc46f98b819ce22e0284bc0330419425621c8f16a10f10e422d4ef1a0aa421c7785091831e17ca843d0552122421a849c0f103223e6a848c22b045a2f0a847c3751e2d42361ba839aa11700cc1ce50898b6e17ca843c0071a7942162468136a10705ac08d4e2b8842109c212842917822ec45e281c100ce38aa840c19d20f319cc7ce8150a0633efc587502ba0620cda680c00700e208b48158d9f045a08ac11281e71a023fb45e1506986ea0eea680cca90502340412190190c5a41a406d8c2ca0d32bc478290531c8600dc83c8c089a030974680905315b540ae115902b2102415c834508184560d5c07681b320aa0754554818aa0ff091c83dc2eb066d41e60b58098a0ef14841dd4fef829e3fbc1235071809a3e6a837cd9b0852109c6d086051b39412e0238f02a0630a9c303502f86de0eaa815d055167140a621c83baa04f0d5c16f501f830a3e6a7d8c0431f353ebe30282a7067d38ae15380d2800f01c47d88d65000e3eba70cc04d0e5f03c47cd400781ca06741409055182209740b68fc71b66011c0038f831e0603dc7148c8f201e))) (q (q (ReplayFast.packedGroup 6 0x109c5e08bfb202e2c3a5fdc1e705120bb412386730d4a040416a865f038e3bca130c001007e3c941304bc382da3f02130cc5b0512413c0308f911c960982324c03f0512079c00080f917863fb45928aa90c922afc14481e7033606cc0d88b9d20d62c3a5e1caf1209e0a245e1816b20ae09825e1cd7919512afe0ea86718312061c2f9464986b22e7431ec2ed1c92399a228c4270c25098663e8fc117d900fe003803f16ca09846b28141191e3f7467a444d87020dfc2da42619c06414400040ad86c206140ec409f81060a2c1768fc2800f0004003809f015a09845bb80df01ae35bc60a8abf044e2f0c6df4261815a027c00082611ade03648268c1484c3001c056905304c236fa0c6c18d1f3502b604f80070002192406b80ad08a23002138c04b203d02b604f864901ae037c05680d5000e00041388c0717da18f460f81b306b2403c2268bfa8c7b079c17682470ce218f47d18d4da01a2fea138c09f0c92037c00380011a9a089c1178d571f1609c46ee4d7986c207626abce3d1aad35460b58db29a9b19240038001044e38f463e4d3786be17ca617c1b103b92f0e0c58fb48eaf10e41da4649813e001c0008649164a413460080d91a6a19768298c2f1a6d192604f80d5000e0004324875717863c9456d80d916722e44807865d161d065e09084e1032d2f0e8268b9105320d547f18b4f04522f0a3abc75715e235346a88d789857375c06c80e71855375e60380dd1b3535e660d80d91b09354606a8e6e9a9b03546088d508eaf41545784649813e00043ab86491a9a3c9456d80d9167135363ab8007013e02b4000904d1fba3532324c7570002001c04f8649184b3fb45c84649815a03547928b9d1a9a0bb4324818718491d5e04f800115e21d5c6a9d04d1aa331b406c8bec8eaf001c000809f01aa1d5c5788e47015a35348298d511bae08a475c4d519f1a310a3abc7571c9641345784d4d83ce2e7458782ed1f463f5c1234d478b0e181a11dc29901f20d6415e409f813e001c11d8ce7845e393a288c3f300e908ee000809f16ee001c11d82618452393a11dd04f1b7d027e0038001013e08ec673828903ce351c1178ea10a2230b46a6816d04c23e4a6a6c0f91b3d14461aa8299057a09646168f9302d614440b68d9e8a230d542884d4781de0a641138d4706aa37cc6e74d47845e3f8c6ee423b813e08ec67380069a4b00bc08d4ce7845e3542228c0ef08a133061ad85f288a3089c6f98d368477027c0038001047603bc07c8451045e3ae2604c03907ae106c0378ffb0135114669e828903ce0bb412386710ce618f47ce82271f46054c7258c0917f605b466d423b800208ec0cd81a51a7a410473d423b813e001c1178eb90002001c04f8227045e08ec14481e70106017417682470ce219cc7d990190c4218f47ce90030c5a3e8c2108cc119ce11440a98c0982d63c2c604816d1aad11462108bfb007201bc22883bd08b63482673ce4b1b8a00140378bed077a026c229845b19793306003828903ce0bb412386710c7a3e8c04f822f1982403465cc22f1a4919260d89034847733040258cb91bb9027e00380010476027c5928f2518b5091621a84271aa616346a6409f813e02ec07a80ef01f22b6c59c816d2062067414c828903ce04047f782eb066e0d545c8409f813e40c45c8810105320a240f38355048a2b6c32e8b3902da192232ec355036611368218e28848b0d5408082990512079c1228b39089a1926840844e889b021c0d18aa90512079c041805d089a09641398af10486012c7d990031c562ef484985f2848b068c14c828903ce020c02e8e2902d60914309cd472005113e67382bc848b06cc043829908423984069409f848a027c7e4801b1e05027e6bc828903ce0174729809f089e3f0432481c11a26373c03b8d850c263a742788e9e8c270a2404183f31d3e3a3c21886128c9335e402e81e70512394c04f844f1f82018432e8d13003200ac14c828903ce04047f782eb1b9e36141038259048619cc33186488cbb394c14c828903ce020c02e80d30842400c7d9824705d61972227c16d1b09027e047829901060d5479082bd1c9609641218fb32032400c3168099013e01042278cb31ef232f26bcc08f18223fb46544c1186b20a648298d78848b3044744904d04893a2614481e71ca641545fd8c1b05320d5415e825904863c847258e888cbb0a24041805d1b0a034c32e83369d1319cc7ce8e6d82020542729c19d0346336a608cc111e0a006c7e44e438512079c041805d1faa406483f4c11982205ac714905717f538a60d9835905320a240f381a3020236ce83d8fee982306cc14c8e431a260a240f3805d0346304460d4d47857a3ecc673c259048530460308083010e3eb4069825908423f1211dc0070512079c041805d000208ec07a80ef01f203f45928b9d16722b6c69e8bbd05da05b47f782471ca600147d986251d5e400a11dc007000208ec5928c11185f08a46a84c11a09e34da383c3611a8d08ee003828903ce000411d8c111a7a36cc61782891f821c1c8278dd68e0f0a247e08f8d19ce1c1c8278c7c99cf413c6734db3811e0a240f3816d1c962ce46c682ed048e19c431e8fa30e0e336a608c75718222e747c68af1201a2c3a6a2c29b057930461448fc1209e3fb463e47578512079c0b58757173a2bc417682470ce2) (ReplayFast.packedGroup 6 0x103e2158373075e40f42074d1381f20d8415e4cf58202306a673c2371c15336e0d980d299a703e40da80d299a3111c1dc4cc383d6093a399c7330e3d32f620a841317d102ae05583a899732fc40a28bd699530144090453f8a7e087264ccf9d0c56026a621c1a30202053a617c299066d30ae045829f01a530960808bd89837016c7d241e583ca097c7fb4c11886614941d541b781a202fc10e801d00e9042e0db810b0275301e0dc82ff053e0cda5fdcf410d5d2f1622f849508d92f0e37a873a824b04140b4411f824a006c08f4bbf88c211f25dec659055d0e8e2db83170be50e661cc801f07452e461bb839a957f3d3c2d4851a956f0b041908f31068d2aa626e846108fd251e230848091030c7c17943798b5e146c28c805506f20e6a426c6a50d363d047e947318b3a0b3a383c4971ee51a96040808305e91a5e26f815f09a919fe1c885188ce716fc2f0465f8a12141c01a465d88c2134a329c2b12071192618785f28c7b162406946319fc20d22309c8810ad221322bdc6970ca515ce15b859285eb0b0c17a445183d60942193c60306090abe040807f02e7072c0b942738e461782138c01b040d09861ba83eb1e2d091e0278f9a848b091c0d18244848f091c66781ab1a95091e0d481a5035a334a122c1a7034a34720dec1b501f6411a089c05b091a10b478a8136815b0a141a28fd50d4e0c92055c63100dd028e0518e6907b6397a051c3c5079e399204fc1b7021605a204ec1a905aa04ca01fc0dd0082106c04e400782d2044c26940018002001c6f6803f19ce2dda02ec04f014d00fe7928c98800f000401f800701aa017406f80e301ae027c6cd8c0718da012c8498ab721223e6a04fc09f014609c460d40a39952027e04f8c01015a316a04fc36103ce027c0568d4d020207740ec81b302d6197c60f409f83ce30bc0ee81d9036605ac3248c4280bb027c003800100ba02ac06a8f251672036456d804b21263c94554909104e6028a055cd5315e1017604f8007000230ac02e904d01ce2ef204fc0ab013e3092055cca9013f00fc04f865d1649027e0008361000e035461780070156035401f828903ce00041b0809f1fda2c3c08081bd053206cc6a881d4837b04040de409f813e310a0e1c3fb00f1027e080809f0386197c6588c1115e1070e0b58d78813f023c04f41bd8512079c5ce82ed128d027e578905717d9017659c904d1855001e0038261048a017469a814118b63f74668405d848a098401f800700020abc02e900f0cfe08bc6cf405d8002001c01f8261048a06f4157824700ba3f740e1405d8cd234f40f3805d0ae6027c30981411789091e1228d3d0002001c01f8261037a0abc12381bf0ae6184c0a081bf1971091e3348d3d0512079c2b982ed048e19cc7ce86a50c26113c2fa863d064d113e21d84ec837b0a240f3805d01061c1c14c857b0176066c0de81c108a205046898731089d114614c808308a23614227cfd506aa113a2bdc707055e15ec3348e53157e050469084f31a452afe14c84511b0a0d54721457b855e405c38382990512079c02e80831ca62afc7ea90190e1a091c1758b910282344c1aa833d0bea18142bd8d269723079c144808300ba3f5480c824705d61c3414c8d8506aa0cf42fa86050af6368255fc299157e05046898bfb06aa181419f4abf9ca60a6466d906f020236141aa833d05d6251a383c2af1fba34f42b986130cff050465c45378a6e14ec2da463d838e054a309c1e705120bb47fc8cda8ae736340a08d1a855f01740f38289055e0b7c65444519b36109c6ce42af995211441aa8d3d196215cc15781bf0b1a2efa2b9c4511a7a32c404f82af037e2e4465e42af80c6027c210813b0052006c07f8e4d0cbe03bc0b580d3055e028a228cc43028231b2122c03f0002114462d87070ae603e406681b3036206d46a48cd11a9e091414481e700ba020c0d486128ae72ad407c8abe88a3000407c803f178618f42b98001007e09845e1863d08a203e414481e7156203340cd81b1036a19fc0ec816b030a307c80d8f928cff079c02e809f0cfe2f1669184350b1a349a31ec28903ce0d6431e4451800200fc5e18e7108a12b1e28585b4956303e40ee4451978a03e414481e700ba020c55880cd033606c40da8ac71d6a114475b444fa032113a563c28903ce0174176809f1ff21cc2558c0f903aa05ac0c4818715622b1c2f94ab183ce197c080900d156217ca5fdcd210852349a5e2c28903ce18f61b0863d1cf509c607c8270978732a407c83610ae60d8407c81dd033606c414481e7196241ac6214bbf9962330c65f81a5086a027a5c8c427197d1cc669084271a451926080865f1961098601f8007000219241308b3915e22e445928731173a0d5416f427384e617ca398cbbf01fa0a245e1819d1552079c02e809f17f62c3c0818cf5178a2b6c0b68fc10e622d3c12c8f0b057a04841ad8d5789c217ca5e2c10319ea018c21080fd010e034c0df8bc1086a2f1267ac0cd02752efe5c88bbd19ea2e7414c8289033a079c1aa900f161e04040a18bbf1aae02ec0778adb02da36ca6abc35505320a245e1819d1552079c02e80831aae2b6c0b68fc1169e0af412c826f048617cc7d98477200604840148e2a9aaf0d5414c828903ce017404180871c56184a5e1c04b00a22b6c5e18b4e99eb06740f3805d013e)) (q (ReplayFast.packedGroup 6 0x1cee5ca8143160d0d3606580c7069a13b439d4bc995d631940a08c3c826f086431f8136904f008c00b81208e7737d439d80c701723a8c2f28bc903ba3a844134bc98e7637d40308d6b1d422f226b5c06500c635ac7108cfa9d4737d406580b908b63a8a782c1411b113a7606380b91ce7077418a81d69ad705046b54e2180c638826fac34d096e031c06584ed0046005c09080611bea2bda710c22f1a5937d66da8023002e0484664c22f199136d60328023002e048464a477380ce3a5239dc34d0926032c063877b0ee61d346da85e90b5a13b46fa831b0e763d826fac0c701723a041918753061a0c141b2815f03ad36d63a6834d0ef6032c06480c70eb20cfc19084ed1d011dce1a6877b0bca124c3a685cb0ee61cec2fc477380ce01942ba85490ede15dc3b94da986423d841a38d5f8d6a1cf25c4c22517111cee78c873a99ef07343e84c458d0e0b3a5c1c75b039a20723c7c14118891db60e68822869b367c249878f069a174c06580b90eda116c413482b825e20ea413c06500c2005c0128db5041a081c758882717962d9c11682b71705209e032806300da1f5441f82171c6633dc11b81411bea0d84784476d8ba6019400b80250eb61d347508db50eda08344138eb11c6613ee10b876e869b174c2db80cb01720d3427d81cd03961d0c22d875b019202e40338065004e005c6da876d104e38cc76b822b078a39cc76682bd04de17cc270839a904f019c03283d1045e38823b6c06700ca01845d98bcb16ce14a42ab876f1d621db227dc0cb017220743ac806d08b6019c032806117662f2c27d8b668df308b45a3434d818e02e40ee85d300ce0194030834d103a1d640368b37165a2d0427dc5290aae20ac7588826869b3c2427d86f90d6a01940308d5f168235b46d4822b0699357e03280611abe2cb4116834d1661357e11b8d5f069b0d342c6831b1ea11e3e6cf8493096e1e3a6d4c06500c235fc5a04d5f845e08dc6af4d6b80ca01846b58b3f045e36a23c7cf0505be3a747a681c50f1e200e196830d06cd1e3e40184f70de21a1c7a4878f1f9e1f2c74f88069e933f3c3a948038046005c09081fb00ca01847a4822704522be23c7c1c50ec2215c3ec88030392174409782c51f9e1e3c34283150d220b6c18d8e9d06cd3d3616f8023002e04842db80c701723cc41ae8f3903ad3d2664b8c750466321a79cc4df0be53cc603280611e2b31cc62f822f15c532866508ae9045e321a785cbc51b0a3f4a784c06500c22cec6b3822f1b453c1e2488f4908d53c166da85971de3005c0128fe905bd36d603280611de23c145a8cdb5045e2d42782c06500c208a411a8b669de301940308bcb1c66089c6f04eb98456089c6e04eb780ce01942c085489d6b089c5e54eb180ce0194757c5050a8d3a8606580b908b53a7e22f8bc51e923ce274ec58d1d373d442e983550bd13a3e781801d1f3d3a2631186c107960ea4004806e9cdf0c3c182467786de0f041d44043808619da6bfcd7f045635b2734c0cf017e0772733c0bf017a18142c54e6583ea3e7a730c1a3020204da72fc3850b69394e14482189c9b014c1ce83a108f21012724c10f027519de07580748487090c33b86a90af1391e1cb80510a39390e2da8e2b88860e142084c7b98f632042448c369c53174c7a74df3861a17ca6f6c5810bae181a6eec4032052101a6cdc0451f0516662cc859b1b3530ae0d98c2a9baf141428c4b918a36146402a8b90872b0e341ca80349b7f006c8324db3842e382a3f1c80b0e971d2c3f187b29b43175c7bb4d9f8ba617a26bcc5d50bd1319e1b9861098c704bc68b4c618186314e0158f9e8f7f17a406280c1011a02242d585d309da136a384c7090dc611aa3d7c4e1062a3dc23a5c74b0ed715c43b5474b9aca1ebc3a8874a8ecb3194629816d17c91d2e3a582c500520064045808902420b3c34286910eca1efa628c2cf18771a3c39585e090b315a43e1484f810e0064045802b041a09ea405c313010e022c15b8278900b0b0416747e38ad6204a3eecc5d02da2f7219dc32306751f3e3438fce8f33022c628879902da31823ccc08701162f823b5c56b109d126624c83150ea2021c01480190112048426f81988ecb0b143cc449989321d46046808909ba35e224cc7650f9e1d443ee82c3059e1a3437184990fc51d963b580290032046c6b2808b01121d9440282c5059e1a1434888590f3317440978c3b05b51dae01480190236030c0158f9f016e3c0c6b2808b01121dac3c38747058a0b3c342868d0d221b8c4058c6318ce2b7c097879898cf0b140a0814718760b6c2cc846c98c7317c5718c3505aa08ac633835518c5202e05b80c103ad1dae3b582c1059e1a343718bc5101530ce6198bd702da30d261dcc3b05da30ca6cec5d11ea91dae01480190236030405b81d70ed5126622f849908d91dae16280c300563e7c167868d0c8a1b8c5e2876b095207240a58c5f045e31ca6cdc46d1b1b0b3c6c2c68f0dc9065e0438029003202240cb81929af3118426c4d6f803200ac1034d65818200a409d4c51811602246284d53803200ac1064d3d98aa34f46334d518d321a4a6a7cf4d0e71353601c806f1ff61c3a6a5c4a710bd34f60b68be69a6b0a5c68e42678d0e099c1694d2783ee07e42da4d238de213e2690c08305023f5268ec1e90439346e7f283171f35) (ReplayFast.packedGroup 6 0xf441e583c502560ef406580b908b63b32095c2d7077a032c05c8027002e15241cd8479098201841de8027002e0e6c23c80cb017204ac662454980ce01847108ceb196e15245774ceb99d60b5a697c5c30bc10b5e16b8e211d0e34bc0338061176613bc5da4e879a46019c58b4e25879a0f645d24e21877a3a82697c06700c2348c7918d2f078e2f2a6dacdb51d8e0f947644db587b60f7476d4d7f878a0f441e78ece9a5f019c0308f23179d348e1e783d107963b8268fc7331fb133f65dc83c1175d33e67db880499eb008c00b85bb02411d4e3a98c3b98763f4a675c479104d33863908cbb8d0e201258bcb1707c20f8c76d4b179daa0f9476b454987c632ea260c3cb162d0b5e1de80cb0172018416b85490982331622d8af28983152416b83bd00ce01842608ea117652e261e18ba89707141428d4b3f97122db2260c3bd019602e42a4845b098120ae3d181cb1061130616b805700c213044158bc68983018416b83bd00ae13045d483c317951cb6040872c966b07ec169483f8d9619922a4c54905ae0ef406580b900ce2cd441f83e507ba2cfc02b806709823a847624b3f88b63b5241fc3bd00ae20ac41f4b35877a015c1e283d1079e2cd425f8ece966b0f3c1e8854905ae0ef402b80cb0172130422d8ee08a930b5c1de80cb0172152458bc3d108b63312576c68705a515260338065191a08bc65d45458a9216a42a24ae1818e02e40ee485b833e34ba425c3cf1d2d1dce1e28e8a85af0b5c1f183e10ee60ef441fc05700ce12fc76d483d8b7217ca16bc05705ae20ae257849b10e10b5e033877300c20b5c5da477380ae01841e483cb078e3bf45e7476d8bae3ada3aec0cb004e10423a1c37308151cfe0d18cf4874f1c8434382cc869b2b8c564816d15c10b5e1de8057097d08560358b8e84271a247e9412b80ce018457c83c915dd015e0638057017204ac0ee8cf900ca084c16b834d02820e9c25b881d1e6211e410a82d30d0e1ab41a782a9046e35fa1d3c34d02560b5c0a080c700ae02e40ee8023002e0e9a1b5c6df1a450d3616b8213018e015c05c81dd19f20194031834d19be08bc66a434d80ca018c0118017170612dc0908c4b045e30e216bc213018e015c05c81dd19f2018c0308023002e0b5c57e8b83096e048456f42d78426031c02b80b90256077467c8493069a112c033806500c20dac097883b10461db425b84011d462d045968b37070e35ac29482d505ae212c7128b3486d7084c06380570172077467c80cb00c20dac59f8d6b09da01845a08067166e019459685291d6e008c00b883f096e0e9e0908f3086d7015c67b812a8427031c02b80b9025607741a6836b04261db41d3812f19ed0e9e033806300c22c5c1e48b0c86d7019c03183e30796347c0a08d988427019c0308b4107922cda095c34d0256084a10ac1fb03fe147c41e421399f2015c249834d089616dc03380610eb21d6c25b84010ece1d841c3845f08d61b7c37884f903961d0c22580c90172165c15e83171e71015e67c8493069a112c0338061004e005c02b82130e9a0b0410a875b096e10043b38761070e117c2e8846b0dba0e842cb8ef10a3613fc30a421580ae04ac1a6421380ae17a42ea8d6b0ede1dcc032885b1c1104b618982b706d504ae229875c8253018c0308bc8824f04ac093861080d70f2c1eb8e8680af33e41a6844b00ce019403180610046005c41584b708020e1c67085e5024201ac094812d046e015c67e412d80ca018c61c806502823cc41b08c86825301940308023002e0484573406b99f220ac25b806700c20d342258401070e33842f2806b025208b41148023002e04840338061004a04b45748aef15ca0d54294820d15da3ac416a87e6825b008c00b812100c6018456f412980c6018402b8b1680d7008c00b812100c608bc62580578046005c090806700d6015c65d406b80ca325a02bc023002e0484030802500ae3ac41068af9044e320a02bc4250046005c090806100ae37d4097812d02521cfc3f3821504260e9c57c80e300d61842670ccf9092617a42de85d51ad61dcc6da884b10b714a4755484b8fce216c435845f025e3c1a415ccf9069a20ac6708ceb079601841e483bf175e1794013801710963ac41cf847915f1212e0308ceb079201941e58b6d08a6212c10b83a50fbd33ae033806500c201b45b18bb9045208b45a68ef116fd33861a680610bd235ac3b983cb07922f4a415c7d500c60184415806519d633bc67e8b01046e08d46768ef119c133ae0318061002e009410b883f0baa3ac441e820d03fe33ac1178afe99f30d34225806700c601847108cf9080a3d3c3ad87d51ad620ec0978d2899f338841a68cf900ce01845e683cb1db13b8e2448ce09c430d34225806700c210147104db19b6208c46f84edd844a089c5c24e259f5e15226accce916a605046ac4cf99ad63d3a27dccf9028235a21a6c4fb1ad60d347a74e219c42127c258883a9c431d6c24d87669ad7032c0638d6a89f70d340328e21176e13ec71a822f1dc533ee35c838a89f701940318e2519f60d347108223093e13ec3a64e259c4212241a68bb700ca019c712822f1db92ede033806300c22f3458a8489176d3a8e06380b900c207340ee8b3e9c430d34710806300ca018471a8b6b19f605143b34e219e9e17546fac86b042e1f7a6b5c5d309d9)))) (q (q (ReplayFast.packedGroup 6 0x72c1878f1f0606053418d81730696023c15482788e0b15a42b38a688acb129c18787050552102454644c98aea3d5a204c1fb04e90dae11c8ffb061e10241b585b90e0e37b4264901f0c92132c814831b124a09cc35787030aca28ba381c56912411abe2b48a0e8acb3d7435686af0e061c8c34a856914aa26bc28185c1058215942ef852705b124968148925206a24946f68a15127a3dac4884a278582314250ad0290636249453f82a90e0a289a492c2390812249450a8db38ad224a250acded0ad2286453789b90396140c402868b0d0e1bf43568565069215d418d860c924b37b40398a1505c215a46f6890b1b66249250acded0ad229fc1548705142a265c7b5c4a70b8215444028f6b0bb929fe12685930822009c018801f14fe048c25c82e1094e32b2383c36b049a1c1a850c411086e110c2c74a2f8ad22962383ca2f0e0e09ac28d83851c56104421b858ea133129c81ec5bf20791c1625385990e092a362cc907e94ff02341ca85190a3e0e141028034945f28bc5c1803104d629862c9841094a7410c2084a2f8a0a146c28c820506ee3c442084705894e072c8004593886e164a1b5c36b14c21c121b5c30f06d6407c15b824d0496294c517870694a71c14187836b203e159c2b68a7314e216fc4db82c1059e1a3c39590a10bc11c163828a7f13a2201434686e3178a2a32382ca53061e0dac80f824d0496102484c8a2f0ad229ac3828a64945f424c5175099861e0dac80f856914d229ac2df89b305820b3c347872b21321782382c2391ffa1c147a088051365407e196901f0c16132c84fc5ad1e5128be2ea8a2f1ff140b621b8410945f110c7158f9f20591c1e2cb8591086e416a1b5c30f06d613243838567213e28ba50bc4a721351c1e50b870714fd285e50b8a538ad2294a50bc56914d2129c50b44c98b6e174c7e290890c0e0bec2648e42a143129c5385099894e29a250bd09b14d10dae1b58a1714c3159c517c56d14ad285e529856914fd0dae7fd836b142e159c2b6849514c1285e50b8569092a2a3250bc49514b90dae5178567124e0dac2b68a16924f15b4493436b8ace15b4530836b14e528be84c8a2f151a2a841b58938a1334264491856914ba29ac1b5c1cb09ca0dac5e2509f8ace427c253909ca13f159c84d909d8ada29c284dc59920791c1e54f8707151942662b48a12a1270df421f84109247159c2b4892287fb0ff402484049ff7137c0af8ffa9eab3d54305508185820e9a2bdc57b0d493d4e7a98bc4a0ff2bb42f050798b76192281ac943146e072c81a48cb9196245a837c0cf067d41ae0e588a0a0cf0c4c8445065820a046a40ec12b103941761908630867b0a7c0dc833ca0af00c400f8120a0a30b041685001a002178253bc49d14ed41361748ab8a09316741665043870a41061bb851883f307e40f5851aa07b178481cc7210e631a1c36f8730a06b0c6c4ed86898d12201272bc5051cad40c60e581769ff33e7c2a24e578baa150272ac685059935ce72a8d7309e6395a7d8c4a91f612bb65768720944f28dc513891b08be3fe258bc5d31a8d1c2e58b870aa053182c2d68e6e8e0f117c3835027803e083280fc60b203716842f945938886164a805c2b504f90bd617a8f591f9d1cce39985e09ffb140c2bb85649ff713542d286488e0f170c3834273925a287c5438a791eba170c24e82730d5d3fe6253846d0dca1ad43478f5d100a2682670cce11dcd3fde3728fef8d1e2012318c6311dcd3fae0d780d29fd314a46d848cb8392232a7f0c4711fbf36141694fdb854216427ebc1f1053a095a7e3c3ef0a893f162e9860a9f8704140914fc1894a129c24a8a489f63129424a88d89f5f12744734fad835e076a398c73108d93a260718e889e1303cc03c4db38aa236ca089c1ab02253b662d88f089d1f112c76c4db5852e3a3a2a4c3d10a9135fe6bf8db49f53069c0aa4fa581ba4262604c0dd1811090614582408e4b10ac392471d851a1c72216c05f08591c6e01c871a9e9b13747a64fa383e6087a65bc423196d3e4e1908f609f2307047d74d1b81e2346a7b3c1b51ecd0636076818c8e1f035c3874f29861a3ca242cc57110b13e3602590928c670a743194f8b9f16029c00e801f04a203442084f8b817a02fc1288f818066104233cc6791e820b4a7bbc4490542034a7b9c44504c13dc67a182ce9eab16b41814f4d82be3ac27a4c1e91f3d3cae2d58f4e9e470a5c1104f19805e006c1064f09860a0c2c187866e9e0f07a410f4efd8b62151a778c0f10151394e0f38e529ddf01440914ed98796130258bcb171e45348e184826b1e551c2e58b8bcb0e162f3a58bcd23162d3ade0758fb09d63118426a4db18b7e3e042fc4cb786e2104c205490786820cfc18683088cc307c433046b99b6208ac65b467783fa07fc483438b87a6106c020842506de127c33b86bd0d7212a41c54ea3894e127442b4ea18bf23bbc2f04e87840e14725c4c57d06aa2e22710c6df08d51ace1a784fd0dea1aca675c1ab091a04d2570c35715c1130626083d707ba3b5a662c22f1b3132de1138dc2971317d419f42d78b1a1512095c3bd019602e422d812b05ae019c0308cb717122e9265bc549175e0efc5e54b8997660f545dc454987922e2216bc54907ba0f5c16b83bd00ce3a8476b454985ae04ac0338e2109833b141f18ec885af) (q (ReplayFast.packedGroup 6 0x162c2ca4df99d42165a5c3cb871bf208dc5b54b87845a08bc5c34ea188b610f42c845fb8b7e17ea6d8c4df09b205642768449087616526c0c4ed019a162a4f6c5bf1d41268e4f68323134527be73e84f51b0127ae16189ea85e70c7c2fe8ff105e5114e7ec8db10e521bd422984f693d727ac2bb89e888a7347c18f89f108a615a44f749f193e227ca865c231044a2d72864c3f5218f0b7c2f74fb190ce125443b4ee79732342672c822b1c15263618f83211319231618e88c491af3ec446b4b7b9bde3ae45bd437b85960dea4f1c0530241264e4f1832313311ce6190831f13251a5634a87388ffb0c7c3fe4a1d820e04242da48c9919237bc1178b7a91cf137c26948c9845a08dc5ae48c786523422251c4a3092e128c25688c8896b111420244a3943a128c46344ab895612d447343fd880a0ff478147b782561eda6eac25105420a542ca4dcf817a02ec19f4dbd9b7a37542b18dce8c33186477350c58b5a430e16f85e883330064090819882af0c4419a81570609430619985890c1142fe24e84b311e142f62538a76a177127425988a88e6716fc39950b9839a04bc66b50b792fe15ac54f50b58ade159c4c250b381d21152858c5811bda1644680858e9437171450d446f9b0a11ba857c4bb1c5142b62498f4e9f270b7c6cf4a79859229e27adcf931eb64142855c2c11ebe2fec16750a98d0e190a297c2170a5d429e7a884491f8936d66da8408a14b3d044ee50a38b2e413c200509f889a0eea84ec2a51cc9291628c8055040d235e84e8a45093e235a2fdc5fb0bc1132637887370991427624d84b111cd426625d85ee8993172427284c8a103138c18d8fc4a0f3146c28c8f7b80aa3dec1cd505d855636a2820c0bf09d93bfe1968efe9b6b137c6da503d8882104281ac58708ae163a818c4ad213540a6271860aa03f16b43045015839a0d3a7fdc4e31d893cce1c3851e94af3ccc2f0497594ae15c42b4897494af295c2b589669fef0074019839a9fb712cc4774fc185560d1a7b8c2070a353dae16383029ed33f0446c88ed093e29ea7aec4e51d3d3afe2df85c50b82276275ec44108861c1a75dc4bf08f925ee182830701160b1a457c8af093e25ea6c9c08901160c1a46cc4b3093a12bc46c4d8f9b1e3af427a8d929b1f13c42778d8e9b23364475d84f31d7d0b1e16382c900690666044808703313bfe1838305011616b477f4f57a13e3b1277fc32d1e8e0c1c15086088cdf0c0c33785b49d8b0cb43054e8786ee104272fc5bf18a1261e4c385690ad625ca4c3c9870ae229ca6dccdb90ad215ac4b84db9930a15c45384db5862220f26d9c1d306cd36362d584731e9d2bb62a38543156f111c78b4a679e1e081a4eec1fd20a118c6356834e86d716fc2e289dc86972bb42f14171839205c2013c02714ce009c1a584dd0b7618c4324836a9273427454f4927924e24e2529c43714a52a266dc822f16a929fe036814a94f30c24182829f04a129d61ef83d9079a3b12534c2c11ee205d21a5c34b004e299e2dd84dd1be50d2e01384dd14ce0d2a318c6490c61299e83c863086970d2c0138a5b89ba41e252ac4dd08c20154028848094a316b42a34a399e821b0e0fe82cc8bf31c3436144c98bf2132427b4a2f9f3e151a50dc2c10e2e3da250cc0f51b6928566c68470942713942fc4a0f82ca0cd426a85ab0c1525f616085cf0c29251680a8596927b07ec28d492d9fee2f12495c4bb1e9d249607c8eff057924868408ee6921736345e247238b6e37ca383c5d30c0d18c604785a4804f009c38380270c620daa1c1c3831cbd18c601386310e0f023c8504703970615147c285948c63009c1a545a584e61042047c033003e023a139c0d1017e09ca2c9c0fd05791596188815f09aa16942f9440986d60d2e2b3834a86d70dac2b7856d12dd0dae4be857114cd0d2e2b5856912d50afe12882951fb509ce15e8592811f0e141bb8e86804f0c3c0468ffb06d6242c047908909960c1c18485b1058e09cc15f8b170822009c32980d30e0e09e215fc90b0e460cfa139c0bb019e104400f83771f3609ec0b9c5190419023e047830f1ff60dac0b98f55203e0c6c1398a2f0d5e1c0c2b489af03960d2c3184173811e0c3c7fd836b0e460afc5448a87125a287c2df84090bc205cc3954409893a29e215fcffb011e1c0c7fd808f061e0dac3918a2f0d5e15a42b241738d1e1ad418781cb02e60d3c15f82a908120b322b2ca5b135e072c82e834b893a2942047c30f1ff60dac1a58f55203e023c2b24689855209d22b2ca172069023e187836b1ff60d2c04786891245023e1a5836b061e407c04785650d1316e432484cb061216b42d88d470cb74104208408f861e3d5419a808d0cb616e432484cb06120afc2d685b11a8e104401383770ca6147413c81fb011e0b4434686592061196e50b87048acb15a42b38a1286970c3c7fd836b0e46196c1a58943128a246c25385bf0bc21c8438f872b0d0e1a4435a8ab712210d2e7fd830f0e460d2c51b909914710d2e0e58565154a0d2c4ed465b861e0dac7fd87230cb61a22485c0bd01a20ac42088279003e3e6a391c2b704ea09e40268f9b0e0f03c42cb46899b66129c2b4892b0b7e17843908687100a242a32dc36b0cb61a242b48a188d13129c2b4903d1435196e2b28569039629d44dc834b86421a220b9c65b0d6a) (ReplayFast.packedGroup 6 0x122474a45a18196031c27685a10e662edc02b846109ba135403187530c061e8c09181791a521ddc0a08da48ea72edc2e4849d08c2137426a80631a52008c00b811b0d2e05e46d281410ea51cce02b846110e2180c4038c510586397a301c023002e420a2d0c0cb018e13b40648023002e180c841846109ca201c1618e5f0b41180e62885a19e9e3a8a064c5a101921d642ed80570ba6180c7448f75093e21dc39990aa8eb3032462880c9024621c20efcd5f21b5048e24f87768193168409186030192015c3ac81de864f16b42d5815f0d2e0c4419347598fda031c05c80630eb1077e09180c900ae21c2064c5a10246180c06480c700ce01940ef88710ba6175419f8e8910d621dc190812b10821f7c7598e130a523b023efc5d30b42031c05c8023002e12dc2f2812103ba04a47ba47598eee077417190b883bf1f7c0918ea30b42175c44285ab05c21fb427180c9018e019c0328063106e344470082d50eb20cdc34b882b03be360a41bc06500c6123410b8cee8fbf168409187df0c0520c67548e930a52381a3efc4e50ba61fcc06380b900c607747ba81cd025e335c2f28cdc8c0720c402b85d3106e139441141238bb6168403180610046005c30184dd09be048c0ef87df097a43723efca170ec10bc618e82f08c071f7c30148078f2a1a5c40347df8b56138c87e475980ce018c687848d1cf11cce41183210fbd180e2d087330c0617d405c80c703ba176c065806300c213b41718d171e0a2e5a399c6030b421d6439983210e99180e30185bd144e1f7a301c5a10172031c0ee85db01960b8c301883709da1dec3b7c1cd1b11180e2de85a10172031c0ee8603144e1d32301c5d70b7a176c2f0871f0d221c8434382e30b5a018c0308023002e04a408d876f1fa6180c50d87cb21ef057c7f4c3110609286e160812f05a20b741138b068edf019c032806300c2345c74a8e09172e362424581410ede1d342958a1a9f7b112c2b94df58c9236d2341c8050fbd168634185a118a3127425987668b4316f42f087210d0e1b7c6fa88050e9a16846284df58fbe1d9c1608c5085e30b0c1784c51896631423d4c49d1a5e1ca432287210d0e05247e981c910321a5c3d445a18b420b0c3e5830d0be613745e287d8891f117c2474d6b8a5a3fa23aec06305aa345a341d0f70eba1fb4438868300c6008c00b8777024212f40978c4691cf037c0e78fbd00dd1d762d580c70172008c00b80570ba635ac6fa85e502423dd409481d70eba239a87dc3c51d993ec609588409eeb1dec27287669beb174c74485d500ca008c00b8f7510ae37d409087670952324a7bac06500c6139487d8fb11eea222287bd0f71ad616ac26e90fd8eba134a87dc06700ca139424684871112085c71148419076139442050f780ca018c43882e521ee33bc3f6812f0eed43de172877700c6018487b8b0721f308bc68c50f790e204bc3f650f189c23cda751c89509ca21c2744c7df09ca1fca002c48d00092f0e162831d05b12efe15b859090c31c8436f8f2e8e230e446eb46839d4612544304631884a3a22133c4dd177d049e02d8126815b016c34140ab834202b2008c3d7007a01ba002c1411d120f2c789871100220014055426584ca099c31844f789ee2f0c2fe42b5865a0d9c15a8efea1b3174c30382a71f8943560228074a01742c46d04f6d81f63f2a31ec5870c7936c62c380d294130a6c66949f186620cbc06949df839613e24a2c9450b1d0286050900a92c3022404684d892bb35fc5d590d9179d256e2d585ad0229255e283838f0a3124f629e85b491630c7c45847cf8a12080c28d41f983f2095a139c2730f6f0c5c87046c793be28ea361c5090a351a8e6f28bcf044e38da2a7c27b04fa0ac412b42739b72236413943e783fa1f3a139c9870d46438c26f83e71bae09cc23090d509b206ec6d890e709d9114e2b8856b13e50f9e1f386a309be28221f3cdb90d460e5c1c783871b6a438c26f86730e3e1cac77686b50f6e255c3a8846121aa1364271815d13da3db401a850907ce114c18f89610ae227c21f3c6730e4e1b1c39086871b6a0f9c361854f127a3f3a1f3c96107cd255e871827384e63a1a1f3c95912ae25741f3895a903b022404583088ffb432c2ca47b7903a04ac3fe87b6a1bf023486f50cf83820c12351d0f10d4643b24b0d0cf12c143d60238f82a1e702dc06182bc869707f41a546a3a1c643c487486a30b1d439e06890e6a1e3375c7bd8b82a1df01247c150ed9bf243ae86585909f2b03347ca46a381fa1a8a874d0cb1a89439e05f82bc9f4b01047d24a4583d609520f6c5b103da2912138c02f04e1439602a8518a1c70c54870c5b91e71437e1bb80349ba3374411a8b94a1bb31c457a8141188d3f0615b827c9d770a7c12b4a0988c23aea3dbc7b71f8220724f5c2a304392786153858a8d8727b44f586c28a9f27a42a789e08e7f123439f49df94120c744ef50db863e0d223e7c7cf1f8143661e18bb49e23137c233815d1e22435e81e84d89e23137c47384d50822057478849a382b213523e7c7cf0d5925862a889608e731ce44d14eb983fa0bd25bdcb7b16923ae46d650d588c2239a869c1fd1f9d043e08785b48d873f6439086870d85433e2ac90cea1a30f241f18b8ea19f154c4c150cb817a02fc2c54b7ba1962dea6d8c4611b61433621d845a9d43))) (q (q (ReplayFast.packedGroup 6 0x163c43585908cdf14ac7918590835f06d40d78f56868f0c04266866e84730c74772834704721a224b5c5bb062e355a4b3c32d06c5253e00e908a923303cc0eb489588922822444c1bb219d22164428b3f16ad2216442822b044e3722442cdbb046237ea43bc05900b6017c5864025806600ac012801d06223daa438c5bb09ba17ca435c7071a023d42433c05308f92186797845f1e950bbe19182c505dd215e082810909a921062708480907739e42948dfc906f28d44f48323133d20ae12f84190915209e15082569047173c10b8bc2903310e41dc48078fee374c72c82251c151fde3fb8233045237ba3fbcdc1045a36b23f9c9f10c151fb63f38e2d1da214b476f47e78fce387c2928e2e8fcf14a42938ed28fb31f645f547d58faa2f7a3efc01f00e91f66635816d18b11f56627816d18bd1f460ff81fd129d1f060238a668f3b1e743e0825f0f311f2e62980d28e771cec0a381411a291eee3dd8147028234323ddc7cb1609019e3dd814700cd1f2e0a18b848f772d4c0a18afe849f349c12747b98282312a3d4c28f051632123d1c1a1199d0ece1f483b28f2b0dcc21583aa8f0300e4037477b886e3a1a3b0c01b0ec11dde0dd81688edf06fc09f453380aa00d41c785328ecf020c0408bfe8ec300c41ce437b806600c41bd41c381ee070a0b9c04702e51d6e44f81cd12311d4e6c78d9083e307c414e8f9e8e9b0884066813e8e670114090468394fa129c54d4615887e0df41dd460386ee40f2295c2a50441122e4b4852b12e21ee43dd85510aaa15644b6896b12be375c1c383912016259c24589728847108c22a453380aa083a295c969129214cc4b3852b12e6174c86188a51e163a7c7fd89528a5714cc29589668a6b3cd482845338a6612dc11185e712da16a42a6867f12d514ce4af85330aa6088c4b6453392be14cc4b68949114a04bc16085b70f721eec80589730eb214d4191895912a637cc23a85571bae25aa29ac3210eb114ce2a9895e8a57139474f88a4870b16bc26a84d9070a40f224bc3132041122e24b88610ce5117603488c91a110d4629685271d2d0b6e2e58d4f1ec104ae1b9842b00be02140d1863b0da6102a094c3bb0066087a091c0f700c2070482340c987d22e02063c1ab210902e61fd80f72199019629a848b05b9018e26e8eb080af085c299401780c61d9c06380b900ca01840648017104607740e68d8b166608bc6b040178192018c3b3805710e212cc06380b9002e32b409484bd1d3a075c065c5bb1aad032602b82e4802f008c00b811b024233d4878405780c604ac41d87670196032402b84e30c16180c3d18d9f15c23cc4271860b039a0724411879506a21d72033c14119d1018e06580671c52018c24e812280cf019c065845d0a5604bc064805709c6182c18d85d105820b6c65d86928a5704ac3ad84b7125a1d8222ec49300c7019c2e88063144e1dda171c31b2051018e033812f00ca018c03082e5160e43e46774067818e02e4030806709c6015c22e81dd0a56124c3a682e30fa21fb40e685c316664004118907e8a571d3424f82e30fa207346c3445d80ce138c02b874d0fda127c77587210e521b7c37a8bc51ede1f643d7878080cf04ac06580c90046009422e874d0a56019c3038ec50faa0b2c3e58615096e3c2c3ec4615897a16ec26e84611c86134a033c74d19ee117405c80c703ba185403380610d0612346628b368d07117405c80c703ba1854031806115fa08bc66f461580ce01940318cd5091a358a295c52b0192185476287ca8c2b127c06380b900c60184011801703ba437408d81210c2a07347a687f68c2b019c03186148a57127c301852a8c2b33742468d968a5714ac3f6460381923d3a295c5c3187511763a680cb0192031c05c8063093e11743018bb71a5205046d281dd06ae182a22ec057097a1fb42dd849f1a5e1ca437a8f6f0f02138479b8057018e02e417187d103ba1dba065c45d0a561a0c39980ca8917122c30a47339ffe14aa065c4931a5e1c7c77685db0196031c27687530e6612f43bd812f08c21ea23a9c4930196031c27687f300ce019427289ed1d2a38242ba8d6b0a8a1f9a399c06509ca1ccc7e846838a56117424988770ce61c8434386828a571174295887100ae1d4c7d887a38046005c25b81208ea714ac3b3852b10e203242f4852b10e2031c05c82df0ea63a740eb875d89be42223a9cf3103921e542d0c4df062a4222295c7530b421174064806700ca018c3ae85d1058204bc09587a300ae139442084b710ce117c5e28c4118721b7430a84ff0a56151c44447a38b421d7409780cb018e13b40318ea305ca345a3aec7ed1d12015a3a9c45d0046005c09087531d4612dc7d847538b42032c06384ed00ae0b943a947598b92353c7e8475380c6318c3f645a18eee3dd402b445d8b42032c06384ed00ce018c3a987590eba1d4c3d186730e421b7c2df85a10196031c27680b900c6018455488570ece43740eb8c3b08da05ac22e88068f4731443aec7530b42032c06384ed01921d747a788708ebb019c031875989ca31223a9c5a1019221dc3bd849f1e9e225469787210dbe2f1455488668b43032401180170b4221dc413875302361d647a788948eb321dc06580c709da170c61d8f4d10311d4e24f877a8b43008c00b85a102411cce3ae8e088c07019c0318d171d4e) (ReplayFast.packedGroup 6 0x24e049800f01b6030c05b8019011600ac04482bd112e1f8c1a983090257081c2d8851a81b7024c207808b0112036c3f18c4f065a3c7c1aa86f90b5a17a444340db801e103c06280c3012a430c2e981350b161be45d84095810e022c3f8888705c2173c10b80950582313c187831b04f60b640fd8534812b030c0608337005608743f88835102e221c18e883a8127103c049812b02a6036c196809482a7021c04586ce812b00640158207012a3e4c3e3412b818603043f1833681b7036c049800f018a030c06080870116022419f890713c21be418685ad1762221c0a985e906ae065c116879f15ae2c7c0b68b3081b7024c00780c300563e7c06180c10116022475786c10bae241a04ac08701162b5404a8ad104b62b5a04ac25d04be2d1a049c00f011a021c03e808b01121b4420780930e821fc44478835073e17e46b288170ee20c745908b7315b22e745be8b09047a08fc06d842b06e6068c080812b0c6e18447ce809502a117e606186eb0bf10e7e44788350fe2030c0158887043a0e7c40b8c4f0ad61f1a1cfc771063a14a45af4093801e103c36880c30056024c374821d105a09943fd87710a520e7c5af42658116022418583070b6617c44b04093801e103c049875f1f8a3d443688019005602242cb82650f1a1e1c6278ed91ee11e36043808b0f1a204c2b587b3062e09e23c6cc4f1b6909960b58f6704ca072c046808b167215845974265810e204c62781cb0f860994567475f801e031406186e90b16164237cc0c3018a162c015821d0ebe3102374c0c30df1024e007840f01860bac37487710df2024c3af88828ee3022c0448b7517362c8a3afc52902a51be628285d50a8e1bae7a48b828dd3367c16f86d1810e022c628874b062609e2367c30f04f11b062d68efc8bf31514045808906163b64528457f803200a408d80c10276021c04487d710921e343af812f1865144e04380890326023463e8cb30a261e745f6442d810e32f4043808b18fe326c5f7882b1969003e007840f816e0064781439f811602245ac82ed1635091637c8b42801f003c61d80c100520064015824502a614a43f48771027608341cf812f04522bfa0a9c0c3018a162c061802b043a02345b2808b02a50916061802b043a02340458245081e2d940a9c15316de1494441440f8bea03040468029011614a443d87e9073e04ec2ab8771025e2c0c5878b19051210ac1b985630afe17e4608439f8a5221b2122c2450a5221ec43685290fd203040468087005204ec2ab8771025e2b2c587842b06e60eac35f86d9045a2c142c68b1101ba105422a424580520304061802b043a091409d8b00848b030c015821d011a2d94215808715a6022458d808b16b217d402f807d0202068c1228b6b0c0a2d7c14582ed02aa3e7431b80db01ba2d6c2c68b66848b022458d81a3011a2d941b9842b005a006424684e70dd21afc1d483bd07860e745b04135818600ac10e80c1005204d42e98887027621d4294852516022dbc24685ff16d504d62d680c300560874060808b0112241c18580930fd6220c44988130a520c8c5af40939aca030c015821d018a022c2c58093026a054c29487e911160c8c407415396b2158c5b7413596e6158c5d14093818600ac10e808d173a2c3c5b287e705aa1fa2007c0c30182022c0448b45001e024c2d689068127003c5a280c30182022c04480930b62241a049c0c3005628ba048c5e70741003e5a285211876017c046808700fa00b400c808b011221fc6b28135024e09140498afb15962c0c58a8b0f051610c41b9839f1622003c392840b163210645ff8b0b07ea0e72007c28b05da1b4436786d320323e7431d8fa902a602440078240873f017c06e8faa83cb1afc1d540939aca04d429080870052022c044809315ba2ca45bc82ed05160e7c35e8fb31f3207946218b5502d6408c57b439f811a2f041b9842b005a00641d583bd07860e745d640938a420234016801901160224218848d01262c945bb82ed0516103c1d783ad06de0ef45d38751073d103e044808d164a022c5bb808715b61af47d98f9903ca310c5a7816b0e2a2bc2049c521010e022421686bd1f32103c0498acd05da04047d4440f885a1b043758f13091a10c40d4808b01122c740808e6118920c8c27340938a4210b435f84310352017c03e80890516024c31a80db01ba2c7c5938c6105ad04d6290808d010e01f4045808915b22e745908b73024e2c240498ba0824f031406084ec8127068c080837308561234089842d081e1af43608f990d963c4c7d48151081604d411e823f01260254093487f90fe0b8444bcc510fc521fe5a2889710fe006401587f118a620d46288817041a0c8c0ff8b4a98a70c845c54c51811602246254c4f811602248394c4b861a0c1a624c08b01122c745818b7916e310b48228fa8968b1604061802b1ff12b5656a8b4504c62dc25cdc2ed173530ee061802b1f3e2d8c00c8c3a98832eec2938b62987708a41068b4c97ff03140618e290446162a5d8c08b16ea02345d88bbb0ac6223c72b8882978700cc01882ca976f13845c2c31510792e061878b3f049a3daa59fc03502ce25ea586c0ef1f352bf6079905895c317147db9050944f038c0084a1b896623a216dc32105b5282644a858e93d311642cb49738b0a16424b8c1ff201114be2e7852e8d13)) (q (ReplayFast.packedGroup 6 0x4dc09f4015802a09fc058c02f1f3d02be1e587eb159100ee29c893c802b09fc0118029005e04dc5ef828305122f8c5f080150ca6094200acbdf05122f8413f802f04ae0a445fb844317da111c5f5837308922fcc01187f117de0a245f0828317c60a3c5f380b3016202bc07f8031003600a417582c705fe0bdc5ec8fa90c961afc6918bdd03c6005401d8ac90fd61fa23f8c29117ee04dc21e87f0910b0cfc2fa857c811b10a4219842f17de2fac5f6808d0e250a3603783e317e907965f48beb06de109402f808d077a038c09b8441110a2fdc1468bdb110e018407a880f206640ec14c8bdf17c22f9c29681a103ca0a2a443c44b08010a3609b80f9051a0772442c441089604dc14d880f0801204e1538061026e03d41aa88131b620cfa43fc29b1f9521d607b8078906f050c5f840e7906e2b22071c0e301ce21d241bc22f17e904de41b8bdf10fe2b245fa813717ea20dc441c22d17bd21fe5fa8837045e2f7a43dcd2704ad038607280e110eb2f6c4228ac8906f02ec0668f9f003a07a47818ac9106e2f721d6c48d075921b67a48bdc90cb115c819485f9e062b2242cc4f317e5205e5f7881717b521267c28bdc908b15e45fa905317ba08cc50c8be28f970fc43ef8ef68af32f7c5fa82ad026f1f2c5f140e98a420a745f0829717c60a945fb805b04fe3484386857d01a203342fa85f709da2fca006c29d17c2020c14b8be3054a2fdc02d827f01d210a431d90030d523e642bc857d0ac617dc5f68bf3099e2f6461282ed02a9002e005800d026d20de11a8bf4821f04ec086810e906b0d547c8482d81e62f6c07b8bef10570fcc40bc4f517e1204e0078bf4901f018407a80d28ff7068414286f68517020c14586348fe30a0c1448be3207e2f823f5c3bf17d201241de8f828fd30eac3f3c52917e91b265ee823317c51a0607a8be304662fd233ecf17017e01d2091c43102462fca146c36117c9090e1468242824710ac2128bed17de0234091466197be0ab61168bf4850f0f2411b823315922f748298bdb050e30441b6837317da13cc3f342878cfa1a041198bdd046e2b248298bdb045a2f7c7c38be7034203a414382ad04b2109402f86bf0c6a020c3304681846e08b41198ac917be2f748298f8717b60d145f346618cc22f8233ec52507920a1c21286810cfa1afc3648c11075a15f41b6837309ca2fb43f3d03d17e51f762198e2b17ed1f5e5fa87cb8452413c5ee47c389ea13bc6ad47bf91561ece2b888e08f4f15b4452479f846e08c46f2479d906e281418e89d88f332754518831d14011e4e3c9899d0646279a3c9c321063e263a3b5c83706420c7c4c847418cea231446946758cea22f239ccd871666051466b46c78e721b1a399c145028e30d2374c30f0dd11c6626f89a28daf1b5c3a085bb056e1c6439982b70ed51e361b78c108ef3007c1da4771958616dc2dd84bc8daf1dc43bc46cb81ae3532206c4130846158c36b86cb08191e1e02a83a08847104c21147798e820adc2db904d0b7632a43b54771856e16dc174823515891dae2db82e9155d1d063a085b91e3216dc15b82e9158a08d455c474180360ae415b87408ebf111c1dd47478aaa2a523a0cf030e3111567f384548e3316dc1748aa68df31bac6e98e0b044e2e62375c6eb045e08a45a446eb9b5a08d45ae46e99e3e06e418146d191923b9a33ac8b1116518de0f682088c23070c06d45f98a6a15fe6aa822f165514d611a8229165911760da81dc82a732840a98af90456325a122c11102d1054e0a9822d15cd036e442845d01b60912289c0f721a913064e189fb063a288a256c9fd139a0c74515445d910a08cc11a822916b510b621d901d09d9103e18a811e873f0f2c1df8bae84b70f5476a419981ea01e2064c01900560322095c019005604ac11f40218a0a16046f685d700421502090c3e90a3100b604b8176801f1d440cc800f005a00640148121010e02240c98d4b04b61d1c256879284b7096c2b0879884b7023404380891c96316a0ccc19910be15a44224199a136003a016c0c1016e0774405802c8193081c5c1402d8ed62164245400f818202dc014800f0ea200b4064825b03ae137c18a819884b71de43a888650952021c044825b032631c40e487a684b71d440148019024103263bc875110ca12a406080b70052006441a81dd039a0484638402d8ea212f2010cdd70192163a007c00f018a00b401083ba82a708bc11b8c8680430314016800f1e2e003c0628021010e00b40148019011600ac044825f1af204d438c867509320c244bd83ef04c204842d8835706aa064c2bf8153040e147412d425f8baa430a12dc42d0a2508fe186881c847b16b42d88540826b0c4c186874a812b0f44260400f801e04d404a41978fba313209ac7bf05be1f8c01080c1018a02dc06187cb0032022c015808918a20cb448385ad0bd20d540a9820701b708bc11b82351b55025606d888f001e08bc02c80c50186030401080b7011a021c03e808b011220d43e587f1012a205c6b28337063a37ac69d8c0f1c2233c4707823f047a035c01c81a3020210ac6334095801e04d401080c1018a02dc06187cb0116022478f86c1012904d601080c1018a02dc06187cb057a0b8422e40db911e15ac40587c6812714a45dd400f801e024c06280c30182008405b87cb1d5e1754447856910a5) (ReplayFast.packedGroup 6 0xb1a009c0af015a2f7c0058bf3001a2f640018beb01662f5c02d8015004614b404686350d7e199c156821917c6004c0f1906307562f745f783cb209e2b22057c0af17c602f40568bdf00360bda057c0ad17be000c5f580b317ae016c00a829b052a2fdc5f0852d01063e3c72940ad80162fcc058829d17c20a945fb8083002a0a5c5f180e101662f5c02d82a317ce06a431d86d3015700345ec800317d6133c3928bec811b002c5f9800d17b2021403bc4cf17d900460118029026e035407180d308762fba005c02f00162f7c7d08be700162f7c3278be301c202cc5eb81ab005e087c0748f9e801702cc5eb800b05aa02345f3400b855a2f8c0018beb00222fdc296807701662f5c0d5848d002a03fc055800b1f7502361568be300062fac0088bf70a5a01dc271813717ca0d5419f870705cd01de0018beb01662f5c07f829505322f845f382d50266031a008c2ad17c602cc5eb81ab00062fac246800d17b2005407f8137053609fc0088fbb00ee0b545ed8be706b203e419b815b03a900460068bd9005e020c0088be080ef0ab45f1829b04fe02cc5eb81ab00062fac246801501fe306c7dd814117ca0b54564881317cd00460b38256801b000c5f580b317ae016c00a8081034600345ef80ad17c60234070852100222fcc24684310c761b141d683af077a0dbc5f4822b21de2b22008c0ad011a0034059814d12b6000c5f5801108562fb43ee8546802301dc5fb801117ce18140568be3022604dc07080b317ae068c040805b002a03fc8018f9906820bac0aa4011815a2f8c0068bdf01662f5c16a8010815b01dc5fb800d17be02cc5eb81a30102000c5f5801501fe008c0148137053609fc05780d3101e03e407e8ac917b62fbc0a0842517ca1cfc0568bf305aa20d45f340af80ee2fdc0598bd7034602040018beb00b600542108443089210f431d8bed17e62fbc36280ae811b01dc5fb80b317ae068c040800317d6016c00a8be301c2048c31d86c5011a110c224843d17da2fcc5f780af86e6123405783a8811b000c5f580b317ae04dc03b8bf717c6044c046800d17be0b545f3814f17e61234014802301a603840d180150102016c091863b0dda432c2fa84e6829f00a40118e6701a5048e0598bd7001a2f7c04682d517ce2f8c089807717ee000c5f58023005204dc210843101a6399c5f9408d97c6044c0068bdf00062fac0088be7011a048c0a7408d97c600445f380e100ee2fdc0598bd7034602040018beb002a03fc01180291f7612345f98e671831004608980e1001a2f7c01781e7002202341288be083cf000c5f58023005204dc210842501a62fbc07b814f84562b22089c07717ee00345ef80b317ae068c07f82a705422f9c5f082ed03ce055203bc00d17be039c03b800317d600345ef80b317ae068c07f829505322f845f382ed05aa1c743328f9902a901de0018beb001a2f7c29680b317ae03fc0118029026e01dc06a80e301c202ac0698bef17c60b5421d843717ce2f945f98bed06aa41ec5b84077801a2f7c03b80e7855a2f8a03bc0b317ae00345ef807717ca0b545f3800317d610cc0d180150102016c7ea870d0a5a04dc5c4407780062fac21980b317ae068c00a808100b618ec3628fd50cd600345ef852d01fe02b410c82ad0026078c5f183ab17ba0ef40368077159102ae0018beb01662f5c07f8023005204dc06a80e301a62fbc21d843717e6044c5f6400d801a00bc10f408d81662f5c04081a301fe005402d8fd50d4e400c7cc80ab064a053c5ed83430e6900460598bd70102068c07f801500b63f5435390031f3237141768ef302d602ac1a181d917b500360598003029a003415280b0801b256c11e85410b5e0452001c00d17be000c073400d80062b24017821b0119000e0088521000602cc5eb802f108a2f6c0cf843f17ce0b545ef828d1f3e0fc40068bee887f0a340088023005204dc1d8882d17ea034c14c82a311062f8a146c031003619f204ec0b317ae008c01481370139004601880110775027668080fd17ce40cc16a8bde802302cc5eb801501fe00c401780d10842111421f8439043a2fcc5f68bef17be06ac04280e30022306c1db8bd7013a039a008c43917de038c0598bd700b610842228bf30356005421f8bed010a1bdc30e8003006204bc24383b717e20fac1f98be900222b22001c0b317ae016c00a80ff0062000c2108445087e10e45f98bed17de06ac04280e30c763eec36d848717e20a341db83bd07d6108c5f4428d800611145f980b317ae10840d5843917de038c07f8015087e2fb40428fbb00b63f54386844717ee1484272857c800700c478b828d159214fc5ef8003011b09045f14003805e04dc0018297011914fe073828d908a0fc41f98816813b21141f9883717b5000e0598bd700b6005407f803100060a6c14b8299052a2fdc5ef8be717c206a4041864b0c6a038c5f78f1707de2fd42938e530cd60fc43208ac919720272099c63f1ca5000e0598bd7002a03fc0118029026e034c389880f01aa03e45f78ac917b605040cf8133015a3c4c001862305190236046853f17ed193e14b80b08c97199c83b8e52848308dc5fa41e78c9e1a9c80c81e705aa09041558ef285ef08ac42f42c797ea0a0e09b822d045e2f8c4078ac884ff008c014813701aa038c069843d17dd094617582568167))))) (q (q (q (ReplayFast.packedGroup 6 0x67c0d48d32834b1e340ce81a519b11e363d18cca8f03059c3bcc46702291db60458f7685fb06e417e82448a2b14040ff85148ecf401c2ee4759865a1d0e18683028e83009c32e473f9d5a0d44705473b8c122254305428181060a0431a471391b2127c46e43958e261f3c1ca473991b223dc2588a488a8716b42d885428e6b42d485b472f970609bc2cb45158a9a1452392c317125215a44a142ad855a0d22178c2f11aa2208a38ec4b114fd13e62e085510bbd0b8e37886ad039a3d7c17184f8865f1994197471782862b7a389c5190cbe081428f470d848a3d140b446f78ace29ca168cd8505a11bce3c987988ddb16b42d385b310f51b4e0868fc88d93086426c46c586463f42359c3231ec11aae2e285bf13991aa66c98f46811b03ec04646a78b92284a1cfc3c9073d1a0618a8db28cfb15544b8467b885242ca330c02f0cc1028618a80a08ca319446d046758456339a320c42b0e85168e1f7864082e7168c0b9466b81ae1e020cac2b70329197626e865c8a270fec289466780fe1d9a332c0f1048d198600d8f108ca31db4858464f86263f02325c30d1dfd15962758a0e8903137c2b2437f86ea0dfc240464188723c3231fc30d12f50fa61f490868c7701447b146398236047c02982668aff0d4c2f9457d87861e320d6c1ad0bee18e22bcc4570b060ec43814215842a3a420b9c5a90b6205ca151c2a3044115062a081c9039a246a2a0d06b119d14fe0e586b289ef139427b453589be37d202bc55300ad14462d985ab1d8a133479442b5861a0ad2273c21d1a6a1b0a255c5910b1e3e14250c3b30a8910fe15d89e8886704bc1b9440d8de634ba205c4e91a8d0ebe15b82831f810eb62ea8e571d5e41845c143ab880e41a4202437d836a41b21b9c323058a1d621b6c1cd095213e202bc5d1074a015a1b3c5010a5d023621e808c81c30c4c070433793d601cc181432f84fa09dc1878826864b128425543119412165a17bc9ef1cfd0bae5e1844c829304bc0a442cd867239fa163cd6119de05045ae42418482182a156c6ab05b10a9e19682411d890a761868966851b0b1438b428b863e3f42143cf3f00c10a0e1049011041909fe30281c1089213b2128c60508922782121c5010b9a167a120c36506c62254304421982d206ec26941e7889a3c5a0f2d02b0c15078e82d89e1060507562b68569154106de18988708357012c3974149829242a44024173889a0eda0aac98d1335053e02080d902da32640a84137826e053c2bf8a8909e62d420a7c535046a08a45b584f316cd04de09b8d5d1bce13cc6f04137826e053c1138d6d09e638ea0a7cb4109e62f4a09bceb51c6504ce15b8596824700c400f811a81d312cc0744113894e286a074c49f095229ea071c0e311da125447b40e7995a30f40a28aea81c7129c7d740e1856e0d8a065cbcd17a217dc5cf40c78e761ce2059c2690cf60b32058c5a90cfd02be2ba8bbe815b3de4827859681570704276409d8622032a046c2a719b501de33a874106420c8c45f4061862a0d9a02dc0450a21002621380dd082a05443288f9d0da618ac2058009013500567f2801f2059004602790de800b037c00240038022000c1208ac880232f8c0088bf48027158c121401180062b24117823510922f7a006c1f50439000e09b806117ea003c0018bf7001a00540088be30536160c0694011802a000c5fb8bf5001e018409b801117de10f40094011802a000c5fb8bf5001e018409b8661054a0044069401597ea02f407a8be3002a2f7c119886c802b2fd405f80bd001e0a0a006cbf5001e00545ef800d017a02fc141400d97ea00540018bf7001e21145ed8061026e19845f1800b05362fbc00680d2804701247814015800614ac5fb401381a60a94441400397ea003c030800300261484293852517be2fac0398be1002a2fbc071842900b62f7402381e91a3a00d405e836d06ea0df40118be917da0ef4206405b8d022fd400985210a4a2fac00a8bef0a4e2f7c4228bdb1056008e03a81b70ef1005607b87ca802715e40098bf51e463c1c3644013802a2fac2198bf500262fbc7bc8be907860dbc1d586bf00be15d44228bdb000604dc2a2802302762f5c7c281f11f0e067c5f18be117ce038414540238aea00542a28bf500262fbc01180f7001e04dc43286c88047004c43a8bee802700545f58bf5050e2f8c0cc805b17e200545f58bf5050e2f8c1e480e3108a2f6c1fc8be9002613cc35f8bf30db20794011405b908a13d45ed402388462fb200ac015108a2f6c2228bf3087213cc5f7401597ea003c0308003002a2f8c116823317be2f7402381e9006a0dd41c08172802b2fd4007813701ea40cc3eb8bde802710941df902e802321145ed800d88922162005c0fd10fd000e0018beb001a2f640058431085601dc5f9400b815a2f7c0058bf300062fac00980e301c200445f78be301a2027414d829517ee2f842968e53107e02aa009c0b317ae02b45ef800b17e600345ec80230052004c0cf81a917b62f9c4228ac9002a08ac5f18cd306b239a200ac0bd01a241d4197815d1f59004e0568bdf00262f9c00a829901cd005604680b317ae02b45ef8be500262f9c0018beb00162fcc02d8015026e18ec35487e7055a2f8c41a8355110a2fda009c0b317ae02b45ef800b17e60b54057801317ee11240568bdf0052) (q (ReplayFast.packedGroup 6 0x1aae7e79051131d17f603b8e7e86930e9c2ac8349017602fc22c897a86930d242ac846b0226176c1d385590692115c09982e10bf911ae22b85830b1d119e0b289f0886b0c4c50d819486930e9c2ac8349086a119c3ce44358692003c32888c886930e9c2ac800f08d60e5408f834902c20b247df878086930e9c2358559133a003c1ca801b06923e6c21a446b88d6176c17389470bfb12f450744a38ca609ac374446b94ca0e9a0b0c30f0062006c445887b04960584069434982261aac2f0872b0d6a128c4a085fd039611ac1a445fd942e288a251c6ab0ab20e9c2f0871f1dda11ac2fd85fd0aea138c2c8800f072a006c3e787990062194c0b1841109b511ae2a8876a886b2e0c0fd8dd7070e128c154846b086a29dc4cc44a392e6176c1708dd70f9e07e47cf82790e5e3de4368446b88d6128c25388e113ed11ae355867308d61ca437a89211219267600783950062006c3e78313056e2efc7cd827920b6209c4ce887f02c218fa233c00f072a00c420884668f3b003c329863d0b211dae3b5879c949b169c2a3423d847a15140f886e8859b1bcc16649fb8a9623c2233c46709d6058c26d49b58b8a17044da856d139d170e2e085c2930315542a889fe891715544fd446582ce29e21d3c3a70aa226042458a6c874f15641d38711081105664b3815908ca1c62518c2e506c50e9e007865114620e9a21ac4a71fb50e9e2048b831bae07ec1c383a7130d06b621a81ac8de715543794a418aaa27524d3c55513a1170e2e185c5138d26062b88569130115662ac89a7148215a44d38551149929ce50d82749487221c4f049a794e61564282851b0bb607ec4d38713124126a607682788a9315246fc49a7935215a44d3496393b22aa24afca4312be15a44b14a438ad615c45214a7b861e222c13c82b1067d15260788278812b02542a48ba507aa2eca517d0d117260f4474849df9d260f445ca49999242270a486c999121a277c4dd43a7874e16745174a778d56178439086df1e5e24844e643a7874e19ca504c2e514111286250858e94e7156441f4a659ffe282252bc00f0ca129463af8c9d0c0d292e2828eaf06ea2bb24a0c551128129062a88a40891715a42b5848a865f1f3c197851e87fb28b41fe4a4992ce165a51fc75f0801186e05e8f9a88d7178439086872092186c23549f7893a27da518c4a712e928be33987211c4225d2516c75f0b1d28ae0e5875a943b40f40134a1ba0e209e250cc3970cbd07b62d881ec942743d4877851e941f047c65641ed83da146a504c12d001e02365df8133011a03824efc4e513bd281605f80cf03b5280679e8a1c93fb15b42b38a6c93e31e6426d47478e8e13944f8474789ca1d1a341c5550bb6295c2a8868293f71544516420b8066007c10549ed8aaa27b2464c5550aa223224f8c551151527be031844113b127b62a88a9c93cf154453247478bb6152c3a341138aa2044a4ecc46109ba268e364810509b12676007885912e6034a4cdc0bb208126465c582351b950ebe18983ae92fb16ec23085b492f7003c4b8c6530b2d24a6494844b128e295a4b3c45708b2034a4adc1d50a1e29aa4a3c4a70aaa29da494c5bf125124f62aa8a309253170c2aa8a909237216c2c7490789da06ec26c479384ea1e4c13c486790ce11fa476c1c101a523867e78bfb1fe50b4622f82d108d92376272849d13d9232650b8a7c8f3f2f3c351879f043639d2463c2e51d512316693825490af13ac7e281b900c505260e4849f029118e642b86388e77209c13c41d183a6074400b815f18950d661ac873a917f340c6728231160d22ce1bd82cb158d22c63a588868f771eec6be48959786079a340c32d18a2018434081d1064e18f4304476d81de02a200bc0170ed91f9e00b87e68483005c12047a3802e1e8a3ccc0170f310a9e00b82a68c77005c31d473b802e1cea1cac017072918fe00b863e811b005c0464311802e0c42143c017050d004600b80108017005c0054893802e2e02447c017167d197e00b865e8fe7005c3f9486b802e21aa344c0170d1114ce00b85329117005c7b54887802e27c2442c0171ed918f600b863c9107005c44a487f802e231a43dc01712f521b600b8c2a90cb005c81d485f802e334a329c0170ca506f600b81bc90b7005c6804859802e3cfa424c017198d034e00b80d2806b005c01a4845802e3ba241fc845107d135e7ef8bc4869f071c1a7446589ae119481648458ada159c521483f947e15a4525450183fe1404160897d1ca920de12b8827053e182239cc2c902351c4e3898738906b12fc554482d9bc62f341138e3490572ccc5cb84f3172518c678986309047321c574822718ed205e26e89469027089c67645f98bf235745a082271ad9103624e840c8fe311e44f1430184622da2127c5b50602093a153c30d065a364c153424193e209021cfc39f179643ec76b45478b6216b42d98547213a08f2376c29f0dd90e7e747839f17711fae7a785a90a391fa679a82dc8a1314240f4851a800b3aac74b84311d2e362c7528d19000a2e623f3c0891fd501d605b807484b70f0c12d47dd9d9e3b6c1df8ee08faf01fc0428c008f970c3c18146ab8b861aaa074c08300fe021460a40e381d2038a3d1c5b50f33119c23280348f270134106478d8f1a06740d18cd48f1b216c66641a9828a35a20d2c1a50346) (ReplayFast.packedGroup 6 0x139454b42918a5e0a420cbc1970699089e6ac822709f50f7e3dc8c7287b30f8427383e507b20f7c5d444a792ba35fc71284a68aab085c44f454b8fb20d341e280030a9605b462b454b98d20f14635454795ca089457343e189ce0f841ed83d317950f865d783e11d99139e273854707aa0f5c5e74547978e0f747704197832e089c3ea448b89163aa2046c08d0259126e38988d90935150e703814519dd14f65b183c116c114e629c85270a523a6229cce010a4a3832049c09316c614945b7452f8a5e2d9c1ed8e1a8a5f0f841e98b608a43369c5e781411a55139e7678ecb07c62eaa180c3011dba2d4c1158dc6860337dc1808db68957324c1158c9e811b202c04640938a4e024a148cb691c3a0f5c718428f89562da2144c28905220a3c72240a3814608ac255ce1d078a388a1cfc0bd019a075a04ac095073d129e6bf8cfc8917212c5cc445d88ba122c1f183d51719122e5cc83d71d190856517848a80d7085403587731725126e258849b11ed122e5cc8ea507963a5a235c03719a21c1a035c06b077e2e32231ce991c1a14a4756445d9d4a2e4c1ee8e8a86771184173837709b109ee1528608810f022c043827a85df0cec2af82ee885f140c2bb852e874f16b4413823d0c110e4e2b48952869f137432442e788c2435c031412186920b9c090849d116d0d2e2b5856911490d2600385c519f10b9e2598121800e048467082e706962542173c0070242338445d89a10bc61cac35a87290c8a1c84343834905ce24421a4c12119c222ec4b59031137d048667081210ad222d2173c1c7069e0e9c16941218242338417d412199c20e4c1a480070bb60b9c0ec8d8b038e04821d3c23102950e4e6708569132d0d26670896b0ad240c44d741198ace15a44d941178232045c32f4347878a2e6217dc56b0ad22522166c45312a90486090890882c300a40b04297865a22c2132c0fb08b9093604087d6847b0bec3764233831211dc08f422985fe0d1a0d3c29709cd039607287fa8013069c00441f384ca223a0f0cc4f112505666c9888a824b04940e588ca824b245c0e6889c8243073444c403b93b21044067812513dd004e253849d1375001e01d83a712d6004c01d855902b2001c81a823312ae0e4408983bb2145001e00983a702b204cc01d8559001e08cc1ca89570722044c00d846303c20ac48278fe30802048484983bb193a1374067800709a90486135801b0242033c53d41e18722255c2ca90cb1e0628fa0acc3a70bb628242ac8459002600ec1d385db001e0b840ac866f06920e5433f801b0b523c0c368858d0c12216c303415980760e9c11481f303c2176c170822900263c1c0ac423380260d22114c559002600ec1a481138722147a009c3a7002600ec089859703e709bc4384113874e004c0998a5703c20ce401d85590e221bcc2ed82e11b9608a401d81130b0a3e7c29c853d03e625f2089c3a7002604cc52b81e1067200ec2ac87110de6176c1708dcb074e004c0998a5703c20ce42ed82e10076156438886f308d6044c11441e1874e0c3c438803a80270e9c01d896b047a156422c803b074e1c440098313056e2efc38f801d1f360eba009c23d0ab200ec1d3871114ae148412c85db05c21bcc19c82330562163474280131bfa15141f8822f1715004e0f88f9f1c7e00cc0f0902d1cf610bc0094229845237f2119c23d074e295c19c803b0ab21c4437985db05c211647288233049a17c42c885750d56124c166820d03d208b46fe42cd87260144241424da0e229cc14181f1095508ce11e8a57067200ec2ac87110de6176c1708e510466372a11ec03b074e299404e83a70ab2115c01d85db001e0b8412682b10b1a194c11e82cd07e2150c25186f8849b0c3c22c871114e607c4126848b041a12ae02386d0891711643478a72869315544f385690aa22a6201dc349074e1564007803b072a08e6018866082b30ce42a8876b1bfa055e1168e50807723242ed83a7007604cc1708559001e055c1ca87cf0036165c15c821b1e06038c0ac4157928e0e9c11c82a902ae15d452b803b0266122c37985fb1482186449e448b874e0d2411c86d70a690b360f88f9f03e61ba211cc03b0b2d055e01d858e8227165400783a70ca60ac452b8521026609640f88f9f03e600cc0f086e908221bcc19c8e7d1cf63a1471f8429002500ee1d385db14120e9c0ab87cf0ab2003c1ca85db05c200ec10f801b08b2044c7818159897a2e541178e0682430b24251403b8f9e16e42828dd7170604847bc8547108a12ac2c6803b0da1055e1d385db1412156422b844b074e0d2418b800f02b2122c08985c30ca60b340ab89810aaa152c4da89e703f617842b487210e56269c34c86b50471170e2ac81590226176c170845708b2112c1a483a70b22170c0fd86830f3a055c2a546838aea156422b83a7062e416c4f086ab004a1e4a2e1c52b0fed055e0ab83350b5a170c30584e30d050b3675f89ed0e8e1a0a0acc5db05c2156422b83a7001e295c0ac86530b1a251c3978f851f8e150c25182cc8e5f0e9c52b85db05c2156439786f306720b341fd89908e5f08f41f783f11ba1056652b85590692003c2c8858509be056427189288e3f209c3c946ab86721bcc2ed82e10ab20b342fd83f512b639da347c1f10fed152e347854b13f91a3e355868f0e5617842e285c1139d))) (q (q (ReplayFast.packedGroup 6 0x12dc24988f50eea23ac000844b07ea115c03088e304860a3448288cf058a13dc42c8389117623f41918dd70a32230c2c885b1061a078a000c49311ea000448282d1051a233a168c133117622b44ee86870991000625b88eb11ea124c00088cf026622ec45682c105a1018625b88eb11ea117c030846f1175018647183ef07ea033c05d80cd096e23ac3ba838911fa375c529851f0a3223fc2d48d1d082e1c7c2c680010e66233c3f98331117606ec03082171c32228408f87d4882f105c3f6428d8002241447a8493051a112c27b832111750b1625b88eb11ea124c44e428d8002241425b88eb11ea163c2ba86a70e6e1b7c5e24001851a161c3ba80010486165c32988ad0ae2238a146c7750d11090e3ba84590c7a1a22000c5d3096e23ac47a845f0926033445181c103720cd46f688c3117623fc16285d104860fec1fa88e30ada23f428f842b0a3207e47a484ff0002105c38442438ba20b1418d845f113e1b541c386ad0d6a0a3412184ff0a3223f2451c4eb0c15227e2498f2f0dca1ad418d86d58daa165a44ecf2f0dbe132244cc43b11d922562d785b102290a1e00e8d2483a70a1c0e980d28d2b07fc34a4893897e19fc25e469583fa25fa16cc5cb05b21a547b047e98582085c3f489dc911f14142ea8aed1e9203441528f171cad12a66eb8f7307590a2e254873105c5077e0ef828a911707ec02b455d8aba291a03ac01900e921b610281e090d7126c33f80e284070814101803490c32e2c6fe822f1d05216e32a84c88cb7294c2c78e2b0886196a425c84b10b62ee41168b6290b708dc1158e26909739ac5bf822f1be1211682188448ef3125c1898778908b104481e84430c1910ae84985190a0e40b4200405f80be021421586349083070c2cb4813817a02fc07b87fa8eb707243ad47fb9e9e174c75047f79cba384c1158b9e8fbf0154027854e84a736d412947dd945a10023ecc3d90eae129a3ebcdb514891e3e44a8f16809b013468d8f391c31037e0df810e80df00f40378a2701be359a35cc13d027e006c05d8f028bf71e3c35c87d7044a17ec2448b008faf2d342448afe8d731ae4118822b1dc51cce0d981b51f891c5e86e87330e2e2b8a1c5c7d71a0e342c5fc838b1a091f5e0a187d6889b1134528478f8f1e1224671881316091f5e6bd8c051aea0e2c6bb47c383e2036a3dcc58d10d515562aa88988f6707c479182768f4f38545d0822f1d851e7680e8169089e136a336c0bd0cd91e4e2c790e90b2d1e3e2fd8dc28f030a8c2958f5087730ee41db80bf0fbd10c670084311c1112965068a21146628a42528a3a822f0e4408b85188e571cac1b24779935229ca3b9c5b91a6d1db630a865c85a307f4168476b88c216ec52a8a6682e705cc7bf85188e8f286408b472f9e8605da395d03706c50dfe091837e894b12942e383a509ca2182393c7c31bbd0d361a68aa48e3f0334067858a8e330a5c3044713820a278a383c033204d1bde104812c8de70b94070467d800e15b432f81fb0ace2b844db465f825a04822e4c201012e302a1b3c54d06cd0e9e0fb83a68677137419d42e789ba0b9a17cc0b10bcd08a617c8228835b0a4c0d64435856e10d2233c0c108cd13de2e484f6829f06740a7463989ba18e4554412d8cbe04b42ed86f3056e202c05086c3066218f45df465f800e015c32f81d58cfa075437b467d83aa29aa32fc65f0e0e15b433e47078de604b44b586f30c9e415409682b700ae176c85e85dd097a2aac56082311575197e32f812d8de6176c0ca864f05ca04b40708f1b01da21b233ec67d0ace27ca259c49d096623d2382c88909d91bce02b84088d870c54518465f82be12042ee84e30b4e347c18d8fe88bc710441c1cbc3070502a63b68ef10ffa02a227dc7bf09f61e9a2eec3151e71170632f897c8b3713740b3833a8abb15a451e41178b5e045c420437792c62aa413383770075015e02b90e3024111c621e905a869326bc2b489be80af2e0c09080570c9e3adc15b86c308e1015e02b834912e911c610f85db0ab90d26238805700270d240094471800e3ccc23845998b3240e42ee447188e21c842ee859b142911c636f847088df11bc40240578226015c09085db0c9e065415b804303e215761728b7a8a6311d4660405780ae12bc4af405792be001c2f187210d0e1bcc39386fb17061c144b689490b82085c4b48057074a14c42ae896e8e0b001c2f187210d0e1bcc2b4834912a11bce2b8856b13ba26da376c1230075114e2f8827c872706ec06942cd859a114c1c946e98df23c9c40346d7845e37da355c095080220fa347cfed08091a0e85d88ae8cc3415482782788c3310f421d860c8bf71ae45b1822516fd157e2af8a9e8bc31c1449c45c39a4e20da14fc0bd05620a7c53945859f7e04fc0d884968aef03f422d456f819e05a22afc54d154515660b18778896b12d41d5452f8f1e2bca13dc21d13d609ea260c5ff0cb9084677a82110c110eee2758718835739040d580bf077512b60e688d103922472184c303067e0c0c0dc830887ff0ffc45143df87be2be2004c10100110f06068906e82ab12b40aa8323131a279212dc25b14ea0f0476683c71d91096e3ee825b1d960f2476343c187a60f0476b431f8982264c18f8321131513ee2b787b289cf428426d43ff839623421f0ca2b11990eee1dd83fe869b) (ReplayFast.packedGroup 6 0xfa423c845b087a011670585ef0a8a14e40038212807f23cc4fd88f6807301bc6b0810d16ba011406a8c0d021a2d7406b805900fe00fc702806f1ac2004401c81d71df6066c0d981b11c1237f46778131077a0fbc1fa8e01086237fc246836f07521afc31a8293050a38342c68dee807300e4098c06f1ac200fc70281310b463834705800f01aa30340868b5d01ae016403f803f1c0a01bc6b085390da239c46fe81ad1c12099415981bc826300fc702806f1ac210f47864039821a00fc70283ef07ea00e4087c58d0da1026612e82631bd21f5c6d64039807e38146ff8e011c1605ac06a8c0d021a2d7401c80d71c1a15f435e86270136026420c82590dd6380c215820b205904360378d611fda3222084c11f0236042423e40ed9c7a1be201fc03f01ab01bc6b080a5191100fe0378d6101da035401f8dff16ba150c6448479157a19c408f40ed807e37fc008802281d73f1425e40d580de04e46b040b782061fc2022c543201a322201fc011007e0ef41eb807916b900fe606841b00de358402280b7007e030473880eb156100fe0378d6101aa106c06e80ed04b2115401f40ed80de358406a841b01ba03b40b584551f4903b60378d61124a0d7c55e8b5d206e06c42a18c89046617ca075cdfd0112022c6288d391bd20bb440040b787c2011605b804519110396321814a81ab10a42138e0d11063822037c01100de2d747908c88816f0044781406f80d207146448fdd058d004636f80ed04c211bc70280b71ac203940088dff01aa2d7414e806f007a187430f86470c4e043c69c80eb1f4a239c0988c0c81d703ac6068c89009603b4083810d0235043e0088dff04c211bc05b80d5053a2d74037861d0d6e3814267824e81d700446ff826108de02dc06a829d16ba01bc30e86b71ac238142fd824e81ab043405b8d6101da02ec0758c0d01aa05b469c8c89048a011439c40d5802237fc2378e0501d6303408680ed016e35840728fa50c4a191c06a86d305fa33bc7368d3881ab11bc70280eb181a00446ff8fa50c56198c07a8def021a03b405b8d6101ca16c42d680d501762af46fe8369068a24540e7810f19de04bc484410d802237fc05b8d6104c211bc702816b021a34e40a780f501d637bc606804108363e9431786db0cf6383413f8dfd06d20d14142881f14161cb427a84251c0e0fcc700414f821a34e40b580111bfe03b405b8d6101ca09842378e0516ba0a74037803d181218744738c0d0c8e04c60778def068a37f4369810182a20404677410d82d600446ff846f1c0a04345ae829d1812079a086c16b002237fc05b8d6104c211bc70280d501ea03ac6f78c0d08363e940a7862d0c5e185c36d867b1c1a09fc6fe834520f900460088b5d021a381c64483f91b35043605b841c81cb06840cf8dfd0da633ba008c0b71ac211bc702801109ea381a008c0b71ac20434677819f00d20a7402c80ed08de381406a8f731c0210941a780ef1bde04c431082811bd207dc07280850102380c69c8111002103960768069016e35847b98e01069e03bc6f78059021a33bc0cf846f1c0a109406a829d026218841408de901ca08f46fe413180d204c2072c069016e35847b98e01069e03bc6f7846f1c0a109414e805901ca1874098410d81da0434809429d816e03b42d885ad01762af408782c6816f02f405f80f316ba02dc42f84fe829f03b42d885ad0b6602f455e825904ba053a127ccb71c05053e1278de882632d74130866b029e3032076c1311c0e0a7460680ed083b108c6b0429d883a02dc05f86df017a14dc6b0885f1bde0a745ae82610c061a24365441d883a1b7a301c29d16ba04c42a18c89017619a229bc1311c0e108e23784f51c090a760988e0708de381407984f51ac104c609880f508de165a098c423181a04c470086df017e02f405b8b5d069e358442f853716f635842378e05084a098406a8455016e02fc05e885f1bde00e406a870f0136096412e816b1bd20764661829d20e914de36f8423181a10762378e05082a380c20d86031bfd0d3e6068b5d00720d3c31486cd08de381420e80d50136190433a442381d603bc1f041318262079e60680eb029f03bc36841318dbe3dcc6ff826108de381406a841b03ce37bc07c80f51ac22d7436a8fa71c1a04c430a84231c0504c66ff846f1c0a106c70586df01762af429b899b1b3e13340038d3914c639244dc814f026233ba36ac6d90c421b5464441e78dbe11bc55e80bf0552079c1f986d083cf00dc0f3853b0b291b7e2378e051c1213cc6b080f301f20f821a7c069038a098405d8621069d1b560348261017619ac33482c68d130964131825d1b5a11446f4426188de381405f83bd04c2381c1e983c71bfe423c70046758bf6380a130c46f1c0a02fc33a8e0b07aa09846ff467588de381470083c91c150f861f08dee8bf705b42678d3889ff339c6f7434f8cd60d3c163446f81fa37bc07b83e18cea2d721a7c66919110cc6284905e858b0b9439542438eb60f82109c5bb058a084c1a78a0284270cc41218a3313ae0c7449f81cb0425090e1218a0308de0b1427bc32d02662efc21e89e088df1bcc1624417849609e2121c24305890cc616287b706610e264b3813286632a6c2b68a6e85a320140e4872e858b260c2b88a6e851b29bc2b48aa2848706dc5418f0b152901862fd83008003)) (q (ReplayFast.packedGroup 6 0x22dc3c080731f4623e43a18323044d014e0218315116e201434586fb0dde0d3c2e78217046615742a983870a2a23c4029878111f210bc47a4053a1de22dc2ae8e3700a62b9c1e78c8c80a70c6c091811f08f6014c084811b11f20414191863f044d010e2ae806d069e154c18a85ef00860894143821f16da085c48784b103920d1459e864306c21a1c59a8300844b01b42a98af8808715740cc90ef008601e46cd90f507721ae443a80bd01e6088412e8351044a12c464043519922324c1e98c8a869f157418a893111e6271c402868d0c8a0d160e4871c84cb07fc132425b868a43bc1dc825a868b1c2c7bf83d88163082413880b119510d066c9849886331c1c3c38ddc862b137c17e42ff817a02fc22c82bb1d410bf67a7831520350bb62f7835706aa0c0478c8ca91f921c5a148c81905210b1e78c8ca8851f0a3c29e83db079e385a15fc4110d910a760978a8506e627e2149c2a31e460d8a142d055008e0eba0d1c223056e193c0d1905506010a0678383b7056e028c5898bcd091a2ed2133c37f1e2d09960fe8976802712cc33e8013217e23641c8849300ae176c2b587110d0619fc1028507014e377422c8f0284c7208c2a38231045631d2130cb871a5909761c58c9e80b7016c66a424f856216242c8424185823d6c1908da9044a0b6211ec497075e3e247cd423385823cec4024227918215a446142139d7a1042105c239063107de00385de83cf079c46d41ad8f9e06b20f3c56911a901c60388518826317a4046813081af08fc06b41dd9e0e1eca0ebc0fb2199073e03482268367001c2af41b19bae2e0c1d68375111d06a6135859108e2165a0b0c1a90f9e0adc40581ad13d20e545df8133087a1f3c046880b05ca419c521801b087a0adc189849702c2063439d41ad977e04cc21e866d203a3c340c284971cb613dc1a041a9826602346eb82e507660eb20d1cf0700e606520d0c35705462cb45b4814315ce403c580419f822e09ca0cec30f0562105a0c7c5b91e39061e1118dd7075a0fac1ba888f1705061618982b70a9204ca0bec88b20a105e6003828c82db13a4221865c82132edc08484931c520e4424d41098926120c23e81090b5e391a0a8c5870c7a13ac3f9414f88c20de20a5c87f024104c62d49078823b439428d410f84321d92086c5930b1d040e0178464808b0b8402241018a721cfa07fc1eb057d03b680f830a80b307fc02c40d790fe1d0a022c011008a0a3206ac0cf017e031442440b7842e0042053c597209e146485183810fb9015602a839d096e1e1a052c933074a247a04dd0e71f2a219204ccdd717060eb402a908c80e316a4861406f92ce25c202dc1a9165901660fe88aa809b08842eb8e6480971d7c5e1909e80830a343638040808b0d44231404190763a0a01ec0c10376225401a403985fe3aea008cc8900b200446b08189030e2af42f940119c1600440258c0d00b205ac0268dff008a0ef401c80411c020dbc01e8e070a262d74335871b0c3a096435d8c111c1a163404c8dee8083303406c804102d60ef401c83f116ba19ac30f8627083e026a025c05900223e3455e9090807b124c01e804a809b0044022803d07ea381c025c5ef01c500460088e070096011470284f50d1e3582025ce050022381c27a8d610096382401e844520ea17ac071404b8022381c2778e0480233814008804d0096016401c805b1bfe00f40b58c09181a063c0c890890979016e6b0806f00b602dc677405b808a0fe45ae83bd0072016c0cf816b007a3e7473687131a7101be02283f900a635841de803d002204747e180ff020634e43c6806f1f3a05440b68247181901be5ae803900b7188c3358c0d01da1b42026ce05008a0ef401e8039002201346ff805307f20fac5ae8e0100b63bec08e8f011c1203fc677848d0c6233aa02dcb5d007205ac0c28179181a34e4335861d0c8e1fc405b80ff19de068c0a8404d809a3fb45ae404d807a047c01c816b030a013202cc03d023d01366048c0c808b011401e88d71c0d011601e84ba807f163c6cf84491af2251201ec04d1c0201641ba80451c0a00f4703803f09de01c47044059807a099a026c03d1c0e011470283c7007e01342ae403f9c16003c01e8e07008a38140088267072201641f6805b007e0ec427a84ef1ac238240da81dd1ce641d42eb8240807f382c7038039075612d401f80cf1c1219a42438cee80b717b425a876c80b3382c01e8e070072380402685ef000e23da026c4850912382480b8cee80973c845ae403d88f237fc0228e0508d200e402683bd00b638041b7804b00de2d7401e8059144d01be0088f20809711e46ff801108363034052804b1c8235840b5817d1a7201bc7818b5c80df067401c8a270c3a191c2798e09202e040202dc4b708f237fc705805b0826424c701405b8072001c472404d88f237fc0228e0508d200e4008804d1c02016c05a8b5d1c060f5c01e8a2708260dc402c404d88f237fc23b80451c0a0efc026405999f6187a026c0390022235425f841b181a012c72083a3014d01160088059008a433432e4045808a099c0228dff00b2144c25b8b5d1c1608d46d68e0300722af400388e5083201346064059a05a0164703851316ba0114008843708b6382c11a8dad00a210ac84b4059808a124c133404580220fa402c83f708f2043c02240598022) (ReplayFast.packedGroup 6 0x1e405f80cb8b6e06040c185f2817f174c042807f0106084460a40b1982630c42968c26815b1eb42e582f281471fe43e6905d1035005e00b8097015a028c2db80b10bba1d12058c30d10e21d8c040807f02ea195c3708bc50ed102b62db80ad0bba02c43d587971eba1e0a058c08100fe07240b786570dc22f1416887e0815b028c18685b710e201fc3ed82d10bba1e42051c5a100fe028c3c287cd05a21d52051c0ad014622442b48854815b102415b906706262efc09980ad104e007402d818d047902b615b8313032a386413c40a381460adc5df81330f9e294c19788271c3203a2051c01f0926028c2b586a50d32132443740a3803e124c352869909921ef204bc8510ad2223200bc08100fe025c00b88150d4a1a7c32c80a302ea1e92051d0e310fa159c4464017861a0cb4288887301461e940af83270d2e0eec1838609002e074415a40a3810201fc43888631ea605d204bc5d30102021404b85a1015a028c058811f0f9a3b1439184c7098a316a058c5b709ba37cc3e640a3812e168405180ad01021a9434f865902e21d3a056c0a300fe0b4405687550d4a429434d40ad8ba60204042830d1d8a1c8c43884c7098a047c62d40a381461e1419687830e8a1e5c2e8812f0fd2368430940a38d4a0b0c51c869a812f16dc2ee80970efe0c4c43887830f221d140518785100a3d6435240a38ba63b142718e9f0f2d025e040809709ba419c39187490f6215ec0b84097810201fc0ba86570dc23d0400f8493100a0b3c2ce846d0fb501e626f83a280d309646da40618a5e31ba02dd01104f9014e15b8778808712b41ff401f8446010c714801f00f2066443a87fc803f01a4714804320aa016c327801f00c2127c35c82ff00a501a60218e29157e284c17f904a80c3010c82a80611c520bfc82580690c9e13ea034c02301590186021887504b6079a02ccedb1c4608bc5da4043820a01647a78abf0b52047428c80431fee06b4103404380b23d3c2d48519070e047455f81fb0b5a38a4082801f071a10fc1fe845700c2010c034900501ae089c7e7868d0d0e1b8c79784c911dd01a60b08058808717bc00f810500b238a455f8f4f0b5a16a428c838d087e0ff403080670cde010c207811f016220f40c482b7092e14843dd822d046e0682030c067093e0182033c13d0b0a09c2030c4570a323be421f811d0cde019c15b900501ae0182033c84b0b22121424482610e3e113a030c22700c215ac78588a680c33c2c4754059820a007c03083991b7e04f44f1831900ce00cc1ba821f01b6010c15b805918f5019e2f7810500c20e6400f83191b7e278c09e83a1003a013c10f864f01b6010c1b080590bf204a463d83b3193a042a030c105003e046c091809711ae19b480e8819044202fc0308f190412354c65482b700ce1c5c17684ab03ae22143fb8f5101962c4c5b4828105aa26b2033c1051e3232a433682211032235c0f380a315e901862f7801f0236048c04b88190cda088405f810511ae068c0308361057601a43ec806703cd02fe2f7810520ae1c1c25380bf03cd025e08d8123020a0c646ee840320ae025c06d8043056e13ea094c79f16a608bc6db4123827a04fc0188ddd2039046e20383d9107d01a63e88059093e01a2082c10509c20bf2021c0430bdd04160828638812f088c04b410b89e21c9a084c059039219da082c4dd1e5602f419d847c817b1334433906508fd02be08f8af719923252056d04b0fd5025e11080d1025101ce0da891880d304bc0e78b1280cf3564029cf210412311c640812f0fa1007e1118053062a01cc00f81fb00d2085c02d8f19027a0824783871520a22b9c6498c390d16051437d88f1015e0d9a02dc2850411014e039801f04120a142f7831500e6007c38a88f31e3204f478380438e2e0d840a9401f80e6007c0218315015a02f4029805b1262271c52f8a8b100a07fc34686591c52193c17f89791e42025c033817680b701cc02d8069936215b44e2405b80a6016c7908f251025016e10b85ef062a014c143821f003e01cc05e80ad00d2041402d406980ce01a45b48143160101a6034823102120c041b081ce821305140a38cd506c233b2029c5ef062a007c03980ad00a60d5c084835d06c2042c4978a5d0006025c13e8976821715340ff8c82821324c44e38a5f151607fc0018c3718f2025c16a897903ba31d2029c315003e01cc05e80ad02122a2c0ff805282130c5400f8073017a02b4029826503fe07744e2821718be324c0a18c38817b226c47988df11e2153432785c9115102b67df810b1fba04f409c876f0d7200bc00d80311f8a087c31f81971226243c498892f126a085c0ff83231b5d01ce7a785a90a3617bc0398271027a3c1c0218f4f0b520c5417c811f0a3202b405e83610e2e237c2b888a8817b047c0a9407380863d3c2d6831505f2047c00f8313056e165c2c2880b072a2efc13c845705421564037401f862a007c10f80730441007e18a801f1f6a41c470c80bc817f1c5c1b08262803f0c5400f8665009e091c58680bd817a02fc3fd401fa0aa010c18a801e820b0d8406d401f820a377400f8b0d04c5041609181aa80e7007430d405398ba32040a18c36808715741a78043116e173c10b823300e6014c1dc8f7f0521014e02188b7069e173c10b823300e61574029828f1b3621d41a840738636)))) (q (q (ReplayFast.packedGroup 6 0x14940518cfe822f038c4634065806a045c08880fd017a05cc2ae8f69097201640a18007051a25944d585290a4614940fe80648287044c08880fd006a050a08bc0bd006a0ef48578f6909720b9408b8ea882873dec3514117800e154c14640d38816034c31e859105321822089c51f0a3216a46b785b90b5e050c205811101fa044c047811708b2054438c41178aee054a089c5190b5202f428f8f7d14a20444200809512bd01962e682c120a21a2c34286fb0d220192088c1130a3216a4088411380923de47938596822316e428f85190b5e1f02086d05900f61472080c10d0b2103f628480bd043d032601a84bc817b0324328408f9f2604846dc4035817a044c6b78035017a044c33f85af011e00ec2dc811703b209c40a187c105d2048409e811a81df163407e86090c0e0a643a88898817b255c01a840b0822023c07784dd08c2136432e84bf017903be4ab84e1107a04040bf82e680bb38f4077805d0a3d040641a808f80763e4a01ac5a90cfe175c4ab83b70a36047428c85d300760484146875110e2023c01a81e905c216942608100811f166c105403b8f5e00ec1c7808f0b5616b42d4851b01fe1d6426e887105ce04441388218811f00ec0a287af071e16e40a3865109ba21c4173840b1be6044410c816310b2023c1bb802f0b22165c28b8589043a18420a3c0890c961f8a0a2c391029d044653083531089023e1c782e709ba25f420581111d0e086201dc7af0b72137423088171be6268c047803a82870144533413f9132212209cc767059904b687a90ef0a3904a6104865e824704cc4428bbe802b0054307411b979201f2085ce8d068e3a5a082c56d14c503a6224907481c30c3431b830281af1dec4a240cb88b6433458b40bf8976129a059c1af100502c63e781f9104e0ac42c840ad815a08ac11b8e36815b1b5c73a40a3845e08dc2c68cec8143366c657409796da2ee42968bd4810713a4275885880c7225c2d5836506c603e403182b3108a020c30684db0b0e1f9a042cf7d04e20afa031c5d7052600442e9806301c2082409682170519020e274885e80c70d8c1b285d300c6274c4e581ff10e2020a031c0f9038a175c33e89c5139e103424e85510b32138c4de860d00c605b414d87e68107135c4e040818eba29ca03fc43b072501f64728569120501e61748043823e07640218c6480d31bb408f401786ae076200ac015002e17142df8068802f005c0fb801480d3005c00a807d0fea194427c8612802f005c39080690d32195403c867d002901e600a807d0102021403f808300f205d43cd84df02be37cc55684810b4e2ad4559844121ee3e2c0a5826d014101e6352880c80d301a403c80970146005402b80ad04da0612056c5b91be602c4056824c8163131401340ad802a001c2dc8df3010a01fc2658c2c81470054003805700fa020403f843f072a41c40b38c02812f005415b85db00fa1a04361827306520cac1c44079802a01e404b80ff00ad025e00a8007010a020c7274079811e2872034c7210d321a94343801502fa1f3200bc121002b01a400b801500f201fc3a482d10f59005e0fe82ab002a01fc0418269002e071c04b874e802f19343588ff4802b01e400a807f01061dfc00b81fd0cf209a200bc015002e1e2403c82ab0efd025e160807f01060aac0fe80b280f3020403f80a314d201e404b884d10360c3c00b883901460abc438865710d21b845e28878812f025c2e980a3109a16dc00b80ad09ba192440487f9055e1954113849f05c502b605180170fa61f6c15786570dc22f143f040a3909a00543c2830f10e2005c00a878900f21eac04b85d30f220a2c3a24079802e02040418079014602b4408882f11022ef434f40ad80f202b435285690ffd02b603c80a3002e0214041869d0d3e1bf432c85671ffa184c05682af0ff102b600b80ad055e20a2056c081010602b2051c0150102021404187850f42028c34e86fd0ace3ff43cd8613015b2e0c0fd82f48147005400b808101061e14440878880f301a41878097002a01e43d0908909ba2174157865510de12542644079861e00542b488710f16210c42382af092a216a034c017105e15a44104015802a1fbc00a80690f8a00540b58725111a159c870887c80d3005c00a883300d2205418e83e6802b005c03c8db5002a02fc03c8081010a01fc19c80a301ae206c3e683211a92307c0c08183107a1022051c0810ff220e43e98fcd0d421cf43628824802b020400a84e30162028c3fc87d31f9a3fc435940a380f2005427180b1015a02fc051808101060bcc17a85c70b9607ec100861317061f92056c081010602b43d840b180f202fc41c87c9103602c435686990d4902c615590150ef9005604180b10196005403f8c1702f635c406b87f9039a1d5206bc079017e032c04180d701023ae206bc08101061ed43d880ad0f91032e05f80790196035c27287bc81af01e405f80cb09ca15ac43740cb8f9215ac44840b1802a02fc03c85b700fe18cc77a833d04a603340ae84d1118a175409d86150c26032c05880d701d2303c2968c1c81d317dc41c881b063a1fd206bcc2318522ff42468154802b01e400a825304aa03447c040158102020c6a180810106199c03c80151a8216dc279818b1a6102fe2db85d3017e3af42f140bf80f2174c0408085010602fc1088d3e817f) (q (ReplayFast.packedGroup 6 0x19bc02e83bd003e124c78d8169001200042b58fe1114d002603081a510ee002400187a901ba005420a8cbf09e631b2004c7a701d634f462a8cb1001230fa020c0410cb61972020c0310976007a01ec093012d00c603880310042001487382df0bde0fd42bb403184be0084002858f00ca43a2014c51f07ea2512010c021003e431a010c0050b2e16e40e1802107ea147c6eb85191ade3df413885af0b5207bc31d821f02a500860c3800500ca43b2002c0050b52058486140058042146c002826f02c2165c2c8843d03623e4c336858a8043146c002826f0b2e14640b090c8800b00a43ae800d02c2146c28c838703f61f3c0188f9321860e3419c85ab0baa087c01e858f0ebe00844a284e7140a027c00283f90ea6055418f84951fc1001686184050bca0014008403d82c21464006875d00524324018c11d0b72053c5c88f2d073602641bd85d30f3a163c07e84db0e3e05a2014c1610052406c86140298a3211d40b090c6800b0014117882a804f1d7c1f7858e8047008400687cf02c2048417080231fae087c198821b1f42375c6f685950d8e1dec7408e3f1d0a39ec2b1834c804700a41028161001a0b8409080210f9e16e401383390d8e3a0c00787b70f32008c0188203007a15e432d84db09a6058c2f88653016227a4539403d8a0a0584170803d021a218201ec2e11d06004415c81568063255c0214023867201042ec82eb0045009e0b080211bda009c014c161001a0b8409080210f9e2e0c28d821f0b5e16a428380230c1607940dc84e68047004414683390d8e0104741875f0a4e3a12010c00d0f9e00c40df81bb019e0304010802900460164844875d098600f4102806f00920e54034811480df16e428285d50f4501660b08121004200c43db8161001a1f3c06682570382033c01480230b720164037821d0bb20b8484f804080df1f3c6eb8665076609e47cf82d680b300840188161001a1f3c06681c1036a02ec02c8dd717061b1c1708f9f10c241641fc82f680b3008401880cf128900c601084ed089e0352010c021001a02c401484eb0062146c04382750b52102c329403d837e02ec3e7851b0a3e153c28387df048e064401e4029801a17c418b80b100522e0c28d851f0b5e16a402c80a50cca09dc15c858d00de03040a340a58052146c2d485f11706147c2d780590b2e0ae4275806f92c2034a02cc04508760352022c0d7120d00a613785970b2210ec01485051b0200a42828030805309bc2cb843b0b2217c401185b90a321dec01485b50bfe241a014c029040a1f3c3cc402984de164418b85970be21f3c01480c3024e16043a88961043a3bbc2d785191ef2054a011c0230b62146c1378597087616cc2f885190ef6241c2c8827f1b4200c60b08f93004f04840a24023804600c432887cf0b6200341d3851b02c216e40138661008a16c409082df059602b403e81071126039a022c24f0b5a102c0b08f93072a01bc09082e1020e06d408d4031801a1f3c01482ca804716c428c800d02c216e47b2899b0062008c01382df0b6216b42f4800d02c2224c43580c70bf9009e2d885ad01bd00360a1800d004e01642d8804480b30c3c3e788890e0a113c22284490e060cda018c1b501d2113c2c74027801a050c18787cf1336009c0938395003600c416482391f3607cc444819d027d009e1878143001a009c0528049018a0162052c6c10a8a11243824059801a050c4cd90cd0092033c4244049933643344a24027861e11142768705018216b42d882c9072a14645258172801b050c1878161001a146c28c8027008a012452585ad0baa01641ba8f17156e4254068859504d60c2202cc2e100220c3c40e85450b06128c02c86d1045a2bf47bc8d7280b302843684049801a009c022851b02860c3c0b081730242012402c8957014a06a48628302814b0b8425c8f6910620a3202cc30f023a146c0d48158809305840138143078227846e783c108b6163a022c7cf043e047428c830f0f9e3e840f8830302b20dd45264027801a14641c6811d0a36009c0a1830f0f9e0584240886d08ce0a7c19f400d808a16c40068e6f061e20740b38394801b050c2d88505008a052c0b085a90a0e16e42d787cb0496003402790c30091013e0b08120809305841db830f051a0784102851f070e01241cb804f094a12e47b4827d055220b40ad870b089614fc052805882b715742728a4e829716c40228e6f061e20742d4814302b60e543a3892b04e501160a18161078216c428285a90b72427c2828143061e16c40f1881d0b5205842c882b9034e052c861804482a301fc0dd88488287050c2dc86490b6216a40a88e6f098e182a0a8c5a9061e16c440e81470816141428385af0f6e0cd4128865309ce165c0b38203065d051e2c886091236181a0a1c24f0f9e3e7c28c81430b0212820a1c24f0f9e3e7c0b08f9302420b840a1828c828b0a3478382e10287004410b89b90ad2276a08bc96b0069044e08f8f1482232a4c2b48a5e81fb03544a240eb9842303c1178ad881931abc50f40bd8ba204bc34886e71b3a420424840ad9b3e01940d682de8107252c2b589be80cb023c089803500ca174c7a790af08160fd421f829701d6165c44b808280cb03240329035022602f4834811101fa00d41d58117000e0a3407180590a4a14a471c8b690b1a02b2051ccf31602) (ReplayFast.packedGroup 6 0xc34a405f8006214a02bc0031371014e00189428097000c51b403d80062a5a01dc0030f8d00d60018a06805b000c4fa401380062a92007c003001205842f04005800600940078a37000a000c01d8a86801f000c00a894313b6201434686590396003c4c2802d14e1003e001801500260d0c007802300b1004e0098a5b006a000c39a40138006281c01e8013150d00f602580258006178200ac003001200544b58a86802b000c0398a0700270b0c4858a968013000c6dc400783e2087c15180248007048400481610012001c02b85db000635bc04c40038012001c02b800300260024003801500ae0e44090803d0bb60c340818751102e29542ec87390b81004e00480070e220052003c00902420584004805f007a0dac02b801303f6001c3b380530599017e029800700be3f643908699059a0bbc17d405f807a261a029cdb502420c340048007002a015c09580ff0206038477783290656259c2cb8355195d0026094803d03aa017c01e8009002604840038fd90e521bd432f807d092e014c0e28f9709fa0a847de407d86263e2414f8f9708690026090880b0012176c03e85750ae6115c22c887f0de501f632f81fb0cfa001c7ec87210d0e237482889c480bf017c090403984f200e40c9405980fa020c02c40a1865a312a041c73502d61c94041409f813e28942b68a10813f00040908a288133045c0cf404380860e0a04bc0431401025602182ea8127010c226408780861e3a042c0430b85020e0218f3880e7010c29a407180861c32037c04306f501ae021822880d3010c0fa406780863992031c0431e1d017602185b480b3274c54781491275013e01f845d021610e413340158012176c0118015007e0c9484d8ce101050056004804f006a01642828b831bae04840038d6f04e214cc0f4812d1496128429d85831d0e00544cd865c802b010c01f8df908b60054298870a80b30024027805700b216a43b540598012013c01a80570242017407f8957076e001c0fd8ebf007e14646fc805901c212bc09c405980860d542bf805908ea3aa202ec2bb21d5013e027800880b3002401f849300ba0162030c23f0e95002609086f7007e12bc32f81fb001219f4030892113a9018632f81fb0cfa19cc3908687151a41440db89bc80bf010c2ee405da1ea015a02cc48b13be0f341f28b8e80ab01ac01f404d80861922025c0230069011639886f08087010c02240498a5205e2022c7710b6e16ec07140438b6e0b92020c0f903b500fe01f8001107d00fe4af8023107d003e00780c9007a2a1c01888eb03fe0b4c34390ad05c5003e020803f001e143432881b2808300fc714849303fe143c7f0403f8a82047c0ec8c72806300c401ec009024100ee4ed892d152d00c601885d3005100c62e980311502174c547845f13a60b042eb828d0b7a2a7c2818fef0b3d00c601885d30bae0a34280803b08be15b452c403b8ba60412018c5d30ada26e2014c02300c9009e2d982451786435a010c027065a0c340148ec5004206bc196830d004e0b12014c027065a0c3401481d10c12008601086c280530cb40d7830d0589009e01385b70ba63b143998511054e0cb47a881d1073e01340398361061a0d0400081230412036a013c0010052009c018803703ae20fc78480950ba6007c2db894f07321d8423988b28063007c01480270ba616dc3c087e31b3e0d5c7a890a7009600c4829870700aa10042c481bc8063174c1ac873301b603cc31e40299f8a0d5c6cf40279b420d5c6bc402186c2018a00ac0a10429002633e8009000e197c0fd8ae102322742004c007000a176c07184bd0bb6231a002c4dd031e00ea001c4dd08c23df413880850ade0b9a000c00500ca00240c380fd002a00c400f83f5030e00140328009089e1c7c05c842b08ae00a407f819b01560fbc2dc85dd01520df417c811f0ede19bc1de85db0a1a00041ef80210226156c00186ff0e02036435d8027045e0a24577805f15e1009e6478795191900861ef803d045e028c0a08c5e802b00140328009002a00842ea842d0f25008600a8009000a01947a784a90f26113c066871f0201005600f84bb002a00140328009133637e41ad8870802b002400280650bd235e401f85ab0b5210ec28c813109ba0112004c0310012019c00a4009806201040c3866f0042001402e82f900121c8c3b98b85023e00541388027008617a400885ab0aaa196c08740438b723302013c009004d00560208031003e147c1fa8014804f00c43918041030e19bc17c801f09260014032802100860124013892d0539012602484c90d0e1cc44c590d3129501264ca8f0b1385010e01881870cde00140108111004e26c42b8894c804f16e466080b6801300140f680310082061c00f8021057601942f88009005235bc42c802710fe05941824027808600240188041030e007c002806500523df401382f90042413c0fd866f056610442c58945015e0fd428c85af09b605344c384e502221fb41668fb905ea0c8c2b089c88087438c01840098082115c0048015800a00c401080410a3616a42f482b31a26007c28f83f9030e19bc09b40098082008401882f9003e001482782711952002411d8355179200061a58000801300c42dc85dd0082115c0108031019e001407f81ed0e86061c053838705f209c4654904f03f6163c22184470842))) (q (q (ReplayFast.packedGroup 6 0xed402a400b836e002400f84b7002a19b40048021003e12dc009800f002a0ecc0218209149a018487785e508e6019c2a280270016036a00ac0090026007c25b802121de179423987af0052005c1b0839f002a006403380da805300240078013003e1ebc00484b708f200a405a8f730cb900a600490ef00860124104810900561efc0148ddb16ae00dc6f0402b805a2b92013c009003e12dc80e400f8012004c00f84750e46003a00cc27100c614ca007c0090026007c25b80210bca11cc00680190ec2003a010c0510012007c25b801308f200ba009c009003e12dc00981991081004e004801f096e1ebc01085a90baa179404680230be214641498012804700ac02740218012007c25b85e910e20c34010835b062600042c882090c220a9423080668043008c01080b5088a1972011c0870043009c01080391d99008601f802100462eca013c0350062009c01d8ba4806b00d45d7803d177100e676b8039179500fe5d4822f046a08dc70d8dd91f0a398a015c009000200ac01f4035806a00dc764400f80de003a029c73101c901466bc8008804b2e2c6e582311ca10036000800980120034012404d80061ff2025c6b5202900be657804b194a3dfc653802f00762bac65580f700f5012e0138023195620646534049809236546d1802f16750126024803700762d02024cb3700623662021c5d50a0a29346c6805c80831394160812f05b500ae0158029022200040018a9d11f610cc0a489ff013a24da01fc02b0052273a01ec3bf007d00ee1e4803e80730f1401f4037879600fa01ac3d7007d00c61f1803e805f0f4401f402d80da00fa015c553007d00a62ab803e804f0f5401f4023878600fa010c3dd007d00660008018802b04d41a04005800a070c00f400590ea0fec8634003800a000a006c00100450016002800d009a00a42c785970b0e194c19a84dd002900360068031000a1d042ff858e801b4304002840b0b2e009c8798f95101e00f400685b3005a009c0328f930041009e002859721820cb43258ec5057631440a8402184120b8437c400d807a024c002800d1baa1d640328209007a09ec7c9807d05c237346e9804900210066019801d0122253a006c02b2182001401e822100ca00347628d470c160cd42cb880f05be004e10486f8801b0194860802b000a36d40068335065a18142ca804121ce203c019802f003a00f4049813b0d5639344a783a10bce00e2006c609001a00cc00e830300d621ea006c0050b2e0194860830d057a3e5407a802b062200cc017803d012604ec3558e4d129e012c01c4005800a00f4337400580260c3c002833500324074006858d01de18342d68888801b0cd4006859100423f1401240218bfe179c0124019800a0cd400ac0311145004e0028019002600542f88564802b033400a845101b5006600283350b1a183406081470b5a02ec06680188027001419a80bb019a0304009858d028e18342d6801980fe0c2c794809a8027001419a80130ba63d3c05c8fc4802b0cd406686a903763d52009c005066a033400a85f10d5206ec0098f54802b40741fd83f71b6a02cc19a80bb019a030400980150c1601fc18585b308fa01e200ac5ab08fa00c2009c0b3019a114400a40058026030c2c490c106663d442d48031000a13743368021009a19fc2c88589066618347a8829501da082403e82e1099e36f2009c01912ce00840478143009a009c6fc80fb01e203dc2298013004a00f42e98f4f1f8a00dc0398043098e00ea009c04d1bf203c422986cf061e016c2c880f701f6050c01e8601006a301c7a7846b0076004c021c923124d00ee01f816b00760e642a58097204500ee23b84750a95009e3dc803480430cb401088030c32216200cc0290032009c2e98f4f07f601d2014c143061e213a00cc08b011202842c980190056036c1078001004f00142b5803a801f0b2c285805c8007003c3a580030ba6009c014840b0086116431e8f51110e3e4a021c0430052000c013804b909210fc7c940438052000c013800f0ba6102c30590d90e96010c52440298006174c275840b018202ec3f98f92804f000c2e98f4f007a000c2e9800f0816000401480271ea21d2c02185950f020824308404390b230ba013c03d0006174c25d8461004e197430280290b12102c3a8800109ba136403881d31f2500b6034827a8053000c42b8028804f174c0218212801f000c2e9803d005a003c01380950ead003e001800f056e3e4a007c02d00061164007808106263e4a013c02d004e000c000803f01960e6407b80be805b000c0998f92804f000c2e98001007a25ac23084dd10ae01c41c284d5004e25f2014d0af0005003e00185d30816022c0428211106e1184124800f1f8a13ac32985970116174c4b3892a801f000c2e98211106e022c0f590c30ba6102c443864f01e204ca001c03d0106000c02b8029016e003c17040298006015c016803d01063c8c295821f054600bc01986090c1a001401882e7029a1ddc2b582f112d61b0c4ac4003805215b4001403d807a16042c8403d8bae160401e8e9b218500f6328805f0ad2001201cc2e1013100d6002800d0ace000a00ac2e1100d004e136820d00a200e2002c0250012003c02580050026005402981cb007a077c00680348007000c02c4079800601e204cc0030235020e001828c80fb) (ReplayFast.packedGroup 4 0x42e78217016e0ab47918f07000e0c7400988be804b000c48080b705463c8c783800700720092016c02d000622f2016c015006a00cc0168493005d00ce00189c2805f07345e284d700a61b94118804a805b27344dd88b7006e0a2a011c4e5002e044426f801d136215c401e894c803b085c190803f0021003e000800d001e08244b5803a801f002c00686f90442087c068866d0066253c007400b800200540e1800b01ea163c02484df0079002e000800b002a008c00e821f100d008e0e1804d1e05002e0069055008e082482783170505000600a8001006a002c0288015000200d4016847908ee008a016c00d000600040168bc900aa082452d8039005e328a02ac6f900a219ba000c00d000100fe1518f231e0e0092000c051005a047c6328001007e15346574009817a0022000c0010485013e6cf8008809300046a240438f02002201fc001024900f61d18008807742640044039800201da01bc5d3001100d625b800880630004064402f80020ce2016c00103b100ae00088d28053000446640278002267a010c0011349007e0008a34803300044c440178002027a00ac5ef0011002e8778d9b102d001616f80018012000420480090002002c0998bbf000a0adc00a82c720c2054a00ac009056e04cc00287c30329004e8128994801f)) (q (ReplayFast.packedGroup 3 0x2c00b803100060b0474f8029001202dc10b85f5000e00e416c4003802a124c01385cd1e162f1400c86dd000e3bb43738011091e14b435380028017003c00a8035003a007c00588e902220104009401f802a00d41a4401d8042005424980230222002c45b804506d9002e005801d003d008e01080230482007a011c015092600bc00688b90ada22d2010c00b0002008c00fc015001e00d4012801700620024001c0030041002600a8493001200ac0148043016d002616085d108be04bc5e28c450dba1a4c00482dd042e007a012c00f001600040168025002707340278015001e00d40098111125a2a12009c2c10016) (ReplayFast.packedGroup 0 0x140068001027a3c6400d80510e9a1ba2000c0510002005400780350042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25576 : (runProg 6 (evenMask 217) (s25576,get4 s25576 0) p25576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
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
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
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
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4380 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z882 26),Z5576,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1867 u116 116),Z6926,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3255,(R Z7590 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5777,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z7091 u10 10),Z2187,Z2187⟩,⟨Z3547,(R Z7738 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z398 1),(R Z4897 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,Z6751,Z1490,Z1490⟩,⟨(R u57 Z2509 57),Z7232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3795⟩,⟨⟨Z686,(R Z5303 u117 117),Z686,Z686⟩,⟨(R u65 Z1701 65),Z6833,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2856 120),(R Z7444 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4427 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5615,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1977,(R Z7007 u116 116),Z1977,Z1977⟩,⟨Z3353,Z7613,Z3353,Z3353⟩⟩,⟨⟨Z287,(R (R Z4747 u76 76) u117 117),Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z5859 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R (R Z7126 u10 10) u116 116),Z2250,Z2250⟩,⟨Z3596,(R (R Z7757 u28 28) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5002 u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1560,Z6770,Z1560,Z1560⟩,⟨Z2613,Z7278,Z2613,Z2613⟩,Z3859⟩,⟨⟨(R u7 Z713 7),(R (R Z5439 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u102 102),Z6853,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2949 121),Z7478,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5658 u102 102),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z7046 u10 10),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3428,(R Z7646 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4815 u76 76) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6518,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7161 u10 10) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3647,(R Z7792 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z551,Z5050,Z551,Z551⟩,⟨(R Z1605 u91 91),(R Z6791 u116 116),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2660 u116 116),Z7338,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3966⟩,⟨⟨(R u71 Z751 71),(R Z5471 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6871,Z1820,Z1820⟩,⟨(R u57 Z3020 57),(R Z7512 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4582,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1086 54),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7070 u10 10),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3471,Z7706,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4853 u76 76) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6732 u10 10),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2393 126),Z7202,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3710,(R Z7844 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z637,Z5253,Z637,Z637⟩,⟨Z1649,Z6810,Z1649,Z1649⟩,⟨(R u54 Z2729 54),(R Z7413 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4010 u76 76)⟩,⟨⟨Z811,Z5509,Z811,Z811⟩,⟨Z1836,(R Z6889 u10 10),Z1836,Z1836⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7559 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4335 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4387 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5586,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z6953,Z1871,Z1871⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7594 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4706,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5785 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R (R Z7097 u10 10) u28 28),Z2198,Z2198⟩,⟨Z3566,(R Z7742 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z422 65),(R Z4953 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1498 u125 125),Z6755,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2542 121),Z7242,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3816⟩,⟨⟨Z691,(R Z5418 u91 91),Z691,Z691⟩,⟨Z1729,(R Z6837 u116 116),Z1729,Z1729⟩,⟨(R u120 Z2860 120),(R Z7450 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R Z5623 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1987 7),Z7021,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3375,Z7618,Z3375,Z3375⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4775 u76 76) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,Z6006,Z1182,Z1182⟩,⟨(R u48 Z2255 48),(R (R Z7131 u10 10) u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3613,(R (R Z7764 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z497,(R Z5010 u102 102),Z497,Z497⟩,⟨Z1581,Z6776,Z1581,Z1581⟩,⟨Z2623,Z7287,Z2623,Z2623⟩,Z3863⟩,⟨⟨(R u7 Z722 7),(R (R Z5450 u91 91) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6858,Z1787,Z1787⟩,⟨(R u121 Z2955 121),(R Z7486 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4520 u102 102) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,(R Z5678 u107 107),Z1050,Z1050⟩,⟨(R u71 Z2023 71),(R Z7050 u10 10),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3443,Z7667,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4829 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),(R Z6713 u10 10),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2326 109),(R (R Z7170 u10 10) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3661,(R Z7801 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z5211 u91 91) u102 102),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6796 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),Z7364,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u48 Z771 48),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1824,Z6875,Z1824,Z1824⟩,⟨(R u57 Z3030 57),(R Z7520 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4251⟩⟩,⟨⟨⟨Z141,Z4587,Z141,Z141⟩,⟨(R Z1097 u30 30),(R Z5741 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,(R Z7074 u10 10),Z2136,Z2136⟩,⟨Z3503,Z7714,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z344 7),(R Z4863 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6737 u10 10),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2441 109),Z7211,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3753⟩,⟨⟨Z646,(R (R Z5259 u102 102) u107 107),Z646,Z646⟩,⟨(R Z1657 u128 128),Z6814,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7419,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R u65 Z840 65),Z5516,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z6893 u10 10),Z1845,Z1845⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7568 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4407 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5599 u102 102) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6965,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3319,Z7599,Z3319,Z3319⟩⟩,⟨⟨Z261,(R Z4719 u117 117),Z261,Z261⟩,⟨(R u7 Z1148 7),(R Z5806 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z7102 u10 10),Z2212,Z2212⟩,⟨Z3572,(R Z7749 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4962 u91 91) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1536 126),Z6759,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u54 Z2573 54),(R Z7250 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3825⟩,⟨⟨Z696,(R Z5426 u91 91),Z696,Z696⟩,⟨Z1752,(R Z6842 u28 28),Z1752,Z1752⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7457,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),Z5642,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1995 7),Z7035,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3382,Z7623,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4799 u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1212 120),Z6210,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2260 48),(R Z7139 u10 10),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3617,Z7776,Z3617,Z3617⟩⟩,⟨⟨Z509,(R Z5024 u107 107),Z509,Z509⟩,⟨Z1589,Z6782,Z1589,Z1589⟩,⟨Z2637,Z7295,Z2637,Z2637⟩,Z3875⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1797,Z6863,Z1797,Z1797⟩,⟨(R u121 Z2962 121),Z7494,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4547 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),(R (R Z5708 u102 102) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2035 48),(R Z7056 u10 10),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3449,(R Z7688 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z332 71),(R Z4836 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z6717,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R u109 Z2339 109),Z7182,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3668,(R Z7821 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5218 u91 91) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1633,Z6801,Z1633,Z1633⟩,⟨(R u20 Z2675 20),(R Z7386 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨Z787,(R (R Z5495 u91 91) u117 117),Z787,Z787⟩,⟨Z1828,Z6880,Z1828,Z1828⟩,⟨(R u57 Z3034 57),(R Z7527 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4614 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R (R Z5748 u102 102) u117 117),Z1114,Z1114⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z7078 u10 10),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨Z3521,(R Z7721 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4870 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6742 u10 10),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u48 Z2461 48),Z7218,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3759⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5266 u102 102),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7431,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5537 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,(R Z6897 u10 10),Z1851,Z1851⟩,⟨(R u126 Z3209 126),Z7581,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5606 u102 102),Z943,Z943⟩,⟨Z1931,Z6986,Z1931,Z1931⟩,⟨Z3333,Z7606,Z3333,Z3333⟩⟩,⟨⟨Z268,(R (R Z4736 u76 76) u91 91),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5853 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2246,(R Z7112 u10 10),Z2246,Z2246⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z484,Z4986,Z484,Z484⟩,⟨(R Z1547 u90 90),Z6763,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7255 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3840⟩,⟨⟨Z703,(R Z5433 u91 91),Z703,Z703⟩,⟨(R Z1759 u102 102),(R (R Z6846 u28 28) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2940 57),(R Z7472 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5649 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z7040 u10 10),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3388,Z7629,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4807 u76 76) u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),(R Z6362 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7155 u10 10),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3633,(R Z7785 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5043 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1601 u91 91),Z6787,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2652,(R Z7322 u28 28),Z2652,Z2652⟩,Z3883⟩,⟨⟨(R u71 Z745 71),(R (R Z5462 u91 91) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R Z6867 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7498,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5715 u102 102),Z1076,Z1076⟩,⟨(R u120 Z2075 120),(R Z7061 u10 10),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3456,(R (R Z7695 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4840 u76 76) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z6722,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7193,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3691,Z7827,Z3691,Z3691⟩⟩,⟨⟨(R u109 Z629 109),(R Z5236 u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1640,Z6806,Z1640,Z1640⟩,⟨(R u20 Z2686 20),Z7407,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z3998 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5502 u91 91),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1832,(R Z6885 u10 10),Z1832,Z1832⟩,⟨(R (R Z3069 u91 91) u107 107),Z7541,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4619 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u118 118),(R (R Z5757 u107 107) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2177,(R Z7086 u10 10),Z2177,Z2177⟩,⟨Z3530,(R Z7734 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4875 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1481,(R (R Z6746 u10 10) u116 116),Z1481,Z1481⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7223,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3764⟩,⟨⟨Z679,(R Z5280 u107 107),Z679,Z679⟩,⟨(R u65 Z1694 65),Z6826,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2848 u56 56),Z7438,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4044 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5546,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,Z6906,Z1859,Z1859⟩,⟨(R (R Z3232 u61 61) u64 64),Z7585,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,Z5579,Z897,Z897⟩,⟨(R Z1868 u116 116),(R Z6930 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3256,(R Z7591 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5781,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R (R Z7093 u10 10) u116 116),Z2188,Z2188⟩,⟨Z3550,(R (R Z7739 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4899 u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1495 u125 125),Z6752,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2518 57),(R Z7238 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨Z687,Z5305,Z687,Z687⟩,⟨(R u65 Z1703 65),Z6834,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2857 120),(R Z7446 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4434 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z5616,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),Z7008,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3355,Z7614,Z3355,Z3355⟩⟩,⟨⟨Z294,(R Z4749 u76 76),Z294,Z294⟩,⟨(R u71 Z1172 71),(R Z5864 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,(R (R Z7128 u10 10) u28 28),Z2252,Z2252⟩,⟨Z3608,(R Z7760 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R Z491 u90 90),(R Z5006 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1566,Z6772,Z1566,Z1566⟩,⟨Z2616,Z7280,Z2616,Z2616⟩,Z3860⟩,⟨⟨(R u7 Z716 7),(R Z5441 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u102 102),Z6855,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2951 121),(R Z7481 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4515 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5659 u102 102) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z7047 u10 10),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3433,Z7654,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4822 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6554 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u109 Z2322 109),(R Z7162 u10 10),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3649,(R Z7794 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z553,(R Z5052 u117 117),Z553,Z553⟩,⟨Z1606,Z6793,Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z7340,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3974 u76 76)⟩,⟨⟨Z754,(R Z5472 u91 91),Z754,Z754⟩,⟨Z1821,(R Z6872 u116 116),Z1821,Z1821⟩,⟨(R u57 Z3021 57),Z7515,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4583,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5723 u102 102) u107 107),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z7071 u10 10),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3472,Z7707,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z6733 u10 10),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2401,Z7204,Z2401,Z2401⟩,⟨Z3713,(R Z7849 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u109 Z638 109),(R Z5254 u117 117),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1654 u128 128),Z6811,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2735,Z7416,Z2735,Z2735⟩,(R Z4011 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5511,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R Z6890 u10 10),Z1837,Z1837⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7561,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4336 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4388 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R Z5587 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1893 u45 45),(R Z6957 u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7595 u28 28) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4708,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5802 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z7099 u10 10),Z2204,Z2204⟩,⟨Z3568,(R Z7743 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4955 u91 91) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),Z6756,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2556 u117 117),Z7243,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3818⟩,⟨⟨Z692,(R Z5421 u91 91),Z692,Z692⟩,⟨Z1734,(R Z6839 u28 28),Z1734,Z1734⟩,⟨(R Z2877 u117 117),(R (R Z7451 u28 28) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4450,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R Z5624 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1990 7),Z7022,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3376,Z7619,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z304 7),(R Z4778 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),Z6014,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2256,(R (R Z7132 u10 10) u28 28),Z2256,Z2256⟩,⟨Z3614,(R (R Z7766 u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z499,(R Z5011 u102 102),Z499,Z499⟩,⟨Z1582,Z6779,Z1582,Z1582⟩,⟨Z2629,(R Z7288 u116 116),Z2629,Z2629⟩,Z3864⟩,⟨⟨(R u7 Z723 7),(R Z5452 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6859,Z1788,Z1788⟩,⟨(R u121 Z2956 121),Z7490,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4534 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R Z5694 u117 117),Z1051,Z1051⟩,⟨Z2030,(R (R Z7051 u10 10) u116 116),Z2030,Z2030⟩,⟨Z3445,Z7673,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z329 71),(R Z4832 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z6714,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u109 Z2330 109),Z7173,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3663,Z7808,Z3663,Z3663⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z5212 u91 91),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6797,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2668,Z7367,Z2668,Z2668⟩,(R Z3984 u76 76)⟩,⟨⟨(R u48 Z774 48),(R (R Z5479 u91 91) u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1825,(R Z6876 u116 116),Z1825,Z1825⟩,⟨(R u57 Z3031 57),(R Z7522 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4602 u107 107),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1103,(R Z5742 u102 102),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7075 u10 10),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3505,(R Z7716 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4864 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,(R (R Z6738 u10 10) u28 28),Z1447,Z1447⟩,⟨(R u109 Z2443 109),(R Z7213 u116 116),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3754⟩,⟨⟨Z652,(R Z5262 u102 102),Z652,Z652⟩,⟨(R Z1658 u128 128),Z6815,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7420,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5517 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R Z6894 u10 10),Z1846,Z1846⟩,⟨(R Z3120 u128 128),Z7569,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4408 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z921 20),(R Z5602 u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1925,Z6968,Z1925,Z1925⟩,⟨Z3320,Z7601,Z3320,Z3320⟩⟩,⟨⟨Z262,(R Z4720 u117 117),Z262,Z262⟩,⟨(R u7 Z1149 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z7103 u10 10),Z2242,Z2242⟩,⟨Z3574,(R Z7750 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z431 65),(R Z4970 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),Z6760,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,(R Z7251 u28 28),Z2576,Z2576⟩,Z3830⟩,⟨⟨Z699,(R Z5429 u91 91),Z699,Z699⟩,⟨Z1753,(R Z6843 u28 28),Z1753,Z1753⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7458,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4463,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),Z5645,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1996 7),(R Z7037 u10 10),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3384,(R Z7625 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4800 u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1217 120),Z6246,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2261 48),(R Z7146 u10 10),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3618,Z7778,Z3618,Z3618⟩⟩,⟨⟨Z514,(R Z5027 u107 107),Z514,Z514⟩,⟨Z1594,(R Z6783 u28 28),Z1594,Z1594⟩,⟨Z2638,Z7298,Z2638,Z2638⟩,Z3880⟩,⟨⟨(R u71 Z739 71),(R (R Z5458 u91 91) u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),Z6864,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2963 121),Z7495,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4548 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u117 117),(R Z5711 u102 102),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u48 Z2041 48),(R (R Z7058 u10 10) u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3451,(R Z7691 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z333 71),(R Z4837 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z6718,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7185,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3670,Z7822,Z3670,Z3670⟩⟩,⟨⟨(R Z623 u45 45),(R Z5224 u102 102),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1634,Z6802,Z1634,Z1634⟩,⟨(R u20 Z2676 20),Z7387,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z3994 u76 76)⟩,⟨⟨Z798,(R Z5497 u91 91),Z798,Z798⟩,⟨Z1829,(R Z6881 u116 116),Z1829,Z1829⟩,⟨(R u121 Z3045 121),(R (R Z7529 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4615 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1116,(R (R Z5749 u102 102) u117 117),Z1116,Z1116⟩,⟨Z2164,(R (R Z7080 u10 10) u116 116),Z2164,Z2164⟩,⟨Z3522,(R Z7725 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4871 u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6743 u10 10),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u48 Z2463 48),Z7220,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3760⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5267 u102 102),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6820,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z7434 u28 28),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5538 u102 102) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1853,(R Z6898 u10 10),Z1853,Z1853⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7582,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4419,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5607 u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,(R Z6995 u28 28),Z1937,Z1937⟩,⟨Z3337,Z7607,Z3337,Z3337⟩⟩,⟨⟨Z269,(R (R Z4742 u76 76) u107 107),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5855,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2247 48),(R Z7113 u10 10),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3593,(R Z7754 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4987 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1553,Z6766,Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u118 118),Z7259,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3841⟩,⟨⟨Z705,(R (R Z5434 u91 91) u107 107),Z705,Z705⟩,⟨(R Z1760 u102 102),Z6849,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2941 57),Z7474,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4478 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5652,Z1025,Z1025⟩,⟨(R u71 Z2012 71),(R Z7041 u10 10),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3390,(R Z7630 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1228 120),Z6386,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z7156 u10 10) u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5045,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1602 u91 91),Z6788,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2656,Z7323,Z2656,Z2656⟩,Z3885⟩,⟨⟨(R u71 Z746 71),(R (R Z5464 u91 91) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),Z6868,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7499 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5716 u102 102),Z1077,Z1077⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7062 u10 10),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3458,Z7699,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4845 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z6725,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7196,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3696,(R Z7828 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z631,(R Z5238 u107 107),Z631,Z631⟩,⟨Z1643,Z6807,Z1643,Z1643⟩,⟨(R Z2687 u56 56),Z7408,(R Z2687 u56 56),(R Z2687 u56 56)⟩,(R Z4002 u76 76)⟩,⟨⟨(R Z808 u112 112),(R (R Z5504 u91 91) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1833,(R Z6886 u10 10),Z1833,Z1833⟩,⟨Z3071,(R Z7550 u116 116),Z3071,Z3071⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4676,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u118 118),(R Z5759 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2180,(R Z7088 u10 10),Z2180,Z2180⟩,⟨Z3531,(R Z7735 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z369 71),(R Z4889 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1484,Z6748,Z1484,Z1484⟩,⟨(R (R u48 Z2479 48) u64 64),Z7224,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3780⟩,⟨⟨Z680,(R Z5283 u107 107),Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z6829 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2849 u56 56),Z7439,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4046 u76 76)⟩,⟨⟨Z864,Z5550,Z864,Z864⟩,⟨Z1862,Z6911,Z1862,Z1862⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7586 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4384,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,Z5580,Z909,Z909⟩,⟨(R Z1869 u116 116),Z6935,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3257,(R Z7592 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4702,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5782,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,(R Z7095 u10 10),Z2194,Z2194⟩,⟨Z3563,(R Z7740 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4900 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u125 125),Z6753,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2535 121),Z7240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3805⟩,⟨⟨Z689,(R Z5308 u117 117),Z689,Z689⟩,⟨(R u65 Z1704 65),Z6835,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2858 120),(R Z7447 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4435 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z971 20),(R Z5619 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1984 7),Z7016,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,Z7615,Z3372,Z3372⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4773 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5871 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2253 48),(R (R Z7129 u10 10) u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3610,(R (R Z7761 u28 28) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5007 u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1574,Z6773,Z1574,Z1574⟩,⟨Z2619,(R Z7281 u116 116),Z2619,Z2619⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5442 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z6856,Z1773,Z1773⟩,⟨(R u121 Z2952 121),Z7483,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4516 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5663 u107 107),Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R Z7048 u10 10),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3437,Z7659,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z326 71),(R Z4825 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z6562 u28 28) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2323 109),(R (R Z7165 u10 10) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3651,Z7798,Z3651,Z3651⟩⟩,⟨⟨Z555,(R Z5053 u117 117),Z555,Z555⟩,⟨Z1614,Z6794,Z1614,Z1614⟩,⟨(R Z2662 u116 116),Z7347,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3975 u76 76)⟩,⟨⟨Z758,(R (R Z5475 u91 91) u107 107),Z758,Z758⟩,⟨Z1822,Z6873,Z1822,Z1822⟩,⟨(R u57 Z3022 57),Z7516,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4584,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1092 54),(R Z5738 u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7072 u10 10) u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3500,Z7708,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4857 u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6734 u10 10),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2407 48),(R Z7205 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3715⟩,⟨⟨(R u109 Z641 109),Z5256,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1655 u128 128),Z6812,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2745 u61 61),Z7417,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5512 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R (R Z6891 u10 10) u28 28),Z1838,Z1838⟩,⟨Z3107,(R Z7562 u116 116),Z3107,Z3107⟩,(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4399,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5596,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R Z6961 u28 28),Z1894,Z1894⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z7100 u10 10),Z2207,Z2207⟩,⟨Z3569,(R (R Z7746 u28 28) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z427 65),(R Z4956 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),Z6757,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z7244,Z2560,Z2560⟩,Z3823⟩,⟨⟨Z693,(R (R Z5422 u91 91) u107 107),Z693,Z693⟩,⟨Z1741,(R Z6840 u28 28),Z1741,Z1741⟩,⟨(R u120 Z2914 120),Z7455,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z977 20),Z5638,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1992 7),(R Z7025 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3378,(R Z7621 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4780 u76 76) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),Z6038,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2258,(R (R Z7133 u10 10) u28 28),Z2258,Z2258⟩,⟨Z3615,(R (R Z7768 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z500,(R Z5017 u117 117),Z500,Z500⟩,⟨Z1583,Z6780,Z1583,Z1583⟩,⟨Z2632,(R Z7290 u116 116),Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u7 Z725 7),(R Z5453 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,Z6860,Z1790,Z1790⟩,⟨(R u121 Z2957 121),(R Z7491 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4535 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z5698 u117 117),Z1054,Z1054⟩,⟨Z2031,(R Z7054 u10 10),Z2031,Z2031⟩,⟨Z3446,Z7674,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z330 71),(R Z4833 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6715,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2334 109),Z7175,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3665,(R Z7810 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z599,(R (R Z5213 u91 91) u107 107),Z599,Z599⟩,⟨(R (R Z1631 u28 28) u64 64),Z6799,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u20 Z2670 20),Z7383,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u48 Z777 48),(R (R Z5480 u91 91) u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1826,Z6878,Z1826,Z1826⟩,⟨(R u57 Z3032 57),(R Z7524 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4604 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1108,(R (R Z5743 u102 102) u117 117),Z1108,Z1108⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z7076 u10 10),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨Z3517,Z7718,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z362 71),(R Z4866 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R Z6739 u10 10),Z1461,Z1461⟩,⟨(R (R Z2452 u107 107) u112 112),Z7216,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3756⟩,⟨⟨Z654,(R Z5263 u102 102),Z654,Z654⟩,⟨Z1659,(R Z6816 u116 116),Z1659,Z1659⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7421 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5519,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R Z6895 u10 10),Z1848,Z1848⟩,⟨(R Z3121 u116 116),Z7572,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z924 20),(R Z5603 u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1928,Z6976,Z1928,Z1928⟩,⟨Z3321,Z7602,Z3321,Z3321⟩⟩,⟨⟨Z265,Z4730,Z265,Z265⟩,⟨(R u71 Z1158 71),(R Z5809 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2243 48),(R Z7104 u10 10),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3575,(R Z7751 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z436,(R Z4982 u107 107),Z436,Z436⟩,⟨(R u126 Z1542 126),Z6761,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2584 u58 58),(R Z7253 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3833⟩,⟨⟨Z700,(R Z5430 u91 91),Z700,Z700⟩,⟨Z1754,(R Z6844 u28 28),Z1754,Z1754⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7469,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),Z5646,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1997 7),(R Z7038 u10 10),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3385,Z7627,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4802 u76 76) u91 91) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z6270,Z1222,Z1222⟩,⟨Z2262,(R Z7147 u10 10),Z2262,Z2262⟩,⟨Z3619,Z7782,Z3619,Z3619⟩⟩,⟨⟨Z515,(R Z5028 u107 107),Z515,Z515⟩,⟨Z1595,Z6784,Z1595,Z1595⟩,⟨Z2639,Z7301,Z2639,Z2639⟩,Z3881⟩,⟨⟨(R u71 Z740 71),(R (R Z5459 u91 91) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z6865,Z1814,Z1814⟩,⟨(R (R u121 Z2964 121) u125 125),Z7496,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4551 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1074 u117 117),(R Z5712 u102 102),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2053 u56 56),(R Z7059 u10 10),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3452,(R Z7692 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z334,(R (R Z4838 u76 76) u102 102),Z334,Z334⟩,⟨Z1358,Z6719,Z1358,Z1358⟩,⟨(R (R u109 Z2344 109) u125 125),Z7189,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3689,Z7823,Z3689,Z3689⟩⟩,⟨⟨(R Z625 u45 45),(R Z5231 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1637,Z6803,Z1637,Z1637⟩,⟨(R u20 Z2681 20),Z7398,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z3995 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5498 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1830,(R Z6883 u116 116),Z1830,Z1830⟩,⟨(R u121 Z3046 121),(R Z7530 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4616 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1124 u118 118),(R Z5752 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2173,(R Z7082 u10 10),Z2173,Z2173⟩,⟨Z3524,(R Z7728 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6744 u10 10),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2472 48),Z7221,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3762⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5273 u117 117),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6822,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,Z7436,Z2825,Z2825⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5540 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1855,(R (R Z6899 u10 10) u116 116),Z1855,Z1855⟩,⟨Z3211,Z7583,Z3211,Z3211⟩,(R Z4367 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5608 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u54 Z1940 54),Z7002,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩,⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨(R u71 Z1167 71),Z5856,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2248 48),(R Z7122 u10 10),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3594,(R Z7755 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z488 u76 76),Z4989,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,Z6767,Z1554,Z1554⟩,⟨(R Z2611 u118 118),Z7262,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z5437 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),Z6850,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2947 57),Z7476,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4490,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5654 u102 102) u107 107),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R (R Z7043 u10 10) u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3425,Z7637,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4812 u76 76) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z6410 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7158 u10 10),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3644,Z7788,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5047 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1603,Z6789,Z1603,Z1603⟩,⟨Z2657,Z7326,Z2657,Z2657⟩,Z3886⟩,⟨⟨(R u71 Z748 71),(R Z5467 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6869,Z1818,Z1818⟩,⟨Z3018,(R Z7502 u28 28),Z3018,Z3018⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5719 u102 102) u107 107),Z1079,Z1079⟩,⟨Z2083,(R Z7068 u10 10),Z2083,Z2083⟩,⟨Z3469,Z7701,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z338 7),(R Z4847 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z6728,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7198,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3707,(R Z7830 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u109 Z632 109),Z5242,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1644,(R Z6808 u28 28),Z1644,Z1644⟩,⟨(R u54 Z2720 54),(R Z7409 u116 116),(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5505 u91 91) u117 117),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1834,(R Z6887 u10 10),Z1834,Z1834⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7555 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨Z194,Z4687,Z194,Z194⟩,⟨(R Z1128 u118 118),Z5774,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2183,(R Z7089 u10 10),Z2183,Z2183⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4890 u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1485,Z6749,Z1485,Z1485⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7225 u116 116),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3789⟩,⟨⟨Z683,(R Z5299 u117 117),Z683,Z683⟩,⟨(R u65 Z1698 65),Z6830,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2850 u56 56),Z7440,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4047 u76 76)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5558 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1865 u116 116),Z6916,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7588 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4386 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5582 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u116 116),Z6940,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7593 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4704,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5784 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z7096 u10 10),Z2196,Z2196⟩,⟨Z3564,(R Z7741 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z421 65),Z4931,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1497 u125 125),(R Z6754 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2541 121),Z7241,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨Z690,(R Z5309 u117 117),Z690,Z690⟩,⟨Z1712,Z6836,Z1712,Z1712⟩,⟨(R u120 Z2859 120),(R Z7449 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R (R Z5621 u107 107) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1986 7),Z7019,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3373,(R Z7616 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z296 u102 102),(R Z4774 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5990 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2254 48),(R (R Z7130 u10 10) u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3611,(R Z7763 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z496,(R (R Z5008 u102 102) u117 117),Z496,Z496⟩,⟨Z1577,Z6774,Z1577,Z1577⟩,⟨Z2620,Z7282,Z2620,Z2620⟩,Z3862⟩,⟨⟨(R u7 Z720 7),(R (R Z5443 u91 91) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z6857,Z1779,Z1779⟩,⟨(R u121 Z2953 121),(R Z7484 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4519 u102 102) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5676 u107 107) u117 117),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z7049 u10 10),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3441,Z7661,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z327 71),(R Z4828 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z6578,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2325 109),(R Z7167 u10 10),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3656,Z7799,Z3656,Z3656⟩⟩,⟨⟨Z564,(R Z5209 u91 91),Z564,Z564⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6795,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7356 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z3976 u76 76)⟩,⟨⟨Z770,(R (R Z5476 u91 91) u107 107),Z770,Z770⟩,⟨Z1823,Z6874,Z1823,Z1823⟩,⟨(R u57 Z3029 57),Z7518,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4586,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1095 54),(R (R Z5739 u102 102) u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7073 u10 10),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3501,Z7712,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4859 u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z6735 u10 10),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2427 u45 45),Z7209,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3716⟩,⟨⟨(R u109 Z644 109),(R Z5258 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1656 u128 128),Z6813,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7418,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),Z5515,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1839,(R Z6892 u10 10),Z1839,Z1839⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7564 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4404,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R Z5598 u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u45 45),Z6962,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3318,Z7598,Z3318,Z3318⟩⟩,⟨⟨Z247,(R Z4716 u117 117),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5805 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z7101 u10 10),Z2210,Z2210⟩,⟨Z3570,(R Z7748 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4957 u91 91) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),Z6758,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u54 Z2572 54),(R Z7248 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3824⟩,⟨⟨Z695,(R Z5425 u91 91),Z695,Z695⟩,⟨Z1746,(R Z6841 u28 28),Z1746,Z1746⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7456,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4455 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z980 20),(R Z5639 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1993 7),Z7026,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3380,Z7622,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z309 7),(R Z4782 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,(R (R Z6130 u10 10) u28 28),Z1210,Z1210⟩,⟨(R u48 Z2259 48),(R (R (R Z7135 u10 10) u28 28) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3616,Z7770,Z3616,Z3616⟩⟩,⟨⟨Z503,(R Z5023 u107 107),Z503,Z503⟩,⟨Z1588,Z6781,Z1588,Z1588⟩,⟨Z2635,Z7294,Z2635,Z2635⟩,Z3868⟩,⟨⟨(R u71 Z733 71),(R (R Z5454 u91 91) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,(R Z6861 u116 116),Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7492,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4540 u102 102) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5707,Z1070,Z1070⟩,⟨(R u48 Z2032 48),(R Z7055 u10 10),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3447,(R Z7676 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4834 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z6716,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R u109 Z2336 109),Z7179,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3666,(R Z7813 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z620,(R Z5216 u91 91),Z620,Z620⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6800,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2674,Z7385,Z2674,Z2674⟩,(R (R Z3991 u76 76) u91 91)⟩,⟨⟨Z779,(R Z5494 u91 91),Z779,Z779⟩,⟨Z1827,(R Z6879 u116 116),Z1827,Z1827⟩,⟨(R u57 Z3033 57),(R Z7525 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨Z163,(R (R Z4607 u107 107) u117 117),Z163,Z163⟩,⟨Z1113,(R Z5745 u102 102),Z1113,Z1113⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z7077 u10 10),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3519,Z7719,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z363 71),(R Z4867 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6741 u10 10),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u48 Z2459 48),(R Z7217 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3757⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R (R Z5264 u102 102) u117 117),(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨(R u1 Z1663 1),Z6817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7428,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5528 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1849,(R Z6896 u10 10),Z1849,Z1849⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7578 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z926 20),(R (R Z5604 u102 102) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u54 Z1930 54),Z6979,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3326,Z7605,Z3326,Z3326⟩⟩,⟨⟨Z267,Z4732,Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R (R Z7105 u10 10) u116 116),Z2245,Z2245⟩,⟨Z3589,(R (R Z7752 u28 28) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z473,Z4985,Z473,Z473⟩,⟨(R u126 Z1546 126),(R Z6762 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,(R Z7254 u28 28),Z2596,Z2596⟩,Z3835⟩,⟨⟨Z702,(R (R Z5432 u91 91) u102 102),Z702,Z702⟩,⟨Z1758,(R Z6845 u28 28),Z1758,Z1758⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7470,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z35,Z4466,Z35,Z35⟩,⟨(R u20 Z989 20),(R Z5648 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2007 71),(R Z7039 u10 10),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3386,(R Z7628 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4804 u76 76) u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),Z6326,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2282,(R Z7153 u10 10),Z2282,Z2282⟩,⟨Z3620,Z7784,Z3620,Z3620⟩⟩,⟨⟨Z519,Z5042,Z519,Z519⟩,⟨(R Z1600 u91 91),Z6786,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2651,Z7314,Z2651,Z2651⟩,Z3882⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5460 u91 91) u102 102) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),Z6866,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7497,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4206⟩⟩,⟨⟨⟨Z88,(R Z4554 u107 107),Z88,Z88⟩,⟨(R Z1075 u117 117),(R (R Z5713 u102 102) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 Z2062 120),(R Z7060 u10 10),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3454,(R Z7694 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z335 7),(R Z4839 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,Z6720,Z1361,Z1361⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7192 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3690,(R Z7825 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z628,Z5235,Z628,Z628⟩,⟨Z1638,(R Z6804 u116 116),Z1638,Z1638⟩,⟨(R u20 Z2682 20),Z7405,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5501 u91 91),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1831,(R Z6884 u10 10),Z1831,Z1831⟩,⟨(R u121 Z3055 121),Z7533,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4328 u91 91) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4618 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1125 u118 118),(R Z5755 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2175,(R Z7084 u10 10),Z2175,Z2175⟩,⟨Z3525,(R Z7733 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4874 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1475,(R Z6745 u10 10),Z1475,Z1475⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7222,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3763⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z5279 u107 107),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,Z7437,Z2836,Z2836⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5542 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,(R Z6900 u10 10),Z1857,Z1857⟩,⟨Z3231,Z7584,Z3231,Z3231⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4425 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5613 u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u54 Z1943 54),Z7003,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩,⟨⟨Z271,(R Z4746 u76 76),Z271,Z271⟩,⟨(R u71 Z1169 71),(R Z5858 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2249 48),(R Z7124 u10 10),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3595,(R Z7756 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5000,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1557,Z6768,Z1557,Z1557⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7276 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3858⟩,⟨⟨(R u7 Z710 7),(R Z5438 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z6852,Z1762,Z1762⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7477 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z5657 u102 102),Z1041,Z1041⟩,⟨(R u71 Z2016 71),(R Z7044 u10 10),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3427,(R Z7643 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z322 71),(R Z4813 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z6470,Z1235,Z1235⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7160 u10 10),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3645,Z7791,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5049,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1604 u91 91),Z6790,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,(R Z3915 u91 91)⟩,⟨⟨(R u71 Z749 71),(R (R Z5469 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6870,Z1819,Z1819⟩,⟨(R u57 Z3019 57),Z7506,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5720 u102 102) u107 107),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z7069 u10 10),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3470,Z7705,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z6731 u10 10),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7200 u116 116),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3708,(R Z7842 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u109 Z635 109),(R Z5247 u102 102),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1646,Z6809,Z1646,Z1646⟩,⟨(R u54 Z2723 54),Z7412,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4008 u76 76) u102 102)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5508 u91 91),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1835,(R Z6888 u10 10),Z1835,Z1835⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7558,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4688,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5775 u117 117),Z1129,Z1129⟩,⟨Z2185,(R Z7090 u10 10),Z2185,Z2185⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z387,(R (R Z4894 u76 76) u117 117),Z387,Z387⟩,⟨Z1487,Z6750,Z1487,Z1487⟩,⟨Z2507,Z7226,Z2507,Z2507⟩,Z3793⟩,⟨⟨Z684,Z5301,Z684,Z684⟩,⟨(R u65 Z1700 65),Z6832,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2851,(R Z7442 u116 116),Z2851,Z2851⟩,Z4055⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5572,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1866,Z6920,Z1866,Z1866⟩,⟨Z3254,(R Z7589 u28 28),Z3254,Z3254⟩,(R Z4379 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25576 ok25576)
