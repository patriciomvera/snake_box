import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 7453250294686092181516) (lf 57349)) (node (lf 2617548835) (lf 1144050653854679160) (lf 122059750834256) (lf 2617548835)) (node (lf 1026930679425286276) (lf 954857684640301100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742821) (lf 1117018059967381604) (lf 7315742821) (lf 7315742821))) (node (node (lf 9740205143286557491204) (lf 102263909990424) (lf 7969786154746709934100) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 1117009263874179096) (lf 59926672416811) (lf 59926672416811)) (node (lf 13624688778) (lf 136347495530550) (lf 13624688778) (lf 13624688778)) (node (lf 8121147479) (lf 1130500273828397082) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 15301959780) (lf 6272613645666841002010) (lf 14026940557)) (node (lf 450611) (lf 1116978477548650524) (lf 450611) (lf 450611)) (node (lf 119311307415701) (lf 900825485704495168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 1130514570432561222) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1116994970222805003) (lf 828755801064947750) (lf 1269787)) (node (lf 140200686117051) (lf 15301640268) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504023779) (lf 116555346772044) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 101164197412872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335429) (lf 3342701) (lf 7453376395475658784780) (lf 1335429)) (node (lf 12013887651) (lf 14227767320) (lf 8781587035567761784900) (lf 12013887651)) (node (lf 1646665) (lf 1026915279752052780) (lf 1646665) (lf 1646665)) (node (lf 13503516619794991923246) (lf 1130511267736879112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 9060565016) (lf 972858890352525332) (lf 1663115)) (node (lf 130303739125901) (lf 139646433312792) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 7114276918) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 138003608764448) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10403111059) (lf 954857684640038919) (lf 7674737332057157451802) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 126455380754476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 9371900858127027437632) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211543) (lf 5903588682303826657288) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 1117002668079775816) (lf 999917875672842278) (lf 18143888236565)) (node (lf 106115691389105) (lf 16643981398) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 1144039658134208588) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506497) (lf 122054918340616) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 7969669061156398088212) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1116987273641295896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 1144008871808679980) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843120) (lf 1130507969470382092) (lf 15973843120) (lf 15973843120))) (node (node (lf 774704907278172292) (lf 954848892238331932) (lf 999889287296352278) (lf 774704907278172292)) (node (lf 3154468903) (lf 7084324429206577840156) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 864793390150582330) (lf 5436465229) (lf 5436465229)) (node (lf 1126034063100707004) (lf 138003608813606) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 83418980732527781374738436) (lf 5100716039) (lf 882793494874718240) (lf 83418980732527781374738436)) (node (lf 105016045559979) (lf 105565599039546) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973286937) (lf 954873077803089992) (lf 5973286937) (lf 5973286937)) (node (lf 3211553) (lf 7305586267904576503816) (lf 3211553) (lf 3211553))) (node (node (lf 103914654638221) (lf 116555346771979) (lf 122058140155952) (lf 103914654638221)) (node (lf 6644392003) (lf 139654620758136) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 1026937270387376212) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 999880490532110348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 7453205263087864905748) (lf 13221666949)) (node (lf 58827831894059) (lf 109956934729752) (lf 58827831894059) (lf 58827831894059)) (node (lf 972891882211819716) (lf 1116998268757737526) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023651) (lf 1130488178931875862) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 12483354682) (lf 7969849206241004863510) (lf 1695919)) (node (lf 8781505959783715651750) (lf 864776896133988380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 116562394103954) (lf 1026922976333447226) (lf 116562394103954) (lf 116562394103954)) (node (lf 3195139) (lf 138003608895536) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 139646432886795) (lf 936849888569327652) (lf 84023517438318590189256710)) (node (lf 864795044787617948) (lf 126456722931776) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827022) (lf 1035937872303833160) (lf 1827022) (lf 1827022)) (node (lf 3375405) (lf 7305649318299359805448) (lf 3375405) (lf 3375405))) (node (node (lf 2214846493) (lf 125351037190155) (lf 1071961177267748926) (lf 2214846493)) (node (lf 55531042054213) (lf 9150422824656682041388) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 1117019159478976598) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408215) (lf 7674539165976971395084) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548869) (lf 3506533) (lf 792710507210866700) (lf 548869)) (node (lf 2886000675) (lf 85765531074584) (lf 1071975470918910040) (lf 2886000675)) (node (lf 56630687899719) (lf 1035922479140929580) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 1144050653250650218) (lf 7315693613) (lf 7315693613))) (node (node (lf 900799099506311300) (lf 5100470283) (lf 936849887495585812) (lf 900799099506311300)) (node (lf 59926672416805) (lf 7114244120) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 1026937269984591926) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 1130514567479771162) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 1138794) (lf 7453205266386399789082) (lf 11879587985)) (node (lf 3959873587) (lf 9150620974244193681436) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 105558888251456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 1130517869235929162) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 105558888153099) (lf 882806693175001126) (lf 50031738740763)) (node (lf 139650863194298) (lf 17046683724) (lf 139650863194298) (lf 139650863194298)) (node (lf 15504007331) (lf 125351037157452) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7969876220142187741192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3309935) (lf 999910177346502668) (lf 1335431)) (node (lf 3020202019) (lf 15435874328) (lf 936857581124190278) (lf 3020202019)) (node (lf 40136939708425) (lf 1026915279752085548) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 1130522262853320712) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 136348770959384) (lf 999883789738131478) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 102265050841116) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 125351439925302) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521802424) (lf 1130507971080994852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 94567328858156) (lf 828753601639006240) (lf 14161240211)) (node (lf 16644571321) (lf 12482723894) (lf 16644571321) (lf 16644571321)) (node (lf 8120901719) (lf 1116998268757917760) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 7969624018563054534664) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305635348) (lf 6040420363) (lf 792726999885283370) (lf 1279039888305635348)) (node (lf 106115557171361) (lf 868442) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 139646433312844) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 5903624713299868942348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 6272586620770541846548) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 6040240152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 102259682132022) (lf 57730333745161) (lf 57730333745161)) (node (lf 974947) (lf 138003608600588) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 85770967400476) (lf 7969741119849947774998) (lf 385055)) (node (lf 7449468967) (lf 9371720694350722990108) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 8412616119798322495546) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1720444884563640382) (lf 1130507971483648042) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558702747794) (lf 116557561364534) (lf 909815092638990368) (lf 116558702747794)) (node (lf 102816351084699) (lf 12482986042) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006204616) (lf 109958276939848) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309861) (lf 675614717875765256) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 1144030862041055243) (lf 7674728336952530599984) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 94563771793452) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1144030862041235540) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 6051207673089068548108) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 9060401163) (lf 720657311219318804) (lf 188423)) (node (lf 90068884532266470469812234) (lf 1144024264971190296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 972891882211803272) (lf 109956934729782) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2056403) (lf 138001058545686) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 13422878792) (lf 7969876227838769135638) (lf 2214731789)) (node (lf 1369121227842879504) (lf 9150449837458353291292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522516036) (lf 102261695660090) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3285391) (lf 134704671424600) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 954865384912748602) (lf 7305793448880598712356) (lf 18143619768341)) (node (lf 69823350956087) (lf 13422395464) (lf 69823350956087) (lf 69823350956087)) (node (lf 17047478478) (lf 8486529204579442917448) (lf 17047478478) (lf 17047478478)) (node (lf 3211569) (lf 828753600028393480) (lf 3211569) (lf 3211569))) (node (node (lf 2214830097) (lf 136347495645195) (lf 972885284000301124) (lf 2214830097)) (node (lf 97926681079912863791333380) (lf 864785692495446060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843598311496) (lf 1035953265466703962) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3359067) (lf 7231844329804901122060) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3178857) (lf 972878683977744396) (lf 548875)) (node (lf 6644129827) (lf 85769020735512) (lf 7674737351848366751806) (lf 6644129827)) (node (lf 98531217821735768226848774) (lf 954857684774584364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 1130488177992351752) (lf 1941677) (lf 1941677))) (node (node (lf 1138699) (lf 9060401176) (lf 7453367392674450538516) (lf 1138699)) (node (lf 11068532859376786292748) (lf 126450683035672) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386436) (lf 1144030862041055286) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114800375) (lf 1130534358689366042) (lf 17114800375) (lf 17114800375))) (node (node (lf 1204243) (lf 17046790270) (lf 828755800259641370) (lf 1204243)) (node (lf 20669939748) (lf 102266124582956) (lf 20669939748) (lf 20669939748)) (node (lf 47834326425623) (lf 1116998268757835840) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 138003609157712) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 1116998269764829248) (lf 972878685722574886) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 126458065109076) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 125351037190220) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522875) (lf 7969885227341442498568) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1071978766501003276) (lf 1597579)) (node (lf 55528357404677) (lf 864785690750451736) (lf 1071978770393317446) (lf 55528357404677)) (node (lf 57730333745223) (lf 1144008871808548908) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773452495) (lf 1103463281961631756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017453136196747268) (lf 10469212171) (lf 7969714098252183502870) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 116558702215196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198023) (lf 1144040757645852726) (lf 13893198023) (lf 13893198023)) (node (lf 3113068) (lf 1130496976098770982) (lf 3113068) (lf 3113068))) (node (node (lf 1946329107) (lf 1116987274916986924) (lf 882806692772347936) (lf 1946329107)) (node (lf 16644571321) (lf 14227767350) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882073) (lf 105560230543424) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 828743704423596040) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 9329000524) (lf 122058140106794) (lf 88521223397517)) (node (lf 869299194305118368) (lf 15301689444) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273252903) (lf 116555346788436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 6493920523659648335884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 7453178241490100633620) (lf 9463472261)) (node (lf 95668720124038) (lf 102260621656088) (lf 95668720124038) (lf 95668720124038)) (node (lf 110514274869385) (lf 102261695397942) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 1130496974890811412) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 999892585831284758) (lf 1187979)) (node (lf 12819243183) (lf 1035913683047727132) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 102260621803578) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 1130517867088445482) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 6040240139) (lf 999890387747520548) (lf 1237015)) (node (lf 9224218816401005428890) (lf 136351925076026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136354006204616) (lf 9150539933640156676168) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260711) (lf 7305631303900850290696) (lf 3260711) (lf 3260711))) (node (node (lf 8117414157133615890572) (lf 125353386082390) (lf 936845486496284720) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 1116987273641377836) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 7114276950) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 5903651734897633214476) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 196619) (lf 7453223277486374420500) (lf 1237127)) (node (lf 6862972516324592599178) (lf 125351037075480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 1117002666804314166) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 1130517865746268182) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 14228217940) (lf 999907978994302998) (lf 3288473609)) (node (lf 11879702701) (lf 9150485866255372320796) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522401300) (lf 1116994970223198266) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3449251) (lf 1130512370872401982) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 102263910252602) (lf 8781532974780047196196) (lf 48930482233367)) (node (lf 34638576148511) (lf 125357748158536) (lf 34638576148511) (lf 34638576148511)) (node (lf 23622975520) (lf 9371981927318366765128) (lf 23622975520) (lf 23622975520)) (node (lf 3326257) (lf 7969759126551875895304) (lf 3326257) (lf 3326257))) (node (node (lf 87045020344130017658339344) (lf 139647305891930) (lf 972886383511928902) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 900814488574951468) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076801099) (lf 126450951569498) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490139) (lf 720652913172807692) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 999903580276637708) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 442392) (lf 891820485338775620) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 954857686116761644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833871) (lf 1130496974085505032) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 6039994379) (lf 891794097059708948) (lf 614411)) (node (lf 97318390292621) (lf 125351439925272) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 136347495612470) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2039929) (lf 138001058627616) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 837764092583575563) (lf 972878684917268506) (lf 10134659219)) (node (lf 34638307680295) (lf 116559775957036) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419557713690646) (lf 8412670166292385923136) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195157) (lf 138004683014254) (lf 3195157) (lf 3195157))) (node (node (lf 102265051635850) (lf 954873077803057159) (lf 7969849215037097885734) (lf 102265051635850)) (node (lf 175926222913568) (lf 737366) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134568224772871192612) (lf 139646433181772) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3350935) (lf 999913475612999688) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 828744804740546580) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 94563771711512) (lf 130856782774376) (lf 94569074278532)) (node (lf 57729796874309) (lf 1035922479409578028) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960177) (lf 1130493675819008012) (lf 16040960177) (lf 16040960177))) (node (node (lf 6346382602072256233604) (lf 85765531074571) (lf 6493992586751244533782) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 126454307012636) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7379562422871689527354) (lf 16040714439) (lf 16040714439)) (node (lf 2007277) (lf 1130507971215212582) (lf 2007277) (lf 2007277))) (node (node (lf 1677893637) (lf 102263909990454) (lf 122058140024864) (lf 1677893637)) (node (lf 1414164371814629418) (lf 15435874358) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 9371972915721065496640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 999880490263674888) (lf 3440925) (lf 3440925))) (node (node (lf 103914386186381) (lf 116557561380948) (lf 855785096081817648) (lf 103914386186381)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780391) (lf 1035944469373599828) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 7305577262904345001996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 6272613642368306118676) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1026926274868150296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 954868679756480566) (lf 119311039013061) (lf 119311039013061)) (node (lf 2056437) (lf 1130514567077117972) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 11543863340) (lf 936849887629803542) (lf 1433739)) (node (lf 16040452267) (lf 837755297698627612) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 954865381624414266) (lf 6107586627) (lf 6107586627)) (node (lf 1148555360443547838) (lf 1130507971886301232) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 47832447000599) (lf 9329000502) (lf 828759099465662500) (lf 47832447000599)) (node (lf 12685107357) (lf 116561118134336) (lf 12685107357) (lf 12685107357)) (node (lf 190221619118106) (lf 109958277021768) (lf 190221619118106) (lf 190221619118106)) (node (lf 3195179) (lf 720650714149552136) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 136348502523990) (lf 936853188446388286) (lf 2080595991)) (node (lf 55530505150531) (lf 837764093791649836) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 125351439925334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 7010456379322219577356) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852209157) (lf 3624075275) (lf 7969741118750436147220) (lf 40133852209157)) (node (lf 837765199679471754) (lf 116554004594712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 6040420406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 1130491477735243802) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 1106010) (lf 7969930271034297679894) (lf 5436219409)) (node (lf 11879686289) (lf 9150539909450900865052) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 7822320312737077985344) (lf 121510330785989) (lf 121510330785989)) (node (lf 3178761) (lf 138001460822078) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 102261695397895) (lf 7674755351953225105444) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 139651399532616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 116554004594764) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 891813890416492552) (lf 3473717) (lf 3473717))) (node (node (lf 12886220956) (lf 1117019160754192486) (lf 972888582535184458) (lf 12886220956)) (node (lf 125907571875973) (lf 8486403088396713525292) (lf 125907571875973) (lf 125907571875973)) (node (lf 13355938164705535475754) (lf 139646433312858) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408225) (lf 828753600296828940) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90117) (lf 3391845) (lf 999892585160196108) (lf 90117)) (node (lf 2885984291) (lf 1144050654123114616) (lf 114361558171728) (lf 2885984291)) (node (lf 1026937276495052932) (lf 94563771973676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742797) (lf 1144039658134257764) (lf 7315742797) (lf 7315742797))) (node (node (lf 9740205143287027277830) (lf 105562176487448) (lf 855785094202769428) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1144030862041055256) (lf 24741897609229) (lf 24741897609229)) (node (lf 113263322349706) (lf 139646433067062) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147447) (lf 1130507970409906202) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 15436144742) (lf 828750302701420570) (lf 10805715081)) (node (lf 483379) (lf 8486529180390187106332) (lf 483379) (lf 483379)) (node (lf 121510330671253) (lf 9150485886046581620800) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 1130517868967493702) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 1116994971498381370) (lf 828759099599880230) (lf 50029859676187)) (node (lf 140200686117039) (lf 15435874380) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 1117009263874179148) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 999903580008202248) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597573) (lf 3162479) (lf 7674737324360576057356) (lf 1597573)) (node (lf 15235113123) (lf 704536) (lf 972885278631592004) (lf 15235113123)) (node (lf 44535120453701) (lf 94565114232876) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538449985582) (lf 1130512367248523272) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155085) (lf 9329000472) (lf 122055723646996) (lf 1155085)) (node (lf 103915728511141) (lf 1144050653250650136) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 136347495645238) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 1130534359092019232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 7231862355198526914592) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 11543593004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 105559156768832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227927) (lf 6051162634893771505672) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 116557561364556) (lf 828759099868315690) (lf 18143888236557)) (node (lf 106115691389089) (lf 17046683734) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 1117019159478976588) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522881) (lf 1071978766232567816) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 999881590580625428) (lf 4630585349)) (node (lf 125355869642884) (lf 105557411676184) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333810761) (lf 9372062976718496792620) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723101360) (lf 1130512367516958732) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 253969) (lf 85770967367708) (lf 738672809240461334) (lf 253969)) (node (lf 4228243499) (lf 774704902915325980) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 9150449853951027707962) (lf 5436465225) (lf 5436465225)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 117108525670547) (lf 5100716043) (lf 7674737335355692335136) (lf 117108525670547)) (node (lf 105015911276715) (lf 109963645616186) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 109956934762568) (lf 8120901657) (lf 8120901657)) (node (lf 3244321) (lf 7674521149379438624776) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682637) (lf 116557561544788) (lf 7305766433879904206896) (lf 121506840682637)) (node (lf 13356277955) (lf 900814488306368556) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 9150611997831264501844) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 666609717644263436) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 7674566191972782178324) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 109957203165208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 1144019866924613686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 1130491477466808342) (lf 2023635) (lf 2023635))) (node (node (lf 927837190414745734) (lf 12483387450) (lf 999903580947726358) (lf 927837190414745734)) (node (lf 1450033) (lf 864776896402423836) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1116994970223034426) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 1130534360165761072) (lf 3227907) (lf 3227907))) (node (node (lf 10134634630) (lf 864793387331960843) (lf 972878685588357156) (lf 10134634630)) (node (lf 1564735) (lf 12885770304) (lf 1564735) (lf 1564735)) (node (lf 2080991) (lf 109958277054536) (lf 2080991) (lf 2080991)) (node (lf 3457325) (lf 7969732104954111623176) (lf 3457325) (lf 3457325))) (node (node (lf 2214846489) (lf 126452897726554) (lf 891820490707484740) (lf 2214846489)) (node (lf 55531042086981) (lf 7379562415175108132908) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004680) (lf 136347495776342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424599) (lf 999883789067042828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3539301) (lf 855785093665898508) (lf 155655)) (node (lf 3422871587) (lf 900805692213133336) (lf 14899675240) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 94565114150956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 1130480481410842632) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960357789828) (lf 9328754712) (lf 972878684514615316) (lf 109960357789828)) (node (lf 59926672416781) (lf 136347495612440) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 1035944469373550646) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798679) (lf 1130517866014703642) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 16644104312) (lf 7674566195271317061658) (lf 14027071633)) (node (lf 12550824099) (lf 1116978477548781596) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 105559156686912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 138003609108554) (lf 3326221) (lf 3326221))) (node (node (lf 50031738707987) (lf 105559156588555) (lf 891813892429758502) (lf 50031738707987)) (node (lf 1144019871287689390) (lf 14227783764) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1035953273856082082) (lf 7114244172) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 999906878543134728) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3342703) (lf 909804097522712588) (lf 1597575)) (node (lf 55528357404707) (lf 868376) (lf 999917877820325958) (lf 55528357404707)) (node (lf 48933703852103) (lf 1035922479141044268) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 138003608567816) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 139647037456408) (lf 828750302432985110) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 105563585773596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 1144039658134208566) (lf 14027448519) (lf 14027448519)) (node (lf 136905573990584) (lf 1130514568150859812) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7748434236364146507923) (lf 1026915282369413164) (lf 7969741125347505913888) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 12885426230) (lf 16644571321) (lf 16644571321)) (node (lf 5973401625) (lf 1144019866924793920) (lf 5973401625) (lf 5973401625)) (node (lf 3162395) (lf 5534689829625983565832) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 9328869452) (lf 855785095679164458) (lf 1279039888305635340)) (node (lf 106115557105825) (lf 16643981402) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273482279) (lf 1144050653250650188) (lf 57731273482279) (lf 57731273482279)) (node (lf 3227973) (lf 6051198665889813790732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 828747003763834900) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 125351036895256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877828) (lf 102260621656118) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974931) (lf 137998105378828) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 85767946993675) (lf 6494019608349008805910) (lf 647199)) (node (lf 7449600047) (lf 864776894657511452) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 900822187169611834) (lf 14027448521) (lf 14027448521)) (node (lf 210015244697662) (lf 1130511270018580522) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 116558232961156) (lf 9060401206) (lf 936836690403262496) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 125356808634426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564360392) (lf 1117002666804346952) (lf 14564360392) (lf 14564360392)) (node (lf 3162407) (lf 5903651732698609958920) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939732) (lf 9060434006) (lf 882802290967740464) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 94564040228908) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 9372062998708729348180) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 6272568601973985820684) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 85771235328024) (lf 8781370836397368541204) (lf 319495)) (node (lf 90068884532267569981440010) (lf 116553870311448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 109957203165238) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 1130507970141470742) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 1105996) (lf 882787997316579350) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 9371810766343270563868) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522515988) (lf 1116994970223067194) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293443) (lf 16846143672) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 102260353220619) (lf 7674728330355460833316) (lf 13745439023113)) (node (lf 69823350956079) (lf 116561655005256) (lf 69823350956079) (lf 69823350956079)) (node (lf 5973352481) (lf 1026930673317609544) (lf 5973352481) (lf 5973352481)) (node (lf 3244337) (lf 7969741112153366380552) (lf 3244337) (lf 3244337))) (node (node (lf 4362346525) (lf 136348770959450) (lf 122058945527876) (lf 4362346525)) (node (lf 97926681115941660810297348) (lf 8486367059599694495788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030211084363) (lf 125351439925338) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 7305631306099873546252) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3228009) (lf 122058139861004) (lf 286739)) (node (lf 11208532131) (lf 1116978477548142616) (lf 891817186803892286) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 954857685043019820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 1130491476527284232) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 5771558923) (lf 7674728321559367811092) (lf 106507)) (node (lf 11068532857727317475340) (lf 7114276888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12248998395249496195084) (lf 6040502326) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130791) (lf 1130494776672829472) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 94561624227851) (lf 7453250302382673575962) (lf 1543675923)) (node (lf 20669939732) (lf 105564659515436) (lf 20669939732) (lf 20669939732)) (node (lf 12618104419557713788998) (lf 1144019866924712000) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260687) (lf 138002668781648) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 1116998270033264704) (lf 122058140074022) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 14227947604) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 126450683035724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 999907978054778888) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3424627) (lf 5682272796012252938260) (lf 1335443)) (node (lf 10773348923200854310916) (lf 900814488306286616) (lf 122059347525706) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 1026915280154820652) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773452463) (lf 1130484879725854732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321394720901) (lf 10470121500) (lf 999887088273063958) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 10469687324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972619) (lf 136347495776310) (lf 14966972619) (lf 14966972619)) (node (lf 2056429) (lf 1130500274633703462) (lf 2056429) (lf 2056429))) (node (node (lf 5704425491) (lf 1144008871808172043) (lf 891813892027105312) (lf 5704425491)) (node (lf 1531963) (lf 704566) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 1116998268757950528) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 7305577260705321746440) (lf 3293467) (lf 3293467))) (node (node (lf 121506840682651) (lf 136348770959436) (lf 7674737340853250474026) (lf 121506840682651)) (node (lf 869299194305052832) (lf 136354743648356) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029808365607) (lf 1117009263874195540) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 828743704692031500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 7674539170375017906196) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1026922976333217816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 1116994970222805046) (lf 119311039013063) (lf 119311039013063)) (node (lf 679987) (lf 1130500273425743892) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 7969786155846221561878) (lf 1187975)) (node (lf 16040468655) (lf 1116978477548355612) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 102261695545402) (lf 5839167571) (lf 5839167571)) (node (lf 140203773386943) (lf 138003608846378) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47830433718291) (lf 9328869430) (lf 828755800930730020) (lf 47830433718291)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 9371900862525073948744) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 7674566185375712411656) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 126452897726550) (lf 882809992917844030) (lf 2214846491)) (node (lf 15235375299) (lf 1144008871808253996) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 136347495645270) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 6125012663782550487052) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 1138712) (lf 7674584206371291693076) (lf 1368199)) (node (lf 783720904639398026) (lf 7114162200) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 1144024264971190326) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 1130522263792844822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 1106006) (lf 891795196571336726) (lf 5435957257)) (node (lf 12953460911) (lf 1026906483658948636) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237843) (lf 1144016568390074426) (lf 121510599237843) (lf 121510599237843)) (node (lf 3514795) (lf 1130514569895690302) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 1026922976333217803) (lf 7674737337554715590692) (lf 48929945346057)) (node (lf 69823216705591) (lf 126457259802696) (lf 69823216705591) (lf 69823216705591)) (node (lf 193519952724000) (lf 1117002666804592712) (lf 193519952724000) (lf 193519952724000)) (node (lf 3375413) (lf 7969786148149640167432) (lf 3375413) (lf 3375413))) (node (node (lf 106113677893777) (lf 125351439925259) (lf 122059079745606) (lf 106113677893777)) (node (lf 125908377182403) (lf 7822320301741961707564) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1117019159478976602) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 828752500785184780) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 7305793435686459179020) (lf 1106053)) (node (lf 11476983971) (lf 12885426200) (lf 7969930296323065118788) (lf 11476983971)) (node (lf 1035937878814244998) (lf 9150539918246993887276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076833839) (lf 1130500272620437512) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155211) (lf 9328869400) (lf 7674755343157132083220) (lf 1155211)) (node (lf 103915460059301) (lf 1144039658134208536) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 139646433148982) (lf 1695823) (lf 1695823)) (node (lf 1693419988264484952) (lf 1130507970812559392) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10403094675) (lf 837764098019508268) (lf 122058139975706) (lf 10403094675)) (node (lf 34638307680279) (lf 11543429164) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419007622332438) (lf 8486457142587358347328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227925) (lf 138004682096744) (lf 3227925) (lf 3227925))) (node (node (lf 837755303000948874) (lf 109960223178824) (lf 7674737338654227218470) (lf 837755303000948874)) (node (lf 106115691421881) (lf 15301640278) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568226422339960868) (lf 1035953265466703948) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3375425) (lf 936823496263729160) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3408249) (lf 7010438369321756573716) (lf 1089541)) (node (lf 125355869642914) (lf 94564040146968) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 9150620983040286703660) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040730801) (lf 1130494775330652172) (lf 16040730801) (lf 16040730801))) (node (node (lf 702640716170477700) (lf 85771235541020) (lf 828752501456273430) (lf 702640716170477700)) (node (lf 3288719399) (lf 10469851164) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 864793388137316410) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 1130512369261789222) (lf 1941725) (lf 1941725))) (node (node (lf 5704458261) (lf 105562176487478) (lf 101165808025632) (lf 5704458261)) (node (lf 1414164371814629402) (lf 868406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 1116998268758081600) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 666607518621007880) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 116557292978260) (lf 882806693846089776) (lf 121506572230797)) (node (lf 5033730115) (lf 139653412798566) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 116555346821204) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 828750302298767380) (lf 11074117765)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 105559156588598) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007267) (lf 1130517865612050452) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 1105974) (lf 972878684648833046) (lf 1695883)) (node (lf 12819226791) (lf 837755299711893532) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 9150539925943575281722) (lf 6107586579) (lf 6107586579)) (node (lf 1148555359906676926) (lf 1130512369932877872) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 47832446984211) (lf 136348502523958) (lf 792723701350400036) (lf 47832446984211)) (node (lf 12953559213) (lf 12885606464) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 1117002666804428872) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 6272631650169745866760) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 136347495612427) (lf 972881985465417790) (lf 4228112411)) (node (lf 46734412161093) (lf 837764094731173932) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 1117018059967332438) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 7231817308207136849932) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 9328574488) (lf 6494019607249497178132) (lf 9739988966106397196292)) (node (lf 1417261) (lf 116554273030168) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 125351037075510) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1130493676758532122) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 737291) (lf 936831192845123606) (lf 9731940489)) (node (lf 12953460881) (lf 85767947468828) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 900825484362317888) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 1130534361105285182) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 102263641948218) (lf 999910178957115428) (lf 48930482233353)) (node (lf 96114251527134608856825886) (lf 14227767372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 116554273030220) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 936849886690279432) (lf 3506485) (lf 3506485))) (node (node (lf 105563922071696) (lf 136348502524010) (lf 122059348181066) (lf 105563922071696)) (node (lf 125908377182341) (lf 900814490588217388) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355929156955920744490) (lf 1144050653250650202) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3440993) (lf 7453232280287582666764) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 765688909446594572) (lf 155653)) (node (lf 3422855203) (lf 10469212184) (lf 122060287705176) (lf 3422855203)) (node (lf 1026937276696404100) (lf 94564040409132) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742765) (lf 9372063007504822370404) (lf 7315742765) (lf 7315742765))) (node (node (lf 79174032212100) (lf 109960223064088) (lf 882806691967041556) (lf 79174032212100)) (node (lf 59926403964941) (lf 6040502296) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 116554004594742) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 1130511268944838682) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 15435874315) (lf 7231844337501482516506) (lf 11879456905)) (node (lf 417827) (lf 1026906484061798428) (lf 417827) (lf 417827)) (node (lf 9003002018649834406084) (lf 9371846814931498893376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 138003609075782) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 1144016568389681163) (lf 7969786164642314584102) (lf 50029725442067)) (node (lf 140200551866543) (lf 868428) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 1144030862041055308) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7305793433487435923464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3244399) (lf 999907978323214348) (lf 1138823)) (node (lf 8338730055520019054755) (lf 737304) (lf 122058944872516) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1116987273641639980) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 1130514566271811592) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 24740957921293) (lf 136348502523928) (lf 828747003898052630) (lf 24740957921293)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 139646433181750) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437720) (lf 1130494776941264932) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 954857688331354156) (lf 7969732118148251156512) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603545) (lf 1026926274868330560) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 6272523563778688778248) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 9060401228) (lf 7305703380186586021930) (lf 15944730714125)) (node (lf 106115691323553) (lf 15301640282) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 1144040757645852748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 5534689831825006821388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 675621314945531924) (lf 1409392645)) (node (lf 1368103) (lf 5100716056) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 864793387331960886) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973613744) (lf 1130514566540247052) (lf 15973613744) (lf 15973613744))) (node (node (lf 385041) (lf 85767678558219) (lf 828753600967917590) (lf 385041)) (node (lf 7449468971) (lf 774704903586414620) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 7822320309438543102010) (lf 5436448841) (lf 5436448841)) (node (lf 69826975227967) (lf 1130500274902138922) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 117108525670533) (lf 9328754742) (lf 999907979665391648) (lf 117108525670533)) (node (lf 105015911276699) (lf 12482871354) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 109957203198024) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 7969669054559328321544) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 1117009263874179079) (lf 7969849220534656024624) (lf 121506572181645)) (node (lf 13624713411) (lf 94563100704812) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 9150621005030519259220) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375437) (lf 8781316788803793485836) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 9059893259) (lf 7969714097152671875092) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1026930672914726936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 109956263641142) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 1130496975025029142) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 12885426187) (lf 7305793441184017317910) (lf 1187857)) (node (lf 35737416605713) (lf 8412580074508629049372) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734814781461) (lf 1026922976333479994) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 138001461477438) (lf 3252619) (lf 3252619))) (node (node (lf 10134634630) (lf 102263910137914) (lf 122058140057636) (lf 10134634630)) (node (lf 35738356244535) (lf 136352327729216) (lf 35738356244535) (lf 35738356244535)) (node (lf 17047478478) (lf 1117002666804461640) (lf 17047478478) (lf 17047478478)) (node (lf 3522861) (lf 999889286356828168) (lf 3522861) (lf 3522861))) (node (node (lf 35736342732825) (lf 7114276875) (lf 909834889216999492) (lf 35736342732825)) (node (lf 55530505150469) (lf 864785691555921964) (lf 55530505150469) (lf 55530505150469)) (node (lf 1621353597059760200) (lf 139646433312854) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490135) (lf 6272613637970259607564) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 882806691430170636) (lf 155659)) (node (lf 6644097059) (lf 85767946993688) (lf 130856783380590) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 1116987273641558060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429720636300764741676) (lf 1130484879457419272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 109960827576454) (lf 116557292929048) (lf 122058139926548) (lf 109960827576454)) (node (lf 59926403915789) (lf 139646433148952) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 116555346772022) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798647) (lf 138003608715290) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 16643981323) (lf 828753601236353050) (lf 14027202705)) (node (lf 12550824083) (lf 9372062967922403770396) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 1026926274868248640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 138002266128458) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 105562445135936) (lf 909828290939273254) (lf 85231410240267290920763402)) (node (lf 139650863194286) (lf 14227816532) (lf 139650863194286) (lf 139650863194286)) (node (lf 1876069) (lf 136347495612492) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 882780300735184904) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3482023) (lf 8781559983183671934988) (lf 1204363)) (node (lf 6778298403) (lf 16643981336) (lf 972886378143219782) (lf 6778298403)) (node (lf 57729796874311) (lf 94565114265644) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718415) (lf 137997836943368) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017446539126980612) (lf 139647305891864) (lf 7305631311597431685142) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 109961632350236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966989007) (lf 126450951569462) (lf 14966989007) (lf 14966989007)) (node (lf 2089211) (lf 138003608797220) (lf 2089211) (lf 2089211))) (node (node (lf 1220629) (lf 94565113888779) (lf 999892586502373408) (lf 1220629)) (node (lf 2031801) (lf 13422362678) (lf 2031801) (lf 2031801)) (node (lf 66526426882121) (lf 1026926274868363328) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 5682263782215928414216) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305586188) (lf 125351037075467) (lf 909828291207708714) (lf 1279039888305586188)) (node (lf 106115288670369) (lf 17046683738) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 116554273046612) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260741) (lf 6124985642184786214924) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 7231817312605183361044) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 7113981976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 1026922976333217846) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 1130534357749841932) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 1026906486276390940) (lf 828755799991205910) (lf 647215)) (node (lf 11879702699) (lf 900805692213346332) (lf 11879702699) (lf 11879702699)) (node (lf 14027399313) (lf 9150485882748046737466) (lf 14027399313) (lf 14027399313)) (node (lf 140204310388959) (lf 1130512369530224682) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 954848892909928580) (lf 9328836662) (lf 999917875270189088) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16644776148) (lf 954873078205808712) (lf 16644776148) (lf 16644776148)) (node (lf 3211559) (lf 828750301493461000) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939724) (lf 6040502283) (lf 7674737344151785357360) (lf 8117414157133615939724)) (node (lf 14161600707) (lf 1035922479140749356) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 125351037190230) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 6493929530858903093260) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 196615) (lf 6272631656766815633428) (lf 581639)) (node (lf 102816082665643) (lf 5771984920) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829174317131) (lf 1026930672914726966) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 1130512368188047382) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 622603) (lf 7674737329858134196246) (lf 5435957261)) (node (lf 1369129474381430800) (lf 900805693153017884) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12544182333624451366932) (lf 1144016568389943354) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3318163) (lf 138004682702958) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 102263910219834) (lf 999906880422182948) (lf 48929945346069)) (node (lf 69823350956063) (lf 13422477384) (lf 69823350956063) (lf 69823350956063)) (node (lf 23623041104) (lf 9150611991234194735176) (lf 23623041104) (lf 23623041104)) (node (lf 3260721) (lf 999890385868472328) (lf 3260721) (lf 3260721))) (node (node (lf 2214797329) (lf 139647037456474) (lf 107764488405060) (lf 2214797329)) (node (lf 97926681115943860034904068) (lf 864785693569187884) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61030211084331) (lf 1117018059967332442) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 7453205258689818394636) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 101164465848332) (lf 548883)) (node (lf 11476967587) (lf 1144000075715018776) (lf 7674737355146901635140) (lf 11476967587)) (node (lf 127007486189767) (lf 8412670155297269645356) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1130493675550572552) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 9328836632) (lf 7969885233938512265236) (lf 221195)) (node (lf 11068532859376786243596) (lf 136347495645208) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386380) (lf 125351037157430) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114783975) (lf 1130496975696117792) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812111379) (lf 94567328563244) (lf 999892586099720218) (lf 1812111379)) (node (lf 169328146415636) (lf 109962706092076) (lf 169328146415636) (lf 169328146415636)) (node (lf 12618104419557713788950) (lf 954868679890862144) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293455) (lf 1130534362313244752) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 1144019867529101376) (lf 101166210678822) (lf 102814874558611)) (node (lf 175926223028272) (lf 136353669906516) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568226422340206660) (lf 7114276940) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277119) (lf 891787499989942280) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3506547) (lf 5903633724897170210836) (lf 1597587)) (node (lf 125905692565667) (lf 94563100622872) (lf 972891875701358672) (lf 125905692565667)) (node (lf 57729259986953) (lf 9150611975841031946284) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712428351662) (lf 1130488178260787212) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 720658410730946582) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 10469720092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714443) (lf 139646433312822) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 134702523793446) (lf 2056413) (lf 2056413))) (node (node (lf 1946361877) (lf 102263641554998) (lf 936849888300892192) (lf 1946361877)) (node (lf 34638576115739) (lf 737334) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901717) (lf 1144019866924826688) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 7674512142180183867400) (lf 3375389) (lf 3375389))) (node (node (lf 86322065875085) (lf 116557292945492) (lf 891806191687614506) (lf 86322065875085)) (node (lf 869298094524989600) (lf 139653278580836) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 56631493189671) (lf 1144030862041071700) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 7010429357724455305228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 8781343814799604269076) (lf 11074084997)) (node (lf 126455045701766) (lf 1144016568389681176) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614601) (lf 900825483422728246) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 1130507970007253012) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 11543085063) (lf 855785094336987158) (lf 1433745)) (node (lf 11745452199) (lf 7084387479601361141788) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1116994970222952506) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443678942) (lf 138000118644778) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 30238650343447) (lf 126452897726518) (lf 7231889378995314442276) (lf 30238650343447)) (node (lf 12953559227) (lf 109964048269376) (lf 12953559227) (lf 12953559227)) (node (lf 190221619183690) (lf 109957203279944) (lf 190221619183690) (lf 190221619183690)) (node (lf 3326247) (lf 7969714090555602108424) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 7114244107) (lf 891817192172601406) (lf 2214846487)) (node (lf 1613893) (lf 7084387488397454164012) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 139646433181782) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 6272586616372495335436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1630343) (lf 94567328481304) (lf 7969732111551181389844) (lf 1630343)) (node (lf 837765199746654346) (lf 136347495530520) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979607107) (lf 116553870311478) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 138003608682518) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 704523) (lf 8781541974282720559126) (lf 3288604689)) (node (lf 106114751766673) (lf 85769021128732) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 9372062984415078187066) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 1130517868430622782) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 1035930177937129530) (lf 999907979933827108) (lf 18143619751945)) (node (lf 69823216672815) (lf 13422641224) (lf 69823216672815) (lf 69823216672815)) (node (lf 193519952724000) (lf 1144024264971468872) (lf 193519952724000) (lf 193519952724000)) (node (lf 3391797) (lf 855785093397463048) (lf 3391797) (lf 3391797))) (node (node (lf 105563922071696) (lf 1117018061242564708) (lf 108864000032838) (lf 105563922071696)) (node (lf 125908377215173) (lf 900814489246040108) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830516477995) (lf 1144040757645852762) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 999889286625263628) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 7674728317161321299980) (lf 1138821)) (node (lf 12013854883) (lf 13422362648) (lf 999913479639531588) (lf 12013854883)) (node (lf 1035941177416278150) (lf 9371900847131911159852) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438324303) (lf 138001058430984) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 125351036649483) (lf 936830093333495828) (lf 1269899)) (node (lf 95119232770189) (lf 1144040757645852696) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 125351037190198) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 1130514567882424352) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 7453340374375221149722) (lf 12013707411)) (node (lf 34638307581975) (lf 11543461932) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 954868681233039424) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 5460866824533992112136) (lf 3277077) (lf 3277077))) (node (node (lf 102264984453258) (lf 109960223211592) (lf 999907980068044838) (lf 102264984453258)) (node (lf 106115691421873) (lf 15435874390) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 125351439925324) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 999917873659576328) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3424633) (lf 7305586274501646270484) (lf 872488965)) (node (lf 1026915284114751620) (lf 1026915279751708696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 9371981911925203976236) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906513073) (lf 1130496974353940492) (lf 15906513073) (lf 15906513073))) (node (node (lf 774698310208405636) (lf 837755301926486044) (lf 7231862349700968775702) (lf 774698310208405636)) (node (lf 4228259887) (lf 136349911810076) (lf 4228259887) (lf 4228259887)) (node (lf 8781650092566125297862) (lf 7822284280641524072506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 1130514568285077542) (lf 1941693) (lf 1941693))) (node (node (lf 5704491029) (lf 105557411676171) (lf 7305793446681575456800) (lf 5704491029)) (node (lf 1414164371814563866) (lf 16643981366) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865689) (lf 1144019866924957760) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522845) (lf 5903633718300100444168) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 116554273030155) (lf 936849889374634032) (lf 88521223348365)) (node (lf 5033746499) (lf 16643981418) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1117009263874228308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457353) (lf 7674512144379207122956) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 7231844334202947633172) (lf 13221601413)) (node (lf 58826892337187) (lf 1144019866924613656) (lf 58826892337187) (lf 58826892337187)) (node (lf 119310502109321) (lf 1035933474257109046) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 138003608666132) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 442379) (lf 122058139942934) (lf 1433735)) (node (lf 16040452263) (lf 9150422815860589019164) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9371900854828492554298) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 1130514568956166192) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 136348770959414) (lf 855785095276511268) (lf 47832447049751)) (node (lf 12953559197) (lf 12885639232) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1144024264971305032) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 6493992579054663139336) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 136348770959446) (lf 122058542874686) (lf 4228112407)) (node (lf 55530505183301) (lf 8486340038001930223660) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 1144039658134208598) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 7305604284502109274124) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 102263641554968) (lf 7674611227969055965204) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1035944469373550616) (lf 26941055131685) (lf 26941055131685)) (node (lf 113263322349706) (lf 126450682921014) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523817079) (lf 1130494776270176282) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 1138778) (lf 999917874599100438) (lf 10805715085)) (node (lf 864788446912544912) (lf 1116978477548617756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 900825484630753344) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 1130512371275055172) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421454868) (lf 102261695397899) (lf 999913477492047908) (lf 10330573015638421454868)) (node (lf 96114251522628260181950494) (lf 704588) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6778806307) (lf 1026937269984591948) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 972878683709308936) (lf 3522869) (lf 3522869))) (node (node (lf 12886220944) (lf 136348770959466) (lf 111063023288394) (lf 12886220944)) (node (lf 1026937276696404162) (lf 9150485875051465343020) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13355938164155175485482) (lf 9150621013826612281444) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3490145) (lf 999890386136907788) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 828759097855049740) (lf 286725)) (node (lf 6644080675) (lf 774704900767711256) (lf 118759604682840) (lf 6644080675)) (node (lf 1630279) (lf 1026915279751970860) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 1117019159479009382) (lf 7315693645) (lf 7315693645))) (node (node (lf 900799099506311300) (lf 9060319256) (lf 891813891221798932) (lf 900799099506311300)) (node (lf 26941055082509) (lf 125351037157400) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 116554273030198) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800663) (lf 1130512368456482842) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 15436177510) (lf 7305631313796454940698) (lf 14026940553)) (node (lf 417811) (lf 1035913683316555804) (lf 417811) (lf 417811)) (node (lf 9003002018649834406036) (lf 954868679756578880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 1130534361642156102) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 1144016569262653498) (lf 855785095410728998) (lf 50031738724379)) (node (lf 105565935583406) (lf 16643981388) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504007363) (lf 6040502348) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3285391) (lf 891789699013197836) (lf 1204359)) (node (lf 1351717) (lf 15301640216) (lf 7969930297422576746566) (lf 1351717)) (node (lf 57729259987013) (lf 1144008871808516140) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 1130517864806744072) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 136347495104523) (lf 7969687076654419230742) (lf 42334217805837)) (node (lf 130304007577741) (lf 10469425180) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1035953265466703926) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437688) (lf 1130496975964553252) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013756563) (lf 94567328825388) (lf 738678306798600224) (lf 12013756563)) (node (lf 1573049) (lf 139649520484396) (lf 1573049) (lf 1573049)) (node (lf 5973401673) (lf 105560230510656) (lf 5973401673) (lf 5973401673)) (node (lf 3293463) (lf 6493884492663606050824) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 9328836684) (lf 7969786166841337839658) (lf 18143888187405)) (node (lf 106115557171377) (lf 15435874394) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820014244) (lf 136347495776332) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178821) (lf 5682263784414951669772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 6125012668180596998164) (lf 2483134469)) (node (lf 56628540203047) (lf 5771804696) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 900822184887795766) (lf 57729796874249) (lf 57729796874249)) (node (lf 15839396016) (lf 1130517865075179532) (lf 15839396016) (lf 15839396016))) (node (node (lf 647185) (lf 85771235803164) (lf 7305658333195195957270) (lf 647185)) (node (lf 4228243495) (lf 9150359765465805717532) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 900822185827434554) (lf 5436448785) (lf 5436448785)) (node (lf 210015244697710) (lf 138001058709546) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 85771907383428) (lf 116553870131211) (lf 891800694129475616) (lf 85771907383428)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026697) (lf 1026930672914759752) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227941) (lf 999881589775319048) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 1117009263874179083) (lf 7305793455477668479024) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 954857684640120876) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1117009263874359380) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 5682272791614206427148) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 85771235328007) (lf 999887088138846228) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1117002666804314136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972891882211819656) (lf 954873077803057206) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2056419) (lf 1130500273559961622) (lf 2056419) (lf 2056419))) (node (node (lf 1140957193) (lf 12886040640) (lf 7674728322658879438870) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 864776897476165660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972254741) (lf 1035930175722438714) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 138002266783818) (lf 3260675) (lf 3260675))) (node (node (lf 1237126) (lf 954865381221548043) (lf 101166076461092) (lf 1237126)) (node (lf 69823350956091) (lf 139650862661696) (lf 69823350956091) (lf 69823350956091)) (node (lf 17047478478) (lf 1144024264971337800) (lf 17047478478) (lf 17047478478)) (node (lf 3178801) (lf 738665112659066888) (lf 3178801) (lf 3178801))) (node (node (lf 2214830105) (lf 9329000538) (lf 936856486981271620) (lf 2214830105)) (node (lf 97926090784102505085681668) (lf 864785692227010604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196222757368004680) (lf 1144050653250650198) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3539287) (lf 828750301761896460) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 936849886958714892) (lf 286731)) (node (lf 3422904355) (lf 1026906483658555416) (lf 130854232637544) (lf 3422904355)) (node (lf 98531217821732469624815622) (lf 1144008871808434220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 1130485978969063432) (lf 1941733) (lf 1941733))) (node (node (lf 109960827576452) (lf 116557561364504) (lf 101165002719252) (lf 109960827576452)) (node (lf 11068532859376786292772) (lf 125351037190168) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 1117009263874179126) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 137999044902938) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252833928) (lf 16644137080) (lf 999890387076431898) (lf 7674638256168252833928)) (node (lf 102266595197074) (lf 11543167020) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106488855) (lf 105560230428736) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 1116998268757737479) (lf 936849888703545382) (lf 85232590831888008332066826)) (node (lf 139650796044462) (lf 125358553464916) (lf 139650796044462) (lf 139650796044462)) (node (lf 59930430971973) (lf 139646433149004) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506491) (lf 7674737322161552801800) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3359091) (lf 936825695286984716) (lf 1335435)) (node (lf 6778363941) (lf 17046683672) (lf 122059079090246) (lf 6778363941)) (node (lf 44535120453641) (lf 1116987273641672748) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718383) (lf 1130534357481406472) (lf 17114718383) (lf 17114718383))) (node (node (lf 81000834017453136398098442) (lf 10469212167) (lf 7674566193072293806102) (lf 81000834017453136398098442)) (node (lf 8707655931444491223180) (lf 10469605404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730831) (lf 1117019159478976566) (lf 16040730831) (lf 16040730831)) (node (lf 2056379) (lf 1130534359360454692) (lf 2056379) (lf 2056379))) (node (node (lf 1677893651) (lf 94567328989228) (lf 828759099197227040) (lf 1677893651)) (node (lf 16644571321) (lf 622646) (lf 16644571321) (lf 16644571321)) (node (lf 48934106505241) (lf 1035933474257322048) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 5903624711100845686792) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 7114162187) (lf 972878685991010346) (lf 88521223397525)) (node (lf 869299194305118384) (lf 126459138850916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029942616103) (lf 1026937269984608340) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342661) (lf 6272559594774731063308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 7305604288900155785236) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 900822184887795736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1035930175722176566) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 1130485979774369812) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 85771235967004) (lf 7969759134248457289750) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 85767947206684) (lf 11879702695) (lf 11879702695)) (node (lf 114912791167120) (lf 9371846811632964010042) (lf 114912791167120) (lf 114912791167120)) (node (lf 140204310388927) (lf 1130514568553513002) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558702747780) (lf 9060433974) (lf 828753601907441700) (lf 116558702747780)) (node (lf 9224227824150619963546) (lf 12483117114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16644776136) (lf 954873079279550536) (lf 16644776136) (lf 16644776136)) (node (lf 3227943) (lf 7231844327605877866504) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 9328869462) (lf 891809490222497840) (lf 8117414155484147122316)) (node (lf 15235342531) (lf 94565113970732) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 126450683035734) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 7969669056758351577100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 1105944) (lf 6493992585651732906004) (lf 1122439)) (node (lf 102815948431523) (lf 6040420376) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 109958276907062) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 1130514567211335702) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 14228185172) (lf 7969885235038023893014) (lf 2214731785)) (node (lf 106114751783085) (lf 8412616103305648078876) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 1035930175990972474) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 1130511271360757822) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 102260621656075) (lf 882795693897973796) (lf 18143619768329)) (node (lf 34638576148527) (lf 13422510152) (lf 34638576148527) (lf 34638576148527)) (node (lf 23623041056) (lf 9371972920119112007752) (lf 23623041056) (lf 23623041056)) (node (lf 3309873) (lf 6494019600652427411464) (lf 3309873) (lf 3309873))) (node (node (lf 4362346521) (lf 139646433181707) (lf 936857586492899398) (lf 4362346521)) (node (lf 117111478853827) (lf 9150449846254446313516) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930564976683) (lf 1144039658134208602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473755) (lf 7674566187574735667212) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3342697) (lf 7453340366678639755276) (lf 548899)) (node (lf 12013838499) (lf 11543085080) (lf 7969885260326791331908) (lf 12013838499)) (node (lf 927851487757353094) (lf 8486457131592242069548) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324327) (lf 1130494775062216712) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 352267) (lf 9060433944) (lf 999907978860085268) (lf 352267)) (node (lf 97318390292645) (lf 139646433181720) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 7114244150) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139654621749478) (lf 1130500274231050272) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1812127763) (lf 837764092583575559) (lf 7969786158045244817434) (lf 1812127763)) (node (lf 20669825044) (lf 11543347244) (lf 20669825044) (lf 20669825044)) (node (lf 103367511405016791359471638) (lf 954868680159297600) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 16846143592) (lf 3326223) (lf 3326223))) (node (node (lf 85772310036618) (lf 1144019866924613643) (lf 1071957877524906022) (lf 85772310036618)) (node (lf 175926223028256) (lf 139652204838996) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134568226422340206628) (lf 136347495645260) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309887) (lf 7969930263337716285448) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3252619) (lf 6272568606372032331796) (lf 1597603)) (node (lf 125905692565637) (lf 954857684640038936) (lf 122059750178896) (lf 125905692565637)) (node (lf 48933703852101) (lf 9371972904725949218860) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960209) (lf 1130491476795719692) (lf 16040960209) (lf 16040960209))) (node (node (lf 95118293049477) (lf 85770967105564) (lf 6272631657866327261206) (lf 95118293049477)) (node (lf 1433647) (lf 125354795368476) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 1144050653250650166) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 138001058676774) (lf 2056381) (lf 2056381))) (node (node (lf 46731190542357) (lf 102258474139659) (lf 972878685319921696) (lf 46731190542357)) (node (lf 34638576050203) (lf 15301640246) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 1026926275271098432) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 7969660047360073564168) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 116554004594699) (lf 122057200042026) (lf 121506572230805)) (node (lf 1597507) (lf 15435907174) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 1026937269984641108) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7231790286609372577804) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 6051252713483388846100) (lf 13221568645)) (node (lf 126455515504774) (lf 105559156588568) (lf 126455515504774) (lf 126455515504774)) (node (lf 119310502125705) (lf 105558217064502) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 1130512368053829652) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 11543085067) (lf 882806692101259286) (lf 1695889)) (node (lf 12819226795) (lf 7379535384781250838556) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1144016568389828666) (lf 6107619411) (lf 6107619411)) (node (lf 1148555360443678910) (lf 1130534359763107882) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 47830836387863) (lf 9060565046) (lf 765702103586127908) (lf 47830836387863)) (node (lf 12685107373) (lf 12885524544) (lf 12685107373) (lf 12685107373)) (node (lf 190221619183642) (lf 1026930672914841672) (lf 190221619183642) (lf 190221619183642)) (node (lf 3162411) (lf 999887087333539848) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 9329000534) (lf 909831590682116158) (lf 4228128799)) (node (lf 42336097181763) (lf 7379535393577343860780) (lf 42336097181763) (lf 42336097181763)) (node (lf 1108016365720617126) (lf 1035953265466703958) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 828747003226963980) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 9060139032) (lf 828753600833699860) (lf 1122313)) (node (lf 837764100167843978) (lf 139646433067032) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99739700883462732043010058) (lf 5771984950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 1130534358420930582) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 1138774) (lf 7969903249436533407766) (lf 5436088337)) (node (lf 12953460909) (lf 1116978477548535836) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530389) (lf 900825483691229248) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 138003609010238) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 1035930178205564986) (lf 891802893152731172) (lf 48930482233365)) (node (lf 69823216672799) (lf 136352864600136) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859683) (lf 9372062992111659581512) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 882806691161735176) (lf 3424565) (lf 3424565))) (node (node (lf 10805805200) (lf 1144039658134208523) (lf 1071965575314260038) (lf 10805805200)) (node (lf 117111478853765) (lf 900814489514475564) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355938164705535475786) (lf 136347495776346) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375457) (lf 738667311682322444) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 882782499758440460) (lf 1204357)) (node (lf 15235080355) (lf 622616) (lf 936856481612562500) (lf 15235080355)) (node (lf 1035941177349128326) (lf 94564040491052) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291535) (lf 1130507969201946632) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 126452897726488) (lf 999917874464882708) (lf 1400971)) (node (lf 130303739125925) (lf 136347495776280) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 126450683035702) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 1130517866417356832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 94567328743468) (lf 999903581216161818) (lf 14161191059)) (node (lf 65425170161703) (lf 125355869110316) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401685) (lf 9150539929242110165056) (lf 5973401685) (lf 5973401685)) (node (lf 3162391) (lf 5682227753418909384712) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 109957203165195) (lf 891803992664358950) (lf 1286173)) (node (lf 106115691421857) (lf 868438) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260036) (lf 1117018059967332428) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440961) (lf 972852293282758664) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 7674521155976508391444) (lf 1409359877)) (node (lf 125355399856260) (lf 94565113888792) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 1116987273641803820) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973843152) (lf 1130500272888872972) (lf 15973843152) (lf 15973843152))) (node (node (lf 774704907479523466) (lf 85771235721244) (lf 7969732112650693017622) (lf 774704907479523466)) (node (lf 7449485359) (lf 139648446742556) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 864793389076840506) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 1130517866820010022) (lf 1810621) (lf 1810621))) (node (node (lf 5704425477) (lf 109960223064118) (lf 7674728328156437577760) (lf 5704425477)) (node (lf 1414162721943142426) (lf 17046683702) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901705) (lf 9372062987713613070400) (lf 8120901705) (lf 8120901705)) (node (lf 3178785) (lf 828744803935240200) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682645) (lf 1026937269984591883) (lf 972878686393663536) (lf 121506840682645)) (node (lf 5570617411) (lf 17046683754) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 1144030862041104468) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 7969660049559096819724) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 7305631310497920057364) (lf 11074183301)) (node (lf 58827831877675) (lf 109956263641112) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 105560230330422) (lf 119311039013001) (lf 119311039013001)) (node (lf 2056439) (lf 1130534358286712852) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 1138742) (lf 101165136936982) (lf 1695879)) (node (lf 16040583343) (lf 7822284264148849655836) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 102260621885498) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 1130517867491098672) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 139647037456438) (lf 882806693040783396) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 125357211287616) (lf 12684992669) (lf 12684992669)) (node (lf 14832795804) (lf 1026930672914874440) (lf 14832795804) (lf 14832795804)) (node (lf 3309867) (lf 7231862342004387381256) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 139647037456470) (lf 104465953521726) (lf 1318945)) (node (lf 42336097181701) (lf 837764095804915756) (lf 42336097181701) (lf 42336097181701)) (node (lf 66527500755017) (lf 126450951569494) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 7453178237092054122508) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 102258473893899) (lf 7969759133148945661972) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 116555346771992) (lf 26941055131661) (lf 26941055131661)) (node (lf 13826089098) (lf 7114162230) (lf 13826089098) (lf 13826089098)) (node (lf 8121147495) (lf 1130496975293464602) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 15301640203) (lf 972859989864153110) (lf 11879456909)) (node (lf 1466419) (lf 1026906483659063324) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 8412616123096857378880) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 138003609059396) (lf 3260681) (lf 3260681))) (node (node (lf 10330573011789929414664) (lf 102263910383674) (lf 936838889426518052) (lf 10330573011789929414664)) (node (lf 106115691405487) (lf 737356) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 1035944469373550668) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 122058139828232) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 139646433312779) (lf 972891881070067792) (lf 1335331)) (node (lf 954873085387358340) (lf 9371846803936382615596) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 9371981942711529554020) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 828755799320117260) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eb69398642a757076473a53a9801210329d3c095012e39fa9d2c0f901e2389a38fc8470e3d4e8e034804101de05bc9d0c07b273f033c9a8d3510df14e7616d938f80e609429b4c6af0d5a097c5a98617169909863568b23164e185c59042438d6e1acc3578261271e026c121935f05b64da4156821b04f14de635786ad07420e229afc24304c21adc35986af0d5a4de49af8ea327020ab49cdc2d7071d4de69bc93691dc54de61218ec3271e026c130827b0d6e1acc35782e3055a0b5c13c8033266a3a4404a939b273203d475193791dd94e6e35782d7271e026c13c80292696126c0715399857601ac35786ad26aa0e441c44243a71e090c0cf805b26964e5e04d80baa6db4db43a5539583b2057a374c1b126fd090e121937701ba1ba49ca8e2e8dd34e3c130829d1dae4ddc06e82a51dc60ae435786ad07120e443745395a71e016c9a58084a727211c3a5536985a21abc356936907154e46424872ca71f09849c682d10d5e1ab41c5826126d24e3635b86b30d5e0ac415a809f05ae4e229c5c2b52713085413c5387896615a23d8c8470f614e16396938390921c3a9c0c6af0d5a0b441d2838a84c30984776537f8d5e4df604e8198a6f70e3c16883b484c34d3413053798d5e1ab41d1838a84c309849bbc6af26eb1ab41c7537381f60212130c26126ce3b5c35786ad01aa036415b82d11dc609f413f8eaf1c9a016c05c819f07120e441d18ea326e61ba6374817502de397c73b876d8232058a374c0f526be07c43a286e90eda0bb29b9c0851c5d4dc639288270ea14dbe0af807b0e3e4db642386f88e33212438c536987423bb29b3c6af26cb027c9b3529781424a5a588c6ed0ea5098635786ad04c20e2246ac0510109206e427881a84c33bb41c88b230d5e2c4446c93691dae098446a88d7163a4d941d183a11d463b8c07a9355093611cc23f8f0ea6d71d4c06786ed0e294d5e3579356a6d31abc9b3c2d704e94d969af82439d464d8c776423b8476008412153638d5e1ab41d18388a6c31174045535f8d5e074c0ea8e911cee4d7604e9356a6b7082412453598ad23c629abc12103394d561739353819e1d9c9a8c8470e194d3e78392b71e1d4d3635786ad01ba0e3a9a5c6af0d5a4d2606a838ea68f01cc16d934584260942045c06f01154d0e35986670cb2015402b85a4a683493c34d533f80ea0f0c20d533d80464cee01b8238a4df015c93753398d0a1b2437bc8590dee212e42586b0a66f040c04253358d5e4cce04e819ca66312dc2b452538cfa494a3c2c6270dad1bd637a8784a6074c0c3c3532f843a087c339532d8cea151c352532b89d64ca63ed869f0de71bcc42153278cf21b02992c1e70add4c8e33f85df0d354c8633e86caa5e74bcc3c3531f86264c7641d8775909e1dd298dc83b0d3d1bc641e86f10f3e0e5298cc6df0f96132298bc68b0812144a98ac4bf0c854c4e0708566a60f1ac42b8930710994c4610c8038a61f1a24365530d83de0e5a3cdc79b0eff216c3bf530b8ada4c263ea9307909e1fe23bbc777072e1bc43cf530590b24c0e42d8772a6030c4c94dc6b125361dda97fc4bf0c7d20ce0ac83228fd320cc32a47d7907e1f5a39ac7e910b61cd297ec6ad0d221b5a97dc6750d261a9c97cc3a10c894bde3e992f590b61fa2979c85b10714bc633a86a4a5df1bc43c18322a5db19543f6883f10654bae28992e98fa61f7e42d87dea5cf1abc1a6834f061609ca972c73925c720fc3bb52e185f60bcc07152df806600d42c552dd84460b6413952db8d1e14ac96cc1590a294b5e1ae86c0a5ab0b5c13852d385aa09ca968c69b259f15b4966c83d107e1fea965c6770b3e1aec28252c989a613a2963c01f006a0ffa962c06108094b0e10b8215255d4b061a692af013e085416b8272a57f085414d8270a57b12dc2b052bb87020d3295cc06f020a021295bc0a109620f2c24152b5a56a3e5c2168f90a56b4a9c7cd84311f1d000600380010576092c959c2e925631d2c423876686a31abc1ab8350a55f1abc1a852ad81ae1582955c6ad06b61b02954c0d703ed4a9e221842b1f294a9603a8416810f01bc0818086a54700240028001093e10ac287840b02c21edc950c8270e494a7e06d80df0071166e2cd929d8d62201494dc83f10a1086610b82190ce54a6603a84b1082d4a5e2598482a52b1a442b1529380ea1a94349841ea52318fc32382d3251f12ec071528d823e1382945c4ad0ac14a2684f90430a1e425a943c10303ed4a16081928380de0212940c10300de1174043527f8d5a49f69398e2a8d5719d4355527b8cea1a4435452798d5a1abc679527780de0414044447d81420f1423e5275895601d422683c3083149ce2568564a4e301bc2558455083149be037810708b6021a23ec4a908f949b62558455082d49ae3588395109a213c3ce52698d06150c34f526786be1b02932c4710c06498e2aa92618d621fa492fc85b1095497616c8274a4b71a742cb883b1007213c401428f851e49663588763105a214a92bc4710ab549562e58258a4a71a74928c6c9249f20e4926c85b10b1492e34085310d3d49260948196a48f19b433185d50b9e491616e8250a4871a0c34f44dd89ba137c01c52418d3e1934188523f86120d9419c425984360b5412c523d89ae1552225c527098a112a91dc5290a7e31a2225c4090895) (ReplayFast.packedGroup 6 0xcdc769550f8a02152aa86c5010aa1542e2d48256aa135144a278e9088f717cc23d5507a9063b4aa68c2c329a1541637e87ce841f0844107860b24bd535e35694d6aa070b0c19b8015002e064c23a826aaa0310d437254ffa82a3c02372c0670dc94ea69d48f0709463c3aa7ec70d019d2f561c9833717a953eea6d82bd1d9153e69d38e7f04124daaa7bd4f705920b2c75c54f79d860b1c77d54f5894a129c9e2d3c51e150c7e18f831924bd4dae9b5824aa9e739dc333865f0d5e09ac67787590bb2212495b870f1cde129406754f18be63b22958d2b105d920c642788310ca953be1b38b28a9db082419b827b04c5533635686af299a0d941b48ceca9d71ab43578c5b1a6a0dcc65f54e980be051aa73d3791dd55396033804100f5538e17b83b2a9c30cdc1bc54df8dfa1daaa6ec16f01de0aec9b74eaf9dae52cc75754db85860ae476c54d984fe3b82a6bc5cb0c6953562f98f0aa9a7019c021844100f953461658ed6a99f0e4c176536f80ce4f043fa87530492004c003936ea783019c380872727814ed69da824ca99b1ab43578ca506ce312a3cac8270f29532e35686af05a20e3aa54c11703b2025c19b831d031a52a4397d3bb0e5d4e0e00c80cf27061b8238ac71504c61d7e3fa875ea713027c9c454c985a618d2a59c2152965530e0ed809529851eae41b87aaa98f085415847bb8f321eeaa62c09b0d5e0a6413a54c386f206343cb87f50e654c7698e945ea7cf4f9c06754c1842a08e2a5fc849297b1c3c0675385866e033c9c2818ca9770eb419854b985a618faa5bcec5066e3b62a5ac09f290952ce357809f052e09daa58c2dd0c811d0e3a181f0a95f1a6419654ad80ce039c054807d29571bf438454a9822e057aa53c33704c5529626b8556a68b01cc9a254a3812e098a0ccc09d0d6e1ad435782cf05fa03fc0cc94a1a66a046c0e8549f86ce0e52a4ec6b70d661abc15a82b329370b3413c54858d5e5212a4cc85d0f13213c3c4475d904e1d72a4bc06f00a64cdaa4ac303263d524e17b8238a9231f443cc870aa91f01d425583c3082d523601e80411c6a39eca45c0ff054a0bf29fac09b01fe0a949fa5489a7023a02a43c83d0f3d521610d82d504f1520e3568562a9030b3c128547f8d3a51f6358883b109e21329a8c0cf26a201f2a3dc01f00a207440cd5479a8f2398c0bd8e0ea8f305cc0b88e12a8ef01c43b6532b89aa14f499546f38de61f6a9a2c2cf26894b36966856ea8eb19f434e47eb909e1faaa39c6150c8151c62b7946fa59a1a7a41ec83f107951b638a80ce9cd73a0c9ab8e6aa8a31abc5a786ad177e51441b98b3aa8d71f943ff8860a8a31abc5a786ad177e2e7c34386cb10ba213c3c494508fab213c3ea546982d20c4aa33c303062551961c886af28ce519493c54678d5a519c1b283731a79519e3568cb506ce317aa32c36918a11da6135875b0eb220dc424874f0ed2518e9ad836905d9518634386caa8bf0c0c188545d813a1abc13b945b80664cd2a2cc441008601faa2bc4590c8d515604e86af007a00fc7208e55023606d40cd545386120dcc19d545186060cea42cc85b10b24c82130c6670cbe512c12193af04c1513e73f85f31d11510602a9440a89b0624746544b8d5e0b7c9ba5449895e038aa23c4bb0ac951161de8018a887046c99a544180de1acc04281070c8d50fe0388162a87b12a4321543b9d3a0754737541b8606506aa1cce9503a6075473f93571cc950de2ec92b727d54ec617194068c3f4ec403587130ea2033c30f824ea857033c9c187588eaf211c3ab4e39a85638e471e53158d664c52a11cecf256e3b3236fc06b057e033c38686df0ece508a9ccc09f05ae1abc13a827b2731508e35786ad284550d610485bb049d50ce41b874ea86339947288e19285f05ac0af542d81e203ac70542618ba20982a15c28704fe3a9a3a1c7430dfb20dc37e542980e2059aa13ce25256e388aa02c06b280950962f98ebca8470e241c882eca84305bc0f8541f8d5a15a4760541d81f2033aa0dc31126060cea3c3c85b0f0d506608581fca82f03c407593a527a2382aa0ac0a108fd504e07a80f11c255046188940fa63a1a72a06c09b01795026a048706a8171d64a04d3bd05d1501e35986409c7309f471c408780a6021aa02c03f00f5500e75e85bb1e0150064248706a7ff4d4c17453fd9cfa3a242dd92b71d0d497e32a86b124be20ba9fdc6f70d954fe637b9320a7ef04049fac05b01714fce9f68ed2a7e321243ac53b5a76a1d3a9f7c06b27a54fb625b93cea7d73af471293d301e24aca9f4c1d30346033c05593e78e1a211c38253e580ba02f29f1c09b00a202e29f0c6b70d6a014402981cea7a312a49e853a9894a129c78046ef8f76033c37787168ddb1d2c3a986df0dda1be43dc93a8a7bf1c4406746e5819e1c3438886df0dca1be43da93a9a75201fa9eec0cf081a1c449edc8370f694f663a987f50f714f5e035806d1d754f560ff8278a6c73a849b18eeaa7a7082412553d1813611fa9e7c6ad0ad14f360198278a7970b5c13c53c98dd23a5a9e3c4a5094e3b7495b8edaa6af02749ab53c5a56e3c129e1c11727654f0603d800502bd4efe05482e70e0e4ef64248768a7674ecc06753bb906e1c8a9dcc07301094ede39193b5906e1c429d9c71327634a840af53af85b64dda3b7c6ed0edd)) (q (ReplayFast.packedGroup 6 0x1d643df820ea98b101c333865f0d5e531475f54d785ba535aa9fc393198154ce333865f0d5a0b4c31a93ed0ba9546ea8d8568aa63019ca98552180ce1ab4a99551b896e12ec783420f866e0b0c0ed8095041d542e169952ca90b12b425d8f14a6ef0284259847ea6c7027c03386ad0d5e16ec2b480e104f207fc9b54eff80ce3bfa757c2cb012a076c03380cf0e2220dc3da86ad1d9e3ac475793311d993abe35685bb155249cc76841638e2220dc3a78ed7013e5214761836329ee019c3578eaf059a080413c8249005200cc18e81631ced4c5618e936e9d5b3ab47808ecd093a54bc7814ead880e128c24f8ecf2a5e3c22755c2bd058e3aca4bdc6b305b2511432346e5880e3b3ca978eaa830b1ab4a2341838306061495b8f050dca25ec0b38ef71d5a074c9b14ead9e323ab416284a7012a019c1048eff8b764daa0b3c97b012a076c19b816692f7039c079952082cf02840b393152a923c420b3d2b71e323c1425382c500ce033c38888370f6a1d3c0b38073059e5514788897b2a164f924bdc0a12a7d059e78c82c51e0a019c333865f0d5e3b042ec82090b76093c4ba831d02ce39d2372c1831e32061495b8f05094e028404a8ed3290a3b0416485bb12f60c6477b81db0dc925ee769818501e24ddc1668ee08dcb25ec95b86e51e0925ee95b8f05085210bc77f847d1e2106160c18f190cce197c3578f0b030a039407780f101ce03cc7508ee11c923c449c0809b1dee16e476985f3066e25eca8d82cf01c612ac78285cf1e2e16b4677551b9e323b04a8d85af1e2d546e333865f0d5e174467754e79d823c64333865f0d5e3c14a62c5d9289b16ec67745b9859a53120c2c1831e323c2c25281851dee0c6476985f30b723ab69d78ec08b73060c78c809503021abca738ee10dbe51345a743198d5a1abc9cd418583063c64252809500ce076c16580cf0e1e212439687590f7e0614a5a951b1da506160c18f19094a02540ed80670596033c38788490eb23b040c28ed30be60cdc104826a830b3b040c18f19094a02540ed80670596033c2a9818506323b822d9c5f124bd11be347925e8633027c16580cf0e2220dc3a786af27fe09ec13b81ff042a4dac1248ead0b7216cc18c828924bd061604f870f10921b8438688470e0a025403386af059a531413a82791c9209ec0ff803d24f202a423781850031552eaa293811d3d5526254847eaa8b0284aa2554789525052aa2c4a9021a54eea9d8482aa7f0edc240553d85b60e3a77dc2431df54eae05080e108fd4dde05086af01ca03c407380f31da609e401480e309523b7ca628e46a4f300f4056476981de03c4a9e8e9c863f1acc31f4183aa56060a0c5c6fd0eb5060e0c5809500ce3c2c0c1831f056e0b4c16e82df05b23b847608ef71da603c410481db26ee3c149d584730ed249e29d5c067019e4dac38685a9108e49d437c8eff28b23c5a9bbc4a326d616c478b431f830612bc785818b012a1abc31d8ee1288a3c5c769831f2756074c0388ea10216238c071431f857203c435686350b52019c1408f0529ae3b0410493d326d61d3c23988370eb609aa140c0f1094654020c1cf0b0aa6062c04a80671e2203cc24e8183056e0b4c16e82df05b23b847608ef71da608240ed80cf0e1e1c4442488370eb21d3c9ff826b26b60a042fa831e83073c2c788849d0d5a1abc9bb81831da655140ed953eaa8b1ab478586af2a8654fa554c49d00ce0ef455455438d5a18d42d4849d01e6025403382c3019e1c3c3888849106e1cb43ac87b50e9e540c9f28f0529ae4f4c76053e580ce2aa6217840c83073c44079818b012a019c35b86b30d5e027ca42827504f23b0413d8029042a038c17c8ee1056a0aec9ff80b503062aa29bbcf0b1e224f949bb8ef6a5634ac49ad53e589723c1421780d701b61274079818b012a019c0ed95291da60b0c067870d0e1e211c42487cb0eb213242388485090e099c77f8e4904f64f92a94c0670d5e521413c8ec1042a0b1ca948eac9c7f03c40738e3eaa4f549c06755418d66191aa9ed3811db92386257863b288a1abca9e954111c2038aaa0cedd0d6e1acc3579540a88b1abc04f827900525112aa0c09b1c8a0ac413f891aaa7b3b7476783630d6e1acc357810b02023a741d995379c8a0ac45eac27f17a9511635b86b30d5e027c13a827901c60854a9b418b8312062ca9e80dd05be511477b553d8d5a1abca9e953f871e3bdaa9ec6af066e51147698029004a09e2a9dc02b01c554e616f838ea88b025435b86b30d5e0cdc769809f290a0b6413a953504f23b0478581ff042a0b1c7568041288a3c442579538a88b019c35680f3093a4dac06785a90e1e18d442484b90dc25114782553981c618eca9bc101056954d6357809f05b209e401b84b5090554ce31a95318b524daa755c0670d5e3b3c784809f290a0b640798eaaaa5f12bc333865f0d5a027ca4282d92a5b175431a552b814212d423f4eab84f210bc75e8215058e3aaca94c0cf0082549e38886fd00fd5496a5a8ed2aa47535c76d863b1e05548672493d11e21547e762863b1da1547673b8efb022e0cdc0c947178e2e033aa8dc337041f1ab435785f30aa6540c679826704d611e4362820eaa33508c2528ed6aa2b5344a8a4a5583ca2952a8bd4d71e09545676482c51df554469d395110326544e08b8e74aa23) (q (ReplayFast.packedGroup 6 0x59c0b18edf095e4f3c770534f812a019c0c194cd26a92036418880c99cf025403380cf0e2220dc3a7870f10921cb438688470ece1be40c18eb11d9201fc0028007032609241b282ec93e353dcaab935e93cf0cdc5a44167897e55040b1c1830d5a0b8c0b18073296a0b3c0b3849b19ce4d3ca9194f51df61294775810d01c627c430e89e6a9eb060caba93dda7da3aba9a7cce709360b3c20384a31dd6551431d93a89dd750547844ce78936127c250849d269e535ca7f416782c60b3c775816703b6557c9c0955d29e1059e0b182cf0d5a1abc1c781671dd6058c16794b500e60b8c0c193dd2a4655dc77a8efb021a551467380e2a7bb55543df95751dea12ac7784f078f7e3c542558f06a7ab3b442558ecc8f7f12bc25c8f0282cf058c16786ad0d5e0e3c7758163059e52d40c1809500ce059c9ee9515019e1c3c42487bf2a3a4f529eec2e300ce1ab431a863b2a3e16a477a95631e260b0c21a93dc82cf3bac0b194b5012a019ca889515019e059c77a84ad1ded059e38788490f7e3baca888163296a060c04a94f502ce12b425994852a0e3c22a88c4bb095e3c429eacec91dea3becaa295071de53bae0b182cf0d5a4f5477581db2abe4e042b494f09dd754449ea9379279e3baaa88d3d502c65444aa195771dee4fb47784ce799ce3bcaabbd4b503061ab42b495758d5e3c147698f19256e55d2aa1d4d7279e3c12a88d3d502c652d40c1809500ce5444a8a80cf0e1e21243df951d1d923beca8394151de5547638788490f7e058ca5a86ad0ad2059e0c180951e323b4c0b395071e1554460b182cf296a4f3c77b81830d5e3b4caa183372a223c2a4d5c487135554464b8847eaa0f0ef423d53d5a7aa3c6aa7ad4b52a0d53c60ed8ef6a7ab058c16780730c52095a74cc3ad03f90e2e35682d10d5e0e2c1d093811d314ed69da80ce8dcb0b049ad4163a9961b940b18ef50d5a49cc77b4ce7813e53c44f341638dca1ab40b1849b0ad2339a757c49b282a4ea2673cce729ea3c62673c63b1e21058e0b186e5279e060c333865f0d5a1abc06d80e1095a12dc25d84b3290a555475f8f090bb216ec6f88ce71bea17cc1b38eaf1a5e0bdc13a41639d82076c04a86e527aa5444a7b81830d5e547420392b702c655ccabac33729aa33a2ab9c0752a433c44769810d0e09058e0ed809500ce033c38788490f7e1d6439681830d5e3c540b1934f021a0cdc104950308ee25c40c88263014e067c13d80bf1c9954760c186670cbe1abc2ec8f051e3216ec4f18ce7066e55cc7695511aa160b4c03a863b2ade3afc76882c7041254829eac6e52a2253dc9ea8f0509563c429eac6670cbe101c2ec8ec103b6025403380cf0e2220dc3a780e101b6060c35686af1e3216ec6738df5066e0dcc76993d5049d54460ed86e5012a019c25a84af09723c2475f8f03077a0b1c0678711106e1ed4a88840d086a3c4aa88c5b11e2553b642487be8e0b027c16680e28dcb520c37293e50e0a3bda9f2c49d27891c1638286e52a2253dc78292b7012a076c03380cf0e1e21243df818329da55d49f2957703b602540c1870f10921cb419b8193022201d40b2951caaeb108403a83b7082d53b695b870f10921efc0c1809529da55d478c957788f63c2aabad2b727cb1c3c42487bf030602549f254ed8e1a211c37c94ec9dfb042477e5573859a55baa88c6ad2a160b4c31a8075256e16a4ab795111d82076c0c1809500ce1abc16380cf0e1e21243df9571088e3c3476a8477090e0cdc725897101fe038aab8c067019e1c3442386f900fe001c9b55511aa223b02ab7c6af013e09d4ab5c2f901c554a608481f6aa23005c0ed809500ce0b1c9b547058e0a3bdaa76c067001201fa9f2cf0b1da611dc2dc84871c911c16372806703061c1478dc4bf063d3bf61d681f48e0b076c24d80e101b6025435784b509723c0475d82c7019e1c34387884710921c1439687590f7e3bf423b80092a063b342dc82751c8609ec0564efd858e035c06d8095090a121c77e8e430b72017476694ed01791b9677b84070dca542ca7b849f030602540c0806703b6033c38788490e5a54a40848f1b0142120c015803501c60b340b295109e371c4441b87b50e1e21243df8407093e060c04a956b27ca3c6ca0185bb08ee11ec243956d9d6216e471d4f1b8e2220dc3da849f2ad64f9476185b11e3555ae1de8f0aaa53101ca858711106e1ed438788490e5a1c3442386f903b63c64a0a842f093e54a49f285bb1d8154a60c1809500ce002400a83bd00fa063c0f38e9c8dcb3bdc217849f080e12fc37294f7097a54a406f80db02ca55a601a8480aa5302540ed8067019e1c3c424872d01c2036c0c181812a525442372c1db093e025403386e5019e0b1c76046e5896a127c3878711109220dc39687b50dca4f94ab3cf170b623b02372c1db0306025400a83bd03260cdc3725559819e4edc0b0418383061ab4aac8568aac31ab4ab055658cce197c35682b72a59558e1db83bd2ab63c22ab0d2731de9557e35686af03a60e3c74d554b85a2552aaaec6ad24e64e0477a555b8142120a9a6d34d01c555660c184bb095a0c7aaabc2bf05923acaaaac4ad096e3c0aaa9c073059e038aa62cf091e2a17cca6255518d5a49cc76f554f8d5a49ccaa6ce470b723b42aa4ced70b723932a85c6670cbe1ab4a85420f8e5a) (ReplayFast.packedGroup 6 0x4b84958497b880e542c9e7897a9357027404d80a11c6a26ac744497b82c601ccaa992e102120be40cc8e8c817b25ec05e951092f7058c25d81910972126c06f80db0c76390c16980670d5e25ec743809705864d5c0ce80cf1cda044408d87111cae20dc0b5872302be2aa418e8eba817b12ec25a8f0b1d3e52d40b184bb0322126c06f80db0c76390c16986af017a067401982530b52059c775c2c31da502f604c8e9f296a10bc0b184bb0322126c06b80db0c76390c16980671cfe0b0c0c180cf090a121c3868e851c6a211c02e80bd0df20bdca46807e9d3f12ec25a8f0b02c612ec0c8849b01b60b4c3578e9f033a00cc13c8eeb05863c361638eb09dd718ec721956702cd3a7e0b184bb0322126c31d8e431cfa0b1c0b3847f8b623a3a18cc2d302c61adc35a86af063211d6741809d26fe0674013811b08fe12ec77b43198c76390c16981630d6e1ad435784750632391e7458769813a4dfc0ce8027023611fe77580e2863318ec721847502c61adc35a86af063211fca6b8e87013a4dfc0ce955302363baa23fc63b1c8611d4a8592b706321ab416986350b521da4161809702c6019ca99819127ca033c38688470f9611fc75e8f0d088e55c223fc63b1c86058ca2884710992111c78b43198c76390c23a87690586058c24f93cf03220c647468f0b013a11fa721c16301de039c0798e9f1c8e1ba4745447582c612ec0c884b9096a126c06f80db0ed20b0c23a8aa91c865442554c1630d5e3a1c0ce8033290111d63b480970586058c25d81910936019c067870f10921b8425c84b501b618ec23a8ef515523c2223ac09702c6514403386af1d0e3aec780819d041211d4088811b003200fc72b4ef582c612ec0c884b50936390e18c8f0a8ed318ec0b186b70d6a1abc3b494b51cfe02749bf819d0236390caa98eeb81fe04240e84e4389763b4a6b0c7b10df10e2e0b186af1d063b2404e838a8ed3358416981630d5a1da4a85863500ea101c2d4956f28463b447588ed501321274163844727da0644ab847699ac20b4c0b180db096a12ec25c876912f61bbc0c882c71551358607380f32a992aa624d83192a2125ee0b186af1d0e0e2c766476982c61abc73e838b1d611bbe0b186af1d123b3c1c5d3cd03390c660b1945108e2060a0c8c1dd1cea4d5c7464183813210bc03380cf26321c320b3c06701321bbc55441638306058c07280f101e6059c0c88e3f1dbe026c9e887690632090ca7a95151db50c6616f84af269906460b3816301de0e2a0b3c3190306058c07880e701e6059c0c8897b1c823bec9e895071de5279e75c8efb0cce197c2ec8ef10b7637c24bdc6af0306279c18cc16301e203cc18c95511dc10c660b180e701e6553ca92816301ce55b4079954f02ce55240c1831912f655cc782497b8cce197c20385bb0bb2278ca9043198306058c07880e701e6059c0c886670cbe12ac2ec8f050b760c6421a8f168633132c6b041918d5e3b7c77a8f152a9a0cdc6748f110be63c242598eea82cf059c257863b02c603c4357818301e60c644f38ed882cf058c07980e701e2060c3578edf1dea279caa641638306058c0c8849b019a25ec9af8243275e27c40b384a729fe390ca8c535fa89625ee0c8849b0d5a25ec9a7c5691ded25ee4bd83370d5e060c5a452b1a99a53aa4bdc19112f6059c72584a7094a4f749e24eaf872653aa725c6ad24e63c620b3c19102ce3c542528eaf256e3c224f8d3c71dc525ee0c8816311c2061476948e1893625ea18ccedf1d8a0b64a22419182c6060c9af819111c2090c9d789f10632390e03380770cce197c35686af16922eb45d4861704be17cca1b8ba68633058c0c888e1275e090c0b381830cce197c35683191c8653fc5d68ba90c2e2e9c9f985d89c871ab40c886af19cf03841c7431986323b42470d44b0321064e03392b08323339c0b393f7012a019c9af8163032252d4a7d80cf0e1e21243ac872d0d5a0b749a781931dea12bc31a94d70b523bc4a808ef883270b7403981630306025435686af066e25c40c9801304c609fcaa084af2a5618d407188e10b52040472594d70502390a9a7c2dd296a1ab476884af0c6a535c2d48ecd2a023b52752d4251d8506460c88ce782c6501a3dfc1ff04ee09ec9ff419182ce4fdc0b1809500ce339c3df94db019e1c3442386f9269e06447788eb9041254c493a8eef28b23be20c8c09500ce033c38788490eb21cb49af81830d5a1abc19b8ced12e2064c0c88013033e098c13d827f04fa3a9403380cf0e2220dc3a7870d108e1d9ca31534f82ce4fdc04a806702c61efca6d80cf0e1a211c3b3935f03063bd4a6682ec8f7f059c9fb8ce70f7e058c9a7897b1d914d3e9a7816727ee339c3df935f02c6025403382bd019e1c34423876712f60bb4a67839128323a529fbc1db2ac253c2673cce72a3a058ca6d935f0306025403386af019e1c3c424872d0eb2547c75c833712e2064c0c88013033e098c13d827f04fa3a9671d93f71d49547e38888370e9e1c34423876700ce4f4c2d882ed299a3be2a8ec16703061abc4f38ef499cf101c9af934f095e54bcab28ec903b6339c21a8ed4a69f4d7c0b386af1d7e3b4477a82c7013e0b6413a81db04f64d3aa8ac4ab29fe3b14a83c5f3175153fe16b9444a9eb4ebc7598ee30cce197c20385bb0bb22e9a9afc163280e)))) (q (q (ReplayFast.packedGroup 6 0x3c2a20bc07300ce1c3442386f9082d1c960b38199296a187c357809d033a046c01a8033017a38fc9ab94d10306019c35680990e4a033c24d84a526b11c960b19451296a1bbc03980670e1a211c37c87250be63b34728803f02d6105e03e842104a2038420b47258e1a211c37c80671cbe00fc55441998306059c05e81630d5a53dc3df9357033207740c893311cd9066605e8167030653dc3df86af013a067408d8e3f26ae3bd40b394f7017a060c3df809d26ae38fc357819d0066044408d81990e4a1d4c252849d1c963c523a9d45d01321abc04e819d0236044471f935700ce033c38888370e461d4c4bd4aa982d601ea3a9c0990ea525ee0338e671ca625ec75947258e4a4f3c78c47bf82c63a4430f8e811d123a1c73e8099094a1efc9f681908f7f03c404f816300ce1abc067870d0e22211c41b87670e9e2aa4730831d0f7e0922554c0f1013e1abc554803304ee09ec1744aa980ea05920c1c167030652d4a418aa89c9f0e4c0f84aa982c63a94a2846ef955239da23acedd1d8a17cc771418382ce02f40b194f703061bbc0c88e5b08ea3a8a377c0bd02ce53dc0c186af013a067408d811100664d5c71f86ad033215a40b394f7017a060c04e93571c7e1abc0ce80330222046c0cc941f02ce02f4a7b81831c9e38fc20393a90dde3b84a2e875384f61d4a727c0991e151d4e03393fe8ddf060c04e93571c7e1abc0ce80330222046c0cc84072752019c7278ed31e32025c104940326d5066635780e104f23a7a0c1c4072752058c35686b31d22187c7448e7d03064eb40c841838132058c74080f126c63a320b3c0bd02c61abc0b38183033201ccaa082dd29ae3a1c04e937f033a038c08d8efe8333059c72d81670d5a15a476080bd02ce060c0cc809d26ae4dfc71f86af033a009c08d8f0705b200d475586ef1cae1d4c20f4e579cda3aec72b475380ce16a49e987531cea39743fa831d02d64f02783c6b301c6191c77fc6b70d6a3bfa377ce511d7639920c1c167017a1adc35a86af0dde02749bf819d004e046c0c1954105ba038c77fc10b020207420c1c1670dde4d5c72d80bd1c7e1abc04e819d02363aac0c182d91c9e3bd675e8e6f1cb23aee18e816b26dd396e0b186ad0ad2064271fc0ef01e24f2471f4e4f877a128c04c8eab00ce033c386870f0e22211c42488370df21b843a78e43283e1abc04e819d023604449ab80670412006401f8e4f063a4d6a721c6af013a067408d93571ca2399477a8eb08ddf059c0ccc6ad0ad206620c1c4070cce197c356952c82cf02f40b180670d5e036c06f80e1093612bc25d84b91c86064477f9357033a00cc08d82790502059c7808e6d1cae02640b580cf0e1a211c37c940504a23aea0b3c0bd0d5e038406d8eff033a00cc13c828102364d5c0b184bb032212bc06f818304a616a40b34281a9b653ec762416782ce3c4c7688f091dbe025c14041838d5e038406d80bd1dfe06740198279023604449ab8163097606442578e430936019c75586ef012e033c38688470df2396c0c18ebd1cde3bd472c4e5b9c863afc7388e5b1deb05aca024183893602f47558163097606442578e431dfe1adc77a81832562121c1d986e91c913bfe0b184bd89763a321c5c39103f902f60b194510d5e02f425e8e831df602740ce8035071617cc3b4cef3090612cc77b438b897a0e2c1668ec88e4b1abc04e819d023604449ab816328a2019c04c84a50be63ac47288e6502d60c740af8725104e1c4c06780ef01ce3a543748e3c897b12f43568569097a058c3b480a1090600d499a8e8c8ed302f425e816328a206643b482cd1d4b3b4ca6a8f188ed31adc35a86af0ed1187e0b19508897b058ca2880e1097a187ca5a8ea51e0e4f542f98f1b1e0212ac7844ea581c2037c05e94b51d4a1abc06d819d0066094c333865f080e173a752c16328a23a2c7489545289d187e0b184bd1d46064407080db017a514435794f70c3e3c1c7529357033a00cc088811b04f24f542f98eff1e374adcaa28f029dff3a7c72184ab1e013a9674584ab1d0d3a8e07080db02c6514435784ad290a12cc7458f09033a17cc01982791da1187e25e80e10c3e5514788461f82c6064405e94f701c2036ca2886af1d464d5c0ce80330222046c13c8e9f01de039c769861f0be63a743748e449d47126c07080db02c651443578e911cfa3a24a2780990b7209e471a81ff01ce3bfa74fc49b02c6514403386ef012e033c38888370e463a7c2f98ebd1cde25ec72c4e9f80ce39dc72f897b1d851bbe24d80e101b6019c03b86ef1d62399404c831d019e4edca184167885e03cc24d80e101b6019c0b386ef1cde396404b803f02d64d4225ec0bd1e3511d635780e101b606740198279023604449ab816328a212f425984751c8f077473b8e6f155317cc7324475a9a203cc24d816328a2019c23a8319012e033c38888370e463a9403385bb1cee397c4bdc31d285d11d6203865f0cce1764079849b01c2036c03386ad02ce3c3c75e86ef1cde3964104809708e912f620386af01b6067401a84bf090212f230fcea30dd2393223ac31d02d6187c65843199dae16ec758419982c63a3205ec1630d6e1ad435782d308ea18ec16981630d6e1ad435780bd1c8e02f418c8163135625ec554816300e6535caa992e11d0e042417c8198955302f418c950b00ea) (q (ReplayFast.packedGroup 6 0x127406780f901ee3a5a392c0fb00de1adc35a93e30eda072a0c4c6b70d6a1ab40e6944703111c8e35694470c3d1c7602a92b88ddf01aca5444839da60cdc3578f191d4239242f981a315b5062676983370d5e39247508f110346121c56c41638d5e31443928c4a8187030c05e84831c21030e06180bd0906387a061c1630d5e030c04f82cd04f200a435981890c7e16e608684ab01c5120e061809f0d5e0b34121827888ff135c93241898d5e030c04f82cd04f200a4a5985b904ea09ec0b1809503b6062408281f483134ea49eb80bd1c4a062430f8417821a0c6625680e28487041412141638d5e030c04f82cd04f202f418c80d702c6090c708416381860c6425c80d70d5e027c1668279017a058c1218e1e86331abc04f82cd04f200a4ab74163812a058c31d80c3013e0b34357827504f609e42dc94b304b64f5ca858ead01ae090c05e81891c49090e01481f5804202120c4c0bd1c2e389c70a8e0b058e011c24380ed02cf4f9c05640c38cce197c35780c302c654240ed94f11de63ae47648efb27da17cc2ec8ef113ce16ec0c48cee82c7059c74181630321059ea788163a7da11fa061d3a7017a1ab4a1484832a120c64061807502c6387c77281f5269e12dc0b341f5820a0eb40c1c24303e9058e356816326623c2a0b1c40702c6060c20381630d5a15a43914183896e1c8a0b1c3370d5a1abc62885f32a363c62061c3190906542432f80bd0cce1abc2ec80c31c3e3bcc75c8ef11df601bc08285bb0be6105c4f340c38cbe120c33385d906325424a1486af066e030c75e8e6f1e1e500c18e8c4e81870c6424195092852030c9d38163279e12b419b86af03061bbc38e8c4a8ddf197c33385d90d5e1bbc76185f328ca3adc1d68cc08ddf1abc18e8e6d1cee1bbca264183866e1abc0c18ce9189617cc3a58ec283070cdc9d493d70e3a1d2c7618ebf03063a4a3a5d3d704120c747368e631ce239dc37785bb01ee53ca38ec6af0e950c66241950928521ab47648ecf1d62399418e831926623b4a18cced70cce197c35686af1d9a176418c8c4f193e32c46568619866a154c36285f10bd6497a241d429017a0b4c31d848328a23a0c7448e111cfa3984745806f020a0c7438e84b901c618644d5471d88fe3a32241d42909061c7403a84b927da0b4c30f810501c63bdc3578337127225c44bf89651cea11c418e8ebc8e3b030c9d3847f1dee11fca8583370e3a1da43a98f0a8ed31abc9588c4b19be0eb452881591cd11d4e3578e751d820c743a5cc510e4b11c4624471da7ae1c72391cec1063a39d238ec49b1cea3b047509511022e0c7407b80cf0e1e1c4442488370e5a1c8c0c681e702bd187e05e8e2a89070b4c05e8e191d923b3c7588e6500de041418e84830972038c4ac89530c3311c44a2448388fe3b4a20bccef030e2c1c121d3e10109059e0b3840709563c2c24d80c31dee3b0478c8ea11e2255d4035818381ee52fc10741679e163bdc0b1cf19066e17cca7340c9817a384c07b8e26811f015c04740c381860b0c1608eb881873c3476440bd8d5a1abc05e953d017a1ab435784170142030c0ce803519ce120a061c0bd02c61ab435780c3273639fa061c16702c639f420b92b71d0e11ac0c180cb0186032405e945100ce199c32f8619048617649fe936916424f4c9c686ed27a210bc7454417817a1abc20b809d033a00cc9e586af082e02740ce801f00664d5c0b380bd02c6514430c824308ea187c374938d04c208e471c46df904e1c7230fc18302c65144a1c85f328751866a2580bc882f02f435686af273602f435686af082d11fe25d950a830702f423f8619275e060a30cc0bd01de03cc30c954b1c7d060e23f80a10d5e060c0ce80350906038430f418388fe059c95b80bd02c6019c333865f1cfa3a1c74082bb0306090c2ec84a70b7653e4482939888ff02f435686af2a7a02f423f8619299638fa30cc0f101de02f40b194891cf111fe05e86ad0d5e11fc15b838e88ff02f4357847f013a067401993cb0dbe059c05e816328a2019c03b86ad0d5e1c941218475094e129430c861d28462d4c12f93ea8e4b1b7c24d86af08fe02740ce802726fe02f4a21816705be3c1a36fc0bd0c3e0b5c36f809701323b3a36fc16328a2059c05e847f0c3e0b5c16f84750486019c067870d108e1be472185f30dbe3af230fc6af26ea02f223fc16702c63a0473e847f09364f3c746447f82c63a2404c80bd0d5a1abc9cc8417aa72187a0b3d4cb017b058c35781671d0602740ce80350ed2058c0b38e830d5e02740ce80270066514405e8eb9296a3b242f992451df5066624d84a329ae3bc205ec09902c6059c7358e830d5e02740ce811b1caa05ac9bf819f017a38fca2a94050df62124383819903aa3bdc74d95610dd2390424380aa833302f40b38ed902c639ac74186af013a067408d8e5502d638fca0286f9108e1c3415d809900ce1ab4067849b269d059e05e81672a56028435781992ad206720ccc1630d5a06642b48e8c83331acca1e4183a56e058c03384b52a6a556c01a83c5266a3a147408e871cfa39fc021842901e201fc37c88470e9611fc9e9416782c651440b38199296a187c9ab8e4702ce0664a5a861f0d5e02740ce811b006a00cc05e8e3f26ae53440c180670d5a1c947808e6f1cb23b3c01f816b012e105c067849b0ad2) (ReplayFast.packedGroup 6 0x9f40b28e351d0a3984075848903ba059a0ccce831cf23a041c986b7076602f470894411d0252d473f86b70d6639ec156827d162506160c18e89018652d4a8481891d0e0ef425182dd1d0639fc16180bd1c224e9c31d8e8b1d1e10b40c281991cf1061603686ad03ae03dc0678711106e1ed420685a9097a18d20c1c183018606141218ed9017a387c08194b51d923bcc03986b70d661c940428ea9055a014c02893e100ae09f472a8e4105023bba121c0bd0332387a0c1c185018601cc23982430206060a121c18508e6040c061824300e61adc1d7808d010a008438680730cb2199c32f832d04aa1a9422b85ce82cb01cc0b2470d88e6030c039818502060214010924488e7090c239461984260c7a239c0bd24fe550218fc2dd271d0a060d284891585090e0c280c304860664356861f24e60c7a121c185018602f412181991c49090e06181850502090c0ccc07303320084a404243866e062431d8243017a388c23983bd031202f4711863b1c4e38b4216806d0586042416794b5274e1ab430c82fd291609ec70a8203294e1d6c41b87b5081a16a431a84bb1c55186605e83ad1c3911ce05e863b1c4e04243578e0b090e259471584bb2aa50a0631d80c3030a52d405e8e191da20a04029805500a24f849a180571ca23a9c71e8ecb090e069476a859315e50a0605e94b51c32066608493b8830b030ca5a93a7030a11cc77994071db23a6c07a81d3017a387ca5a82810d5a0b740c481991de201b41de80cf0e2220dc3da9541095e18d42d48ef9081a109c9378eee88e711cca418f0a847b084c11e448381ae15a2239c0c3030a1adc1d984830c32520c08386b7076652d423987be8c330614aa04483a96a02f43578e191c36294470941858d5a158c0c242438946127478141859dee030c03980bd030a38941219480830b030c0c2861f296a1adc35a8619039a120a30cc10508e701cc46a4335a85609aa0c2c0c3296a18ec775861903120cd423981848c330b3c24d84a32a2d11ce78880f71d410cd60368f04831312e4a6b41858c7653c4a5a93a71e22033c38888370f6a1c3c42487590e5a0b3ca5a80731da63c5ca8182570b52172c782842d0819030e0c480c308e60614a8480bd066a3842239c1891d19030e0c48e8901863a0c7558e810d6e0ecc73c8e831cfa514430c84731d5d186604c80f503ae01ac30c46c5813e497230cc0cf0e1a211c3b394ce83130624a418ef685c30b6431a41f580de015404441898312030c35986ad275a07d20b1c6ad05c2058a23ac55324bd0cd6081806f013e1abc39286c50109083e07e81fc83eb3c2c061820f0c320cd404f86b70d661abc23a80dd01aa187c39282b503ea09da362c02100a2527413b4619841e1c5419ac76d0c3d0b861b38c82841f030c0c48eab03b60254356820f1d7a3b7474e839301ea0b84785856909361c8a170ce9d017a389403786b707661acc1708917013603ec19a8f0a841f030c0c4820f0d8a186435685690d66098a391c06b013e1abc070827504f64d5230cc0c3031218643b4861e8c331adc1d986b5039a3a8435686af07263c6472481a315c62b54575861915cd1b1675581db012a02f43568e1b1d6627c47718ee10d8a014407d856900d602f470d806f095a12dc76f8edb0e960ef42dd8711106e1ed4044842108191b16356931308eb027c35b86b30d5e4e2c13a420f8d6e030c1d981890d660b8423a89ab0ea601bc107809b01f60cd60718263895a190a107c0c303121adc1d984750d6a1acc35782b1039a0cd44f389ab0d5a49cc06181890d6e0ecc23a86b5039a0cd419b86b305621c8c4d586ad0ad2082403583371d56076c04a849b096e083c424870f0e965314781420f866e02543ac820f04c609fc72643358d6e1acc15886ad0d5e3b5c74a8e3d0726068c5718ac115aa2bac57385530c0a0cd436285b28ea702f43578e2f1c32384c2f983372a7d11d675586ad0d5e11d47598ec5296e27c4771897919e633a46608369041e3b84424874d27da50d476d41898d661adc0618189013e0b64357827504f2085415a875301fa00a40108eab03b6025447080e3095e12e49eb8aa926e61abc16c809f04ea09ec9d293fe955302f49b98e1a8ea7030c0c486b30d6e027c16c86af04ea09e410a82b50052008413d8eab03b6025405e88e1155212ec07180fb0ea6386a554ceab03b6025477093730ea702f470b8e13282601ac1c993548e2b030c769871515b21d4a4f3ce9317aa38ea0c4c1890d5a511c78549179d9e3b7435b86b30d5e54da0c4c0c30d5a06244f3927315522b6438a876d0d5a49cc30f4715866e030c75581db012a1adc35986af0562392413f80eb17b6245c5ef84731d82033c104871495b31ab49398ee0955302f470c810b03ee4f849424a51866e0e4c6608cbf08e232ea4f3c189095e1ab42b489aa8e271c4c06749ab8d6e030c1d9861f0ed21efe35b86b30d5e0ac47698ee11d422f5472447238d5e32fc5ed839304fe38da0c4c1890d5a511c760418981861c8c0c481850f7d25ee24e941c8f7f1d4c3b6c05125091da6028806f26e51d4e35b86b305623b4c19b8e491e221abc24394d917b11c9602a92848313030c3918eab0d5a0624a2380fb00d6076c04a8ed3066e08243a9870f10921cb43ac826304f64f8c392819f2a2606323a9cf110e97))) (q (ReplayFast.packedGroup 6 0x8641204e3b8dfa01fa71cc4b90786106271bc055250538d616f86d49c5f0ee42064e2d89560a02715c3a3064d38a602893969c4f0b7c157c4b901c50aae15786bd0555389636985669c471b4c16f838c9c434a742cc4e1f81fa503270ec7e50ca9386e08093969c330ccc1c883869c2f0404a064e158d621e8c1cb4e138382070c36043c987920f1c3394e1180b60aa4a064e0f857209f4101940b04c9383602992829c1721343fe856c99e703ac023828710b533be08584ce99bf1244660c7c91099314626a83db09d1313e41092e328bd3126a0480a897ab05bc5284adb8842153a05dc059037a02ea56cd3d908192b560cf81f890b7024c9df41678126059a42bc06b26d5215603593b490a703a49f441938576064a376c06d0dd921460ea93a284a30b0c128419d80d60672427c2bd299d11ee04c847a9093024ca5648478cea4a4a41fc55d03ed20de35792c08b7301d42dc483583aa5372416c09324f120ae02f82389053111495348238d5e4aea03fc06700fd01ee033807a8103019c040407d80ce01f2041c0670105063604a818c849301ac12440ad812602b2058c093016109a604b826884cb025c132418f812a063a207c06d081d1036036840c8153024c0544479813211e2205c06d0815104e0368412882301b4208424f80d6093a125c06b04950936035824c82c301a40b0415f80d2057a23bc09908ed02ae04980aa815f024c057426b812e09aa133c09704cd1fa641f87e88fc720fc3f14783907e1e0a402c83f1009207e42788348e6f213c39b46e3906e1b8a409c83710251d1e41b87468e3720dc38d47ff908e53f236ec8470db91e9642388228f471e943d147918f4a1e423bec7a50ef91d963d287648e7b1e9439e47fd8ffe1ff23f8c7ff0fe11f963ff87e48fb71ffc3ed47c98ffe1f2239dc7ff0e752066416881e901f20b440747c7905a1f1a3dec82d0f79201e41688068dd7216c375479990b62062306c7990c19209e3cc882a902f1e6440b47d18f321f423d7c7990f5d1fd63fa8828902b1fd440a47498fea1d223a2c8270e891b8642486e08f5321243d446b190ae1ac2426c8550d6120d642686b0905f214c358482190a21ac232ac8350ca91bae41786548c1b208430640198dd60062373c6e700311b8e37180188dc31b8400c46dd8dba0062561c33703b60b0c1bc4aa985ae0e0413c46e580d61b92528c11700d24e52374c1d30dd127c6039948093cf1a4c99647858d5a1e124d5c09f25b925ee04f92d292f3027c96a4917813e4afa46ac07524d9030604d80c08b4319dc2d047c380e64952240c0a109010956039825484a701cc129425780e6095a13cc09f04f109c604f827084e7027c1394275813e09d213bc09f04ed1b6e35686da8daf1ab436b434d8d5e0d3236ac6ad0da91b6635686d88a0f19e4283441980ea1062046c06f011902e604d80b8817f026c05f459f8cee167a2d3c6770b4d168e33b85a28b4b19dc2d2450d8cf21432284c6790a11141633c85048a1719e4285408980de0222353c6750d4d1aa633a86a886a71abc1a9434f8d5e0d3a1a5c6af06951efe04e9248832f02740cb419b813a066a20dc0750835107603a841c830b11ac0c240c9813e03220c8c1db032102f605e94268f6b1a4c978479787964a623c9c05524ed1db602b928084b301cc12c4763817a38ba3aec0bd1c511d6e05e8e268eb302f47124753817a388a3a7c0bd1c411d2e05e8e1a8e6302f470c472d817a385a395c0bd1c291c8e05e8e128e2b02f47074711817a382a387c0bd1c211c3605e8e1e8e0f02f471646e9812a04540d0818c8d4b20b43b144bd81e250120e4c35b0559071e0e486bf038d11ce23981a303423eea239cfed034a4182128c09703b60cdc128818c883f4ef43ac42eb87260baa05dc09b01fa02ea140c075083d0946135875d0e61090e3fa879683130b1c03581db29c206249ad419d858e076c19b935b06fa06263a788370f250616a658084819f1e643e140c3908e1caa042c1891dce02140c48ee4810b030c0c4818128a20214a5a86af013a0674013803304a20b740c24085818606049ab818928a2021435b83af019d066604980eb050e011c0544189810a030c04e80bd0d5e06240ce8027003e4cdc7128e1f01324dfc0d7819f0dd24d5c05e86ad1c36383ca168e0b1c1a0af403481dd008a0664054870710921c3c4bd927d1c4d066605e827b04fe517470c41898d6e02141d98326810b030c042807328b652020b1c03508050326357949a810b1abc061809d0192067400f8027021202f40b180851c3d058e357809d033a007c0138109030251449ab8163010a060e05e8e1c82c704241d68085256202f470b8e251c1e0c740c140c98186032405e81631c3d033e06792b0830b3b1c2f98eec8193030c0648163a572014c04e86b70d6a1abca3d40cf88e239a40b180ce830711c40674163863a3ada067c16318ad03260c0945126ae027405e86af1c2e38947098e0f058e075c18e80c91c5e17cc70c82cd28b609e2064c09900d602f435782d30c76389c064849d019e1c4441b874f0306093c0ff820904f238620c1c2d3017a1ab42d48635097238b42d88e228187030ca5a81831d1254240c48e8700da128c0c281991d023a0c05e8e11020652d473f82c3274e01cc39280851cf6007c01d805100ae) (q (ReplayFast.packedGroup 6 0x73c35d82b111fa0c044d1888112d250c609d8313284650ba4d1c9a328ce23c409d887293471df4a1894370276268ca1a8924a86f1df44458875286b182c358543190e61dec3ed87730efe027c04e9037137250be29b904789aa13aa81dc93910f60c0c47b83130ef61df43ed903b129214dc27584d512a540ee05080850cea157436085ff0d6123de04d809d025a04ec0e7855d129122f645e88b3026a21ca45ec02d003a051c880809f013a23dc45d88bd10d60c2418987730efe231c81bc309285d23de016801d028e0364017938f2202237c47b9047110123de47188df005a00740a391010136027c04e903702b223da81bd03720660e8c81d48c1918204d409e888e918321ac09d88c0a85f1a3c0ac9037064540ce8198fa5034640d281bd037066e40ca419c68f1065411e184809d11360c4c0c387732066411c3c3831d0675225629b88948a4b134c29284eaa85715ec12f84710bf5509e27594258626508e3be87dc9d5f026c016801d013a3abc0e3541f803a00bc11c5101805a50fa824c61105613f5604d809f013a3f5488081a72091507640c85f89dc7128c771540b803a00bc11f4f1b9e3617e2a04c68328114bbe977885ea80b5014191540986461a7ca02c6f51089500e3028958a7fb0c0c9804fe1834e06847f053f78fd2217a92ed25d10414fce96084e8a7db1afc1da53eb859e4f4a9f4cb8f16f60f745b553e58eea207c1468316a673181430b9338a7c7181412f884b0f0e0ce2110c221044619ca9f0d23d0a524f763f593d98ff215ba9eac097057251b29e9c21304a54f4670b835f272d4f3e08483ad05f94f3608b9372a79703fc14c940ca7930d1c0cd53c78212038a9e2c4b9083909c61668297042a09c29e0c2d1074a0e1a9dfd015008a423a42cc85910714ef62bd8598a7734e14071809d255d4ede24384851f6d4ed6a3e9242a75f3efc0b98fa4a1eb042c07e8fbca18f43cc87a85af218d4eb62f98e0ea75300f424380aaa74f111421d90e8a74b017c0a553a383b2045c0c6539baa0a13229ccd4ab01514e563fe884c9c970134725538b8be6188a9c2c09f05ae038a9bac12726654dce03495588e5f044c0d281d9031a1cbc0b0418b8316528a9b8c2092945107e15c82e7083e528a9b7c2b9040609f4132536b894e16b4206536981c2035c129802101114d8e090943ea62712c4989535f868e0b5c1c3535b868e25e29acc2a726a303fca06479fa5c61e7a9a7c3732486493c365534d90ba15fc41853438af2165a99bc4d30a3e13aa0a7c4d3029d4cc62b793198ffa21820a7c51f28c213ac3eb885e8293053c00f8148a6270f2c20c52dd862a19442cc52d58c1e191a969c60f0d81101633a835f0c221b021fec3fd00461012965d2f10cc21682961c3010efa0c42960c7db10994afe3008f00a5771f5440185950c9e13a2959c36706794ac61138310a54f0c041b48322a53320bc40c85faa52719b42d0859f00c60f1c1ff528f8f321d82940c653062549fe04a80971e211f163cc87c4a4fb0fd49655279812a026477f84d524db1fb492ec7d709d5495633e869ea4931ea43e652458b0a160c01c50e385e255aa854c3570d81418631780e2a05b521c1cb5021907a490a7f6c5231e193c6e40c882e9e33212c1818787067d3c5ea3e869a9e2b1f1c3f74f1385ee190a788c303067d3c3e16c821504e53c0604c80971e013c36a3e869e9e17077c1d94f09812a024c0f581aa9e0f5294782c7ed1e0720f434f4f018af617ea77fc4d50ab53bee16b8347071d3be603587b927b62c449ef800f04953bde04c84a50ffd3bd604d80fd01c53bce00f82389de30f0c22792a4901b20342df4eef80ba4e5a776c05f047d3bae77681d91dd53bb688f81dd03b642a2775c1db21c53b8e1de84351ac310346b0807e8633042c18c4ee1808603c4220807e9dbf0af41c9946d04860de20b3c0eb091201240b34edd808610a42068d6100f93b6e81685bb20413b662d686209daf0174a064ed588be02322e3c6390d8117062e085c70ce53b4636185669d9b387428b4ecb8b1619ca764c10903f93b1e35e863e9d8b15743604ec38ed2071a760c3cf079a19ca75fc09705864e1219ac09705860cdc19a4ebd8e920062040c4350b62020475dd36d04953ae60e193969d670f241ff43ab87561b02758c4ab08313abe0a5855d03993ab631686d49d57115c0444ea98066051a753c3a70d813a9601e843b091e01f4751d4ab01553a8602c940c9d3f007c9414e418582082404b806b28da1d7c7204e9d85a60bf274dc109074a07f274bc63d0d813a5616293de9d2703842674e8f80364e5a746c059272d3a0607f805b1d013a2e19b81db03191d069c8874103e13a161af861105653a0e16884169d030a94a064e7b8772102a73cc7c7092139de25b82809ceb0aec2d786209ce30b7c9474e6f896e1072736c71b0e111c6638c81409cd70f0c734c4b72549399e930923c9ccb040c0fe4e6386060ce2730c48f0155397e25592a4849f4dc41274e5d82c24a843734e5b8956133a72cc3c32549395e01b84009cab00242054e538cea1b02728c6bd0c8d393615d85af0bcf4acc125440f84961d343aa87a90f76205c1f5840f0a46179a725c4e70281392696182389c6b38d41c34e478dbe1b9a721c3c3050139061358333070d38fe02d93969c7b) (ReplayFast.packedGroup 6 0x24fc28e948d097e01d4037802b0036236ca758877060253e4442854708c6224444683d509a61a3c27487d30806183c32394930b4215dc37554f991b6221ca4654eb91b61a9c34994eb113e536403994f923255406307859ea9ff0d6c17b83b4910f131444354e180e201bca7054b3885e10ec8f148db927e52cc2a388da91df184c95548db91b623cc97488eea9f316c490554b3a91a01c403788e9295a10bc21694b31e9152b6a7c806f00ea01c4a568f40a9f301d40388447296643caa7bc6130d8124fea4684bf00ea01c403794f929ee119c9788885127e53ac4cd815921f953dea7c948d29ee01d40378f9d085e48aa123d4e50df2091c3ff4edd87723b72a7cd48d097e01d4037846729f153f6a1b8310a9f7537c1744f63a17e3d8c0b79124a9ef53ac978548da9ee53aca4692f0a9f353e42958541133553e64428527112153ae06f94eaa9ef523403894f3296643f2a7ac7a907cd53ce479852b10dd3d1e03a807100de3e747a3850f1f2553ae34885669e7f3df40b88f3ea9c340e4a708f3100e201bca73c1691e7d5386038903900de3d3281cd4e102de05d481c54e1a0b605ac8554f439e8605a479a54dd82de44e2a6dc1fd06ba07da79cc07100de3d1c7ab81691e7148e67bf90dd02d64232918d239245e16bc91852398b6216ec91c54d980ea47caa6bc39529ab1e8c43154d18eea0c4a81fc16f02ea40faa67c6c10aba0ffaa46d48d11e553361c094cb86aa0ecaa62d45f10f952fe2b086d8a96f04eca43942328cd524e00d802929260c9aa59c86f295b23cc0ac88daa953184c2d354a780ea01cc31385d6a93b01d4039949b8b021752a4ac68b1c3a4c5aa46c07500e201bc46d886f02b24ba4477854711d2523487690fb086a3d0aa46c8db10de4ba447785472913037c06984cea06704d481952e989a6521c97492daa90f04ec99b5485a5fa1a441d086a6a9070aec42b46ed8dda092a3cdc79b072d5206093811d039551ee1ab834ca8cb0804a31c2c9049551762ae85049c7738ec3e7544780a2511a9b0c05726c15166011802b006200dc26e8508a8ab12e420c544f81ae07f2a26d32f271d512e1e98672824b0494a1f544781f60222a22c20904961d544138620a85720bc40c85f6a84f20643f7540386aa0d329e6c83b1006165239ac5570e6a06aa96ec69125e146b635783550d81444631391018d2a1b52868c60b092138b62328e2d08d14336029808aa14b0f8485284ed0c9e194c2cc9437062542963ec87dd100e1df496e504b8af6165281bc64b0c9a509a750c6bd0d76073475081ca9fff16042cf4fd98bba15e4303859509221f244044ebb8c16029c4ebc82f0f8e12624e7c3f107f200e20b1c01f02c5270e1b48396937301740604987a30246342f9919692db412405249399042249e971831092373aec03f40a5814a249c4c1893912363f64a3e896c92ff189c31f4927814a22f435380db01b21a4c348929512ee261c4bf86350c2e483248ac7df0a292256346857f24bd1e1634a878490f70a1c7ff40a5814a243c45e887b122a270c49389b9124a22544eb84d5139d275e04d809d12b221340ef87db038e04b427549c386ba036c04d809f013a15740e689270ac2404c88d91b1066e09fc8ee83a52381245643d88c710f622f406d809d139e158448a49698c0650aa456c57924bd21ee45e887b115a254e34886a6915b22f488080db01b20e3c2b388ac929b1a4c35348ad813e027488d91dd06e60cdc456815921a125260ac90dc922b061c88d48bb805e4e3a43dc953122a500c04d809d12d222ec1ae89490aba07344a681df10f6268e2958959a72a15ba4a4c94909aa2514932895892d3061c48a9403129a23de93094a4919f1df44b4488f8caa21d63ed84e8814b21d44d180a511ee233c4474969845e517a494c4712479233e494886b24d220ec40f8605119d24a604d809d06ba15740e7812d27fa15741ae85ff264d223e47b888f0a6a24a2447c88f0c0a270a494d2431076249440f48f791760d7447b40a590ea0294a01884b25ea254c0c394a51299029688088bd014a21d21b8c5610db5029634180a10136024404f809d124a213440f87fd107649a434f852913ae0c2412f93e3222243347ff91ad06e20dbc05281a3279a12742b849258c1625a243ad101122a21d449248b5a0b6412c0d18fb290eb245445e9101125221d42ae88b5030e511243ac929013a21d481b88b5030e42940ac8926a88b22d443a80d1013a07dc0f39102a06f026c04e835d039e04b4a4a9268924b21d4184802d003a027c04e8925029604ec18987730efe40dc493544382765102497c92f123d5106189943d8efa211434f492f8c0624baa1dc09b003a027c017823f056550e604d809f05620aac309940aa86f201c3bc504986b6026c04f82f7209150d61808135062541661808312a07704b40e7496da48614a44b64fd98c0a25fa47bd40310f623dc9fe4fd386e6494a7e3cfc71fa60c747ec4901845e24027eac57b0b2d22f645e832c9363027c7ea89b10346069482c49b19faa026c04f8faf03423f924d1c0d901421ab41c78084911f223c4a4947d24d125a630289b0917b440445e835d1d5e0e8c81d80a106ba3abc1d18085075a19d404d809d12d2157436081cf025a0c0418992e30bfe20824b4c09b005a007404f809d0296))))) (q (q (q (ReplayFast.packedGroup 6 0x134c8d2557385b21902ab7c21b05aa09e2ab6c4530ba555ae34886d8aad314cc29a851f1ab5559e2948a78aacb1804ab15281a50213aaab1c57b2531558633e8f0ca8fb51f4350555f8d023c32aa7c4d3112954e62948f0ca69f1a249a74ebf83b63afa19ac1db0669216e075885aa387176c8e15521820602327ecc3dd1fb1542607c82ec9db3129c76c419381e2064aa31c60128c54ad625f92b4a79b026c9e654ad822a52b2056c04701594f4621a9508a42f548490b4e6181da39829dec2d1278d3a960768ea4909f03d4427447b894a11ea424c03d1091087610e82549d730114a9c4e918c024ef2744c369261d3a1e08093d09cff03f475c482d81ce20b2411c355104539f604a80991d124adc74380971cfe52d473e95351d22199c32f954eaabb01bc06f86ad0ad2187a1a0c2d706815566308941501ae50340118480aaaf0f14285554981c2556a46bc5bb0dd91d8630888d70ec124b6327855a8ec317fc0498097125a183c4f9822f05261d8497a9548aaab09ccaa8c0372ab53c0625d88ff85b2038a46bc60f0bfe024c04b88ff11ae3c0447f822f11ad553e2dd85d91209553625b8ef0925b1844496554b868e0ecaaa4c09913aa48f44f255458a3e13a2aa1c665069555061178292aa7f20f434e528f84264e3a148d25905213c06149928f1e0154f634386c6aa6f3c1491e55338cc64bc2a8fc2cf04ad546e019801f047d54661098254aa0f19bc2ea549381e21bb2a44c1df0ae5236e08080be8ddb236c3765483897638920a6c05f0299518e1f193bca56b10bc38c4f359e6a4ad29fad2af052e20da414cf351f3620a47cf4f35aa363cd21f0c3e307c22da29b8c03d26e14f3603780fb1ce138a607d8e28a733162401c53418cfa4d043635395871e0e341aa92ae92f7086c4bd537181ce4e6403d524f82524cca027c04f0872164c1f4522d954a08bc55b52158c220bf2909c095022e07649c15211811a022c06b8023254916563038594a38719fc2bc93cd0d3946ce29a852913694696180925ea33f181c92d519b8b76518a3a3c7090e8e08ca890c4d509d1062ea49818a9d331b1c927869e9d1f0804a414917a72a15d21a0c341122d2b6e11c85a491d718941d09536910f1f5427445d7911a22920c5c18b0842522491644bd83061b020c5c88700ea062c21080df01a647d422384cf23dd062e21085d7110e062ca448e99097a05ac47583a32a0d23ae25e807500e623ac8cf9229239e484c15d80f32a3123ae03a8073088e466c8e69211057603c4a8c44bd80ea01c425e4719aa6610ec22092288317062c06980750842037c47584cf098a450a25ed0ed088e43ca0c5cadb0316547c44385d700e201d4876811302ea03bc01f84210056006c9148441242a01ec1ff86fb09c61c620c5d51f110e175c0ba80ef01a601d40398071004e006c0cf81a703423a3c8cd90ed204644840ea80b9033609ec19984bd27ea0a648b991b329ca0804160818a897b009c0cd833300e201d48768073233647348d284bd262a1be4908875727924dc48d94e8f8bae067c4438447034e01d47479026a34b01d401382bb058e0b048e193c92349545e1b39516aa73069c07480aaaa6f1b0c1c654ad808a06940a04e6d808a03a4736488780de01d421094891f1e52b44435509885a542241ac31d106902b614380acaa6748542239218aa63183c7ff552f83624e5aa96c25f247d54963be8316a6e71a0434f531fa63e1a72002c0f105761ffc9b986f9000a01eaa91c431087a3e12a8fc421291148b603a806f2a364ad4a8f842b1f35485e916921708924862916c43f088248b2a90c429086a10cc911551f80ea01bc95a8f9e9d33034c74c551d8412215aa8dc433086a10bc91a53ef85824fbaa8cc1dd2629545e42c9474aa2b0a1c9ff55139f2a10947c655118452215aa86d40f20b1542e0c28758a87b50f4a3352278c9a0c4a84ec77520b13cd679a8445088e48b279ad227089248a2105c20d04161baa2ebc42101be034c0378adb0bae42742678f34801b1edc9ed92a127be00340b0509d8bae2b6c210807500de4274a448f8eaa13109c7c355038af618042cb54e18b02168284ec42101be034c2eb84cf15b62234037909d29c23e5a84ec06f15b61084446950d1f0e109c7cd4853812a214a84cc2c72629175e2eb8adb0842037c06980752132427422484412a06223403a950d29124852a81c4cf244d4276210888d29c2540a84cc421111a10a421a84332132153c9115099886610d42eb8adb0842223406f80d32a1a133c91a45d795b6108406f80d30bae10d4267909ca12f1dd418b45d7911a037c03a90972132175c4818f4b0acd175e2ef890a8ba7175c33085d2aa0f034c0fe550583aa3e92a53c43323e9441e86b816f22613fae21491e69d1f034c7474e6d834e39b27eecfdd220e06947f54fdd834e06847ee4adba94e111c2228adb0842540e44680750a9e48b2a7cc67725a553ae33e86c6a94f2234a5394e18a7e149c4ec54a780ea2b6c03794931f212b6e446806f085a10bc2158adb1f3d3d2e34a94a688ef0ef423b4f2d90763c863ba83109e3f3c7c7978f1d03463cb278fcf1f1e4206947a54f1f834e068478f5493884222342a7548d81a607f4a704e6d815639b40a053d9a9663de26b0c77728cd24fe3ea93d891b7005c0038d60911b) (ReplayFast.packedGroup 6 0x455679a9414a0970e04a9586da962708bc5894f0586aa0e0436d9543096a18bcaaa4d698bfa11aca0a848101c23ab479a80370cca19ecb2b85ff0d7a184413992af030230e4ade95c52cd535161f195a0987357dc426881f0fe220ec77f869f1bd930ae94e904a979b0e9432245fdacae1844a0a80e1090200dc13980230c1e09041e283d3076e12d425480d70bfe4adc2358f052b5217f45e68c2b07c6166c61c8fd92b3a2fea2cdc22f22e245a48b591550b3610b4162936b1db230f63fa87b8985756b46ca4bcdab5a37aa2fed65709020f4ca0a84b5256e3c14ad4861101c200dc13980230c1e0f1425480d70d7a17fc23595b31ad215ecace8c3d2c5630ac26a85fd179a0c0434492ec985730ac7ec8bf6987b30f4ad68d452cb617746c94d69acaa567491084d50bfa35a41ed853327e556ce308860f0bfe12041e99415096a4adcad483c5004612a406b846b2cc25a1c26a959d17fe58acac8cc832b223692782d6570c1e18442ff846b1e0a59f4ad9967e9e0b11acb2b85ff0c22183cb378f052bfe59ccb35565da71e1762782d65d1e0a59b2b37c46b2cde59ccb43cc312c563662b37d66f1c095a16262921cad0737ac6ca8df11fb2358ab40c13b09d556362c2958ca5ff1b1c97f856cacff30b46f58df70c1257fab3ecc331bf2380c7048da909aa14d4b3e55b39e0a56cab3ec3e327e5599e6cc8d671fb237d261ecc050bfa30225ffcbff187a3f6460745fd89aa15fc30b86852c3217f440e885d0fd2599c36452219abe48846f456559b22366c34285fd10ba59e240dc605109917f62bf84d50fd6206c4188eff2caa17f2b3dc18104b64abab3cc6170d0a1b1a910c61707b61314910567789aa4fcab35d66b185d4c6e1808831263559d61f192baace71804ad65671a5ea1552b37d021195559b6b0e95ff185e5974b35d62b1b2d59a6aca9414accf0d8c17f834aaccb1804ab056638c065582addc13b2b7559866f78da12cbf1354932565584b65952b2ecc351bda1814ad6565b845e57b2b2cc0fd0171595e8359414acab060417f92aeaca7065c1c6834eac671a943e38819052a1254b1985f6a84b50942785651902a1ee2b27c58913e1593628e92dc8dd70c0434686eaa97352e432354c9a992191ab25c1ef122d568e3fe87e50fb61a1c26995a2ac9319bc41b56478aee089c2d056458a964bc2b1fd63f1099590e0518294ac8308bcaf4d5e9248558fe3ed9486ac7b5094a43563b8cea46b2810c8210a6a4082b1cc6910da958de25f86150c8558d630a9630ac67185425f963185c61912b17c22f2c5b0c04188562b87c6180c42688212aca1f2440284970506518aa25c3d128955496a9286b09877310cb0c8c3aac5330346d58da32c4f1814b12c82f10325862b11d4e10ba64d143225621ac3a1ac43be8da12c3f08bc18b561d8c02301a56dc03700462b6ab0dc0e101ae584ab0cc57f0c2e17dab0bc10d05f94b0e11780a70525367696186b0986730cc3048607181530ce619860b1b3958561179462980f18143018c06aae709cc1669572ac270bf4aca5611a4b20a4ab07c0a72c1b21343e4849695b70f4c1e28adaac170c04958560983d63852a1bd437062956ee81b95baac0f0ab4158805b272e040432356058a3e3632b01c6030c02367a97fc61525fd2bce301860115e5580630b942aa0d712a425a863ea0ab415483581a31f8957fe33e95bcabfb16042d0859f046e4a7e1e2929f2ab5565625495949fb313147ec55fb8cca208aafcc4a92ab5470e30391c2ab4f180cad3493f927e4cda92ec4d324b957de29a95d0abeb0f8c30393f2aa87550c36c55f38602135c92f55f1990e0da46df55a589aa134c6e652eda5da5692af7c677215157b62bd86012bd74a742cb55e986023cb2a15c57b0c0250aaaf3c5df175d2bbe0c38aeea12f425c34f55e5814213742828507078a050c01c50a98d5e42a2af1c68727f5578698c856caaaf028401c81472aad55eeabd8ae49e0719f478155df86b6394a816c365205957763409538aa9300cc01a954904f1576e01a8023029557669d29333039d575e26987e8abab04ec18955c78056571aae9c5291b5d572626a95c8aba3147c6ed55cfaaca37b2ae6c6530621572e34483690d91572634f883b0faa1fac2758eff025a06040e755c781be556aadac57f0cfe20c4ada5303a606398a404c7db101124b6425929925ea24b2ae2d2611dfd570e11182150b413c1633e85351e0a5692ae0c121032d56fe2bf92ecab7b14d478655bb8d3e4a0641d87750faa4a02adcc65309d556de11383d50b494bde91e92f7266d56d641d869cab6756b46fb553faa7e2072ad8c64f253156be2c095a8a58307ac0d644efa58213baad6d2612b4956ae9c785d2ab531a4c2e755a78afe4a6284bd0971075569626a8554ab4713a428984230ad93cd63488eac90533cd441455a189aa3bfc97b84e8ab3f565c756559da506118aacdc57325ea1fdaaccc023047d565e32b86c0ab2b12d4321559385ea0ad2ac8c30111293c46788930328bd216642c869e8bfb15fc30b85fcab1f1fa440e85faab1b08542d2558b8a66147c6ac55898efa4162816d02d2485561e11b85a4ab0b4b8c189558390424b8c82c5581903e20eca3a53418b624d02abfc51f1bc555f641d869aaaf7079c52c557989e255dea118316aaeb)) (q (ReplayFast.packedGroup 6 0x4ed2790c81f1e0b1e741cc4ec783d62ffc0d6493f8a3e24fa733c2271c0b16042d14dff850e0c5a6f4c4c51d75377e3ba87e09baf1fb43f192da982f144c2fec7e30fd9176633e86831969166e92d883b0ca23c821e9c64d29f90f46a0a84b50952488424083c507a60edc0118037282a12d425480d701c24adc040846b179a5034120827318660f442cd95a92b3a5a0c7338d8b1bb2377c7ec8d588b3730cc61f8e011b4e08bc2cd8c1722f90f460408481179a30cc01b941501c20f4c01a84b5256e17f4050846b1bae0d5478283d1032e4b9c2ec83631bd237e46168deb1b2a37c433e822f0af2176c8cf4de990964bd491e8de52aaa4fea1e8c481006e2f3461983c507a2008cae3855d2bca142c28e812d2a6d375e0408481179a00dca0a80e104e600d425a84a90bfa375c0cb95c52b19375e6198481078a0f442ae92268353079c0d44d9b8c2242a261dc67d0c0e3c325ffc73d0d612b6e294853f1ab1097630495fc8103505404086bb20d502062fe8adb282a035c240802307a20f142828547011200dc25484b51e2619e461d861104821474aac85ff01c20f4c95b95a904a600d4a1f8f3508d6366c282851d0a1604b45ff9601010230245fc83dd2d090206117965b285655944ac916d1fea43048a891751eca0b1412e804902de02025ffc57b2cce2ffc70296210ca649926cdcdff2c4a37a46cd847f1bad37fe6f78ddd1bfe35bc65584d70afe0c04a4a4e0597fe37f61179584987746b4854961a96130da4a304adb890250545848ead0cca444456d83d1006e17f433c86af08d630ec2ae83590d8217fc308860f15c60604410884b25c64bd46fe857b1c0a156c91e86532a7e3092702cc2f2c5e328a6fed59f1bd930ee2409415078a0f4c01a84b5095211ac0cb8c3b0c220d44321825b052e1694b018dfc987700dc7638ae2961312041e28023006e505425480d72b8e4adc2fe8b090aba30ecaf24dfdaaca4a642bf8dfc9613505425a84a9161256cc1ab8481006a038456d846b2ca6096c70295652c06573c6cf95ab2bed3816a0a84b509522c24ad98481006a03841ab96530c220f141e992ec961317f45848481078a157401b95c700465794a0a84a901ae3812a9fc22f2a55381695b8c3bab3a153a584cadb090200d4a0a8197179a580c01b83d3096a4adc235958d06aa1764702881f105e58a442e8819187654fc5869679161157f61178d9c982b1a2460a4e059c0a30d4b138dfcab5b08bc592559fa47a376a976c5a5052e190a60ac36927f5176657186650bb259744bd82db069d2b8e957834d05ae09ca56dc5fd15b6120401b9415095212d41e283d100463054ae38ae30aba5794285851d025a56ccb0e9536a2ab0c04a204ae3982a505425484b52b66120401b80e104e60f141e8803506aa065c95782ff095212d4ad98ae30d7618fa571d61d0a162b86096930095b7571c2fe92ed282a120401b802315b63ab425a86db06c619ec3578ae10aba0d64af2959f0a3a17fc7864ae188d656b4571915515c156b625a84a920d617fcad64adb89020f141e8941501c217f42358adb2bfa15743009226abfb15ec3008035244e1afcafb4adb8bfa2b6cb0c4c07898a15b256dc481078a0f442ae850b025a00dcae380232bca14741e9803508d6489c2ff860315b6301c33e8da52bfa3682603c6030bfe1a7c84b883b044e1dd43f585a506263644329855495b717fc56d8c06ac33505425a84a924425632b09c5e116a957fe1178b1cab9357241a755f7aca6572612d9298ab8b3ab43328ec7255d56f60c0955786c60d3a913c82125c61414285851d025a489c78652eda82a4bb4aab55ab8c9e4992aabc481006a067ca0a819707a2008c01b80e12b8e17f4139958d1d5a199495786bf2aad56362408037282a0384139803501ae594c35e9612ab0b2084a95d2e3100a0c54a958598aa7f20bc2bd80a7045e58caa9bcf0d10421934ac24da58cfa19fc6d2552b87aa04b4285504b86d2490c41c924d261d3706031805f0a1517f6240952b0bfa2f363078ada8bfb17f45e68d812a5630643058dc1045e36746464bcd979a17f495b9415090212d41e995a909523c4c6be8f3508d62e5cb128b909e27183c31f4d7d8c0618046be4bcdaa7e30545e64c89a5c658b260ed58d04e530563079415090212a425a8f1315b52f36a9f904b0bfa4adc23594150902038425484b5006e00d401183d3078a56cc1398bcd1b96370ca1586172b5637125e6c4a9096a035cad9940d048230743418301095212d4ad980d7281a03841aa846b20d61aec60a965d0cca0d2c9578363032e32243ba8313025a2f340e84c898f020c8412285d2982b56ccb0e8c1510424b8c188822f171d30766448c75178e08bc8be916d182f123c7fa4c15982a3074a9b8c16ab67184478955adac6249aa378c6f10d3954feaa3941501c2035c25a863f242a1912a9bc67d0c02176ca9f9618a2e348f46d951558a5254da61cc4d71b6517f68b885fd22aa30e2aaac67f0d02377a6b4c609103d30e62fe91111ad2505475686650cf654ac61984810046035ca06803701c209cc01a846b2aaa1aec35e92af0302065c61c95ad1bc637dc6d3851f1a8956b6a3f85db1be214d4ae455558bfa412ca0a952b2c35550e2698dd2aa575054976c4b52a8e4886308863e9ad335a48b8c60f2cad) (q (ReplayFast.packedGroup 6 0x604a528b7c97534b4c5d496992d3629cc3058d7f98464ba451f4a739b164ba45394ba997524b4c1ac8821109a22543eb87f1030252946a6cdb109b22a2264fc5fb2d1e11c4b3c8d7e925b04cc96983590c1e24b4349949d2a625384031894107e2589cb3e96209283018c949959d047124b61ac892d25a6353442688950fe206044a089431bea36fc6528dd50afe1a34aba4943a94a363cb4b8db4928321343f8881f10ba25044a18c9f0602365c697954f1a45365e1b495cb28c2185c6e74c9facf2327a6a6cc0f29ae5a64b4d86030c0a1354180868917ca30249a68e889a83018c99d83fe9287304c6dc8d172be24ce24a0c5fb2d1e11c46838e8918e924b696983590c1e250440f884d112a21743f88181125a37e4a528de4925b24b4b478d3119422c246e84941981e535cb4c942b2d36135418086891d1221743ba88312c8e58b2496cd1d1d123232270c033006e1382491c13b2c792486b43860f22ea16840318e48912b5a1c30796910b420bfc1138938906f207c42e86c68dbb0e04ae344d9827650ba1ebc62d099618fa099c1332a7e0f5c9698dbd09b2147c6e944d99bee328caa1830127e622541ea95311be50f5e1eb84d509b255fc9328b8689b30f5c26a953f109a1f6cb3b84eb025a2ef4a9f884d0fe213541ea86dd10424b8c41b889524ca13646d1483789aa579236ec2ff060220dc8cf8c8087af4b4ca9f884d0fe2371c6c1847122e104ce09994d707ae14d49da8f0d0d02324a26cc58122f90f5e9698b8c827f14f4add413387ae136429a84d508420d64496884d10424ed4b3b87db0fe24b8c41e83d509d604b4099813f0dba24840c09687106e0bfc8be49218a6a135492b869f2482399caaa46dd87aa14d41ac858d178a1b740c09687138a490236ec941128614d477f83bb07d21e9c36e8229248120de1ac88368fb31a047f644db8c1e538226cd2d306b2067cb4c87d9172611c46a0854310424b8c6a6892312422f1c180962d2602012c932864f09b2136c94c81410406391a6a6c47110424b8c42687f10f9235341808311044e56c41ea85a32d0e06042ac4d4d88e221343f8923d1909350642687f1247a4ed46424c7da94a36c23ecd2d316f50f7e26a84710a660f6c26284e909221f1c3ec43d787ae0f7ca9f881f0ff2365ca9f92d318fa55a426a967707b649946b94c7d89aa54fc6d38d4b190214cc1809677112a0f54a988da2938b089c2d143df8a6a0f7c4e294d7103e20ec921853518d621341ed87db09d2192c78649c587be14d449684d50a6a59dc9da83db24ca31ba1efc53507be535c9da8c7887bf14d41ef892d8bfe5a6c34195b687bf14d440f93b52cee20ec63283d5264654c463e43d7a5a65a6442687c91a82323c6de8d511b8e271460d89c71b060c04262847121a212541ef83d71a9a1504358877d26020c441148283125a045472394ac9a9b36f44268d831b8e11c43e484950146323c18086b10efa245c0ef962d26020a0c096892d0302071a6a0d6991a825a746438fd91a995a76358877d109a1fc43e4969d0a7e319c5f98d4f06020c4411395b12d430f54b4fc60f0b4d56c62388497050656c42aa569d903e20ec42687c9276a32346338bc708e2131499190d119160f54a984d4198ea3f646a04d979aca365c2998c06ad375a6c3058603179d56de26a83010d3e20ec3ba87d510620c4489085772b6d5a6e63f860517894b3e967869ead335a64305860318315a666c08605180120deb43883715c6169401086bb1c3f072c70f81cead2f135492b56958c5a15826b8c3db1ae15a4e786864b27e55a46b4388370b41573e358877d2b9e0c42a6bd4d70c061814602568f89aa155ab46cb910bbe2daab45c6830cfe322a6a9c53f1aa52a0e2a18a82ad130c043418320ad0f19bc2c28ae2ad0b14fc67c568389a64fcab3fc09d004a5952b3ec03309c25672b39d61b069555a6ab49633150214ac6d9566fa54a174ab36d0db23223df48df9137106a476ab35c67d19631a0c33f8cb0accf1a441c095ab2cc3592497e565da82a596e25984b52c71595e2a78504acab0d341a7809f2c35594e04e809f069d592625d8560ac67150c294853f14c158a632983012bc9589e06881fd1d5d58861ac961b00720654571561b86160c3401c55c7869e0d3404f86652b8d57eeafd95aaac330e041d8455b90964bd4a52855b1a1211c46935601951211c453655f7903e212c3ce92f5072e07bc52394a51491083e0e5820f039d57966518c8124ca32caae7c64d1e19571e1c092e7069e0b6436b55c5869626ac33955ab87021b62acfc4710bf5567633b86af061616143394cc199824342607d59d0c061814607559d9882182c6d4558d90964bd441087e3247a135c2388c8325b629daac2c5290a7e3572aacd24b1bc94f0e03493c2aaaf1504b25553faa7e180c3028c0caa7f30fc3058da6a5a715741ac86770d5e4b4aa9cc1f30765535e616860b1b2950ae5f6860b1a1d504617f8310a5db183c72952b183020d3292dc66309ea4bc2913d4d70d91467e0c09256a2fb4ac42d151758b3e59242d3516d8bbe51d441c924d2cf145462ea85d1218312e495250a98d0654e22fdc84b25ea20bc40c85590aaa0604327864b0bf64fec12d9556a0d7089ca08503b843208e27fac821105e4b8c35283150526028c81d4fd98a7e) (ReplayFast.packedGroup 6 0x208497a87d70e8220843eb884b25ea15ec67e8d0d1286135426c86e924ca363a3a0cdf91bca3724a5294870dd320843eb881f0ff2147c99b89590ada1ba40e980f70e8134366da8c911a13135c67fc3010d1e1fa267ecdd5194a36fc656c3010d1e575a620c8050ff52fa699886ca946b51849878c968ab704cc2ad917114660d6451a8be9188232b41ac881f2b3e21747448ca8995b45c46c4868727f60da463d4c419b42380c23f8ddc97d337bc6e6868727f60da464e4a359a6e34e4686959f1a59156e0998a3317d245c41ac855b146a3104acf881f10ba3a2464b884b25ea207c42e83590d0e518469e923d294a1b1c1b1897b18fa060430a85770af20d3465686650ba1310642592f519fa31044948c2699fb212c97a86b10efa33f4117962d196933f6238923d045e58b464d4a35a2e2156c8b886b10efa392451a4c7d90964bd440f885d0d0e5184a528c7d08e9156e1ac8d130ab633f4acf8bec99fb0d64acf881f0d62212c693885d0efa4bd41179461294a0d8c0c094110699156e6878d090af61a1c26b93fb0ab6497c63ec36303020bfc1a64be9826645c45198be918fa45c460a8cfe98fb30c411786b10efa58b46524be99a6a342c6988be9045e207c417885d100e59e4a318d2f1a2e31f44f38cfc9fab14ac9ee923c9c9307bc4ac852b16f933fe5248cff192534f6a5295bd28c1344e6898d2b1a6a11fc69e4db98a6e04ec6d7c82126021f5cadc4d79827654926b1c3d50b3133fe0f789a299f31a1c3448c9499ef08bc7fa4cdf9d123236982962c98bf185c5f545f98af617e262cc22f29fa3f52609c10303a1302e417857b28391e7e986879f062530063ba8728903752943f8881a94cb4bf425d956a949b17f428a4a37a84e17da157c075055d28ceb33813314662ec45198a3702662dc48b88a4d17021314aab8a8f098a555c42687f108e248f45434a4da2e2343442687f11a5a11c491e8d24948b17749a14a33946e04cc8b88a331802291441092e314ca1314aab8a3f2c5e2932532cc0b2c5e31fa522cbed2bfa317a519ca33146e04cc8b88a4514ca304c62c84c507ba2084aab88051d2208bc51d4c1390424b8c4028c1318fb0f74748822f17d129960998a37146629148b8882125c631acb178bf6948b45c45228a6518b213141ee847119bd316641092e3146a15040f7895894cb29148b8884b10424bd49718a6508e248f4b26895903de2982522d171148a45c442688210f924b8c60984c507ba11c42484c1397ca58bc62b4a458af60d6467c8cf717c631542ae822f0602208452286712a5528ce51b8a32980331bcafe8bfa94cb2fc4b178c64946704cc8b88a3314ca36e46af8a8f1b221314aab4a65a2e230046098a6507be131463e8a9894cb29946e78c6c982729c46e78c7a9803343467f83df1a6d28ce8b88a331b723004ac58d63152630b409d822f214930066098c01098a555c51d822f1c8d30066358c0114c5304e5378c79180304ecac14a33a2e2135460083e31466562c9f94a3387c60f7c238962b2cee14dc5194c01909a20843ed92e309b228d2522c47110965594b3d8e48946f599c5228a37026645c496e8547182636dcafe8c86948b28dc09984e325ba14746bc9171109a2dfc3ed8a45151e58fc6e64a4587c6391c278822f027628ea51bc13322e2291496e8547146e29fc3ef884a946f300428e917108e23164425881f10424bd43fc92e3247a28dc6d7962f190931668b88d1918b234542bd846f8602135c2374c019b02300464687e5103529168b892dd0a3a29148ba9677109a0f8c3ed8a99290e37628bad17125ba597c5225171ac3a30ca522c51d09aa213441087db25c613ac09d8a3594e228d4b178a44946f28dc868c1ef0add375e26b8dd729493f66323871d08c5399e76082809c934bd46cb4e47a53a518a0e5c1cb039a01640a54df5827655e26f9c2dd2899373e18094309b47167c03182389b171abcae24d8588e24bda6bfd2510d3d35ee3408f06993f038416c837098fb14dcb254c098bfa48f2539c1690add25063fc885d14e524b697a8556912b152c3554133826624b4b33889492430f6c26285332616448244ac94125a62254490860b2d3235fcb4d492186b2248442592f50302302463e8dba9813060442592f52d1e20843eb881f0ff2212c9268c08912b250496983590c06212c40f8821249a4bd43fc87d7112a060464f8d971719327e0c096971813183c5cc851f290e2a5c539c68725fd25069698133125a599c4a08d8114e631fa4a0c3591242183c04e8181032a30247ff94e112821a4c03183f1293a59f401c4c09993e303ca6b96992d361814b4784d50d120c04adf8c089283183c34995311282538264fc84d0fe2207c42e8d7b16fe21343f8881f10ba135464f95909af7361464f8d7a9af336ec65083011ba2248c5494c8d9af231d45488a6a9753387c02e81ce94ff32346d88a7f1523135c96d492da5a62ea449694d72d325a6c3018605060250c451a492d9752183c099892d25a60d6444a81811b16368c1eb85612ad644441b18a911a2e36e6691963f14ad2a4640f879d072e57dc0f7830114f62a14aa78a909b47183c96e8b7f0d621df428e8b8d1b464fcc2698b989b470f541ed85a72c1631aa6c5c359112a060442687f11b16365e23885589b1721343f88359112a)))) (q (q (ReplayFast.packedGroup 6 0x16843338583299d377622c8dd9864e1aaa6eacbc1172e2eec5d68a2f027619fc9954dc98aba137401c81430a0d36b65e0968d1b5a36fe8908bac9b5b1f743ed877d108649026a9cdad0a6a354a6dacf7d26e24042299cdb11a0614cc68f4db18a6a5a126d6cd770a66372a6bdc3670671359e18783c89ac701840a54d5186d20d9c6294d4d99b633ac66a89211999047e6518c81191e2484638411d823a047c3394bcf8cfa2f3a69ec13b127d32fe99981c6997b517c1b39302997732e465f8cbb124232f2646cc8d2b9534e63bb945e9a6f10248f94d358d02363a693c35f0376038c16982b09a1b0dfc0714cfd86be02d417a82b0982312dc2334bf59a1a14dc67e4a798a72151453c4bf397e614e42918bf497e730442968bf29a2714d46a7852d1b61343e26a881a9a1b36cc540852f1aa133f65338521151533e606a838c8c3b12d430e4cf786d20e52656c4d509a6348a654c4d725b1325e1c083b30c721b5a63bc66518730c9c3534c33845e2c62496c77d2b99206e496884a8d8f1a1c40d86c6979f1a1c3448c98815f50040574ae1870a18bc36b446f89aa30e2149c55d0a0d04ce099829308de2ec251ac5290a862a1a4fdc5352ba511be099961d08dd23de1808ae127692286096850688df11bc099829310eb207c41d95dd192a49a4543446f98ee0a4e237830d061619c41498a3510ea157447b851d0a0e14140a289fb15b6150c1f788a11146586a4fdc9fd13f62a7c01c854107de35ca47bc46f146a23dc17f813318661ac43be8311045e2f3a47bca35052630fc2378c7d10ea157433888f6991308bca1b8e9098534b841da4ae18a3a2b842834bd189ae2c6a51cc529192528d643a855d17a215ec300846f05fe19c46fe8a350a52150c51c4bd1852615ec3008c2917a2309434795f3185d30a643a855d0af6180423782ff0ce237f21e9c3d30b2d300e2c3939896ff1804117882125c62014601481ba8d61452237c81b08de2dfc2948c230c1257f464b45578ca6155a40dc46f16fe150c29488750aba28e4300851d045e20849718805062e3a44096881a96ff2dfc237813318512f3e9da8bce9863182447b4c299862308c619955e96ff11bc3008a350c0230a251ad55f276a2f22411c6811046060478348598cfa21624a1d4611e06217a48ac915107123de1178821100a4b8c18b8311025a19446b1850a90370f54286446f946a0a4c40d818108dd206e63e88f7103608bc61284d716fd23de63e864f0af623dc6f1481b98fa2084644881a88df0a4c51a88750aba31f41ac92af04b6250c2bd8ca9045e2f442378c24928731f461f8943196532a643a855d052631f441092e3195258b45e84ca986b258a467b4a3590ea0a4c63e8c2f1bee374c1178ca30af6157451a8820994b07bc0ac90aa994314a46bd47e986021a243f44c7d8c12180461f487598fa21d40998b8f194230848b887d8994331f40998875171e3284654853522e24ed2650c6050a6a4ed4aaf8c9498fb21d463bc13305262eca61bc0f9099130c63048c29845e573a60fc62722221904741863e98331a0c98d48f796fe15ec47b8df696ff20844268cff0fe252946514875826645c45bf88750a6a573c11793b50fb22f22601ce9109ce0c5a43acb7f0526300c6598c3f1bc60c04117851f09a60c446d3877b07c621d2601c29316fe15ec41092e3100a300c1178c25195a2f42601c29316fe518cb168c8096ff0a4c5bf8c030c12180460c4c03980608bc60890a9178d300eae785291b3a32125bfcc1b0c1208bc6ce8c8e903732cc5e88c991036328a32ac68f0602195254cc5471acd29fea9c80e290132024a314a4d89ae29342ab4a3f9e2a124251dc3131bbe1452519d6612ad51ba62a592dc8c3b0284a9d45fb864e254a2adc7e10a290dde18095d486eb08bc593429382660a4c1ba8deb1bb232a426b8c33103e1f8496d8a9886eb04cc2ad829314661ba467c86752c3a28ec2ae91ad19f2207c41093fb0bf61d843c0885d25c637346148c9d151e59e4363830106ea0ddc29581590c3a2564188832503da544251dd61d147617ee1ac85fb103e567c42e86c70be231f46c44a3b9b9a30a46db86052c7e2a3a374cddd1bde380c61b8cab09ae181440f87e125b62a6a149c1330ab61ba45198563052528d61808cff0e831344a9542938cea1d042ae91ad0bfe20849718293186228d4611962f192d28d642592f5103e21743f0835909ae529491e8d3d030231f412d865119ee28fc96d8bce852719d43a0855d235a17fc41092e306b215ec149959f0bf631f4601962f18ed0a4e33a87410aba46b42ff882125c60a4c60f962f19250a4e33a87410aba46b42ff882f0d4a201c40f885d0ff21a1c36383d116fe08ecaff8e9122f6122424285f30ada0a4c2958a3a8e831d04619874106b2208497187d71862353440f885d146a0d8c42592f50fc2529469e8181013e4b9c16683b303be29fc28f895898633284b178c2c8e830d64300857b104230c4acf85fb18fa300c3a08c769863180441788071862307c6d696151b0d30c65bf8b8d07c6309e28f9682928708bc1808ff48dd3156c519867502661ba42ae91ad0bfe207c41087e1128630c433a855d235a17fcac68c269863379465a8a911541309e61387411935250e6188ca50e8308bc64446e98722067c19991711096) (q (ReplayFast.packedGroup 6 0x16c45b94533a58e358c2a8833106be09ec15982b504b60be40468dd50a662fd49188dad0276422a299c5331d92071a299c551033e06cc1a393630e2236d46e28cbd0a65371e9698d3e9b8b402c9b88f749b5b37146c18dbd1b8e11c4ad34d7184e209e406a80e105b235c26d2d415010935c6267864499e3183c6784d538896183caf74cf197d6334e2c2861c999b586c01c819527e9330601c81952ca932f61b4929c98a3354c628883b0d3e1a846d2867f1b5a35c4b464cbb899e18d431f4cb1856209e406a80e105b2378a62fc53324aa20ec3ba945f197530fe30782b3056a1694178858504f12ff6274912109a6361c3018dd097d70acc15a82f104f12d5e12f8f188897112c5ab958517812d5e099811f16ae58cc2254711a0723d34a738f3084c31d2c130871097cf0c0c74e4bdd84fa0e52225cbdd0896183ca7082271782303cae74bdd88962f043decc0f19623c32225c11f0c1e112ca9894e107aa089c0998bdd16ca32f43de953f17fa30fc606882f098a11c473c4bdd8266495433e883b0eea2f74a2f8f0d17cb182c3028cd297bb495441d877528be2f7cb318bd8889704cc08f844b16af2c945b28bdd16a1112e22581330c1e495441d877516ae169c113945e889704cc08f83d508962c945b287bd8f7a2f7618191a28f7b33c466a8ceb08e22f92225c3d5023e495442287a310761e243ba813308961ef45ab8367072a517c13e8e6296af2d3c5a6916d16851ef662f8bdc8897495442087bd08962d5cab0444b98be112a5f2cccd19aa13143058cc097c7096c731444b97ca2f8c5f5844b17cd4c0e04e809f255d468e5a88bbd06ce4f8a43dd1a310f6454a88cd1750c8924860508920a163183c66b4e9d86ce0cea730c0550115368e166827485fb038417e4d418c1e54c46a094e09a27015c0454cd79e0e2f368ba8640910b1544038818b2ad222123b1d1751d391bbe30595608c3b183c2d042fd81ae0bf208fc35d0722377c3078677023e15748d686c10c3a09ec17b9331271a0ac411b8235010a52d413c95352a92022c23592b72b2a4f5c15b876326661d2c38680bd0aca129c73e942d03224d5230ec6770c1e0d742ae86c10dde07cc04687110c3a1d2c13080852b2a2f34aad4261a6ce098413f87308c3b183c1799381010a1874aa3863e97e7012473046ef8cee0d74147d0b10d81047e1ae8ddf0c1e19dc08f828f235a1b0437782f7271a0ac404295492bb11bbe377855119ae1c943ae874b0e222fcc13f873119db085413b4cd78f2633b2377c35d039a0744981882a851f344c0f9828f0c1e335a147cd1303e6183c783931b1a26047c39281b3037e067c1d683a50dde2fcc5fa8535051e3532377cef304e2154437742178cde085c6d146efa68a50fc7be9119232246bc84591db21b605ac377531b9a2607cc3078cd7026548c654f8a951502299c1ef8a749a27047c1ae8ddf0c1e48c499d82f7046a4c6c158428f844e0b8c689969904be0a3a99dc11f1de64e9408f8ef32462377c65f4ef380663bca918ce070265221679b88848e57018c2cf411f86ba377c30786772662047c8d686c1216207cc2a8808d0eba1c443958bf3050e0a0c3a5873105e609d2858d4a1039924861e28038823f24840d981bf03e6183c6ef835d26625384858811f1aa62fd45f98d130c0a5604775c5352d19047e30794e11baa183c9989231011a1544a70811f0b42169c7838585258e0bcc1d28f150c6a50fc25d8eeb21b63df48c890112116476c0b580e72131047e0ef860f29c218fc25f811f0aea19f4a3752318c1e0eb47834d4d8a6a48c2490cddf2162183c2d085a70b064b1c1ff8061197d047e4908d4d06e6047a858c60f1bbe0d7499881329e6f42c48328f3702de410299cc11302c14cc617b82b4a1633d547a2817521613d560b4816b1ea9381e19694fe924354fc4908d4d27f6193434293e31c0d4cae1ff85830b414c8e17b82ad26370ecc982c2d704f124866068c2f1242306a132c5f304c933b6ab4875c99af0bdc7834c518eea1f54a2f8cdd19da333c6288cd6a60700cc99952ffaab6021297bc55d2cad4b9e26e9656997b30bc6758cbd1bed4a7629f9268924324845fe47778eee0c4292fc2db04a5377e92f8ddf0c1e4a7402d82390b0a167a96cc2df0c694a9e34492a6a5a733d41b28cb696af182c5ab439786ce0e5a92fc0b51bbe183c92f85a69f23109c7c8529d9bbe5a7a949c46f2a8636f269cc3671a7149a6633853518e1317e62f8b14a4bf0a9478352578cfa501492a4dfd96ee13145c34cbd84be32f26a8cd511bf949461b38c46a483182c14a4b41967e2d4c1b28b6696572d04a778b2aa46314fc662519f9a3e0d9c66d517da37e458c13e91ae9bbf01746ef935122f9317e62f8b24a33b10b42238f788de30d9c378517d9bbe2fb496a4c5f8bbe2c825eecbdd1d312fb602e8e1697bb2fb4a8b8bdd0c2e2f7a5f6cc5f17d945d606a80d70c692fce5f98bf4a15312b42674ddf9bbe0a9405a860f1e0d429631a86449e0f3c1c3234ff5a46246725a0c36906e62d02474c18b11d13c5616e82529e0f133c25786409aff19f46bf4e998cfa3a62781d45f0c064a6a002c06b000939260f78dee9bfb330c1b98c609bdf13142ba4ddf80ba377a19ec3670d96526419e4de3899e190a1efc60307bd377e1af860f0cee) (ReplayFast.packedGroup 6 0x1c44468f4721fa4a240b588a490d30c8400d89df00e201bc455852b1e6e077c9788a0110474b349b9432180360c844ef8823115621a49788a0090d3277c06f856700e24dcc42187fd1e8e43f40b7856e904714ac455432181be159c446832113b2252c41188689107422c8c94869825a4c8484e885c9047252c93383228643037c2b383211f211d0e03a807121ba195e902850f23e50c86343852900e6468403890fd00ea48ac28889151e8e195c0b780ef03aa225c294868710b20b1c19046578a521a1ca38401b911a006c94e801b02a62762232d4d5072d054e29588a48037006c0a98465111a1d0c4ad80d300e2195a3a1c153111a276232bc8a503fa0cac6524639a40e47c42d8919088cb22344c843218d3e210c3fe88390fbe20ec3f584d7194248f42b68515012a12749e1415380360c840a986c301a607f434c80df00e201bc2b3832b21ba53747bf432182a6006c441885906d221da0a9c6990036054c1958321291a2242190c1530cf604b48aa894a83db07bc89c41e3894e080456c41538036034c0fe86990cf6037c2b081530d2a0cac03a807300e201bc86e91f323263dfc89c851102de227c43b85b51831054e4ca88ab0d3e07bc966401b9f22006c0a989df13da22ac26b924b10721f7c96d895e82a753cc06f801b0ace3e4434c867b00ca054c43484651122153c34f88591d32210c16587fd0ade15b40f181ed09421c5c3dd84210d2e16a4208832d29b1054e34c83910cf618e492588591d3220e416587df064232a40a9432180e20c844a74153a496210c3fe932510721f7c41d877509ae32842b7851502a605a4a3394c28c73199444b887710b232841b183730302500c43e446592962164191c07300e2468418e90fc86430cb44a4428d897e56ca00dc0df0ac2006a0f8c5ff103d006e7c884650cae19ec34f883b0fd6034c00d832106b60d7405c81f11296253c49a88b7030e52920f8c18b0cf61a7c42187fd0ade15b407b8027266620e43ef8391060257a4a20804b03e20d8c0eb828d1192230c26b851525b60c743a1428d80e601c40d081a71f8d07c6180867b0d2a1a7c41c877f06465104af4818b004e4ccc42187fd10761dd41c8806f11f251a42b68f0d01ee07c436790191f06447c0d2828d10910c8633d86950d3e210c3fe883910760e4431c83630d9e15b42b780f711f207c43f587890cf6252c49a84d7247a0c0c73188310bea255a0f8c18b0fbe1dfc3f587890eea01941808321064607c44e9897509ae48f4a52946728be398c289820b077a128c02582c1242507c6411816f03aa1fac3ba80830df21bfc38f874503e241640d094a52671208e03a806f1f2616ec7d1463990461b6c33d869f10861ff42b781df076619ec330801b005208e431c85a122e23c32411c67b0d3e210c3fe88228e8701cc0378f6d221e01f40d08742904715bc17b8f0a88cb1a54294846513a5195e34a8f910cf6195c33280272bf606040cb899d134a15748d989bb104626d24d2cd9b0265267603a806f0a6a1a7c41d883910861f543f587df0ffa5a3c2b689cb13c612fc26992c9262e0f54231899c933704f482c44658316266c03a806f0a3a46cc4d284650316266c1ea83f52386274294ec52924cf150c44852318c0e56028d1c4d30a2545b62dd9340922b216418e891526e5422e038831d21b9418609d9040a07310a490f4f91911a242a78cc55d25ad3c161fa95009dd714d4a384edf82d605a47ac4e9d8c220bdc3204e7990761f549644dff8c1e378e1fa8ffe9bbf0afca8445f98c0217e26eac6ad29f102b607580ac8aa3184c2a8424780d6091a6e2c069276536d60eb8ede801b01a40064ad98b762b648cd4dad8876010c03e4d539aa60a2e14593e51e09354e40f88210f3a4b8c6ff83989a9b15b498c86ca85df0bd417780e29a4f161c9524cf180a60222319c6950c661b5a66bc60f183e1e121ffc06107fd33360859448997f18b48304cbd85a64f1a65dc38301c532c61aa961898bf532431f4c51816a564a61fd2171f123e447cf48e98cc6199409546f186b203641c6967e81f703eca0645c98b060fcc2cf4533a656169a225c5c90ce5047e26f9332805723a42258ddf06be14cc3788c3f046a047c0159627046e1574973477786ca1dda442c48101091bc608f802b0652344c0c1855d0cee183c933844a8aa3161411a85a08a6700ac2ae8d52897b570c13c402b8896183c25e94e1046a08dc2c0953106be047c6ef86770662022c0c186c106be022c19892c71ac60ffc1e1802b006214cc658888521c514ce1af8551005600c429982b11e0e191c1368cf902164e3ca1f95692cd914ce1af82f9052e4d142ea85d30cca18a469393f4897b047c198844b06be377c30786770a661bc46788237011612f25fac0d503f91bc66a98533823e0cc4225835f1bbe183c2a88533197a089c11b8235011632ec65882e3197e33345fa8c510cfa317c77586f11a9933368fc90111efa481c8f4848908822da265fc481282a00d49d28884997732f411a835f0c1e4b1c6b1888519620be41788cba997b0d7c6784885a89e32fa299c60f19ae112c65e8237011608d4299835f023e589c307859f0cde160c9fa8ccd036e06cc4424cbdad3e14ce2258551023e0cc46ef860f0a6608dc04583ff19ae0f0c9f5956923223df490391f1086a))) (q (ReplayFast.packedGroup 6 0x173a483c35b06aa0292473c16b210522ee01e885a8e3310d438c4353921e0d4c45d832686a7036445d809f013a254c1c686a70cca0d4c06d856901b20e3447388df11c60d948ee48bb92da009406d80d101b222ec04d802d003a027c04e8f5b07020d549ca8665128a1a9c1d186351d5e051c4848911120e21cc4598617026a4152792c09b003a027c01782ab1e4a08fa819d04902653f760f58f209ebb0d7c7574f278eea58b24e8cfdd13a13c9604d809f0c2640ca791cf251eba3c8c13e8f269ebb09fc1418f5ca0fb183c32050718c2240ce1ab82b0934f03640528386928b1994a8348bf803a00b40a3943f013602744a289a7117e222c0ac90328e8f026c04e81c7014241c484885930e8e3eea50ac09b276e2852839cfab0b263eda50ac09b013e41cc83e8fbd142a424a915cd531261484e1b993faa38711c44d951b3a65a100a8d0d3db08193dbe4b68f5b813e02741a7c355069d3c967928f5b050e3dba8b6c037006a0c3a8aac6111ca517de30184d708e233fc40e85f6a29b15741ae8dd4a23f180c40f4a7f86be29fa887c3572a960ac2882c61307f6561a881c2b301fe4e5a098c30702620c4a859c38112d9427e30383d2a13b537c176508b8d06503cb1646518ca20c42827d5b3026529fe1778a7e9e7f182479f4eb9a8023ae2822c7b10f4d410e0ee9338a03303cc6d64fe9842a2192615c60118553f6e30a94ea94fb150c53e4fd782762be27e3c4cd0c8d3e8e3158ccc92af03e44ab433f8606097c19f4f9d8c1e3c4c65486409f231924a8f86409f0715ec8d24f6d8cf20d7c7624f4787020eba79fc22f07a5272e20389ca9e734aecabe4e578042395a785c2db28993b5630985a0997b12ec65e4e798d761af40e64029806e00bc014802106b259ca6b3c2131dd90b9e17394e4995358e474192fc994b1a049684ad98d761afc15848778aba21da07dc05101f50f1697f83c50109272e96484d325d50ce61b98309067126d656c89b5139530f62ae850a95d7027c16c8ccc95b3069c4e54a5da3aa16c48c3424d858e093246bc4a711ad28561418489162d2806073807e93eb0b6413c49ed895610722cac3dd0b29278ea6a89c293bf277c0d281a11fd1277e7ed81a7220927464e88fb893b3008c04449d3a09a068c82e49d1a0be068c82744259f6e3eb47dc84a704020ee42128ad893973f9c0d08fd6937708242538ad8936b0694881492b80aa40ea466c9f5045e24c23a3c8cd12560a0c4d84047808e0a1c3a380ac917722ec07149a5808201f24cecf3f02f605bc86d4995807a02a20b0c11702c1063e08b818e93230d740e6497582de4112173d4df05cd257e226948e92b700f403e4955803e2552446c30906750fce031803907e622324abc2bf26a6377a20fc20304fa107a4aac0350801253e01b80351acd252e04b82b904fa4d523d7c7af0e1525260838ed49287184c2cf493b84360b549c7493580a6052a490c01f0111245625883cb0501205e2d794650eaa205c2f2490b9df2103447cc011002e215a479c8f314ba079c57548f383de07ac50a48c98c0a1882461c3c5252d22de61e8620915701a40358324839318440e448a59ca20eca324c2dd04ad166e09d94d087a7166c32483d28b37166c34e489f81e253ec03f48978c4e173a448c49d099122360318240910714a44a1487da7ee1b2a43bc4dd0a0921be1aa8ccd076521a61ad94e290cb018c4904743a5ba195e28e89588adb18448d6432b8a4639e492a43238b7616bc8fa420b8576524a103c68925de4c3a0f8ce0103db181c6d3418b80ce549a0aec09f01360aac46c404f890a013a0adc09f05aa038a0a9c4a3077a102a06fc44d1cd501961cf86c0803723cc0c5806525ba054c0ad801b00ca037c03a832b0ac2195a00dc1ed02a6056c0ac801b1149054e294815282b70194038832d21b50196446820b10dd006e0f6815b02ba062c9b988430ffa20e43ef877f10761fac3c4877506022194347801b01be01942b088970db256ac26b923d06c621f4a62856d0ade20c428984a307825a2473181f1040e03dc160804b27050c86078807e8417242c0f683010316056428e801b01be50241b194be83db07b406f856083e31a04a1e41ed90ee062c00d80d300e214ac0f687431e8e43f40b7914d03fa0e8c36c41ed911a15344ad86790a5655749b9883b10861ff499288b70aba07b41ae81f10d8107b644680d3065624ec0fe81ec8317062c1058321064652bc10545d78f560fa2191c51d26e620e492680df0ace01c42eb8323129222aa2ebc51d01be159c4af807500e63a648f991930c2a45b42e98954864701cc44194608643082c0c5851d064204b44ef925510761dd482c894a8643062c10589df01be159c28e8891064249540ef92cc8417082c479432180e23ce4190906702de410a190c16b02ea42ca105c5d701be159c446832d0415093e34392ef28c1082e038894912b5062e19080df0ace01d4039807110d2227c33e88c324aa20e4926818b28c23d1c91591a121fa4a2419182c70a2245b408981dd02d6057c105824e8317227c43488c30642037c2b3818b00ea01cc038806f2456468487e8f9d213e3a6442c916d094e104408981dd02d61edc950816091874a7444fc89f118614ac2eb48c38036230a44fc32101be159c00d889f11874bc44ec489f80ea) (q (ReplayFast.packedGroup 6 0x3ef4849c457210715ac7df506f804a3f0a833c06f020a038a82bc333033e066a82ac1d7057a1ffa828c09705864f7a063c0c70196127c24e84a11f723eec7e08fc50142245465e824d1f6140d62578e24a06707547e8c1d31fa13f962d88fc29fa326d47d24fcd80823b8a7aed43f1f49168e7d78fab1f620aac13e8b1e843f087c10d8faf044e035c0828fb1055609f47ae84511f86168c8398b1e9ebb00dc95245e5875a3eca2f1c3b91db2127c01285e31eba164c7d880f90bca16c47d682dd1f9a12d47dd88912492013a7e6c10300de038a7e4c0f300fd17962f2840c9ebb178c0378815804a32f47e045e39dd23efc3b68fb707723b647e280090b5a4dac7d887b90e3a205483985e30d3252ec7d94ee98206101c25f851d1dd211840464ee980ae4a1276cc42f0856108c78e8ed19f7e1db47db4e8584fa0ba2726c5ad1f6e41cc213936b0bcb59442f24e3b812e54726efcfaf26be3e9a464c107119210840fa48c9919203d43928fa891930b2425385bb1bbe2094312876b020e01bc171890b05da0db47da8fc1095a4e144644ddf8b76129c9ed9433081a005c8cd48d781f20b2421788d699bb11f47db48c99f623ebc7e18fc1057208242d8824b0eaa209c00484a71f7a12b4464462199ba3ebc9f78755104e18846e3c5f31aa34adc7dd4cdd896e01bc9c281031f5207549b18fa4801f16bc4bc8097012a003c7d78fa71c9a0d1c16b827b04e925e615d806b10ae3a3c9ff81ff04123eac13d8faf06824d6c4bc834315c523062d7891b118117067de85a90576246c012807705c638cc7189571093e12847dc8fc51f8201d41268fa9021e39c47da88350b823e9248dc003001e246a126c5a9096e01d42e58fad1f860aec012862b0632038c7de81031e3a111c66e824d1f75337604c849d2ae109367e181031e3a172c7d685a91c6638c46a88fb50b823e9466e831d1f6e09349b68ee09aa312dc7124cdd87864a5a2e0d43f024a048c2e0497b9f4a4ebc98a48c98b763b44312423d9f86002666e8ddf19ba16b421682bf01f2127c03682e9001210343dc93db102a1fd42f285e91db218944648d69109621743cc92bf27be0db49904009857e03e466e82e90b5a10b424f806d0022002420887b927b620543fa93df0bd21894464836d27f1002600882bf01f2337417485ad093e01b4004882527be1894464868706da4fea004c3b91f6e005c00482bf01f23374174827b0b5a10b437e9433102601fc12585e51e3a3eb42c68057047a3eac13e897b1f5d3376216876b27b64dac1db83bd1f764a5c7e049b5a6c63e9a131c0e3197e098c75648b5936a22d2648d1371e9a05cc8554b579aa2371a555d243195528de0b9817902f640d2501c0ef2841279e4f3828304fa3f324f3cfc904fe42e24f1d3b7212526c64d8909b09123ef24d8c48f090a3eea497c0f31c762242492c3b926d5243e01184189203044c6e248fd9dd219d433c854c91c7121444885f30f9a53b423c48d980c6100a448c4851121231e16488d691830b24ab848bf8a6a2daa459ca21027a2812454c4b90501228ea4884c891370b149c54897842e08ea445c1012151220644588808aab13549368554911707bc0f38aaa9103286c0f58a0490d70da49284847992233741b28d208fd32c4c5af470b8c0e4b0a306c60717e117d621784231f1917be082808e8b2304140464353803a00bc1a9448b889a167a239c66d0cc6225a142d24325e648fa012c5f5005a0074423819f028e11cc3f48847026a009400e802d033e051c2fa847310d626c4068809b0bde079ca9b8fa9050a122c2c8860d0e1620b49418f2e8b230074017858d0b2208fc82b45ef826a17bc012486b804a150c3f4c89b111611c445144738142026c04e84730fd244240d38fde908f17d4012809b013a211c43581c71eba3abc0968359115222041818269260122a60128543108d21ae4358531118d211e2fa809b013a22cc0e38f5d025a009413495368bdf1fa44d885ef2a6d1fa6050809b013a11cc8284733826a54da2fac0d103fa07dc81985f501a207f482482688beb03440fe9049005e007411c88d903ee0d742fa8901189e238a2fac6770c1e168433386c10aba23f443988e311e20c0ca1845658136027c74243538472136a134c925125d08464f18e88804b0d4c4f583531152034404d809d108e234c0128211132607f40f781c71fa204b47ae922a842341241a9884711a60d7401280db013a3abc1088f5b07460e042b2911a84230d4c4c18025126227f43028b56804b0d4c42380251306234c454809b013a0c0c10881c71d5e3d74096835d1262264c0f7879f1aa6243a108c0d103fa41241a9884701a207f4052802591a6036c01280a1013600c400e809f013a0ccc1ac93032caa589c757895d05fe0d8c1c083a50746280c2b2930f040e47048fd90132362217c9d1827f0aa61fa439982110bea1d7c134484786a622a40f380d1033e07dc06d802d003a051c09a856120cd1d1e2388603146e15521a9c35301b600c414080db00620d4c952835301b6009404d8031005a007404f802f013a28544a68907108e279c45e92af2caa114c778814b0cde0e8c1d081c7117e3c9446082390b461d1a50ac69318712516141827f20dd1d1e50a874692230d54981490f8136027c04e8fd1066e3f92484c6650cde) (ReplayFast.packedGroup 6 0x44417342c1906a3ed4138c6d30936159a088c2dd05be3eb441a8fb4804f00d49758fb9004e126c96840279f82009c56a88e8804f4bac7dc94291f4a170c7d68fc1004e00b408881d503ba3ea47da810329063c747e28ad506323ef446b8fb1278e0e94a27411191d6170c7d685c51f6a4bac7dc8fe50b863eb40888fa728523e9403482c1006638ec42b8faf04020d1c9ad935f1f5609c413d839126aa3ec22e2d2eb1f7250a47d285c31f5a0c746e28fc50b8a3f9416085c310aa3eb26e2c5c31f5a4bac7dc82c10b7623ac42a45c39f82170c56ac0e10ac123e67128fb491d73f0401a8099252e3eea474c027005a039477480e3095a3ef22e2c035013217147dd418d9fca06322e2c4b52ab5063677c88f9082504467e088eb1f8a06347da86d3005a04447d88ad5004e23a424180e2831b04447d885c51f5a50a47d2831d031904464758fc50b8a3eb4a148fa503b202549758fb905820444013802d05a64b3447480e320ce04240868f1d1f523ef40b7849f1f6637147e0831d24563ed2474c8eb2585063656a8fcd0b8a3eb40198e8f11d206349638fae9d1f4bac7dc94291f4a009c016849b093e038c7de810721ea3c7441a8fa895ab3f344758fc50b8a3eb4a148fa525d63ee401a80e105be0b647da8faf063a4b4447448eb91d6038498c48eb95aa4bac7dc84a70b8a3eb42dd94291f4a076404a8069058251b438b8b110f764c6c4758fb11d1e466c78e8017000e104c0ac93a091d750a47d285c51f5a4c6c7d9831d1f6a4bac7dc84a703b20b0404a806928da1fd42dd88eaa6374bac7dc84a728523e940ec82c1012a17147d685bb10a92b56013802d01ca3ba40718fbd095a3f022e2c5c5006609520c6d4291f4a02540ec8111058201a4a368243297a4e446da8379031a3ea41c88ad491d350a47d2809503b20444160806928da090ca5e93911d160cdc561819f1b6a0e440fc8fa885cf05bc17345c5a8524bac0c085c505ba170a2e2c8e91212173c336812a824f049c09485c4a63315847e04d51808624bc6a8526d820649b40b88fa8a62b114c22693af1f86534c7db43218642001c12452f38b961912977c91b10a94bae95e8fc0a5cf12dc7e04e8f9f9a16ec7478fab047a23247de48c191823f0a969cfbb0b522452968c4a32ab63eea966c027005a039477480e3095e3ef22e6c5af1f8517162e285cd0ce54b1e199827885830b0415b85c380664e3a225c5c308950b0615b8027005a00cc7d682bb05823ec47d792c721c609ca963cfad05924b0e7e292bb89763f022dcc4a1094e12947de8fb91f7602842dc529d888e3f0a8d0c4a105964f7a4dacfb503ba3e940ed89b48bcb3edc7dc83b9093e01b405084211dd212cc94e8fc50bca3ea495d806f020a419caa9870505a23eb47d78fb50b76075c8d09050a57712fc23145e5821217940fe529d896612fc169906708c54a2625c82d320de419a027c2bb0402092c3a687a91f8212e43cb954d254a3eec7db83b7009e3f0a942c2d3289105ee077817b00f909961628264a4e3041c046526d9f8639a41e583c31f6e49b47de89b10872297a936ce69020e2762933c2b7057e419c7d84ee981e603dc7744e7b884639ea460c2c911813f4611082789f9b03d40788ee99f52040c78e4ed1857e0bb273ac4a7094212947dc8fbd1f76114c3cb42e79e3a3ed41c982bd01de4a3c7d582e704f609f47d7821b04e5393649d80971f5d389e31d8fb0904f01d401280e3270a0adc16d82d11f5e3eb47d882091c4e092c3aa88271b8e39d24d2c0f3031523fe26595528bc70b147e282b91f623f444d240c5818a16a432440c5818a178c7d893451f9a3eaa2f1c2b9081f24ec7d7410382063ee42078fc30bc63efc7748fbd24de3edc1dc8725250a41cc010801f02ca3e9428788ff1e2a39347e248ff9c0a2e6a081cfc3081e01bc0818fc1004a12dc07182dd2aa6023422a8644902f11544ec9270902b115472d440f9f5a3f0c08188151f8a103c7d8871d011a4a0c7d5842100ae205a207c40f1f723f0c081808d0e4a10842288fab102f41cc40b48159f5a3f0c08188151f62103c7dc88ff011a1c9422890732d3e168a207cfc30bc63efc7748fbd24de3edc1dc84310b620aec08192830e4a00ec7d590730402103a2f1cfc30206252404687251f7a115c7d585e31f71205603788151f85178e2f18ee91da140ce210844108320f0c7db48ff8972040c037809f11fd389e01285b10b5e3ee47138fc48ad31b0c2b48fc09fa3025c2e58fb900da039406b80d501a23f4478e81070206419c7de8fa91f62127c15c827d20664ffa7e8c5cb1f723f0c0728041086a01fc37c87011fa21dbc7d8925185723a127e8c10d1f7a3f4424f84a11f72172c7e24fd182123ea407280d7012e3f4416182c51f6a3f14924ce251f813f4603388511fa21ffa4d2c10d1f7a494407281051e3a04347de81091f5249247d680d5134a3ee49338252934b04247d481051e3a05bc0ea809700ce04347de80e501ae10bc4d28fc10df21bf43ff9051058a3ed47128fc4a4cf00dc06b8280a4a3127424f8fbb122a3ee2924c09702de07541608851213212847d98fb51f823f14915c3a11c4547ee0b78f5c9c330ae413e82e71c32528a8d8c2e3097e077c84d810ea21305ec04150b9868e55ba855d3471f55426e0818fa9020e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7743ff84a701b34adc7dc407380120b547d782dd1f8a00447e6800d1e3a3f0c0398fab1c1e49442f9876b1f761bf423e8ee11f6d01ce00880091f86003478e82b701c201cc7e68027042603644328fb71dc21c043b782e904f64cf4aad40d9842600440068f1d00120b547d782dd1f8a0adc07080d900e6009c7dd85f305823b847db806300720f0c7dc843516e900260048fbd00e63f04256906f01c50026039801105c63f0c01280e301ba23ac0048fb881bb3f0c00884bf05c603749798fb881bb0044004c009258500467d880111f8501c62178fc880df47ec7d4404f840201047e482330e921c02008c0110b52087c00880250b5e16c47e28fb905a60aba008c01112063ecc008804f00ea01cc2e980dd24560e84888838c809f003478e80731f5a01d47dc80710b863e940138fb5058e07740379099093e47ec7d98fbd06323ea2008c0111f8a00940068f1d0206056c7d685d30592013c38280e31f5e171416893ef1f6a4e4c37c823d010650a47d293af03ba0c7473a92ee847b003478e844108923edc7df954d1f81056e012800d1e3a554c9738fb9268a3eac2e1815a8207040c10fd51f1f590676997825282b7003478e80411dc63eec2598fc0820700447e2800d1e3a0b2402787051f5e17149f793930df2040c7dc84a700dd040e0068f1d2066003478e808300fe010ca148fb7275e0f0c2278418809f0b240068f1d0936013c03792e71f7101be21a86ec809f00342e24011804a0f2a006c06f1f8600940ad8fc5033a00340088fb105a618a40714011801a056c7e28fc3004a01bc10f82dd04790036497819d02b63f140838fbd020a3ec407280d70b52013c7dc8fc302063ea47e0800d057a23e2006c1d5085a127c036800d0f621ffc008840c801b0754216849f0ece1f2c40882ed05d213242f481ef0c1657740068410833b013c7dc8fc302063ea40ce8fad0b6210940728105020e3ec47de82bb093e10b4a149505121510967e1819d02b63f14012806f043e3ec41e5c2d3047b4aec071421f9f5a013c0ad8fc51f860094037821f01c612bc11e8fbc843f3f0c0278fb90b62056c7e281031f520b6416f8faf1f6a087c9f743b780ae4a0a0cec15b0c923f12027c04f02b63f140ce84b921361072027cfc302b63f149448fb1033a041c7de8fcd004a01bc01385a90b963eb415d804f0ed61dc4a1987d1049607fc1008fab00aa00e41bec3c307963edc7dd84391121013e1be8faf02b63f149448fb10b963eb415d85a9033a041c7de8fcd02063ea4174827b23620edc7d5804f21050ede02a94c086fb056c7e292891f62172c7d682bb0b5206747e693ef28661dac7428fab00aa426c045419d82b63f149448fb109723f0c01281031f5201bc07182b705ba0b6416f8fad1f5e3ed4104819d0b52092c10fd4330ed6213a0cec1031f52056c7e282df1f6a075c16c8faf012e4a247d882dd1f5a01ac15b8fcd033a3ef442787670ffe12747dd83cb1151056e7e1802500de009c0ad85a90b5e16b47d68fb904b23ebc0ce8fbd1dd2128410f8fab00aa084c9e9803901aa0edc1e183cb06fa3edc7dd842111c5087e7e1815b0b5a3ee42d78fad0b52109406a821f04a510967e1815b0b5216b47dc819d1f7a16bc7d681031f52424c1bec08926d2243a0cec107102d056e0ce837d1f7a49bc4a48fbf02b6168c2128faa8b470df47de819d1f72129c7e1926f1f6e109c1dc840d0f722c442f2815b1f5a041c03788c91f62168c9f78fae8b47132c382415b82b609647d7951f2a323ec41558fab04fa2c820adc19d1f72129c7e1837d1f7a49bc7db8427077210349ed806d0c2a040c7d480270ba6056ca1f8fa5268a24ec9a381d51f623ebc7da8fcd20a1056e30a819d0ba617941be8fbd24de041c0378e050b46132c0ad4621857e4f7a2d1cfc306fa3ef493790730bca041c01288ff0b4517961be92711f790df60ce8fb91f8600247d885910c423efc0ce8fb91f8600247d8842d1dd211747db897b27b63f043e785e506f91886081856b1f510df64488fba833b4b9c7e18025033a3eb41be8fb1020a554a1bed635020e20520cecfc11f86009493381031f52067406581d703a63ed43108fa6833b3f0c012926702063ea40ce8fb11f9a0df44278ad51f6a3e9400784a11cea3ef47df845524d90df60358fc3004a01bc013876b0ece50cc77b824b28ca3eec0ff8fab0796015401c419d9f860094933806f020a1c148338faf05a23ed40ce831d125d06769f787510f2a009c712874d033a37141be474da7de1d349f8820906ce371c1354e25804e06241bc8dc59f4e0ccc9994ad5804e50fa4bdc49f084638ba11ecfb9047a4b0a497d4291f4923ae7d88fcd097212c47e28fbb04a6084c10d8fab275a3eba474c4b7050223a47df84451dd200dc1db83c307963edc7dd849d04b23c547d788e31f8923a6aa6929d1f6e2454021892f1f75226e7e680270dfa020ca1f93ae8b8312fc7e685c11f85215e7d281dd12f520d69e48fa68b8b3c742e1c0ef1f523f347d88ee91f7a3ecc18cc3ad28310b9e21a936a858301cc0ad8faf0e021dbc37c87a500ce0094071955305ba0b6c7d88fc51f6a3f342528ef71da20db444d4271821a4a12088cfa91e3a04441388e26822341bc08882d3082d09c603982c11f5904467d48f1d1f620b047d682711e3a) (ReplayFast.packedGroup 6 0x35403780050df24e4c12480070eae01fc7d88e191f5e092ca148fa500f24d7c12381d91f4d001ea148fa500063eac10080050df24e4c1248fb300de0024072800d1e3a019c0b781551f521ffc1d18078800b000c7d5800d1e3a0104a148fa50012039406b807b275e05bc7d490f502ca01c403a8fb6800750a47d2800901a6003478e8027000605bc7d490f5000a1be40b28fb7000e1d54a1987bb001e025c04c8faf1fd23eea007c00d1e3a0024a148fa502de3ea487a81651f6e4ebc072806727be040c7e0954d1f7210bc72a8070800f0024a148fa5001a3c74001816f1f5243d400286f902ca3edc03180070f9604247d8806f275e039412582490b5205540ac80111f863ee4007837d089e51547e24007801a3c740b28fb70012034c068802703fe001c01c807107863ee2002c06f001a3c74a148fa500063ecc0b78fa9074600240728067004e38cc718939300f21ffc0aa81d904921b947d381ff1f5e4f249ad834103660a7c36040038012039403f8fb101ba0e4484e800901ca003478e807b02b6000c00240dd80fe3ec403794291f4a00240068f1d00f200140ea8fc11f5243d40ad86f9272603747dc88d71c463f1206ec00928523e940ea8fa921ea035c06980d1001a3c7401380dd031635447db418b80c60f0c01c81ff049616a472140dd801250a47d281d51f5243d47e0800d1e3a10ec22280dd1f6d056e00494291f4a07547d490f51f8203940068f1d1b5a020c7db8ed9088a3ee406ed54d1f7d001603f8fb128523e9400480e501ae003478e80670ffe4f7c9d080050df250cc00380830496108420485a9083a3ee203fc06f1f660e840398079812e02546ef4073a8523e9400481091f5207540868fbd01ca035c0068f1d00ce1ffc9d086f90086020c0398fb7085e3efc03acef11f7101bea148fa5001203940068f1d1f6a07740378fb102123ea40b7807f21323eb2037c00901ca003478e806728523e947da81dd01ba4f7ca1993bb0ffe1cfc37c80d700de3edc03f8fad063a426442a832100ea16a403c80711c863ee203fc00d1e3a01fc0abc0411f56084c00480d5271d01fea148fa51f6a07740068f1d00ce002407280dd0ffe1be401393a123f63ea403f90f480df003478e8043001203940068f1d004e059403d90f500dd0376a148fa51f6a39347d6831d11b901fe0068f1d0012039494e807e80eb50a47d281dd001203940068f1d00ce009c7de90f5021a3ea47d88bd5072636d47d39057140501ce222910880230024072818c801303747dc92e700e603747dc807500123eb4008800d1e3a50a47d281dd03aa3ed47d493851f5e055c0aa838b0325055e06e8fb9002200247d6807328523e940ee8fb500ea4e147d782bb1f9a055c37c870127261dbc9f782e91d0a16a413d8fab267a0a020abc15b1f7a03747dc800d1e3a00447e6816501063edc2108e5880e7056c7de815701ba3ee400880091f5a0aec0068f1d1f9a01cc7db80430876062c48d809925a501ce1048faf013e055c06e8fb900ea00440048fad0576003478e8fcd00ce0f0c03993df01323eec25880e305b23f1411e85a9123610843cb423d80123eb42e6890480e703747dc823d254a08f40ab80dd1f7200440048fad1f9a12c47dd8099083616a403989791f6908260ad8fbd02ae03747dc801100123eb415d800d1e3a3f340338097041238ec9ea93df0b521d7c3fa86fd02ca3edc1e1823d2626515420c8fbb1f8a03842f9895704d6188c1c883671c823ed211ec00d1e3a00440ad8fbd0dfa05947db80dd1f721084227889a82cb010c21d8fc882b7055c06e8fb900ea00440048fad0576003478e8fcd00ce12ac0ad8fc3004a038c16c8faf012e05949ef8e3b0dfa16a477092751f6d05960ad80dd1f7201d42558fc3004a038c16f89b482b7059406e8fb9047a056a10fc1d51f51056e0ad8fbb1f8a03747dc84ab00ea059410f93851f5e17cc0048fad02ae004415d9444847b16a44f6407382ae00440048fad05763f34013807310a9087e2558fc11cde1e142b341659f8a03747dc84ab02ae00440048fad0576003478e8fcd0842114c44d88c11f861dac41285af104e3b44312836d1f69056e06e80d882af03747dc8075002200247d682bb001a3c747e6849b2852055c42b93af1f6a4e147d7821f1f7a056c0b28fc524ea3edc021807b0df23f0c9c985af27dd087e7e0801100123eb415d8fcd001a3c74a14815710ae3ed406e8fb900ea128424e8fc51f760284738416581ba3ee403a815b1f8a12947dd849b002200247d682bb1f9a003478e942902ae215c7da93851f5e16a49f7879727261be498a415b9f8200440048fad05763f340068f1d2852055c42b8fb501ba3ee403a906f1ce1055e7e08e751f8a50a47d280cb01ba3ee40088fcd001a55347db81571f7a114c088824d2789055e0068f1d019603747dc801100123eb424e843b1f76170448a4155804e05547ae4103804e055c7ae40dd9f8203749458fbc81bb00440048fad0576003478e8fcd085e127c7f286ec80e70c747ae400980120b7400896310012004403982b705ba3f1416a8faf05b63ed406e80e11f9a040c0ad8767109e0bb47d483912831056e3d285690c45040e16e8fc5094a3eec9bb8fc081bb003478e8fcd0842025c03380270be63eec23e8fb7008601fc37c81651f4a)) (q (ReplayFast.packedGroup 6 0x326a501cbcf0d1e32da500c4d7182e24a2069c4c501a5279e30396748dcb042c37245218a42568a123c55d048d17d621685f4936b0d74a9c499d894230da47cc35d18a1232647c878488ef128c23b465b88a6232214fc65b053d265624f8e7a84c34e34130495b81ce256a0e4c2f7039125e601e8a008de300c437848e38c22238a497c1011ddd2496356891b8ac6187a48bc6112645245610a8d70921f0d64660490b8c0e391a481c60518b123fe304954091f33d2c60f48eb8706327a474c16d1ea91bc600e86f091c70d6c99846dd86aa1b7246bc5e12bcd0f361e183cd0a1523262558cee918303f4777489b81fa54ba432c05f262105860ec816090af09fc4ca485580d20774a36485181d654521cec39d0d8120d60758c48904f109c49248258996183c31484152c45205e9ec91ee853f19843378667053d20560a281431805204616d825687170e2c3c247f587c614d479c47d188fe0ad23e5c6111ed91f0e1b2874883974ccc0e547b984a64fac2c285a08f5f190431f93450f4b257c2e9477185f61dae3078fc6849f0564127475f8c220bdc23f93308c331a4cad7949b0c325382233c4691c86119a127c3730612093a3aac1eb04211d46ad98869097e52223a6c1ef0a6e15ba3a4c30910651c163438367293e53543654701830e206a376c67729ed1b96257800e8da718ec1d946499fb6191206ec35b01b9189692f8259069513c609e84f0852b029c92c82948b13162413c4623856a0aac1ab89f48c43182c40f45fd8a5a29e22f2c50125890f6e1ed89e71f950536779814c8bc745b476042c182b20b022e6c38923b5172e89490c502de3da21f0c3e10db11716341947e8b870d547a345c1861220c22dcc49f0991168e02483e70f5e02aa2cbc82f0d62201c3be86510b2d15a698e92548aaf14a49b945078a3e01ba25cc36728c112c66bb85291ab911fe11d823f0c22531a212c6d309764b6220fc13502762b7a207c5271c150f861d883af197a1b5a19dd32110ba1e243f5855706750d061a0837d17010f6e05189e7216e0a1c86543cb814609fc43d43939d824a921c5c2db070d0df69f4834107b62dc21a0c3e127d10cfe07e80be864338d436c431986ca0dcc68242ed866e107a16ac0d103f50b2617092d906950abe30386031c0509ae08d8196849b3fc424491408493016470d4247848e09346f38249049a363c3018abf0a3a151c54682af1ab9093655f851d049a366426b8a7703ce320c96d87e30ff615ba126c249048e2afc126826b08e20b541648aa285ab151c53482c983ce3f52135ca991bf509361248603157e147412682af04d50b0609a817d18024162157c1e7098a245a14fcec1083509ae28e8a97153a135c49485fd262d09361248abf09fa1aec12684c51ffe2a5c54d83dd01a5093628e84c503ce2eb4238959b247909261238abf0a3a36a46fc8e090a8e35d45508de5098a079c26b85730ff61f8c96d8cb4848f2afc1238aa103ce09243fd883d2ab1092628e856e848f2afc12382491a6a147434f824914ee147442187fd264909262388249152d091e55f824d048e2a5c23f8a8c849b091c124c6030a3a1cca123cd991b1e29dc0f393e0847b14d478b421f8c223a82104c347249d06ce30386011b29066e3008c0a83270e04532418d8c220bdc323418b8c22191a0b2c0350046051a088c5430221056e29a8a7c82af028425980e2800b00148048ff704fa40120aac6bd075d044629585371b65042686c908902d63dea081c1031502147c54541038a6a559a072ca6b0a6a29d206ec2f7075d03661ae83550335034e3018471147e24a2066c99d1921031e1818601045e0cfc12f9541034a0c52062c60b2c1d01fe30580a72c2101ee1fa85090cda540203cc71b028101d62bd8c1880e70dcc18481590a62495a038c55d0a0e116461e406f89a60f8c27440418602166c41d924a804f49bc38e864680230d6435786791d89003e16f80e2801b03d4310400986ba0eca003c0531d55001600291a90506456a002c28704fe455a001c00f1f5a50a47d28003001200149a28fab0bc6103a002c00f1f5a50a47d2800d1e3a001c7d4816f0006033400480e51f62043c15f82b9000a3f147d78fb91f86096406285a91f763b7466e400f8012000c1638fb505923f1406b9248800f000c00481091f620af47da82bf1f8a520c7e0400580060ae47d782bf1f8a0aec3e18fac800700240698003000a031c87a4005800600340078009021e00147dd800701b10016a148fa5001a1294002400f8006032ca148fa50012039406a800d1e3a043408485b91f7a3ea47e2800f02de3f047d68fb3245642647da400f800e3ee40068f1d09423f047e285cb11d1001ea148fa50012003424f84a71f7a43d4002cfc502223f02001c06f28523e940068f1d000605bc7d98e2b1f51000ea148fa5000e087c004800702b61be43ab94291f4a07647d3806f00063eb400280731f62039406a800d1e3a009c0088faf001e42aa008d3c903e64d7a007c2031c31001e03780031f5a001400480e5001a3c7403381572741001604b80951f5e42e47d3400380de50a47d2800901ca03540068f1d004e000c7d58201000a1be437f87570e8a3ecc003807f1f6238647d7800f07220e8c7d481d5140621440cf80951069003e0068f1d00063eac100800901ca) (q (ReplayFast.packedGroup 6 0x4dcc41d87d509da164c84b44eb8c160a52258c14302210c56269813d062a13aa19dc5291d310c26180906a80e714c42588309165a2bbc039886b14c60dcc19d486b9dd2293a298c4b1155901ce92a883b0f1201cc4418373111a061c298886a91073324b328cca80e72b5c505807315d915a635d864089630c2432588830ad212c491d8529198e355c56d860106e64fe22b4c8f724aa20e49268a6914d62d0a298c37324aa20ec3c485692c82398c113853117ed29a663692551072493441d867d29d635a49678615051a2f0a47bc55d0c96333c6b78c731aea1a0c300857b0d3e20ec2e084d111ed220e45f8a6915de220c92a8839249a29dc5b64883861229a4577868319922f545eb836311052f5e4348bd697ab33140ef8eea95df192c5bc4a698612192c6398c6d24d2495441d8a6906c635a45e1886903be19f47758c6694d3192c577453184b60722184c64b06322f54184853114ce4d3a298c64b06322f5429883089107220c66345319972293c7748a4f248620e43bf8cc702b24a9a184c64b1a0a333c53483090a623572184c3090d06502481681692881357e29e8e2297ab192c18c8aef98e6220c634420782b2081a435caef1abd0c664358c5510d60c6465c486b97aa0d944358c728c97192c3a0caad165a28741608b6c8c97192c35687cb02661d025b7c22104ed1d063258b710d5a1f2c2ae8b15045e2d0c5968b6f16da2dd45b483030d1e1d024b4c60112b120762b083208e83097c2bd860912d211c440e87412b1d38d633c8f189c671f2c0994d479c6638d46a34ef5830e3282774c531198d0b060f3852b0581200672c82aa8f3320043cc85f89dc727d41584ee1a852437a0f1c3bd03c53b661d28c509d97253c1878eca934f269c65d4e3b9c761b626aac32d0769298e6b28a630a62355251dc68f14751e6e1b281ef0f361d225ebcc472c822f5a768d363041d377e8b683928c97192c5b549b587023d6c4da8cbf06e21b6c256904e8de70e0471d95aa8aaf521c37985569ad71b5c3328c909ab31a04a3f40bf81fe02fa325c64b2c9a192c6b58d5909a657d45b44d6b9aae351c2698d6b24ca357a00dc01b1bbd044600d8110993f006c64f4e0580363812432c01b10c9314600d8c509543006c550481580362052372c01b0dc90f8600d83e082af006c0ab4271803609c2007c01b001d098e00d826294ff006c53f4ec58036491266bc01b19ad32a600d8ca89d83006c7ce43f380360fca43bc01b10ed3aae00d8fa295d7006c5754ea1803659ca177c01b05dd32ee00d8cba999b006c6664cbf803632fa65ec01b197921be00d886e921f006c4874d0d803634326e4c01b1b9130a600d8c289d1f006cb0d4e85803659524e7c01b139d3a0e00d93849cf7006c9dc4e7580364ef2738c01b21c5396600d8ef49cab006c7384e4d80363a0a20bc01b082d391e00d92e09adb006c94840e38036038a01cc01b0071137600d84dc9a87006c923464baad235b47238d430c0e0f8c3254e4789a6391c6a58e332bb9391eab495f49c8318444644e3bad2a1b5a71ac6031ad5356eabb94869ab3350c6ac8e271aa9192e41093f30fae192c7868d5a9c67181c3008d489adb35b46a38d6b0c0657746ab4d6183ca04d46b04d5b9a96141c6ad49e793ce55f2718c4d502760c54b404e2f84f227d416b86d68c1b18243064e2b8bb62dca713c47107c6135496e851d224259c43e94e2586b60ed2624c0c1137201642854a6794ce3122711c13b2879325e1aa8c972359131e263938282ab0e3c0aa4e1f89a6223a51dc159060228ea70dc6131ed9082e251820a97bb0d945ee923e9c330d7c15648238a52208a3fac6070fe9383e303947e9c1314046b14e0599760f826f9cb77176617745dc45f58bea3e6c81c9228921319fc3418b388cd719bc332866b0ce217546f9890894f30b5c53c45f5a56a17d47ca44efa5360c4c32984ee9c0704a470f4dfb8c2a32326fcc55d0a19379633086630a8e49f26efc679023a13ec4324dc78b0a084c2d041a59b8e06940d190629b8f000c0d08fee92af12844ab4dc59b8a403c07c90069b8b03ac07691bc9b6b40540d3913a9b5b09f47f94d998daa0e3a6c7c48f0092108c1dc897b208a0fa26b8c09301323f7a253d1392026068c88d416783aa059a208c4a7082135461ab834a849b09348a44a3f8d0228fa088c4dd0a15040e08881029a6b135c68b43eb89ce01341f540af815e1f3266ec055047d330627d928c996b016c11f48e791ce3dd264fc09f1e01000615d80f10002227a64dd31d0d3532461c08c8386aa0d2a63ecabd0bb62ae262cd20f064646524a2c9450005314636b8cbd0db1299eb19852b14cd2a863098aa10aa2273a624d633151615046ad44b389664cd401a955a986f199433785d0986b31f461a86051c01307e3038b16983317742bc8594982f149c26b949498170d7c55e4c038eea2b7a600d423208d2f564358cce95bf1fe486848318aee20c256ac1711e552a86550859e9547584c5af4aa1a48a08dc2d3433b830e0cea176c0f105d92a7654e81351fad2a76540813d14252a6e1b28e149533437c85d859321ad2a5e8348edf216929f668d86171a390b0e16382c323010e5e0d08396862b508c18a4a798cca197433586711fa1144e26b851294ef0dcca304a6b86e64c3a51fc6830cfa) (ReplayFast.packedGroup 6 0x1cc35c87338a8a136ca988a3f044e0f544438f2a8d73009435686951192189c3c286b907062f543228e47082a220c2398f0a8a8b45c457785de8a4733dc1ca839906ca2952195cb2b1681097620a8560829b2f5432240c780e600940638dff19ae54c426d83d51372089c0a6825d0a8a2c5c19596991b390cae2918ac906562b12291c301133614e4291929b0c06308a2a2cbd3178e2f24291888684bb0974b16877d25c61ccc2a28abb0c0a2082399d6990d61151609e80032536029c274c605170909765538b3109d22cba063d171018e2c3c3418b1f16463e0c5e88b1c818f031c34c832900e61ccc28e8545100a097455b8301260204d4513425d818e1a6419480730e6614742a2825d100b08ec5538b37165e08bc0538ff28e674ed42cc45dfaac22b6c78640c7818e208412e92e3156e50d451340c79676031c2cccaa70e662862063c6b10f221d94410880525c614742ef8b31154e2cdc597822f0af6031c03f83110b320c5c594825b05fe0f540968355255e1efc28445df96fe2cda2a2c8db199d01ce0398b6916ea180c5968f1727690a165db8b3916422d341428b6080e7177c0398bb716722e0c34186031c4615147864b158d3e3d2c41d4acd85ee26d2324cf01055914e609e94248a5b32ec96c42959baa00aa03ac2272d4101ce03980750a72157414a86791b3501ce296869900ea14e42ae8295004a01cc2c086130aa2282c76a85c9044e372428e95e90c9114e614a85390a5a160476a8699044e2b3453395e8959b31bc6328c690c065772531c0fd056122fe6ae8f068c9331bc6328f03188d14e629682950c9214e46a38a628a7314b414a85391a8e089c6ce46498c9631b46378acd18e61804425924d117e31540f58648917f3f6c74e42958d32009445f8cd7005614b455684db044e54c41ea8d9d05292ab65568bf10c062fea556c6050c16352214acc6f17862b346328605052a3aec1718ef895472da488f8b7494c7192c5318aa306d2582455648bf8a5a3e945b8825d162917861ab86111d420ac4178838c8a5b14b42f08699117e0ca47d4802b1102153c0fc9633226d357608082b0917f1f6429645e1917e14b47d485e08e331c649e88f8508723e3a680d19d1ef610d48f748f7a3e210d47be45e18bc22cdc5518a630a7e412a45fc52d031a12fc2f08b370d0614fc96745399d3a18a40c688e30202133a296c53f0a5a136c11395e9004a14b466b95310d320f540158b0f154e37a4597452d8a7214b42a288f68a7317847d18b1f176218149da45318292000a274c0a7027a000a03ac07509b6089c2748d01117e2daa274c0750a62136c1139531004a335c30784e90a72148c3d78db118d237ec6ae44e980ea136c113953107aa009466b84e91a8357a459f44e98cfa13a492a4d01abd22cc2530d69325922c6c3028b9e8d932cac364488794c2194c4434a619e5a4952298c7d90a61272e1968d568f4b1e9431f48bf8a5a2e2a306c38f076514c66a0807580ea009446486b90c9629842f08b37171e1a0c3c291110d2a189c53b82db0d5a2e6c1a0944d139611ca03ac8bf14c6183403a85311f4e2cda298ca6324aa210c3fe818d097e355c3088eeb291221a203ac5e116d6298c7d585e1165a28fc34f8839249a3a242f085311a02134c03a4fab8c1a1f66a578d568c1b18343ec8b709f4f412c551428584be0a123ecc60d147e3e9c513460d8bc218345b587d916d93ea60128e409f4f17845308fa5171e0c04a214fa5965a3e8e2f08b369cf3046c73c4e77915239dc36a4f9d81fe3a327aec2272b9d016e02d805f03a13d562c0949b0786454237bc6f72a79273e01b803500464cf430989ce9a57208c6954ee987361b02505c01f07f63ba42e48677004a167c33686670cc2282a7a5c81f223e181458b426184c202127a3c14318793ce64408574939f00944e78ec50b3d3cae6078f0c9e4322a423144e990761dd4ae684e89dcf061477344e9a65213a278ec5352d31221e92a95611076221cb4c4f19915218fa78bc52916d93c5694b83d09e0338fc1584ef9897e4b52775c363074251cc6bf4ee9804a169c2d08e9987f63b1210bc66f042d38ae7308d130b4d388e50e85df145135d60fc8881226d085e10b85a09adf1e4c96a4d57a9fe0094693ce9d031a1b9406e4d05a5be047267dc0231151333e4dc80fb08d122861b395e289a313444504ccb895a18fa1f7c3ef1b913326303881e8c93207c9838f2110ba12fc171864898fb31f49358b5e98fb1a642ed8c7d1fba2d8251aca350bb6150c514415b9992056c9674cc993f64b3a0adc5db02b5331e34c85db18fa07ac5b04cc58bb6181c5c1487599922ed22abc8752bba331a276ccc509da2e6c5138557171d13b62ed8cc7172213b45144cc98bb62eea663c5db173933160ad85db1469235e46b8e2b11ae2dc265cc2fb0c8d1d7e1ad875e996b1a642a74c678a8614a45114261aa160982038c66d102a01c25fbca3f097e2bbc9674bd7a42a35b25eac4cb099a038a2c7c2af0b1e3682577c5350a522e2a576c6bd0c812b6e3408ba295af393431f4a87a1b205bc7bd4a778ba6174425b8d2694d30ab465a82b094c72de42f08bb4917f22fc530c5e10a722e3a527c67d259d282e432850a91ef29842f08a86910718a4435c4150ba514c669285e119f513b6269813b0d02)))) (q (q (ReplayFast.packedGroup 6 0x19cc1e484fb07fd0ae6049885084370dcc3a441e38a9a481a0c5c3851cf5047669a8d14822351f4a3f86810d06150c52340c78d761acc339811d1c0502be26b870080e714d42948c8480e312b42578d988003000403980af00e21ae40f14071800202bc038861100e6031c08883d7043617241fa829b05023f62088c0012cd601c4063818d015e1844039802504362a842e483f50536007c08882e305e21c74a4584690316147434f87bd108a2afc59f88f30f46148c695418b852e007c2f0411187ea1724322917525063c82063c0710d32272c0388073099a132c2e6869906520004057867900e20ae4088818b05c60a8caa38ee71d2e031c38e8073015e0fd403886110b920004716851d0ba2091a063c0c707f1062e0888073099a1a6419482b91c7e0004a8c80af00e209ec210844b07ea08dc0fc8881250644bc7f38f4d225244c4024818a8897031c2ed832b10ea3852088c073099601c40128e7100e20d5c03984cd05720004113966b099602bc30880250c920b84137856904362a841fa8a0b09be0444282812d0a3a425a1fcc32b18f90ae603980af04360a6e1fa969e843700040f1c0c70aad062e15d889e800301c4000818d015e18440398de31f5216a433c86990652086c1af855d031618ac14d832b07123b940f1429b815e01c430880110435078e2e381e284931abc71941e3a3b2184413d8e512372078c2c780f9230e07fc225421b80e200040c68fa903f21a6419488810ac644e20c5c0710c22000431f415b8ce21994a268c36800301c47d480af0d32056c000835f0aba062caa3832d010a355c1c4418b8c224c9a000c15b00e6133405780710c22378c000835b05ee3a742c78021272e1d7a000c073099601c40128e7102b601c47d48389015e18440398de306561a6419484cd0b5209ec21091b9031638fc80580eb00021afc576829b0c2a46ac1fc82b90a3a086c11f81ff0426179c8c3421b87ee017c28640019c7e46e4308827b0c9211fc49d80550001062e0ad80711f520e24057861100e6378c1958699065246e426685a904f610840c586bf15da18541fc851d04923a1c31182ab201607fc10d80eb230e112e15d85e6849300841fb8623049214320c5d1b904f6192415a893b1c520006000918682b702bc3578e3300e201cc26580251ce20d5c26686110c9209b40128bd4818f33145c08603176102be369819f00e2184413d807308421a6401280c7031a0ca40ad848b1542154400f803504aa120422580e109360f5c1c6890f031613b4113948b015e2cac4438d40815f47648eb900b090e03b405784c889db03841c6858d2d3e2bbc1ea966b0d3e20ec3ea84ed165636fc42344ed8842476c8ec918722ba11740278f74891713b40adc15b0c52112e01280711ce2062a105c05f038d062e03880c70315078e49d938f04260ab20adc0c7244201c2063c0710d32272c03986d300e200940ad8aa1006a132caad86990652031c0f18aef00e601c41af80251542132c26685cd0c76185403984cb099a01c430880252cd60b8496c82ad0cba089c34f8839249a1b246a041e380e2056c2a88073004a2a8401a84cb2ab61a6419480c704aa10844cd8aef03c60a5c140854d23e247e49049191235e0ef44dd41e388425a7c93a845923e247e4904919103c6458a063c0c70aa219dc30884210b521604a9884db091649bc22c866b1a861ebc31d844b15de47c48fc8f7d237e082c8c847af8c221eba0adc805097e24240ad499b80e22356308864090b3158c902458f93ea29a21fcc38906561a64194807307f235fc22c8b3f23a61a0c2c7400180023dd2402c0711f522fda3ecc6830cfe329a3decb2b10b1163e2c78f0c8e670d6c3088f0103911b4e3698699065e2bbc2a68d748da71f64038465d86ae00d400f8ea104da038a2e8ca3f0d3e20e49268b2b0d95173630880251ce232fc32045998cba19aa1fcc32b0b9901c62e8807100e60fe435c87bc87f301cc03883f90ba219e435685990da6183c78283f5100a0f5c33786612d3e147473389091fb212fc34f88430ffa3ce2369c0710f791666039807107f217443698a350b311b4e33c86ad004a183c78283f50ee20f5c33786610b0a5a7c65d86d71cce1ccc0fb8fd90d7e1b4a2e1c32d196254a42e14599a2e24ed42cc4883899a32e22e8c5d100e2242403acaef0d3e3c34441883b2d3257a43ea807514c1220e5988b0f16762ccc3028fec90eb176c66381eb156d1ae630780250aba3c141fa8a0b0cda3d1c76245d180e213b21fcc6b900e60fe4402851d0ba10fe61fc807110e90fe635c807100e60fe428e88050f79176e5af85db16c1201678283f500f61614415969e8f7b45c42ab47338c1e282c11c4599a2e2166235ccaef0ba1177e29a8c8a8ba301c43de83f980e259acab08b15170a182c591438b955e180c55d40c78cce060c937950080e301cc06383f90bbe04cc35c87850c4e1a54012838b070e174416880710c89177e633807307f237fc8b885de8b0f183c33b92d68a8b0cb41d743f987f2031c09985a900e61084012854519ae1a54313878507160e1c9b285d10ba60b442c3864515de55b446a8699065208ec8c88f7d237e45f4000454595de1cca1fcc0730d721514a98860f07f2136c11c8dc70f4a18544028883110f14d454148839e3a212c92694ea900b) (q (ReplayFast.packedGroup 6 0x12fc29a8b7c823b23b434e8841101e18545c2857f2b6a16fc2de83bf04020472274c0410896180c5ba800109b6242434e88430ffa1a646f781df1c0d112e00084db121251fc00084db12121a7441d84e908962c8a274c62109d12a5e35f82b49417282cb4c9121180a180c61645db8cfa51d4a3f883b152e35a460f413f8bb62f9409f4ac58a564c9254bcb1f0c162e02541c5f508c6192a53ccddb1bda38044948d9e82bb027c012809b000a0572538c62704b929a625784ad0db5299e6338a2d0a562e82435cabd170e029c59246318c6221aa3ccc7992a0529866888d3b08e234ca0b3d1bf23e244dc8f491f92322404486d82bb00da128c0b34a5baa3e002251ac68f1469097634a910104ba173a52ccb8b17262dec4948b8c8feb2d1c3fa8b448bbf177ca3e41f1ac0607c2110c6ad044238ba319c3830c65177e2ef947e94ab58146c14a538c22035417882d70c9128f6ae88dc2946b38745484a1b974a2adc5a58ef51735284e5098c990d1632ba509c68d0d1e3782507d127218605bc7b3410d821a133a505d6990c1618148908d9494134ccc5d444679822119a4efcc1b1b06029c57c49d393be274c0014a03a07e3d0a362c6c526ca1b5a4f3c94520d9177e33f86830bbd278e30386b084d707bc4f141edac0607b2111c9e7044609ac57149e784d64aba4f1ca5b03ce2ba2148c0a70521266e1c6834a87b70f6c0b58f2290eb266c5094817902e21d479d49cba78a27b431f49bb81c20e324d8d1030559269e2e28caa930724c412f8982933707ac52d4975abf24adc23042ab9fa20aaa48bce391051239e47390d48e2b074c0ea870f26ae1c52487c0a72481235e8a5842f228d205e54b817512e911162228817089210f42218f868f5f30fc90b95230f5d21be4378f4889a3289c2688a2c8347274478f842913be000c46b81a3209923ce4d889e32121235e82e842920bd111640b8445087e10dc7cd44459f1a111490f4887a1f24e9c7a24817902e221c21c843b1f3d221e7cb844124691b962b483b50dca0eba43acedf1e9121be87d843b21d51d263a492068f871f0ca7f4845908a3da242bd2a919dd214653396330da505ce8c881732189211e42385af0b6247da423d18b0b5a465a422d18b085e463a40bd2232436111c7c4427385e60e841398c82900b27c49ce83b28f87412469347bda29e3fe414191808f730e0c131431da3ba437418e91928e3303540fb45f58e3217d23d7d2172a251d26a538f808e031d6c3a784230ea517062e08701088e10e47bb47019f0210ec8f646c99a021b22311c8170c463fac7bd46d38a82149c54546c99f02480c21791f48d7339bc9e296388d3f2cc40ac8b8a8d032a2c0f38afc8c4752cc2118f768bdb47dc8cb85b1241d17069018f7b0882479a1cbcbe7072e519a2b2d45f189511a623485c0898f0f6426344698aee1692201c09f01360aca19ccfd30bda0ce2197c60528f908ce308943a827f180c5ec411d9d7a08ca027ccad0239010609f804f008214a4544413f827e013c0208529148d04fe02780010b8a180c50f404f8a8601060208b3b008228ac027804100021a0c34d883b0eea50d455d404f809e04fc00086830d3621143d1883b0f121dd4020832f2c5a2c8c5ee8b4e865f04cc027c13f00021a0c34d88430ffa20ec3ba80410d3258b41bb822708060cbc2b2804f08d2353c7248d8088070004341869b10761dd41bb80411726179c5df8bb118762e1209fcb630083010450c813f008218a432e413f8082188c09f80010d320cbc0fc913b03ca100a311c041000251f43018c56827f188c1af80410d32589c234865d0c0604fc63a465d800251f2311c00100821a8441d8b370c02207a268ca2113ce287a258c08d288e433460940418082000434c832f03f2220489d444b8c062c5a0f1d43f0e210106000844b0d320cbc02081e2850b05140a18ec4808301042ae84db096204cc31180010d061a6c41d877510720a142bf86eb09a24162311c041053632d20f1c0010d32078a258c69900820d7cb13846900021a6419781e2809f136c13d804f0aa20952234c35f0aba0a5414d8aa107ea154411b84b08897089c845404f8b1a1084903969f22ce46549b084591f02013c90140418d320cbc0008469008207e4225913a80830004020846928fa1a7c6be4041808211a4000865d00021a0c34d883b10721dfc3c481330c461a043e18b4a8cbb1a0c34d8839249a179ca3e86031b122c246d044698d061804786404180021a0c34d883b0eea0104234865d14b1107e20f8a1a88d30004300947c80830004341869b1076200c0208b5f1626540a020c35f00021a6419786c914b23494020855d08d21ae2364c0010d061804a3f40418082349235cc15921bd1a7e301813f14e11a0651e952d14a519ae2148f808cbb50d457246298c0a180c5e2404180823462311cc212a5a33822f3c6ad0f95178620491b48bb72f945ef440388062b2a016c02d0cb917461c089a68b9b235c6f9458f8d02280a289c6870a25155e07388568a6b14a465243c7878e3302291c0951ae10d0e1a18a788a0b06fc27f814889f73d6c43744ed86b6245a167c2cf0f710f2e17183ca899303d482a448baca63a82234d4771da1112e22581eb2af5112e57281ef141d100e0f78a0887ff489491784291f410186030840287f3) (ReplayFast.packedGroup 6 0x5a4706907697872dfc94145a3891e168a5dfc5cb1ed22dfc74f943e976f2dfc04645cb80ee077c0ba907728ee172a5c2c56b231d17a600085e896ff4ab48c94b758dfa25e25b8c43523292da6224919496c73c3c8c04b6183ae461c81a9192968b4adc8c6431f9b8e0c7a072c0e528bd2a061968a808e472ac409a8a208e2b1c543914b418d621e44627822724d6398c398c2e304b61cc2595c381031a3a7425792d8959309b415849f1805a038c0cb826d069d279e09a943503ce2b224a2c60b1041245e48b844491af2b4c09e8c8e910f5784a9e486f895a038a095c66d0cde04aa3a3c1590e8d1076210841d267e106c4f68035287e221a3a3c4210e8e107499f841b13da00d4a1f886e8e8f50a487947318c223862380c4d70e8d0f6e1ed8373928a279a18cc0211d5108e604b8e94830b235c0c28435085a3d4a0c2d143088e3d4202dc05b04710326ad68bb28113153c782854c8063008c018808901920614042950b26962d04a034185804600d401b92b7253e551c38040c9804602240c186af1686008c0448037165627c439686670cbe1ab4357837326f20324a8581850e1a1cc495b80bd06320cdc2ea85b105ee514412f8bf886e7008c04486ad0d6600c43208b2d16f20dcc386934b1683395430f49f18d6627c4a58938e9657008c38380898d5a1abc04480d7269236923cfc30106d21e7a593c373040d2b7e0f78d3c85bb16043499151251e038416e92a52b5d194e09d853715be1dd43ea865288cb119425c40e5844e0392591c22700e5194e18986532d010e5e000908a846f1e8c3be8791072d08d64288f05020500e611b82350071235e46b8f5896430c7450c4b1390d20d6c5314a7380da026425193de94131aec4a48646934f07440e6811b1269137e031805d17d50a4e2ae82931bf2137c5044275826609d240ac81518791f164d3856e8d8f3c6423145f9a8aa3ac431f4499826633b20e4cb13084e11047a840a38c0e0f8ca318227031a3a740e488e3097e185412d80a30bf21f1424c45258a3e134ca9e86c710ba21843ea87fd14e6149256ac389010928de6ef92a48b73108c2dc4345868a4dd2474cf37146e2b5447481771e792b5651b8ad51e5d2c5683f8f7102d6433a589d13d086a3d3a577c63b195127e62ee8ab893b34ab485442018c221da4100808c9343065c571498381aa3a4a41fd0631ea605ac857441d883a106c06b89d88bc320fc9f6428181b600c41408025013e27e44ee89a10bc2260c4fe49d387ea0a142cf41a593a6274421181a5221606947f0905295032a041d844dd8cda441426e4a6394c61922572d30b208d2b6e7798ec48ab7207c2ad4ad18afe3c6a14fc29f267e167a566ce9905092b2e238917a90c7218ca304ac9a5ca06b218ac51f06292a8e60d813d158d2a06a9483ae948308bc6bc4a1ba66e4c24562494580062514143907a879b08bc50b416582ca0f32505ca8103ce2be24dad44b0901269e52081e7158d23b62ae935d287e51dc26f8ba91879223e304822f2bd521de269868b111d0fbe1f7887691d74dec1d848aba236076486e4865901e2192420c65f2b2d203e01b9598900308ec07247f5865a0372184c683061219321e9c0010fea193411383d30c02422c63f47f580021934113909e8e6756044d3464d81ca010231ec0a708e240aa310ce831001177e09d8d5a83db16340f645db8d5a38d22e2cde5265916fe34392128b7b0bdc39945458d0e35320cdc1d102364cca072c0e50002066c2a28611209223e465f8e9c8a8b01cc278c00122e20442268c32d1851066e07284d1039213c412d8e9d0c2a189c0cd89091c1e2e12278c07301ca13440e488e314360e0413688691cb218b453495b289a3134403991711e7e356458d44ed86020c0c59444d180e645c42e28b3681cb0004072807301fb2e241578d591745039607e84ed0c220bdc07287cb2cd202141b1947324a5039607285450cfa01cc34c923116f613c426887f481cb151427680fd0c220bdca3a8839249a1a6412492310a7a150c072454580e6289c5c08bb10a86598a268cd5f09a103f627686990392238c19694ff01ba4aa407e8e828a7b53acb1b8a4e8a7312fc52744ed800201cc2ed84ec89e31a6429e80e489db2c9c79f8bb489cb18f41d9446986ba15121dfd55b22da512a1dac22f16410e2e0b590ac850b19b41428c3c852b23041da40738d3201cc1c5804106ba0a521c5c0730082334c23482f703920efc1c5446988d2136c000969b0bbd11a62728073008211a4309867707164aac4718cd3038613b2272c07308d20104566838b89b60e2c0e4446980e60104234835d09c913a6475827489cb1a6414a446989b6183c03981330d06000434e85df2a1a20ecb4c813f1e3a1f5450583d509ca11a21dfc8eb136a09e214ac55d05360a521c5ce9d031a047625782e080e7136c08e80732d16000434e883b16f6447c5c94073877e04741c58072889704f422543bf8716136c00096a1077d112e81b92810d350efe1df883b0d36193433f853915a10efe3ea84f1154d0e2e81080010d060c0498f813d0715047614d811c8403041415a411d8002136c484869d10762a8c29f811d165e131429a8b32823b197426d890900021a7441c877f060222ac41d87750896010413d858d20b258b402584e9155e2e0c098811d2b66))) (q (ReplayFast.packedGroup 6 0x12ec8cb82392796460213fc0ad01062dfc04741b5800e41dc0d38014815b2dfc05684ad0106133a056c079231a4af48c583bd0106462405687cd231e03dc4484179a88e3fe2056c00720ee013403c918d16fe02b4076d0a9231d02b63d4848507d216343258562810702b42108079231a4af48c583bd094601b40039077001e2dfc22c845d231e3da48ca80f7007e01f401280830df21ec420688471caa461c0eb9051193e4602056c079231a4af48c584a300da02640078b7f231202b4256845f1ed246540778edd29a6009442386f916c206d2056d2bd231201e48c6918f090a03dc8c591950b721f3c9ed897b2c92211a03cd3772325011e00a81fd002a003c4ad88490df21ec402391830c76465c23e918d00f2462c22683c3095659bc93a4079877a0b9a023c27b00c609fca609180802b463c076800720ee011400780ad2322011c8c4843709ce2fcc2d18709002a01e2023c0ad2322463c0039077008a05e48c68487093a011c221919482f34adc0569191231e001c83b8045231610ac24f8179008d039e24f836e815b02b48c7800720ee011424f80e723120dbe2478423008d039e0738b7f08ba023a073d18f000e41dc022800f1ed23a948c4836f01ce05e6243817886df463c1f68f6885bf003c16982df2306461c166c0f51c9d087e96a87930c39083e21e91948087010c0bd41fda4de3da2061c1d9001e1c7c06187ff14a24e8c15b836f06660e1c8c341cf88a239aa0c7d26f2311039e4ad80e71d45001e0c78007232106d63ff82b701c5001e28e80070d56040a006cb7f001a0af48cb8e55230d020e7b4800f0dfa020a0c7c0070a9a464c4a9856282f34634461919282e7087c7294007800e02b605d918a800f001c8c880ad231e10ac0b9817916d905ce8ca8025000e4644056918f16fe05cc0c78451036a10542b59129232607f4a6d85670d2a38120dac4672325063e8ca80072322003c8c581790d56000454541798a1e51dc862417388c202ee95e9192800f001c05d850123121474056918f001e2dfc2a38a6d1516123c2468ff900b23a34a0685e72ac22a3205dc501231202b48c784e3001e001c210817323160ee405d818f1ed2010c0bc9018831f2dfc70640bb8a0246240b9918b16fe123c242848d1ff202ec02c8e8d2252067c0da910d031e4a0c7b4418f83a6003c80c86f9018651dc862851124c6063a0b9c5470a0246248ca8173090a2d120b9c00f000229d2003c501231202b48c784e3001e2dfc0b9918b000e1e5c7b4918d0876010c80c8485077605e20b9c501231213fc056918f084605ca0bcd4f50df505ce0078b7f1d6e297c2a7848f1ff201647468405281902b65bf80ad2152464a056c0ad2a8e46340bc91912312003c0b9927b0332073c7fc84890a5229d20e7c17316fe016474685e71c2d0666b008a8482f3551c2a39195231a003c0008a75153e11c454a41738ac6464a056c501232a000400786ab1459003e0b98f69015a172c8948b7f001e07da00bc63b2305003e00b918f02e63da48ca800f088210d48c4815792be462a007c00f0b9644a400b918f02ae196c8ca85d3108e2dca0abc017231e172c89484af19dd003e0ab8ff902e63da401e8017231e2dfc210845308b2465401284cb02f218ec0079183230e0af444f827b04fe0a1c8c08499229d05e68c4918b232a10840ab8ff902e63da48cb88270f761c0c4bc4173802e463c4a485cb225205cca4b907682e7005c8c7926f2312172c8948b7f025a4a1c73294db1bf205cc0bc918d014212a472386e482f346440ab8ff90912150c52a9193252a1aa20b9c12d0b9644a48c8816d218a4a1c5bf94db02ae4d8c0e741578b9644a40bc81bd20ee055c2e5912902f206c40de81c1038603ec3e1820e80cb0e447b480f3012a3ad475b817300ca0eac8c39183057a26920b9c05d16fe38448a78ed726b20a848c1894b2301005e00b8769002e172c8948157017641da0abcf6902d650a48624017a85243140cc801723123fe42e5912902ae46440b9816d1ed241dc0439195084211441668e9b230d0b368c5850f004a01a4076809303ba464c65e9197108e46849ed841082af06642e59129285243145bf801723124d847b4816b20ee3a6c8c381dd00d23fe40fb819f035e443408b919301da024c5bf954d2316127c75f9181059a327c0ab9197231a0b2c9f393a88baf121c0234557a81621920cccb7f002e46241db8f6903320fb62239194833305e40cf8ff916fe005c8c483b71ed200f48c183ed229e0664a558fc887db05e40cf8ff916fe005c8c483b71ed200f48c180ed00c625e437d94010aae02a48c0827b298105e62e5912916fe07da056d19102e605e4a3b9076808f03b445180aa802f2dfc00b8421087602347b440179ff2123c2e59129002e02b474d80471d9102b62e59129178a123c07680ad033e228c5f940ad8b9654a48944047a30e027404f8f5b221a460419b8964802f005c7b491831ff2011c24787090f9e20b4056899d04f609fc8a78b63232d011e5ba8f68802f3fe424780491786007402a8053229e41dc8ca8593176e0fb48c180ad008e1c2400b85d687db123c0248bbf178e462c3d5845707da139c8c84bc78b9644a43848bf3033e4a1a5dfc5cb2252101c6c78bbf108d2f162509197177f32f48c945cb96fe172c7b48bbf218a) (q (ReplayFast.packedGroup 6 0x1e48c6800720ee003c2a9833715861cbc346831b1ff220340288d572cb101165bf8c9f2302001c83b8113033e01148868e8b2906461a022c19f001644a40039077013a06c465e8ff92306011407580aa808f462c03c918d077a128c862800d007e104c00b872129da11e42bf84770e4e090c0a984210026001c83b811300da02645bf9197130e186c2db85eb0c2e07d48a7804b0dc20814023847522190196005912916fe07ea023c06d00f2463404c800720ee044c1de804b0dc207fc005912908422dfc021918703ba011c0fd800720ee012ca00800b2252067c0d88ff9045202c2023c39106f60ccc490933280870d1c982401780f246348c590c5001a00fc0a98421077a128c009800720ee044c036800b225202640078b7f1d6a3adc0b09043232644348c381f5229e012c00b84790f821b8c0ff8203230208249af82d71df60d1c9ad83a50da24df415582a11c25005e5bf809d1caa01e475a8016807f001c83b8079231a0ef4251800f16fe3ad43d987b729da4a8423c81612086464c8869187013a395400bc98704123bec1a386d10441004e7b4800d2316464c5b8800720ee00fc03c918d2316128c007928b231e03cc9cd807c801b4314006918f2516464a006c00720ee044c03c918d23160ef4036800b225202640078b7f090e12147fc918900ba230476b889b033e070c88681d9001a03cc07c8f6923061db414c82a5232246048a7850f2546080c72e400d83b2462c005912900f2463400693bb14e60adc8c98e590976465c15f82c523060a648c0400d83b212fc003907700f246348c584a300da002c8948099001e4ce428791910eda3da4422803f00fa019406186f8801701e48c691930016128c24e918b231e003406f9188801b464c0068079231a002c251918b093a463c2529197002646440039077002e3da401f817b0dfe1d1437d87a90df21d5c065849b16fe139c1dd83e7091211b47fc809b193e038c138918105be460c0cf936f1c7e453a00bd193001a01e48c6800b0946462c24e918f08aa39ac8c480171cbe00d4a1f4017800e41dc8c884e700f2463400790c50226511c0568ff8802746442108e6b041e4622005c00d2326002c0098083231d004e006919100162da47b4818f001a4644107800b8026465c023918703ae00348c8919300f2463404c800720ee2dfc0058f69007e03bc05480428017004c8cb8047230e464c5bf80670016005c054cc9f0585002e0069191232601e48c6800720ee01a4005806d218a462c054918f039e4624273848501d102a6036918b2322001c83b80df08aa397c8c4945909ce2662033c0f701ea019a00bd1930026465c25d8047230e075c006919100f2463404c8b7f28da1ffc3b7873f002e3fe404d80510152067c05c827b01c60b4c17591828153075c03c918d01321ffc39f800f059a15ac033d1830c76463a00bc1d7000e41dc00781a7036a0b3400b404380ce010a009c00d23262dfc0098421010603b2009c047230e0b2c0eb800d232201e48c68099000e41dc0098f6900ce00fc0778043a73e05ea009c013231200348c8919316fe15ac8c784ad08b6133a009c047230e0b2c0eb800d232201e48c68099000e41dc00783d509ce010c7b4801300d2002c03690c5231602b47fc80a901d21214714918f1bf211544cc40e980f246341dd800720ee013400783e70f5a1b7c0a0819f0342570488640ad891239b2009c079231a02640069191008e461c0eb82cb00863da40039077002602a47fc80e909123ae4a5e40a98842511a009c079231a02640069191008e461c0eb82cb00863da48c9801301ee03a407a918f1ff2460c8ca80a90f4e1ec4413918b08aa222a054c079231a0eec003907707d6164c740914e802701e48c6809903ae0b2c0218f690776001c83b84e7009a003c9ef94bd1dee1c6c3d593f10e7e0f9c2448ff900a238a407d819f04f60b34725918300264f2c13291808087019c21f80ef273e010a023c00d2322464c03c918d000e41dc5bf80ad095a3a0c8c080472312013427383bb01523da4033843f01de010c37d86fd0f520f9c2448ff9013639548cb823903a607548869363218902a60039077001a4644023918909ce464c03c918d001e2dfc0549197279a39547fc809d091239b408a910c8153001c83b8047231201348c98b7f015a12b47419181001a077c03c918d058a02a4726809d013644340e388b51ff2219c2448852815346041628079231a17cc30a800720ee46448c484e7232a10f4054918b08aa15a42868d4e8153209c2d688b6808f02b40fe80ad001a4644023843302ad011e077800720ee00fc8c98b7f015a12b4741800d232205ec37d940102f23fe40d380a90f7a011c8ca41798df21d5c37e80ef00ce2dfc2568e8323020d8c03c809b17da39544378e4d04f6465c4c382b7230608e4133936f03a6506a056c00d170a4642041d191084210dc21591891cd6462a006d193257a020c00680ad036a05e4422427f909e13243b340ada326020c5bf90a8801b464c0418b7f2152003c0039077232609fc7b4803f01de01f437c86fd015a4af48c581b51ff2017417390c503aa0032173d193015a06d47fc805d257a462c007800720ee09fc7b4803f01de01f437c86fd001a074c9b1910c801b026c03c918d094601b404c8b7f0ffe0adc00680e32306) (ReplayFast.packedGroup 6 0xa4e5338a2d14322c8caf4428f8c1e002c96e92f1145e1984b3c859f10ba21841ea87d50ffa0a3c782821f143e149c603428f94420726269954481f728ac3038a2f0153185c37b400b801603ec34c81c912a61a9c0548b970cc2187411385de8393019c193400b81f6019c3078547043e080414f8f91001607e444094290bf62eec59f8a2f08120564856400b802217ec5dd832b001506860e481a081f7073c36180670c1e3e4407d8547064e38ac10f829f0d4e1b2433095010a02260ca14838d283249cc3888b2081f7183c033851d12821f5407d828f25920f54022c0450b3d0a3e598836916b103ee28e860f12821f5434386cb1a9a217c43084bf0fc618fc323861505c603ec964852123460f5410f84071fb2169a07dd22716b1002e2a38011064e0a7c1c4800a80cf03ec03385c5051e2ce451492e91721019e307882500cd0a3e28e80fb0d160a3c14982ab14322cfca5b86910de62ca2155c0fb0a3a1a2c147829305564ba451742ab8d221bcc155896d1d810aae07d87710de625b465f42938b8a2e5c59888f116f63b045c986150afe17dc5c6428f8b8a183c4a087eb14b21f542699487259228641ea83011062540207dc28f0402183c2a580fb167228a41558301164e00445a640fb8a96183c715828f01f6080414f8f91043e147433a84090ea60a4c32385f509fa3a9c3644293897e221c93986151fe90a3e07d860f04020a7c10f8b3f177610245178e2b0a960b043a98e35157d03ee2a582010c1e176c155828f0fc61fec10f851d01f62cbc50c8aa7098a079c2b940fb843e080430785db055610247159429053e3e4414982c102b21d1c5578f41218e1314220862d21da4394677950f01f640f2155cab916720b04514429390e628ac50f8ec10afe18542fb8a24851f0a3c5978b3b11be15fc76086150e022cd2147c60f0bb60a3c5028a9115690a3e180821f058228ac2bf8c1714490a262e2821e84e7300482c40ad922202b2138c5411c91099e4e7880e8247048ca1f4265821642a2121c9091425016e32c937f0d661adc35a945b00b60a9414742398982131a063c6bd018d088e337822281cf0bdc139407181c201c2024c04901cd08de14382891d8d08a609a81a8843f2db410f8b43143a0884a5b8b6a84432db450e821f16860c0c1108b79164e2cb2110c22116aa1d048a6864a8443087c5a18b6d143a1e6c596421f943a2cb45b6874125d209245b5420f8712082601888848403183c1004205904213bc97183d5138a0c5a101d51b032d0806a9884db0c320f0c16e41ff8afe21da08ec2970c82047432341fb83f63a740c684af0aa20bdc824835b0c2607f43b58aa103fe08041e2802d0dd90806309855103f607f417b876b2092063474e84af0a5907fe74e818d095e15443e190490c26540419686672bbe14b4016c01f095e0bdc1ad8869005a39fc77141fd9d3a0634257898319de069c4348aa916560e3a0fdc18d0f86184ca98832d12be18620fbce610401077630789d3005507661ab82f11591075633b88ee83a7089c32641cf8f6a183ca988619089e0f0c16e94e0834f0d6c17b88bf031906868a3914108523d620bdc22f189d05e62a38179034e195c2f381ef103e212c41087e125ea4b8c0bd81a102f2151c548923d14c2068426b8547049219e40e7914d17721a2c53c88ad0606314a0bdc17b184906862a3824902f2374c0d08ceb1a661e6c65141a78a8e05e40d3865703be381c13541b597fe354c96041a78a8e05e40d3826b0cad069e2a381790a3a069c36e8181103e212c41087f925ea4b8c3e281b5294a05ea0d3c5470a3a207c42588210fc21fe497a81a70f89073e35691110d2a18cc53885610cda513431841a7a5c6151c0bc81b5034e05ee2a3817b193106d658094351945069e54894a515a6061c62941a18a8e374c4f5817902c209242f3835d1bda33ac617822f11da37dc274825f1946056411d90b6831f3024548417b82f2151c4ee94352c5e2bf40b08dda82f3151c51680010a3a05e4523868315121a6c41d911f14d905e61e98179053637fc1fa8065097e14d20bcc3091495058630789d282af0d74099829282a708dc35841419a1a0102089c1691e8103ee0ba838a81eb1cac2d040f396162bf45808af70bee2b4a076cc4f12ed03ae012893111a627f44d9863d13d503a61b094f8801b0ca400640e5908e316206fcbb9174210245bb40cb842a55ca061cb0f045e2cda05dc375176902e61e68a26816348b40f587e8815b3434641400d800e00345dc40ab8d0e134c28f895924ba382c426883727f6075c07b87e509420b2c4808514815328b44a98a2e81072a74298407d81ae038406d8bd680f303ec4d340678b02167c778861880cb4b5438e860f2a023f641e786c680a3018c200854711b1012e937821e808f19b42ce850a808b198461c403fa8ea20ec3ba80e4802f2f5473892d4802b22a48b68e66802700940508329008247f44f591c313f9003e5dc8b570015003619185ec801729748ef4007817650a48c5800b22522dfc8628013000e143c8c881f7033e1da47fc89490029001e8c9918b00f246341de84a3218a003401f8413002e1c84a7684790afe11dc393824328024e442d4801316fe011c64f9181008a01942129187000e44340cb937d003e00d41aa848a800f0e4430a800b2252))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6356855f01d103b60128073044e51fc33f80ec81474c041818b5080c3189c0a64059865a0f8201dcbcf0b1e379a01ac0b903ce48b200cc0a301f614ac01d80350b8a006407d80a305822cbc59b860703ce256201ac01901f6028c10f82c1166a2cbc0f384c509ae15cc3fd87e30f6a4c5c59c4019806a028c07d8aa7003204b455a84d71475006601a8aa70602028c07d803b156a016409c812f02b21a3c45888af15220cdc0c787e707821bd44198325058e083400c8b11049616a42bc85b50b562adc3a3828880b303ec55381592852410201dc03501f6028c01d8aa725d22ac201dc0a30d5603ec295803503a205241608b31290e52dc49181e70fba2ca417f90650e7a0d541d192b1045100d605180fb0a560d7401a803b0aba17141c385868077028c01d8061168e03bc0a8805881df2cc407d94670ee64b743bf821b172d01663da83b901f604b40ab803b16620c043da8b91014603ec34f8059171a135c077942921fd01863da80fb043a018409681510246052c0abc3092255048e01d8b310602028c07d869f02460d8c1c08207172d048e1ae90ff26c6048c1a641518d5600ec5c680a301f61a7c3da80590cea0e440ef83a3075a50a415096990665052e01d8b3106021ed45c880a301f61a7c02c815080c31ed410e803b16620c045c880a301f61a7c02c80610296054607784d71719052e864947720f103be2d885ab1d99018687f9477214100ee05180fb0076248c180813b166a361459d40598d161a3c59c403b8f6a03ec0518b2f17062dec180868f02b2134c09d859b06f61ca43c087e102fa05fc192851725ba03bc4638525171100d6a1481510076052c739803500b21f2c030414b970208ec58b822f217d018607d814b20c22dea02cc03b0f6a2e0c01a81511ce6062407d80a3004601645bd813b20820dec49a80611c5a087a01dc151285239cc0b1803b00b31f2c0a281568077058c01a942902a200ec07d805906fa0ff48744059804650a43da92f10cc21a441c5819900be24d402c83aa833323a43b483b71f9e43a4244897521ed058e01a94290f6a00ec07d8199035e358c1fe88e925e2058c1db41af82a2028ca148e7300761ed41dc818906ba3abc07d87cb0476055c85f812d25e2199433081af043e0fbc0998205044906be1bd83b5175d066601a8151285200ec87481992a6651720ccc7b501f6052c1a088e925e24a0c0b1c691071500d6a1487b502a20d7401d8eaf0066007c01a8dc902c643a41a092f10d2238b41c592828313054401d819910d22cbc0c48b36833308ec0619429217d05461ae803b1d5e03ec0518159166e2cbc0cc823b02a2035406b818914fd05460cc951b047603ec0a8803b1c6e1d7447487cb2749066605180fb02b22cbc59b8151007606240048199020a0bd40618f62833300ec05180fb02b22cdc597818910d205640a880c31ec6449470681690331062630380a306c61ed459c868b25e21a449fd8b3e80771aac1ae80fb014619d41c883a3075a50a41e882a102b200ec471876903861d74202403b84f6067c33a87250eba0aa40c4803b1e5205ac00181bf080906263928323210247140d78d671dda445c8c282150312469a01dc03b056e0aec15e928f233100ee42d803b08fd0a8613d819f1ce6438486982bd054242fc3928f45055222ec7e742a98552384a150c2bd1ce6067c07d8cf31f9e1da40de81b11c260a847a290a705da2c521e8c1df22e225621baccbf25f908169b28da30011066611d904120ea056406140a381f606645c58b7d01462e6c5cf813b0c064bc4330820481472df407d819917162ccc5cf830107c604ec6448b1b06ea028a0ccc3d10aba2ccc18087b5173a2e7c1f3821f033210142c38b1b1736177448143e78aba4bc42e286630cbe2e6c2028c3116350f4659980fb156604d41e88b9b16fa181cac143d18f6a2acc59980fb0b8a0a3c58d8b7d014e279a1e7c30107c6509210ec259043a204464143cd8ebe08ea1e2c829267e11121dcc81114b50eaeaed8e2d00c2358c73c85a0874b594c45e438b81aa035c26682fb214906661ae86ab0d6a00c41048387090212c4a1483a30eb251e40cc43878d6a12c43ae437b82b21024297841d21de51dc84a4375ab12202a0b2c16525490dbe73a8c5086c300c497f43379bae063c2a98a34866714ac7ea8a4d0aa6156a191d0d302d63dca18dc81701f50c260ef907902d205d48648f6b26c63b0a175c2eb140e07ac51842eb83de079c56042e78c220b7e178862f0c810b763588e2105a71df432842cd827613ba162c3dd1c410b0e9bb83d0857f15e444742ab907a000434e4293a4d6313c35882e3044e1e445f182ac851f154430781fc83a304ec39140cd819a03ee07d8a2d051e0f4c51340fb83a2147450f87b51452288c96e828f01f6289a0e8c2ab143e0a3c51381d1145e28ac1498a211c4e2892149ca2b0d22288c1478a27265a087c1ee80d314490746511828f144e287c303887110da074450289590dee22040f581e10c2a382c74e8957142e02e427541d194461a1c149812d051e289c50f860710e221b44ac882f03be4fec6648e0b0d4a250426086bb0d7a184413f81d1142e02e4b2142ab945a0a3c5138a1f0c0e1972149c28f144e287c303958314310a3e511829305561a4c514828f14550aae149800b25e1) (q (ReplayFast.packedGroup 6 0x7ac52b41fd8bba2e9a0eac6912222189c53b41b79fa2138413c418f899e42a479a406f8842152c3d7404f975a1a44016842107020e6c1d0896d009e18440cc818d119207f40808150809f2eb41c0802d2bfe01bc02791110c4e4a2c97d404f8366291402783dd1b2501be405877d031d013e7488a451be100b65d681b7005a192c02785ff0c222eac348932d00de37340ddca8f1b6e4ba464e406f8d224cb403795ff037501be34882050de601ba0ddc691265a4bc428e81bb041a348c68b8d0b1012141a027cbad036e00b43258bab0d224cb402781bb8de60752037cdd11b762a4ca5b8ce8809f1a449968205009e18046968a8f0ca636da027c691265a0814978851d041a1a4499692f10a3a26346918d0b1a2e013c69688c900de15ec0dd8d2e841b1d0c41081ef0fae2a145478a6f00de29ea0ddc7d30dd6316a016c02d037508166988dbb0ca62a4a0ddc5fb175506e62a8860f097a27d41788640805b087c01681bb229a06e40eac0fb037f2e345cc92e9296e312a0ddc7710c1e0f5c2e88e3b0cc21a4430e8f051602328c6e982271b7a0c0418a41b98c1e19dc8d681330abe1bcc3308f04836f06dc0d88073044e0e5c63541b7808206c4307802d0c9a032c113800118ce225c64886a110761dd40c7402d8c1e0f5c3b881d520923a740c68551197600b455041b187a62e920c7d62d0ac9061e43d83cb050645620bfc9271289048e0a88cdc81b30364091412d8d4a243a091c691065a0376348817f17562cf406e8b951b9e28b206ec69102fe2cf41d880dd164a19ec0ef8123025a2eac0c7962f1766135c8a6886b157a1cd40c381810dba2d420c7c691167a135c3b986eb0afe2ef20bfc67b0d220ec40ef80dd1046048a096c6910d2a208c5dc412397422c6c155894516f9026690585b123e5025eb2989f0812b0cc40a481f901de048a049c3a303f102466a58d650e0235ca019c033012a23ec65088f4806700cc09688e4806700cc784873925c62374019943510e100ce458890d025a00cc09981b1012200cc04a8099012605fc1c481b7031e261449b8369223a405c0dc81bb0132025ca7c897322e2558c4be418f812206c40db838902fe025404c8093031e25841b2888d223a405c3c681b903762064a7c89f7257e27fa0dbc09512c6265c49e9453293229aa0d8c091270e025c0df81b70126400c0dd8ed3012200cc1028097037e06dc0499003036244b40c7896303de21fa0c7c097012a063c343833d11c9063e4c480910066025c0c7809525661e44106418f812a025c48e8919031e24ca106c9d50c0a1ac2102c1b9012a025c49989851e2208bc97689f6837f08140dbc033036e09d413b80e12aa106de04a80972229024633a86ad0d220244b2d83be812300cc34880950132025c04886c52225024601980910d5a19d40dc81bb0ec21b02048c6910132024c04b86c5200100ce0488093013206dc0199028836f06dc0498091012e00cc80141b7836e08140198091012a024c7f14033836e02449bb92950cea02640498e450a464ccc9ba924f006619cc2b080930132025c80080e1097612dc2c4821b120906de04881bf26ee4adc04981b70d5e19d4a0a84b5289e071c10e8349136a1a4c4828259041908760498097200506fe04880930132025c8008523068e28cc2b19028836f1abc04881bf036e148a10dcedb04a63fea0dfc6af01220d7c0df8481036e07342ae95da836f06dc20241bfa89e5052048c1bf04361a4405a8091012a026404b861105ce5974889829904c5086e0df8e7d012a02643e5821b045208744d689a90ab21fbc40c92bf135d087610e86030c0e27ca10ec225043908a673e87cb0c2202dc04a8099012e0b0c889829d05324b2c29994572951089604c8093044a26f41f1960c844b025404c80930ab21fbc3e38819092e4afc1f189c0843b02544f08d0f137d086e0df8e7d0f96025404c821b130a27bc4e48eff0fe61e4493f421b837e39f43e5821b0fee08744d4884b0c06279210ec095013215643f98791043a49fc4b1421d812a02642ac87f30f22025c95989670e9a21fa10dc095012e1e1c10d898b13de4acc4b7421ba5ea025404c8558842b1e4443141bf837606fc202420d9ffa40c42dd9024840b552499941bf9cfa516c35781bf008609e49d58084837f39f404c80971d9e12cc769418f92261a2419e412d825a229c09689e9012a02640c789c7037e079c46885590fe61e4493f8249130106fe09689e901323f544ed418f827614dc93c412d825a03ec0df8761013202542ac80950fe61cf43c8822924fe006404c820d040a151c4db818f128d08161028b6c841b108410289b712d600444624205803202640c7854b126e004445c41bf8132025477f87ed0fae006428e95a107aa1fc426a84d910f222246a2889d2a02224c2bb8654825b273444c8019012a06fc4de8547133e08144b7927f0f161e343c792e30f8e1ceca338229025a232c2ae8099012626a426284930ec20f5471a86690a15081644c81bf137a1abc4a882c111961d8471a41bfa90e1f743be837712a106be1bf87192995066617b86110f7106261388c41183105fe3578ad482fb2bdc0f58d1082c72bc46388d030eaa35da0abca03107d0546a6382b48297184417b8b1282731aec11f8402825f1c4407d4123953a416a077c26b10e9) (ReplayFast.packedGroup 6 0xd5c35786772ca63a145508e8f01da04a434b8672801b004c309866f0b0200346a8811d0cc2003406f86af0cee1604336866f1aa209b4074819d01e651ec1ab93031542046c09081fb053603b4194831d11ae4232074c0130b02037c0fd86610b0603cc61c80e881e707ec02040e983f62ee420d8329174234dc0b140df8cde0034a3d835726061984009819515422b34b22802a8017002c5ad4039a4d60e543ce87d517f9003600981fb1376003200bc5c50abd003633785810cc21abc33b8e670b02004c1ab866f05924c0c33081fb0c26190417c82cf028230e4006401386ae15440fd86130cee09ec16f8d9b0082004c2bb866f0cc2160c2c093030c4a061478a82210c2a158436c818b002e39c42fc92d5199a040415a82b10b3a00e49af80df0bce17ec0798329094d037e2af80e9038e046406f83310a9e059a009c1fb0082184c12180130da2012e0c28560802707ec02082430c2603d44a185a10cee0b7c1ab86af0aa2444402581850daa004c31d8f2504c6005c08082b1068619cc26e8eb2802744444a1861303f601042d08243009606143238e710bf6004a025c04b0d9e49d431f42439286184c2d082df03f61e1412186db0db218b4721804a84870d5cb2986130531088632086d715ae1b52106c22701de08346298c811e0632ca106c30116ca1ddc5a841ff8a4e15120b0c64913ea00849cb815082870cb42f04111a88e238a082c001022103fe2f3801081db0d5c357855f22a9039607285fb01d9039607f8d1b1a3a348453e868501ca20da07fca1501db010468f40e58c06341a06fc953002a0a3c193406f8bf60ca200ac011002a039402080e900de0f5406f40eb80162cca074c51d25ba040a06fc5fb01bd0396307801101ca1a4437481850ee20832072c60f00de005412183d5042e004408180df000201cc11380cb19220a0a06fcbb917422cf45ca8bbd060207fa05fc18501c632fc32082d10dad01be00a860f0b4e4cf42cf86611cee02fc008806f0c1e167c330801101be06142d3941f01ca03a457080eb17aa087a075c60f0b4e167c3308015267a39dc05f8463043d0396099881c81bf087c13f860f0b4e507c99e80bf002a2f5436340bf8c1e037c2cf8661017d037e02b926f25724b5205fc6ad0cee169c2cf866d1255019e0058b8a802b0d4c66b401180220a6ca0f80e500220a6c782866d05420054356867702c207e4779806712560246198943f025d0046008860f0c82189c30a82a1017e01cc5dc80910da62ee406f868b174102fe30780110c8e3c1c08380e5030a33bc15086ad0cee225c05f83fb0b3a0fe411082a8817f183c00888971de60054072864713b23c1c068859f0cda16141428ec51b82065c35f8ae306410046072860f0b9206140088de307ea0a6c73b8fd9003718ec2b086d48023004405f860f01ca0614086863f0c4e1854150801b0a9e245c0828cf080372db455695dd01222ee2008c60f01ca0614086863f0c4e172415086ad002203ac0a281430a9e49dc1e28aad01da3b1430e801b0b3d03ae140860f01fe03ac0e340ff9d0203fc76b85a681d70a843078281055602fc008935d023e04bc2f792f6817f183c0728185021a18fc31382a10b92556c9528281055602fc1348bb901d61854048860f01ca061408694b920ce1b22134c07300021e4c36491f52406423c80a93bf23fa127c6da85d681d7026c13480eb00e6319c7ae42818c1e03940c2810d0c7e189c150801506de09a416a801101db03b414042ab802a0a8419841858c5a332c75640eb813a071c075411382ae205c0c28447085a044c79942a1802a17ea095c435084e3e2a072c695002a01043308f050c1e17242d085f9009502465b68d730afe0242025c6950d222ee4194951901ca001c3668098802b00541fa804b0cc204ac13cc60f04f104ae307804b0cc2168434a80150cca032c648822707ea1a4433d82a102562ddc04483c48543000415b412b93b2153c1968851240903361ed8b0f154a0b0458d404b9c760e0433b860f002a0fec02582a1055609fc71d82c3019a176c9be82a90c3a3b14a14812a819b0bec32381070d5a140c28094771dd20332161c0e3197e01c431f42ab813a1b744b642a18542034406d85d11c750a8676c86410c8e18bc666404b87ea19b492d84f9078e37540258221073e38ea110c125065a04ba033c05f05510056150862d0c1e09fc60e82c30bb60b9c9be95310d5a19dc4b682ed0ba200543b882f511b6333408385a70b3e19b42c2882b0a120aac11081a300ce2aca155c2ed0c1e0a8417a85a70c5a17443b8827f183a0b0c2cf866d0b0a20ac28586bf05550bd613f82a10c5a183c60e82c312da391c96a42ed85ce1b64b4a82a085cf183c330859e8587324433286f28543183c13f8c1d05420e046b542b798ce0a0a155c0a519de1342154c6ad20750a86a8086610daa029413f860f05334ab4144c86f1ad9037e5d58bbd17422e1c06f8a008507326c09f947c84ff03841c1862f06e109e67308d130b4900ce019827e815700cc0554239806608e213bc03310a909c601986e684d700cc38b425980661c4a129c0330dc5092e01993fe845300cc9aa42259b4e303412f8cd4843b47b433591f484370d5444b834a842b0854731404f809e17ea106c5d11ede0dd2027c9530d86013c519420583ce))) (q (ReplayFast.packedGroup 6 0x50d208dc195175a046c5678a0d06020da41038afa82372eb408d8a49192604d429581628237046c1028bad0422065608d8b5c83172eac08d8040830f33246c3411b830e06c408d4187830e046e08d8baa830f005c5d6864d044e07ec1cb8bcb18f228e4377416780162e9208dcb9902362eb4027816700162a3a0b3cbad009e059c0c2c00b1939059e5d6804f0582002c57f411b823603ec09a8ab48237046c10f81671492006428e90590ef61ff46038a6e82cf006428e8ab502c71a1c0f382c1158a2fa43fc83630e6e1dd40d481ad0626519c0c093e505fe312ca3d8bca823700642a3811a8283002c6e6411b956a03ec5cc811b171904e61578da12a0636a209bc9c31e4e1e72094c12911fa19d433c8102825b367459e412b93f628f2094c675065904863dd826a823b0d9c70a411b826e286a08cc609148103b642e8e8881d704d407d40e9859a03ea073d15b0b223d9a06fc0f9049502b605680dd802e0102056c0ad0d220362056c0ad0d222eca056c0dd0d222e545d08301015a2e1c3488695177215e433d83e31c3d03763488b3c81b3003c00a40ad8d22040a04bc05907020d5405695ab012e0e041aa8059150102b602c838106aa170cb2486d7012f036423440598d221bcc005809700b202b473782650c9654842fa8691003219d43568e5707fa255427a8eca815b03ec00c85470a3a077c056896917362cdc9748b8e815b2e4c5cf94b7169d025eab583a312a501663c283a31299012e43d81871b5a401a01cc0cd01f5005e00b81fb002a005e4008017007202b402c80dd070601c402581f3278232eca058620809701c41c1804b01c602d403386bb012e23e206eca69297d0166056803906ba1a641c08f5b00b102b6633867b002e12fc9674097870601c49c48cfd1975005e0568e3b015a00e400b81f306ba03641d783a5012d03661d680dc815b005c1c0803903e602b44b68cba815b00e400b81f301b6025a00bc0390096005c06b8097997e56ca033c35d03362642025c35d013a00bc00e809b0272073200bc2ef00721a6400b40398096019c1e987d903a60004633869b10761dd401c40679002019c3268097070256cc31680ac812f0e041aa8a69099a025a056c5610de6546c06c95fa80cf20041ad8611031a0bdc74e82df00ca193448a960680cb0e0427d404b8f0a0e044b686270c661a54326880127120d6c30882f72b6635740cc40458d5a0efa01cd45f2bd2313200bc35d1aa9002e00580150ac6002c0228039039e171400c8017002a0b8c032804b044e02b407d80eb00ce0ddc974877916fa2acc0968b1a815b002c09980ac80cb002c3078217008a005c032861d19a6198435380e7015b011401c85c50032147407d80eb00ce06fc09d827280cb00e42658045039e01941ea85c5044e006428e80fb1bea019a01cc21f01f603a43078045015a005c715801901be38d40e789cb05f6002c35386c90cc2133c30e859f25523bcc01c40e9815a011400c800b0c1e005c71580df039e272c1798677279e3a9c27f84fd285201f640b812b00f9037e0c19379041102b602280998a960062044c0fb0226087a022c60f008a022400b800b05fa0c9c35584590219022650a801700163c4c00a876280fb3e4c878816f2289012e30785a708b2317a01cce0903c5005e00b80278032376200bc00b0c1e085c3238641095e005400b84592a620b843b585a70b3e19843538327015a089c2a3851d01d603ec03384ed25d238c45cc4017839e002c00a90b08017002c33081fb1871002e00b86130b42002c15181fb0c8e190425782010bf6260c31a40178c26168400582a30c8e250c0fd8ddc8017009c005855f0c2607ec0058017001a37541078e52802f30e400b8840804f184c0fd8027108230e2013c94309fa07ec6ec400b801a184c2d08943004e002c07f891b1c35002e0fd894307aa0c9c4a986ab112a147422c92d505c6002c195803900cd003e025800d0aa207ec0208329001e09549ce911100f9003e0fd800d06520104025800f071201f65ab91dc801f07ec1948007001e0104025861322222ee490580990b5e272c90682671151003e0fd800d06520104025855109b63b545dc82550cc2160c003800f1cee0262007c00717720e245ab800f23be22a42d791e08097158c00681b90096184c03e8ed508060ab433081851ce101f630982df00fa026c152864717aa222a03ec00d0372012c0fd861305621584256807c8097184c0448ed50cc2012c2b140898ac60d7c00681fb0bf60104106400d801a004c2b1400d80260d5c0fd8613001a16844a1808901be03a47aa86650d2603b41e192a52182397c0708645052e266a076c041044e174c30a8b3d16ca32345e040e9801a022406f86130b42004c1ab81fb053e010407480ed0b92046408e8c770695046619485492ad218e45dc40ed86ae184c07a85a1023a122a074c1fb0112004c4dd92d919f226ec2678f1281bf154412a861301ea250c1ab8551273a24ec1a5848b07861662044c613001a03d44a185a106ae0fc404493471276122a044c00d1286037c04488250d261ed477885d4811307ec0098329046a022442c40df801a250c1f8861301ea1684009835703f6037c3788aa11d1e065408e92ae81bf00344a18613002607ec06f8cf91dde07641c640df92860fc4782861301ea) (q (ReplayFast.packedGroup 6 0x46f34223800232da110c0011b9508760008cd483e300045f041e38002314a0efc00119b507560008ae8839b000456e41b980022d420a5c001161904fe0008b8682730004612412b80022e82091c0011649046e0008b64820b000459e40fd80022bf206ec001172901ee0008af880eb177410f4073800207c2020c001177900a649d8255102200a201fd4470f26048a00bc32d1c490006020801703f6005c00080730d3200fca0f80fe807f005c000803f00e601d406e83f5008203f44b695010ee2160c082860f008e38dc03d8c670d8e14e4123410587ea540402f8ada81fb01041aa8017000200fc03983f50c1e540410b822301d901d600b80011bfe00fa000c017008207ec00b800101ba176403a400181fa000408294752b0220ec3c4813f067218a2082c0dd181e041207ec1330082005c307855f037103b67798585008e1afc4d0401789e2037400b800101f9005e07680dd002e319c020800128ea210c3fe864d023621a40a581df271215d416c828c82370d6c9a48a53271216f200bc0412092005c34c811b0c2a56cc26584cd1a1a1fd208dc64d044e0f4c000947510761dd419d962d192903b632680dd09e21a641e98041032204ac020822707a6000408d883b1072200c9268733000203b409c4193902a059a0c8c05b0f95056e02c8566817b1a440c98a6500e218b497c40678d221ab40ea87852222189c16d81cf02b611cc25b81e280870ac402181c680b7016c359835d05ee0ad43b4805b0d660d7417b82ad296a0ad405b827b07221d2c0c1872d00d60aec033871528264ec4470822880cf0e441d1889b010a1c3ca0a9377282e53c424d822880b7016c35a86af0e4a1da4033405b83060e4410e870d010a02f435a835d075a0a9402d81cc817b11ac05e806d04f61d2c15e9417282a4ddc24d8191045108761d0874b2762520c30f421b840a24d2109d2630b6620da0dac213036908661c0834e84270a2c96087390e764b8c3d08317046e0e62106c219041a10e4211902722ee0a1c8e7420d841a084c216901f050e45ba10cc2190436109c8e4916b050e407210dd1d122fe0a1c8174219a04647341439172842745a4143901a841f002c11d41d183a222ca106d1cb085a471a103c6bb152d07760208d2881ff03fc0ee41298c223db432f932c808b04a402241b7825206da102c1291a09080609485e283ff04a451b41fd8252155a0adc12902b5031e09480c683eb04a477441f382522dba0f3c129192d078e094839283b304a42e341278252049a0e9c129129d073e0948f0a837f04a42b641bb8252362a0dcc129235906ce094932e836304a4a2641a982523a5a0cec129079106660948218830f04a43604167825219ca0acc30319e903d66198b8e81e7087c2e0821d009f12ac0b2403f802e1a6410f803f01ba00ac00780010bfa013c2258b93065e2c62027c00128fa2aec3028aa4807f005c34c804f002200ac3078217007e160426d953101ea01040008227283e3bcc1f994c1042628fc63387a50c56065c9ca821b050500fe00b860f0b92013c008821f00e6010400085f901e600fc0fa859d0bea42a41ff403f802e183c027801100e6010407980cb0b9217e400082272cd6087c2cf82790e0e3c1c01f821b0a7e0a0a01fc12907420e7401f84fd240d03ce17d8bcc809f03cc00b403f802e087c28e804f007d029648880a4829f527c13e8d7a802f005c02041418252370471e411ba4aa2aaa00bc21f0a7e1934113801707a6046caf48caa8237193411383d324aa20ec3ba962d18f6131452740ed85ee184429e404f80e607d40838d6e807f1d2447b843108923de2016c0ed16ba00b401f804f02cd00b60ac8141029e00fc00c8bad005a087c26281ff06c6152c08d82091c6a17fc2074141828200fa0accb99029e00b410f84c5007e006428e8bad0d0e221c60386150ff21fec40187830fc62cd40a7802d043e03ec01f80190a3a0c0496d81590c9e0c9428c8595048a101c2e981fc830b188c10f414f829e00fc00c802d0a95053e08d8249007e31e46688a6f1b0e093c5d6804f00163642016c199007e061c00c85470a3a0614210802d033a324c5248c870a4a521c09d81190c2a1f540a78bcb0ff20d8c3a8419d807e061c00c8547030a2e6401f80190a3a2e3497484d32bea29ba0c3c421005a1b0c2b180ed007e348c62d8a570a56056497480e50a8e50a487e418581da00fc6968dcd0032151c0dd40ed830a061c07680fb030a07bc0ce822f1a72046c1248b48830b03ec0ce803f030a0c041b48207028106160c2803e830f03ec5c681b31b7103b60cc819d01f6061c01f80ed0236157407d81ef163a0d7c0ce84650422312c3579154830f324c6e68369261a061c3ce40ed833a03ec0768c8715be324a0cec03f175a013c0c28199033a03ec01f8bad009e046c6e6879b049233920cec03f175a013c07d802d1b6e04ec29d8dcd2b4a28ea0cdc367052503b60cd80ed103e29bc3018a9283371e7c09d8b8c8333002c01fc03f00822eaa0cac2270e6100fe5d583d31756005c5d68001007e2eac00b8bad000206540fd867d023604cc4b88ce917b60774302823d19b106565d58017175a2eac0008deb28ea20ec88f8d908317181c71082d313c5058e0948d9a823706540c5800b02361b0c027802d15fe2a3c64e85411806) (ReplayFast.packedGroup 6 0x87c0cf807907fa068c10294e880f313fc27e81a280df105c31d8aef00761b6a030c381012e53345348e46808b17ec022405995ea2c145838ae703122842022c01d17aa087c02582f50082005400085dd019257b200ec01d005f004c1ab8232803b027c04e82192c2e0074017815d044e0904005804104860aac3028d9c807f0c3c2c581668037018434886a7064e0184348800b00960064022932d28521ae435380bd01f6016400d839b0ac21b54037803f0aba176c2588637150500fe00580190d224cb402586b90d4e03ec02c86d500de0e8410f937d00f21da486689491cc200fc0d2820d154901e600580190d224cb402586b90d4e1b54037821f0d5a01f454184ff0c6e07d2037c21f0d5a13f42f28d1303ea18dc089401b80c21a4400c80450d4e016405e804b265a1ae410f86ad25fa55ac956808d00de006c1d385f509fa0762037c691265a063c4524067847603ec5f685e5019901661d18e3a808b018404c80610d22254c05e804500321ab413f81b700b225b4005804b0ac228cc7238bd501c61b541cd80670c8e1aec037876926c2086c03c823b03a20dcc4798b1680df043c03789b9018233ec231406f8d7602cc0e592df2902031a033c18d0bf5018609f80d90002181c03080c900b606e4082811b15360d945a080ee80c30004303929b28be06e2025c62700ce1e1402590b30c6601841c0869522221ab432284ad14ee07fc23981ce8097189c033907d11aa019c3138645009600bc00e8241004a036c06880a10136027c04e80670c4e1ab4267856915da001448f82430f6a50640b9845905d60932025c0670d2a1e14313823b00de2534064804b029a2b8416b91530082048c12f81b8809701bc4a680c90476019c88886270c8a42a44c181011fe6048c17782750095019e34a862700ce521461c406785c61e141b18067055e010430190b324d60a92033c0670f0a189c72080b705f6174412e964f0c6102de3c2911111920b44956921480cf02dc66b821f05c61e141b180bf0bfe18440698e4700ce010406480010af60b1410540d3a22202fc9bb86110d7a1aec2ff8785016e393466b821f05c60d8c34a86270d5a12dc53b8473036604442fd802d0082034c10541118d2a3b6440240d380020f7423883df01a613141518139028208bc8bc40bf8f0a444405b8e4d12fd02de31380d101b6133c31f802501b603443c286110c1e17442fd804100020b24af640b5845e0a32048c471005900ee0a1836300b618441ab80b50076010400680010c0202dc2f38111017e0ab415989b11c523e7400f8090817f1abc2f380010c02089c05f86710cca0c340be83d507ba087c0bc81fd0a1102fe1ab8202816f0d8c02d800d00e6085411e95e303b900ee05f8041001a00042bd807300b60d5c30880b5016e0ab4178836313360b7c17f826d044600ec8d240bf86ae184405a80b7055a0be420180be816f02dc1a28262841749ac14140b780b60d8c1138041001a01cc13780b502860d4411f80b7041509be00081111216069a11fc00d061608fa136c02d056e00ec43e4263805a003403980b506ae4abc0c082b71035080e10192ae816b02d4006805b06c601cc171926b023502fe05680be834f0394b04807a82fb15ec3008e20822305f470a8282816b010400680010af6180412d805b016a01041b19299005a0b9c238817d1c2902d6020800d0002180413783570286184402182b5016a044402d818680870a7411f805f0085061e082811b182a09a20a1c14300b63b220a1c6110286191a0b0c6110fa1050e02d941882230d7ca1c8611070a179c0568262807f0d6c0fd8611007e044202dc01700b6087c01680dd027e0f7c020401785ee184432382f70286042c00b414385ee016c3fa8161030e050c0df418799ce4d24267416180b60bdc3088381034e3c1c48a810111c501960828269037216fc095405b9d3a0c4c17b86110c8e0d6c82482f70c22132c266852d10d2016c531816104da0194170405b86b6016c0c381c315d62b62189d0490c22063474e8883099618ac07142a1881e087a10ac3910082003c00086010af6207c42e821504520774139ce8905410856016804103c721343f8882109ae24a467f828e832b0644020800f000218041248195047a09cc14c85bf16b506561af8611032a08a40cd829e832b06440ca82cf03c62d0411a41e3982a078c25c8cc910b90656167823705060874145828f19be1c140ca8214836b07ac0da400180022eca0acc00102b104b6000812c812b000404a422580020892184c00113bd00ee000803a81df0004077417d800205f2051c001014505e600081788107000404142fd80022a8a17ac0011771032600080c885e700046fe42ef800221aa176c00114150b9e0008a6085bf000494941ed800207b216dc0010d010b660008c3485ab000454e42d38002302a167c00116ad0b2600088cc858700048cf42b7800211ba158c0012a7d0abe00089b2855700044ae42a98002263a152c00113250a8e0008db28543000464c429f8002338a14cc00119850a5e0008d82851f0004640428d80023032145c0011b190a0e0008d108503000455e427d80022bda13cc001158d09ce0008c6084d300045e042678002306a132c00117dd09160008c4284870004498423d800234fa11bc0011b5508d60008cf48453)))) (q (q (ReplayFast.packedGroup 6 0x1cf497a805b092a127c02381ab03b600b491e8135132a0dac1cc82e50241016e16c8033103e1fe42428571008f005c077403381c600ac16c806d0002011c0eb8ebb018a127c07b83bd00660a4482893db1026042c24f80c101a603442d686f6808f00ac16c8001014e01b400b86b11d7603143d1873d093e0ef40d581ad03b6045402382310456094c02d83990235016e15e80f914e5011e41788071d7601fc2758e211d2203e42be833480570b6400b8011005608f4b04814a80570b64af1812a804b19c43df92ae802f00440098017004a032411d802b008204fc0238563159600b2023d387010100ae0238064804b009400980171bfe00aa023c013002e0ac2012c05b00f6004c0128047283e3bcc02f807d028d011e03d8013053600ae091812b027e0bcc30582a0804b01ec0088013004a011c1ea83f5005602ea023c0130c1e085c2e4969f2a0200b4a0f80cb050a03b402084810ac648cc0a191b6804b0bd4009802500fa020c04a969f2a02089c33680470a12091c15880fb0122549204ac01307aa0fd405d40838026009403e831910565a7c14d83d5017501ee0098011002e0b6402082f504d202a4095401381ba004c09d80fa8027004c01d807a8027052400982d502f21534081906505da497416d407b82f2028a009c01300b60cfc009805b02f20b5404181031b5e0c22009c12d012a01ec009817910961e1c40f879d0606004462780ab0442053c13340ab82f2313c42687db10961e1c40f879d060600440e48229029e04e204ac12d002600440bc80950076077c11a881f059a2174055407b82f2004c0748011001a04b40bc822103be0b0c03d81a6825b03940098179184e2d6a009c11b0026037203dc01104420d9c0bc8b408027004403d803b02f204b4308835f027a0f8c0098000827b08dc0cd821c825b01ec0bc8011007636e440f885d07aa04b449c8c4f02b202ae055829e825b089cb4f80c880f701ec06e813d002205e440f885d025904f617e804b127e04e2096cdb902e603f40a580ab961202aa03dc01102f20034096822103be054c03d412d802200340bc88210fae04b40a89337053d04b60bc93fd002218440bc812d027a0d9c169829282f30ac4009807282e704f40da4163a552059206cd1eb01663dfa050c0d9014203047bd40d981b23e02006c02d001a0004020857b0c02078c10a8b5a825b04b41104113a3a602f48ea410b9856010205dc2f3021502c63f480bb018602c410840918082044c048962482bb004488c4151839a04f40ef414da4ca01020a1c47104490506358892d103504de8918f5f02de42f205ac0b5062100ee01d8132826b48f45ad4107851e3424145403b802200b409a8107001a00041ac804103da016c01d813708e20a0c60a828e826f15ecae4413583020034000813503da06546878296826b010400680010c0e49846cb4107805a010411b81952cbe0882047d08f026a421499f9087014203047989089020e023a09ac09f013a42244f69086825b04f40a54113826a09f2088c5cf05e9019e80791bd050e4582031d0d902d244d202bc75301821d6a013c693293656bc2c08599063e1acc92d8166802b009c0058027002a1a4c996805700bb00442b1405792be49bc30f802700ae005434984010b32067202bc027002a1a4c1fb801f25e250fc23e895f129a260c02e805700c6008c010938f064e09842e9915111c618ec31b89ab1c6a019a087cf1f01422742082c82f05ba1f1c24880b4804f0f540138001002212fc09f8607020a016c0918ebb050209240324105827e181c0088186804f005425f83d51bfe00ac071802700b6042a013c4db044e37fc015811b01de04dc0824015804e0054071c01104d1005601380e3002a173408781fb0235043e2e6802b097e0f54085c13f02463aec1404015804e0bd41ea83f5000215e408582d90029042e071802700b6046a071c027097e0f5407185cd027e00ac1408ebb001e048a071c0270d8612fc1ea83f5000204fc0c580e3032a0322071c607072203bc9834027804e038c07fc0ff00ea2e740088bbb01f6093c1608b4d04922ae207fc00b00222e6c5da80fb049e0b045a58249156d038e00580db004f116401340db967201d459b40d9816e480a069c4210815034621085e8818f108c10f40c1885a087a05fc4c3043d02f6214821e816f10bc10f40b38876087a056c447043d028621a821e813f10e410f409d884e087a04dc441043d026601084de8087002c0214097920e0e9203ec00b01fd01e61f2823880df0044852406180220652015c011005501661b38d6101f5012e13c81eb04c901165ce8b1b057e2e6a017d2a104e1006e1ee821e8023004400d401d8342087a00ac0c91c41004e005800e8023004401780130c2218fc3168e710c8d004600a8691015a004400e4015802a011402586bb012e079a022c045002a012e2fd801c808b004c3238ae1070256ac17d8f5b0511010e01b80212366395a00ec2d9019204b2009c01301c218bc1c283708027012c00e8bd5043e018402286110026058c0378f070c82040430a9071040e096c113804314660bd402080010bba1e62021c1630c223c1c0808207044e41c412d835702a2190430a81070216004c10f804b0d5a1b3c01d935f25e21ae403c804300b22bcc03e8ad1160501f64fc879880f3) (q (ReplayFast.packedGroup 6 0x151c00686bb000a035c2578f070ba63a74171820f003600d400780e680670004004801909fe151c0129429002212fc08684cf0ad2040430a831b048e000400c84ff0a8e043c0008005003214744438ab2804b017400080190a8e0102004c001000a00642a3804b008e0094004805702c900960008047006600643538547000a249404983ad25521c640b18025037e191403785990baa19b40dd4025927600940d840478002001400c854710ae000400c8547000a2494729803300be0594025801d000200642a3800502ca00344c181bf0c6e08ec01a80470ba6006c50780fa80bf000400c8547000a249407092a9095612bc00e80470ba600340df801b047600d40078f668067000400289251ca600cc954805f00e2139202fc0010032001401992a90096151c02dc00900af12dc02040338002006402585470066009c0ad8040809751dc092850a808f000412b81b10cda56a2019c011005d00c609b809b013a3d82017c0010032151c4c18cef021a1832013c03103fe0026004802700b6487a013c057013602747c74009801202b404f80c11f0900260198f8d018e3e52002c0010032151c2ae835d005e12c4351802700120014025804700b6031c0598f9480b748a405e8f9a808f000400c8547004e00bc351855d06ba12c4004804680973e3490f80b7008e4862002c0010012001400c85470aba0d7401784b10d4650a4013804b00ae02b406080471f0901660d9880480af3e1c873913f02de03ea025c0010032151c013855d06ba00bc25880090d46026c04e809f1f1e011e1248031040239a402040318e0e1d3c04f875a8013000400c85470aba0d7425880270492002401887070e9e397c04e87528013000400880050aba0d7400c8547130606a41c78008800b0044000802f0746025c00c85470aba0d7425886a3004e158c002804700960102026c0570e0d012e2cc804b0412064a025c0010cda3aacad440478002158c00c85470aba0d7425880270cb601060208047015a027c7c540479f32026c90e4005800200bc1d680190a8e00144f693c50c8901067d09225016648da002c563000a00042ae80270032151c1ae84b12852006c7d09225214602f407d816b21e500160008563005e0eb400c85470aba0d7425886a3004e051427b81bd001609240c883cd000a006e000800b01fe036a002c00100161c1c0f98005163e2c5c00d9224806702cc05b9218805f00041ae8953005e23ac3e18132805f0004017855d004e1a9c331850b12a600642a380870ac60102017c0010aba0d743538841005e254c00c854700650106000854701b24802017c0010aba0d7400c85470962060a013c0010aba0d7401385db1ca658ec00c854709621c1c00a80570f2e3bc46738084804f000400c850109ea15741ae85470d6600bc3518041008e184c2c08f55004e2ea409981670366049c187404780021acc2ae835d003214042a3915504922ea44aa93328083000400580010032151c72b8955005e1a8c35984f5049200ee0e9803e802702840098f78805f000400c8547129a4cfc4a9855d06ba1acc258802f002600ce0d4824913060552009c0a1002647d2017cf811ef20054050402b929a000200bd33f13da474c05991d8802702b48f7400fa2ee02f48b7400d80160006006800f0001003600b80130506005c009826516b6182c008823d001a00b2009c02d0562004a006c84b25ea4934410953d001a48f2009c0111096493400982730451004e26b884b25ea4934410801124c60034a9e814d046d003602089290be2041a000c0e30002004c01d8073006622840dc4001801a004c01d8073000204e40bd829e80270034000807300260a340648046802700b4000807301c604ac01984d71036212c3ef86870026146c08b851325ea48f4015836d06d201a4358877d045e587c16e831102da01341dd8305005e057a015c02b001b005c008800d00e603ec01981ef0066038c08e81b88067005c5ad8011047a0a0c019800d0002181c34382cf27f500ce000801705060994019803b0532233c4f14033802e00041418011047a005c0ea82650c0e2d6c37b8615006612fc117963109d500ce00b81d504ca005c3038b5b260e078415481e90dee1a1c9fd82cb014e21343e48495094a09643ca826b019e3aec1ec89e30eca1c2c23d84d7015e012c1808378802700cc02c8061002501660008011006600ec02c805b046a004c14f822f0c1215742038c310dee165c331866d0c2a16b4088405b80b200041178609189d016600b803300760044000826503e204e41228303097221743ba8cc90169012e3048213008100ce019801700220034000804b03aa0a0c14c8607060603ac980404b806600443088017001a0004025814b04fa0b4c0e686070335012e025801100b209a2025c0330022005c00681b8806700ac16c80170002038c019826506d60db400b86b10f4620849718279051a09940368131008e08b4025805b0732079407d405b851a01b402d89d7020a128c15c405b80da127c06f404b802e012c03c9306808f005c42592f502720b74016923d090a012c983403380560b64000803301fa09f4417882110961a9497192f5045e00b41888047247a24a418383050912050412888fe808f08bc0c54033827e038c01582d9002e01b40538033105e1ac442587c70f46) (ReplayFast.packedGroup 5 0x422011c07702ea2a1c010d477211100763558000803700145b38ba3003a006c55f813316a603ec3cd8b3e803b000400e8b9700362afc3e5812906be158c0fb861e803700040058bb5003603ea00ec00d176a2e241f1860701d1006e0028b8916ce079430389a31745006619380058002006428e800501f6002c00d8b8116f604ec08c8b17003a063200dc001004203ec00d813b0032147401684710aa90086000801b01f604ec00580190a3a2cec1e78bb0803b00b425f8ae480370004002800b16620c0400d8001000a00445cb80190a3a063474e84bf0c2a221c5c5401b803605fc58c401b800a03d200acd131292023404590852112035c01180c70832421a009c045173601d45ce400988320612002c013031a004c00480050035004e00080190a8e00844c180012852004c00c854700120074010895f0b32029468980150e0e1a8c28084f50362174c666831a804350a4000801d001200642a380131a261a8c27e850109ea00140128093075a4aa438c8163012e0d842cc80210362059c2e989ab01f6312406640258002002400c85471a26140400280fb0112205c0ab954d015a003411d8f65006a3d5a00dc92f0035007600080090032151c6898501000a50a400e8025002a215c18d4025800200642a38009002650a499f8d130a0200140128efd0111009600281af00020064a14854700124cfc6898501000a0224954806e80433bcc0cc83f2803b000400e800b0002002400c85470026344c99f86a3009a074c27a89551cae00fa00ec001001200642a380131a261a8c27a8015001a1c1c02189550075004e0048005002626e400080130032002427e800506b6007472982a70529004e00d8012803b000400480190a8e344c0c1401b8002006400484fd06b6002c30882f702c206fc04c401380560004004801324de005400580010032151c11d80090a02023c7c09167017205ac77040138002002400c85471a26253499f80128013000400c8547001243340458949011a1644908802101aa035c00d850b1a8601ba00dc0010032151c00485911411002600080190a8e001400486910d261a8c00784ff2852158c91c80fa801f006c0794009800200642a386a700120ea400286bf06aa012c007804f003a0d6c005823b006a03ec0188a0e801f016c013400980021a9c00c8547000a002435d800f075a215c323400f8002006400484ff0d76151c0028025001a50a40078e5f0956396c01b8023101e043408081612ae600e2007c001003200242a384f3000a249402c80252852004400684ff0d760074007810d099e00bc01983b30202065c77d910f2a3600e2007c0010032))) (q (ReplayFast.packedGroup 4 0x1da402a823b0e3a0d7c23f400381f6003400e894900161da49b0819f038e003c00a84570006007c898913300923f9a001d08700060124842401f82d207bc54c803c802b03ec00e9361002a0d0486b81692261003e9b08249023e30f2002c01d008a00fc015800f2422511c2c8808d26c2398404589491b8a035406b801f0016065c2b08011001a095c4558041000e013c03580bf23824594163800504f6092a007c02b003a011401f80330a0213fc0074033806604ba022c14900660744022905a802f005c7ba404fa3a6031c8ea404d82263dd2002c005016100060288000809700141954047880a0002022c0051101010e00287e88083001467c403f8a8e000201ec00516bd00ee00280e4807300141c44035800a0e32019c00503f100c60028c5c805f0014521402d800a318a013c005188900960028b5a8017002c07d40218022006a005c02100163dea010c023226a00948ff817102ee008486c40258002008c4a9802500c64224029928309064802012c001000a00942a38769004644d4a3b93632112071c0f7841e804b008c866808b2112007ca1f806280470014732400b800a000403b8023226a07e45fa819f004a403c01e800b129a095c0038027000a3b22013d00f237a0aec41a827b0476019a012c00503f2070c0de81c11da2) (q (ReplayFast.packedGroup 3 0x3400d8001001245c4005800f0682207c8af885d0186010c5848012801f004412480390096005c026400b801a0044002801d07fa092428080fb0072012c4734009801a060c0cf801d04f61f2c02383fd06823ddc0048505038a441c9b8900c8013435c7bb908502d603ea000c0050006003400480070306067c00e823b101e546c13d86110f9600041a08f7721ae002c740900d26e205ac9d2908480173ddc00891bb057603c4174876f0016260c75895f9006a01348f191e5094609da005c18528aa190a004c25704aa03844c180371cae0022001c01d0006014c95c894902ba4a0a001c0050016008c001400b801a) (ReplayFast.packedGroup 2 0x19285200ac002801d000200fc00480250076000c97480fa8007007428e8031005e1a2ca5b9487004e1f4c014924d0fbe001c8d185bb2a7a000a004c001003a00fc28e80fb03de15bc3fc87d500122ccca438b308013007428e80fb03de15bc3fb924d1d120082001c0110059000600180050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37819 : (runProg 6 (evenMask 217) (s37819,get4 s37819 0) p37819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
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
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h46 h47 h48 h61 h64 h76 h79 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,Z6976,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),Z4730,(R (R Z7760 u28 28) u47 47),(R u1 Z814 1)⟩,⟨(R Z1761 u102 102),(R Z5258 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2777 62),(R Z5858 u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3996 u76 76),Z7124,(R Z165 u20 20)⟩,⟨Z1080,(R Z4866 u76 76),Z1080,Z1080⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5462 u91 91) u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z6252,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4168 u20 20) u84 84),Z7295,(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5034 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2177,(R Z5594 u117 117),Z2177,Z2177⟩,⟨Z3357,Z6632,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4415,(R Z7568 u28 28),Z599⟩,⟨Z1583,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1583,Z1583⟩,⟨(R u121 Z2535 121),(R (R Z5713 u102 102) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R (R Z6846 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3817,Z7016,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4758 u20 20) u76 76) u84 84),Z7811,(R u65 Z854 65)⟩,⟨Z1818,(R Z5279 u107 107),Z1818,Z1818⟩,⟨(R Z2848 u56 56),Z6000,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4034 u76 76) u117 117),(R Z7168 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R Z4900 u76 76) u117 117),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6340 u47 47),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4213,Z7378,(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5068 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,Z5616,Z2244,Z2244⟩,⟨Z3424,Z6716,Z3424,Z3424⟩⟩,⟨⟨Z653,Z4508,(R Z7627 u47 47),Z653⟩,⟨Z1637,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1637,Z1637⟩,⟨(R Z2608 u116 116),(R Z5742 u102 102),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3618,(R (R Z6881 u47 47) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7049,(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R Z4782 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1834,(R Z5309 u117 117),Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6068,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4084,(R Z7212 u47 47),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),Z4924,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2032 48),(R Z5517 u117 117),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6440 u47 47),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z462,(R (R Z4325 u91 91) u102 102),(R Z7466 u116 116),Z462⟩,⟨Z1475,(R (R Z5102 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u48 Z2260 48),(R Z5653 u102 102),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3470,Z6757,Z3470,Z3470⟩⟩,⟨⟨Z692,(R Z4575 u117 117),(R (R Z7694 u28 28) u47 47),Z692⟩,⟨(R u1 Z1678 1),(R (R Z5192 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,(R Z5775 u117 117),Z2651,Z2651⟩,⟨Z3665,(R Z6898 u47 47),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7076,(R u65 Z70 65)⟩,⟨Z1038,(R (R Z4840 u76 76) u107 107),Z1038,Z1038⟩,⟨(R Z1865 u116 116),(R Z5441 u91 91),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2955 121),Z6172,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4134 u20 20) u84 84),Z7261,(R u71 Z332 71)⟩,⟨Z1177,(R Z4982 u107 107),Z1177,Z1177⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5553 u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3319,(R Z6524 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z515,(R Z4367 u91 91),(R Z7526 u28 28),Z515⟩,⟨(R Z1547 u90 90),(R (R Z5122 u20 20) u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R (R Z2449 u79 79) u107 107) u109 109) u112 112),(R Z5682 u109 109),(R (R (R (R Z2449 u79 79) u107 107) u109 109) u112 112),(R (R (R (R Z2449 u79 79) u107 107) u109 109) u112 112)⟩,⟨Z3527,Z6799,Z3527,Z3527⟩⟩,⟨⟨(R u48 Z762 48),(R Z4627 u109 109),(R Z7740 u28 28),(R u48 Z762 48)⟩,⟨Z1726,Z5233,Z1726,Z1726⟩,⟨Z2680,(R Z5809 u107 107),Z2680,Z2680⟩,⟨Z3718,Z6927,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R Z6990 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4736 u76 76) u91 91),(R Z7765 u28 28),(R u1 Z823 1)⟩,⟨Z1773,(R Z5263 u102 102),Z1773,Z1773⟩,⟨(R u62 Z2790 62),(R Z5871 u117 117),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4007 u76 76) u102 102),(R Z7132 u28 28),(R Z190 u84 84)⟩,⟨Z1089,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1089,Z1089⟩,⟨Z1931,(R Z5467 u91 91),Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z6272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7301,(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5049,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R (R Z5599 u102 102) u107 107),Z2186,Z2186⟩,⟨Z3375,Z6656,Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4435 u107 107),(R Z7589 u28 28),Z615⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R (R Z5147 u20 20) u84 84) u102 102),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u121 Z2548 121),(R (R Z5719 u102 102) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6859,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R Z7024 u47 47),(R u65 Z26 65)⟩,⟨(R u26 Z869 26),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z7825 u116 116),(R u26 Z869 26)⟩,⟨Z1822,(R Z5286 u109 109),Z1822,Z1822⟩,⟨(R u120 Z2857 120),Z6016,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z268,(R Z4044 u76 76),(R Z7185 u47 47),Z268⟩,⟨Z1121,(R (R Z4907 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R (R Z5495 u91 91) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u128 128),Z6368,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u109 109),(R Z7413 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2248 48),(R Z5623 u107 107),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3433,Z6727,Z3433,Z3433⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4523 u102 102) u109 109),(R Z7641 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1644,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1644,Z1644⟩,⟨Z2613,(R (R Z5749 u102 102) u117 117),Z2613,Z2613⟩,⟨Z3633,Z6886,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7056,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4805 u76 76) u91 91) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1838,(R (R Z5420 u91 91) u102 102),Z1838,Z1838⟩,⟨(R u57 Z2939 57),(R Z6092 u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4090 u109 109),Z7223,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z4936,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),Z5526,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6460,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4332 u91 91),(R Z7477 u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1490,Z1490⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z5659 u102 102) u117 117),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3495,(R Z6762 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z700,Z4587,Z7707,Z700⟩,⟨(R u65 Z1695 65),(R (R Z5213 u91 91) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,(R Z5785 u117 117),Z2657,Z2657⟩,⟨Z3677,Z6903,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3939 u107 107),(R Z7080 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1048,(R Z4848 u76 76),Z1048,Z1048⟩,⟨(R Z1870 u116 116),(R (R Z5445 u91 91) u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2959 121),(R Z6196 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4142 u20 20) u84 84),Z7268,(R u7 Z336 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4989,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5562 u109 109) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3324,(R Z6554 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z547,Z4384,Z7539,Z547⟩,⟨Z1560,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1560,Z1560⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),Z5693,(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,⟨Z3546,(R Z6808 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u48 Z773 48),(R Z4643 u109 109),(R Z7744 u28 28),(R u48 Z773 48)⟩,⟨Z1735,(R Z5239 u109 109),Z1735,Z1735⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5823 u109 109),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3733,Z6938,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R Z6997 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z830 1),(R (R Z4747 u76 76) u117 117),Z7777,(R u1 Z830 1)⟩,⟨Z1790,(R Z5268 u107 107),Z1790,Z1790⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5968,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z194,(R (R Z4014 u76 76) u107 107),Z7146,Z194⟩,⟨(R Z1100 u30 30),(R (R Z4878 u76 76) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5472 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z3045 121),Z6292,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z387,(R (R Z4188 u20 20) u84 84),(R Z7333 u28 28),Z387⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5059 u20 20) u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z5606 u102 102),Z2204,Z2204⟩,⟨Z3385,(R Z6680 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z623,Z4462,(R Z7593 u28 28),Z623⟩,⟨Z1606,(R (R Z5152 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2573,(R (R Z5726 u102 102) u109 109),Z2573,Z2573⟩,⟨Z3596,Z6865,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R Z7035 u47 47),(R u65 Z30 65)⟩,⟨Z883,(R Z4771 u76 76),(R Z7831 u47 47),Z883⟩,⟨Z1826,(R Z5291 u109 109),Z1826,Z1826⟩,⟨Z2868,Z6030,Z2868,Z2868⟩⟩,⟨⟨Z272,(R (R Z4051 u20 20) u84 84),Z7198,Z272⟩,⟨Z1126,(R (R Z4911 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u71 Z2016 71),(R Z5502 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z6404,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),Z4248,(R Z7445 u28 28),(R u26 Z446 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5092 u20 20) u84 84) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2252,(R (R Z5628 u109 109) u117 117),Z2252,Z2252⟩,⟨Z3446,(R Z6738 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z4540 u102 102) u117 117),(R (R Z7649 u28 28) u47 47),Z680⟩,⟨(R Z1655 u128 128),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2623,(R (R Z5757 u107 107) u117 117),Z2623,Z2623⟩,⟨Z3642,Z6890,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,Z7062,(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4818 u76 76) u109 109),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1848,(R (R Z5427 u91 91) u117 117),Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z6124,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,(R Z7235 u47 47),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z4961 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z5534 u102 102) u109 109),Z2083,Z2083⟩,⟨Z3256,Z6476,Z3256,Z3256⟩⟩,⟨⟨Z493,(R (R Z4339 u91 91) u109 109),(R Z7498 u47 47),Z493⟩,⟨Z1498,(R (R Z5113 u20 20) u84 84),Z1498,Z1498⟩,⟨(R (R Z2294 u76 76) u112 112),Z5670,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3503,Z6786,Z3503,Z3503⟩⟩,⟨⟨Z704,(R Z4598 u107 107),(R Z7725 u116 116),Z704⟩,⟨(R u65 Z1703 65),(R Z5220 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z6917,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7089,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R Z4853 u76 76) u102 102),Z1070,Z1070⟩,⟨Z1879,(R Z5452 u91 91),Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z6216,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4152 u20 20) u84 84),(R Z7275 u47 47),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z5000,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5582 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3333,Z6576,Z3333,Z3333⟩⟩,⟨⟨Z553,(R Z4392 u109 109),Z7545,Z553⟩,⟨Z1565,(R (R Z5132 u20 20) u84 84),Z1565,Z1565⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),Z5701,(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨Z3551,Z6825,Z3551,Z3551⟩⟩,⟨⟨Z779,(R Z4648 u109 109),(R Z7750 u28 28),Z779⟩,⟨Z1741,(R Z5247 u102 102),Z1741,Z1741⟩,⟨Z2731,(R (R Z5828 u109 109) u117 117),Z2731,Z2731⟩,⟨Z3739,(R Z6944 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R Z7006 u47 47),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R Z7801 u116 116),(R u65 Z847 65)⟩,⟨Z1814,(R Z5273 u117 117),Z1814,Z1814⟩,⟨Z2837,Z5984,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4019 u76 76) u109 109),(R Z7156 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z4890 u76 76) u117 117),Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R (R Z5479 u91 91) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3071,(R Z6312 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4199,(R Z7358 u28 28),(R u65 Z415 65)⟩,⟨Z1352,(R (R Z5063 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2214 u47 47),Z5611,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3413,(R Z6708 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4473,Z7601,(R (R Z649 u79 79) u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),(R (R Z5731 u102 102) u109 109),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3613,(R Z6875 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7043 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4775 u76 76) u107 107),(R (R Z7852 u47 47) u116 116),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R Z5303 u117 117),Z1830,Z1830⟩,⟨(R u120 Z2908 120),Z6048,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z294,(R Z4063 u91 91),Z7204,Z294⟩,⟨(R u7 Z1132 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5509,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3204 126),Z6416,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4316 u91 91),(R (R Z7450 u28 28) u47 47),(R u26 Z454 26)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z5642,Z2256,Z2256⟩,⟨Z3454,(R Z6745 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z686,(R Z4556 u107 107),(R Z7688 u28 28),Z686⟩,⟨(R u1 Z1663 1),(R (R Z5185 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2631,(R Z5763 u109 109),Z2631,Z2631⟩,⟨Z3649,Z6894,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,Z7070,(R u65 Z66 65)⟩,⟨(R Z969 u91 91),(R Z4832 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1855,(R Z5433 u91 91),Z1855,Z1855⟩,⟨(R u121 Z2950 121),Z6148,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4124 u20 20) u84 84),(R Z7252 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z4968 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5543 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3260 u128 128),Z6500,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z503,(R (R Z4356 u91 91) u117 117),(R Z7512 u28 28),Z503⟩,⟨(R u126 Z1536 126),(R (R Z5117 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5676 u107 107) u117 117),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3519,(R Z6791 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z4614 u107 107),(R Z7736 u28 28),(R u7 Z716 7)⟩,⟨Z1718,(R Z5224 u102 102),Z1718,Z1718⟩,⟨Z2665,(R (R Z5803 u107 107) u117 117),Z2665,Z2665⟩,⟨Z3712,Z6923,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z156,(R (R Z3991 u76 76) u91 91),Z7103,Z156⟩,⟨(R Z1075 u117 117),(R (R Z4859 u76 76) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1894,(R (R (R Z5456 u91 91) u102 102) u109 109),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6236,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4158 u20 20) u84 84) u109 109),Z7283,(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z5019,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2167,Z5588,Z2167,Z2167⟩,⟨Z3351,(R Z6596 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z561,(R Z4405 u117 117),Z7552,Z561⟩,⟨Z1574,(R (R Z5137 u20 20) u84 84),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R (R Z5708 u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z6841 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z4704,(R Z7755 u28 28),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1754,Z5253,Z1754,Z1754⟩,⟨(R Z2741 u61 61),(R (R Z5834 u109 109) u117 117),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3759,(R Z6961 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,(R Z6979 u47 47),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4732,(R (R Z7761 u28 28) u116 116),(R u1 Z817 1)⟩,⟨(R Z1763 u102 102),(R (R Z5259 u102 102) u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2780 62),(R Z5859 u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3998 u76 76),(R Z7128 u28 28),(R Z166 u20 20)⟩,⟨Z1082,(R Z4867 u76 76),Z1082,Z1082⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5463 u91 91) u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3022 57),Z6260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4170 u20 20) u84 84),(R Z7297 u28 28),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5042,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2180,Z5596,Z2180,Z2180⟩,⟨Z3359,Z6636,Z3359,Z3359⟩⟩,⟨⟨Z603,Z4416,(R Z7578 u28 28),Z603⟩,⟨Z1588,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1588,Z1588⟩,⟨(R u121 Z2541 121),(R Z5715 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z6853 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3818,Z7017,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7813 u116 116),(R u65 Z856 65)⟩,⟨Z1819,(R (R Z5281 u107 107) u117 117),Z1819,Z1819⟩,⟨(R Z2849 u56 56),Z6004,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4036 u76 76) u117 117),(R (R Z7170 u47 47) u116 116),Z247⟩,⟨Z1113,(R Z4903 u76 76),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R (R Z5486 u91 91) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z6348,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z427 65),Z4215,Z7403,(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,(R (R Z5617 u107 107) u109 109),Z2245,Z2245⟩,⟨Z3425,Z6717,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z4516 u102 102),(R Z7633 u28 28),Z654⟩,⟨Z1638,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1638,Z1638⟩,⟨(R Z2610 u116 116),(R Z5745 u102 102),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3619,(R Z6882 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7050 u47 47),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4800 u76 76) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1835,Z5312,Z1835,Z1835⟩,⟨(R (R u120 Z2928 120) u128 128),Z6076,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u107 107),(R Z7213 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z4926 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2035 48),Z5519,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3211,Z6448,Z3211,Z3211⟩⟩,⟨⟨Z473,(R (R Z4327 u91 91) u102 102),Z7469,Z473⟩,⟨Z1484,(R (R Z5103 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u48 Z2261 48),(R (R Z5654 u102 102) u107 107),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3471,Z6759,Z3471,Z3471⟩⟩,⟨⟨Z693,(R Z4576 u117 117),Z7698,Z693⟩,⟨(R u65 Z1689 65),(R Z5210 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z5777,Z2652,Z2652⟩,⟨Z3670,(R Z6899 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,Z7077,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4841 u76 76) u109 109),Z1044,Z1044⟩,⟨(R Z1867 u116 116),(R Z5442 u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2956 121),Z6176,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4136 u20 20) u84 84),(R Z7262 u47 47),(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,(R Z4983 u109 109),Z1182,Z1182⟩,⟨Z2136,(R Z5557 u107 107),Z2136,Z2136⟩,⟨Z3321,Z6532,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z4371,(R Z7527 u28 28),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1553,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1553,Z1553⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u109 109) u112 112),(R (R Z5683 u109 109) u117 117),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u112 112),(R (R (R (R Z2450 u79 79) u107 107) u109 109) u112 112)⟩,⟨Z3531,Z6802,Z3531,Z3531⟩⟩,⟨⟨(R u48 Z765 48),(R Z4630 u109 109),(R Z7741 u28 28),(R u48 Z765 48)⟩,⟨Z1729,Z5235,Z1729,Z1729⟩,⟨(R Z2687 u56 56),(R (R Z5812 u107 107) u117 117),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3719,(R Z6929 u47 47),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R Z6992 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),(R Z4739 u76 76),(R (R (R Z7766 u28 28) u47 47) u116 116),(R u1 Z825 1)⟩,⟨Z1787,(R (R Z5264 u102 102) u117 117),Z1787,Z1787⟩,⟨(R u62 Z2792 62),Z5956,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4008 u76 76) u102 102),(R Z7133 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1092,(R (R Z4874 u76 76) u107 107),Z1092,Z1092⟩,⟨Z1934,(R Z5468 u91 91),Z1934,Z1934⟩,⟨(R u57 Z3032 57),Z6276,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4182 u20 20) u84 84),Z7302,(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5052 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,(R (R Z5600 u102 102) u109 109),Z2187,Z2187⟩,⟨Z3380,(R Z6664 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z618,(R Z4439 u109 109),(R Z7590 u28 28),Z618⟩,⟨(R Z1603 u79 79),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2556 u117 117),(R (R (R Z5721 u102 102) u107 107) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,(R Z6860 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R Z7025 u116 116),(R u65 Z27 65)⟩,⟨Z871,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z7827 u47 47),Z871⟩,⟨Z1823,(R Z5287 u109 109),Z1823,Z1823⟩,⟨(R u120 Z2858 120),(R Z6020 u47 47),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z269,(R Z4046 u76 76),(R Z7192 u28 28),Z269⟩,⟨Z1123,(R (R Z4908 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R Z5498 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6380,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4232,Z7419,Z436⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z5089 u20 20) u84 84) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u48 Z2249 48),(R Z5624 u107 107),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3441,Z6731,Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4524 u102 102) u109 109),(R Z7643 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1646,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1646,Z1646⟩,⟨Z2617,(R Z5752 u102 102),Z2617,Z2617⟩,⟨Z3635,Z6887,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R Z7058 u28 28),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z4807 u76 76) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1839,(R (R Z5423 u91 91) u109 109),Z1839,Z1839⟩,⟨(R u57 Z2940 57),(R Z6096 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4091 u109 109),Z7227,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z4953 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2062 120),(R Z5528 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6464,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4334 u91 91) u107 107),(R Z7481 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨Z1495,(R (R Z5109 u20 20) u84 84),Z1495,Z1495⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5661 u102 102),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3498,Z6764,Z3498,Z3498⟩⟩,⟨⟨Z701,(R (R Z4590 u107 107) u109 109),(R Z7710 u116 116),Z701⟩,⟨(R u65 Z1698 65),(R (R Z5214 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z5788,Z2658,Z2658⟩,⟨Z3689,Z6905,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u76 76),Z7081,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z4849 u76 76) u102 102),Z1049,Z1049⟩,⟨Z1871,(R (R Z5446 u91 91) u109 109),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6200,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4146 u20 20) u84 84) u102 102),(R Z7270 u116 116),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),Z4990,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5564 u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3325,(R (R Z6560 u28 28) u47 47),Z3325,Z3325⟩⟩,⟨⟨Z548,(R Z4387 u107 107),Z7541,Z548⟩,⟨Z1562,(R (R Z5128 u20 20) u84 84),Z1562,Z1562⟩,⟨(R u48 Z2472 48),(R Z5694 u117 117),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3547,Z6814,Z3547,Z3547⟩⟩,⟨⟨(R u48 Z774 48),(R Z4644 u109 109),(R (R Z7745 u28 28) u47 47),(R u48 Z774 48)⟩,⟨Z1736,Z5242,Z1736,Z1736⟩,⟨Z2722,(R (R Z5824 u109 109) u117 117),Z2722,Z2722⟩,⟨Z3735,Z6939,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R (R Z6998 u28 28) u47 47),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4749 u76 76),(R Z7780 u116 116),(R u65 Z840 65)⟩,⟨Z1791,(R Z5269 u109 109),Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z5972,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4015 u76 76) u107 107),Z7147,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1946 u46 46),(R (R (R Z5473 u91 91) u107 107) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z3046 121),Z6300,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4195 u91 91),Z7337,(R u1 Z389 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5060 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u47 47),(R Z5607 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3386,(R Z6684 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z625,Z4464,(R (R Z7594 u28 28) u47 47),Z625⟩,⟨Z1614,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1614,Z1614⟩,⟨Z2576,(R (R Z5727 u102 102) u109 109),Z2576,Z2576⟩,⟨Z3609,(R Z6866 u47 47),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z7037,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z4772 u76 76),(R (R Z7840 u47 47) u116 116),(R Z887 u20 20)⟩,⟨Z1827,(R Z5299 u117 117),Z1827,Z1827⟩,⟨Z2869,Z6032,Z2869,Z2869⟩⟩,⟨⟨Z284,(R (R Z4052 u20 20) u84 84),(R Z7199 u47 47),Z284⟩,⟨Z1127,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1127,Z1127⟩,⟨(R u71 Z2018 71),(R (R Z5504 u91 91) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3197 126),Z6408,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4251,(R Z7446 u28 28),(R u26 Z450 26)⟩,⟨Z1447,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1447,Z1447⟩,⟨(R u48 Z2253 48),(R Z5630 u109 109),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3447,Z6741,Z3447,Z3447⟩⟩,⟨⟨Z682,(R Z4548 u102 102),Z7668,Z682⟩,⟨(R Z1656 u128 128),(R (R Z5181 u20 20) u84 84),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2626,(R Z5759 u107 107),Z2626,Z2626⟩,⟨Z3644,(R Z6891 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,Z7063,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4820 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1849,(R Z5429 u91 91),Z1849,Z1849⟩,⟨(R u57 Z2947 57),Z6128,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4116,Z7244,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z4964 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R Z5538 u102 102) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3257,(R Z6484 u47 47),Z3257,Z3257⟩⟩,⟨⟨Z497,(R (R Z4340 u91 91) u109 109),(R Z7502 u28 28),Z497⟩,⟨Z1499,(R (R Z5114 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2313,Z5671,Z2313,Z2313⟩,⟨Z3505,Z6788,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4602 u107 107),(R Z7733 u28 28),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5221 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),(R (R Z5794 u107 107) u109 109),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,Z6919,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7090,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z4855 u76 76) u102 102) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,(R Z5453 u91 91),Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z6220,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7276 u116 116),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),(R Z5006 u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2163,(R Z5583 u117 117),Z2163,Z2163⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩,⟨⟨Z555,Z4399,Z7547,Z555⟩,⟨Z1566,(R (R Z5133 u20 20) u84 84),Z1566,Z1566⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z5703 u117 117),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3563,Z6835,Z3563,Z3563⟩⟩,⟨⟨Z798,(R Z4679 u117 117),(R (R Z7751 u28 28) u47 47),Z798⟩,⟨Z1746,Z5248,Z1746,Z1746⟩,⟨Z2735,(R Z5830 u109 109),Z2735,Z2735⟩,⟨Z3741,(R Z6949 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,Z7009,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4755 u20 20) u76 76) u84 84),Z7808,(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),Z5275,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2838,Z5988,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4020 u76 76) u109 109),Z7158,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z4893 u76 76),Z1107,Z1107⟩,⟨Z1977,(R (R Z5480 u91 91) u107 107),Z1977,Z1977⟩,⟨(R (R Z3092 u58 58) u64 64),Z6316,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4200,(R (R Z7359 u28 28) u47 47),(R u65 Z418 65)⟩,⟨Z1353,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1353,Z1353⟩,⟨(R Z2215 u47 47),Z5612,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3415,(R Z6712 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z650 u109 109),(R Z4478 u107 107),Z7613,(R Z650 u109 109)⟩,⟨Z1633,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1633,Z1633⟩,⟨(R Z2586 u58 58),(R Z5738 u102 102),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3614,(R Z6876 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7044,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4776 u76 76) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,Z5305,Z1831,Z1831⟩,⟨(R u120 Z2914 120),Z6052,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4064 u91 91),(R Z7205 u28 28),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5510 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z6424,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4318 u91 91),(R (R Z7451 u28 28) u116 116),(R u26 Z456 26)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,(R Z5648 u117 117),Z2257,Z2257⟩,⟨Z3456,(R Z6746 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z687,(R Z4558 u109 109),(R Z7689 u28 28),Z687⟩,⟨(R u1 Z1666 1),(R (R Z5186 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R (R Z5764 u109 109) u117 117),Z2632,Z2632⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7072 u28 28),(R u65 Z67 65)⟩,⟨Z1023,(R Z4836 u76 76),Z1023,Z1023⟩,⟨Z1857,(R (R Z5435 u91 91) u109 109),Z1857,Z1857⟩,⟨(R u121 Z2951 121),Z6152,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7253 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z4975 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z5549,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3261 u128 128),Z6508,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z509,(R Z4362 u91 91),(R Z7520 u116 116),Z509⟩,⟨(R u126 Z1541 126),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5678 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6794,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4615 u107 107),(R Z7737 u28 28),(R u7 Z719 7)⟩,⟨Z1723,(R Z5227 u109 109),Z1723,Z1723⟩,⟨Z2668,(R Z5805 u107 107),Z2668,Z2668⟩,⟨Z3713,Z6924,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3992 u76 76) u91 91),Z7107,(R Z162 u20 20)⟩,⟨Z1076,(R (R Z4860 u76 76) u109 109),Z1076,Z1076⟩,⟨Z1897,(R (R Z5458 u91 91) u102 102),Z1897,Z1897⟩,⟨Z3018,Z6240,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7285 u116 116),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),(R (R Z5021 u107 107) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2171,(R Z5589 u107 107),Z2171,Z2171⟩,⟨Z3352,Z6600,Z3352,Z3352⟩⟩,⟨⟨Z564,(R Z4406 u117 117),(R Z7554 u47 47),Z564⟩,⟨Z1577,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R (R Z5709 u102 102) u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z6843 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z4714 u117 117),(R (R Z7756 u28 28) u47 47),(R (R Z808 u79 79) u112 112)⟩,⟨Z1758,(R Z5254 u117 117),Z1758,Z1758⟩,⟨(R Z2744 u61 61),(R Z5837 u109 109),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3760,Z6965,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R Z6980 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z7763 u28 28) u47 47),(R u1 Z819 1)⟩,⟨(R Z1764 u102 102),(R (R Z5260 u102 102) u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2781 62),Z5862,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4002 u76 76),(R Z7129 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1086,Z1086⟩,⟨Z1925,(R (R Z5464 u91 91) u107 107),Z1925,Z1925⟩,⟨(R u57 Z3029 57),Z6264,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4171 u20 20) u84 84),Z7299,(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5043 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2183,Z5597,Z2183,Z2183⟩,⟨Z3372,(R Z6644 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z606,Z4419,Z7584,Z606⟩,⟨Z1594,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),Z1594,Z1594⟩,⟨(R u121 Z2542 121),(R Z5716 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z6856,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3821,(R Z7019 u47 47),(R u65 Z24 65)⟩,⟨Z859,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R (R Z7815 u47 47) u116 116),Z859⟩,⟨Z1820,(R Z5283 u107 107),Z1820,Z1820⟩,⟨(R Z2850 u56 56),Z6008,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z261,(R Z4042 u76 76),(R Z7178 u28 28),Z261⟩,⟨Z1114,(R (R Z4904 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5487 u91 91) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6352,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4216,Z7407,(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R (R Z5071 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2246,(R Z5619 u107 107),Z2246,Z2246⟩,⟨Z3427,Z6719,Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4518 u102 102) u107 107),Z7636,Z657⟩,⟨Z1640,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1640,Z1640⟩,⟨Z2611,(R Z5746 u102 102),Z2611,Z2611⟩,⟨Z3620,Z6884,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R Z7051 u116 116),(R u1 Z40 1)⟩,⟨Z917,(R (R (R Z4802 u76 76) u91 91) u102 102),Z917,Z917⟩,⟨Z1836,(R Z5418 u91 91),Z1836,Z1836⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6080,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4087 u107 107),(R Z7217 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z4928 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2041 48),Z5522,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3229,Z6452,Z3229,Z3229⟩⟩,⟨⟨Z484,(R (R Z4328 u91 91) u102 102),(R Z7471 u47 47),Z484⟩,⟨Z1485,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1485,Z1485⟩,⟨Z2262,(R (R Z5655 u102 102) u109 109),Z2262,Z2262⟩,⟨Z3472,Z6760,Z3472,Z3472⟩⟩,⟨⟨Z696,Z4581,Z7701,Z696⟩,⟨(R u65 Z1692 65),(R (R Z5211 u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z5781,Z2655,Z2655⟩,⟨Z3671,Z6900,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,(R Z3895 u76 76),Z7078,Z88⟩,⟨Z1046,(R Z4843 u76 76),Z1046,Z1046⟩,⟨(R Z1868 u116 116),(R (R Z5443 u91 91) u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),Z6188,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R (R Z4139 u20 20) u84 84),Z7265,Z334⟩,⟨Z1196,Z4985,Z1196,Z1196⟩,⟨Z2145,(R Z5560 u109 109),Z2145,Z2145⟩,⟨Z3322,(R Z6536 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4380 u102 102),(R (R Z7528 u28 28) u47 47),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1554,(R (R Z5125 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z5685 u109 109),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3534,(R Z6803 u47 47),Z3534,Z3534⟩⟩,⟨⟨Z770,(R (R Z4635 u109 109) u117 117),(R Z7742 u28 28),Z770⟩,⟨Z1731,(R Z5236 u102 102),Z1731,Z1731⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z5813 u107 107) u117 117),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3722,Z6934,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R Z6993 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4743 u76 76) u109 109),(R (R Z7767 u28 28) u47 47),(R u1 Z827 1)⟩,⟨Z1788,(R Z5266 u102 102),Z1788,Z1788⟩,⟨(R Z2795 u56 56),Z5960,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4010 u76 76),(R (R Z7134 u28 28) u47 47),(R (R Z192 u76 76) u84 84)⟩,⟨Z1095,(R (R Z4875 u76 76) u107 107),Z1095,Z1095⟩,⟨Z1936,(R (R Z5469 u91 91) u117 117),Z1936,Z1936⟩,⟨(R u57 Z3033 57),(R Z6284 u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4183 u20 20) u84 84),(R Z7322 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),Z5056,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,(R Z5602 u102 102),Z2188,Z2188⟩,⟨Z3382,(R Z6668 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z620,(R Z4440 u109 109),(R Z7591 u28 28),Z620⟩,⟨(R (R Z1604 u79 79) u91 91),(R (R (R Z5149 u20 20) u84 84) u109 109),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2560,(R (R Z5723 u102 102) u107 107),Z2560,Z2560⟩,⟨Z3594,(R Z6861 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,Z7026,(R u65 Z28 65)⟩,⟨(R u26 Z873 26),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z7828 u116 116),(R u26 Z873 26)⟩,⟨Z1824,(R (R Z5288 u109 109) u117 117),Z1824,Z1824⟩,⟨(R u120 Z2859 120),(R Z6024 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z270,(R Z4048 u76 76),Z7195,Z270⟩,⟨Z1124,(R (R Z4909 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u71 Z2012 71),(R (R Z5499 u91 91) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6392 u47 47),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z440,(R Z4239 u117 117),(R Z7431 u47 47),Z440⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2250,(R Z5626 u109 109),Z2250,Z2250⟩,⟨Z3443,Z6732,Z3443,Z3443⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4531 u102 102),(R Z7646 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1649,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1649,Z1649⟩,⟨Z2619,(R (R Z5753 u107 107) u109 109),Z2619,Z2619⟩,⟨Z3637,Z6888,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7060,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R (R Z4809 u76 76) u91 91) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,(R Z5425 u91 91),Z1845,Z1845⟩,⟨(R u57 Z2941 57),Z6100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4100,(R Z7228 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z4954 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2075 120),Z5530,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3254,Z6468,Z3254,Z3254⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4336 u91 91) u107 107),(R Z7483 u47 47),(R Z491 u90 90)⟩,⟨Z1496,(R (R Z5110 u20 20) u84 84),Z1496,Z1496⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5664 u109 109),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3500,(R Z6783 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z702,(R (R Z4591 u107 107) u109 109),Z7713,Z702⟩,⟨(R u65 Z1700 65),(R Z5217 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R (R Z5790 u107 107) u109 109),Z2659,Z2659⟩,⟨Z3690,Z6906,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3977 u20 20) u76 76) u84 84),Z7083,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R (R (R Z4850 u76 76) u102 102) u107 107),Z1051,Z1051⟩,⟨Z1874,(R Z5448 u91 91),Z1874,Z1874⟩,⟨(R u121 Z2961 121),Z6208,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4147 u20 20) u84 84) u102 102),Z7273,(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4993 u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2160 u58 58),(R Z5565 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3326,(R Z6568 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4388 u107 107),(R Z7543 u47 47),Z550⟩,⟨Z1563,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1563,Z1563⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z5696,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨Z3548,(R Z6815 u47 47),Z3548,Z3548⟩⟩,⟨⟨(R u48 Z776 48),(R Z4646 u109 109),(R (R Z7746 u28 28) u116 116),(R u48 Z776 48)⟩,⟨Z1738,(R Z5243 u117 117),Z1738,Z1738⟩,⟨Z2723,(R Z5826 u109 109),Z2723,Z2723⟩,⟨Z3737,Z6940,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R (R Z6999 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4750 u76 76),Z7798,(R u65 Z843 65)⟩,⟨Z1797,Z5271,Z1797,Z1797⟩,⟨Z2825,Z5976,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4016 u76 76) u107 107),Z7154,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4881 u76 76) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1948 u46 46),(R (R Z5475 u91 91) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z3055 121),Z6304,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R Z7340 u47 47),(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5061 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2212 u47 47),(R Z5608 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3388,Z6688,Z3388,Z3388⟩⟩,⟨⟨Z631,Z4466,(R (R Z7595 u28 28) u116 116),Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5155 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u58 58),(R (R (R Z5728 u102 102) u109 109) u117 117),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3610,(R Z6867 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7038,(R u65 Z32 65)⟩,⟨Z897,(R (R Z4773 u76 76) u102 102),(R Z7844 u116 116),Z897⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨(R Z2877 u117 117),Z6040,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z287,Z4056,(R Z7200 u116 116),Z287⟩,⟨Z1128,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1128,Z1128⟩,⟨(R u71 Z2019 71),(R (R Z5505 u91 91) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),(R Z6410 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4314 u91 91),(R Z7448 u28 28),(R u26 Z452 26)⟩,⟨Z1459,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),Z1459,Z1459⟩,⟨(R u48 Z2254 48),(R Z5631 u109 109),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,Z6743,Z3451,Z3451⟩⟩,⟨⟨Z683,(R Z4554 u107 107),(R Z7671 u116 116),Z683⟩,⟨(R Z1658 u128 128),(R (R Z5182 u20 20) u84 84),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2629,(R Z5760 u107 107),Z2629,Z2629⟩,⟨Z3645,Z6892,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7067,(R u65 Z64 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4825 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1851,(R Z5431 u91 91),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6136,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4121 u20 20) u84 84),(R Z7248 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z4966,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5540 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3258 u128 128),(R Z6488 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z499,(R Z4350 u91 91),Z7504,Z499⟩,⟨(R u126 Z1530 126),(R (R Z5115 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5672 u107 107) u109 109),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3506,Z6789,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4607 u107 107) u117 117),(R Z7734 u28 28),(R u7 Z710 7)⟩,⟨Z1712,Z5222,Z1712,Z1712⟩,⟨(R Z2663 u116 116),(R (R Z5795 u107 107) u109 109),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z6920,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3984 u76 76),Z7091,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4857 u76 76) u102 102),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1888,(R (R Z5454 u91 91) u102 102),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6224 u47 47),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7277,(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5008 u102 102) u117 117),Z1222,Z1222⟩,⟨Z2164,Z5586,Z2164,Z2164⟩,⟨Z3339,Z6584,Z3339,Z3339⟩⟩,⟨⟨Z557,Z4402,(R Z7549 u47 47),Z557⟩,⟨Z1571,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1571,Z1571⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5704 u117 117),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3564,(R Z6839 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4688,(R (R Z7752 u28 28) u116 116),(R (R Z805 u76 76) u79 79)⟩,⟨Z1752,(R Z5249 u107 107),Z1752,Z1752⟩,⟨Z2738,(R Z5831 u109 109),Z2738,Z2738⟩,⟨Z3756,(R Z6956 u47 47),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,Z7011,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R Z7809 u47 47),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),Z5276,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2839,(R Z5992 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4027 u76 76),(R Z7165 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z4897 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R Z5482 u91 91) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6328,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4203,Z7364,(R u65 Z421 65)⟩,⟨Z1358,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1358,Z1358⟩,⟨Z2242,(R Z5613 u117 117),Z2242,Z2242⟩,⟨Z3417,Z6713,Z3417,Z3417⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4482 u109 109),(R Z7615 u47 47),(R (R Z651 u79 79) u109 109)⟩,⟨Z1634,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1634,Z1634⟩,⟨Z2596,(R (R Z5739 u102 102) u117 117),Z2596,Z2596⟩,⟨Z3615,(R Z6878 u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7046,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z4778 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1832,Z5306,Z1832,Z1832⟩,⟨(R u120 Z2920 120),Z6056,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4068,Z7207,(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2024,Z5511,Z2024,Z2024⟩,⟨(R u126 Z3208 126),Z6428,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4319 u91 91),Z7461,(R u26 Z459 26)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2258,(R Z5649 u117 117),Z2258,Z2258⟩,⟨Z3458,Z6749,Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z4559 u109 109),(R Z7692 u28 28),Z689⟩,⟨(R u1 Z1672 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z5766 u109 109),Z2634,Z2634⟩,⟨Z3656,Z6896,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7074,(R u65 Z68 65)⟩,⟨Z1030,(R Z4837 u76 76),Z1030,Z1030⟩,⟨Z1859,(R Z5438 u91 91),Z1859,Z1859⟩,⟨(R u121 Z2953 121),(R Z6160 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R Z7254 u28 28) u47 47),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z4977,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5550,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6512,Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z4364 u91 91),(R Z7522 u28 28),Z512⟩,⟨(R u126 Z1542 126),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2393 126),(R Z5679 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z6795,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z4616 u107 107),(R (R Z7738 u28 28) u47 47),(R u7 Z722 7)⟩,⟨Z1724,Z5230,Z1724,Z1724⟩,⟨Z2669,(R Z5806 u107 107),Z2669,Z2669⟩,⟨Z3715,Z6925,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,(R Z3994 u76 76),Z7113,Z163⟩,⟨Z1077,(R Z4863 u76 76),Z1077,Z1077⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5459 u91 91) u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3019 57),Z6244,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7287 u47 47),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R Z5027 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,(R Z5590 u109 109),Z2173,Z2173⟩,⟨Z3353,Z6604,Z3353,Z3353⟩⟩,⟨⟨(R Z569 u28 28),(R Z4407 u117 117),(R Z7558 u47 47),(R Z569 u28 28)⟩,⟨Z1579,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z1579,Z1579⟩,⟨(R u57 Z2516 57),(R Z5711 u102 102),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,(R Z6844 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z4716 u117 117),(R (R Z7757 u28 28) u116 116),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R Z1759 u102 102),Z5256,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2745 u61 61),Z5855,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3762,(R Z6968 u47 47),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R Z6982 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z821 1),(R Z4734 u76 76),(R (R Z7764 u28 28) u116 116),(R u1 Z821 1)⟩,⟨Z1765,(R Z5262 u102 102),Z1765,Z1765⟩,⟨(R u62 Z2789 62),(R Z5864 u117 117),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4006 u76 76) u102 102),(R Z7130 u28 28),(R Z189 u76 76)⟩,⟨Z1088,(R (R Z4870 u76 76) u107 107),Z1088,Z1088⟩,⟨Z1928,(R (R Z5465 u91 91) u109 109),Z1928,Z1928⟩,⟨(R u57 Z3030 57),Z6268,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4172 u20 20) u84 84),Z7300,(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5047 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2185,(R Z5598 u102 102),Z2185,Z2185⟩,⟨Z3373,Z6652,Z3373,Z3373⟩⟩,⟨⟨Z609,Z4420,(R Z7588 u28 28),Z609⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R (R Z5146 u20 20) u84 84) u102 102),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u121 Z2547 121),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6858,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7020 u116 116),(R u65 Z25 65)⟩,⟨Z864,(R (R (R Z4762 u20 20) u76 76) u84 84),Z7823,Z864⟩,⟨Z1821,(R Z5284 u107 107),Z1821,Z1821⟩,⟨(R u120 Z2856 120),Z6012,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z267,(R Z4043 u76 76),Z7184,Z267⟩,⟨Z1118,(R (R (R Z4906 u20 20) u84 84) u91 91),Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5494 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6356,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4220 u107 107),(R Z7409 u116 116),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5072 u20 20) u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2247 48),(R (R Z5621 u107 107) u117 117),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3428,Z6720,Z3428,Z3428⟩⟩,⟨⟨Z663,(R (R Z4520 u102 102) u107 107),Z7639,Z663⟩,⟨Z1643,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1643,Z1643⟩,⟨(R Z2612 u116 116),(R (R Z5748 u102 102) u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3632,Z6885,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7055,(R u1 Z41 1)⟩,⟨Z935,(R (R (R Z4804 u76 76) u91 91) u107 107),Z935,Z935⟩,⟨Z1837,(R Z5419 u91 91),Z1837,Z1837⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6084,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4088 u107 107),Z7220,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z4935,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2045 48),(R Z5523 u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6456 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4331 u91 91),(R Z7472 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5105 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2282,(R Z5657 u102 102),Z2282,Z2282⟩,⟨Z3491,(R Z6761 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z699,Z4583,Z7705,Z699⟩,⟨(R u65 Z1694 65),(R Z5212 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z5784 u117 117),Z2656,Z2656⟩,⟨Z3675,Z6901,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R Z7079 u47 47),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z4847 u76 76),Z1047,Z1047⟩,⟨(R Z1869 u116 116),(R Z5444 u91 91),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2958 121),Z6192,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4140 u20 20) u84 84),Z7267,(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),(R Z4987 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2151,(R Z5561 u109 109),Z2151,Z2151⟩,⟨Z3323,(R Z6548 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107),Z4383,(R (R Z7529 u28 28) u116 116),(R (R (R (R Z544 u76 76) u79 79) u91 91) u107 107)⟩,⟨Z1557,(R (R Z5126 u20 20) u84 84),Z1557,Z1557⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R Z5686 u109 109),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3545,(R Z6804 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u48 Z771 48),(R (R Z4636 u109 109) u117 117),(R Z7743 u28 28),(R u48 Z771 48)⟩,⟨Z1734,(R Z5238 u107 107),Z1734,Z1734⟩,⟨(R Z2690 u20 20),(R Z5816 u107 107),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3724,(R Z6936 u28 28),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R Z6996 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R Z4745 u76 76),(R (R Z7768 u28 28) u116 116),(R u1 Z828 1)⟩,⟨Z1789,(R Z5267 u102 102),Z1789,Z1789⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5964,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4012 u76 76),(R (R Z7135 u28 28) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z4877 u76 76) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,(R Z5471 u91 91),Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R Z6288 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z386,(R (R Z4184 u20 20) u84 84),(R Z7329 u47 47),Z386⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2198,(R (R Z5604 u102 102) u117 117),Z2198,Z2198⟩,⟨Z3384,Z6672,Z3384,Z3384⟩⟩,⟨⟨Z621,Z4461,(R Z7592 u28 28),Z621⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5151 u20 20) u84 84),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2572,(R (R Z5724 u102 102) u107 107),Z2572,Z2572⟩,⟨Z3595,Z6864,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R Z7029 u116 116),(R u65 Z29 65)⟩,⟨(R u26 Z882 26),(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R Z7830 u47 47) u116 116),(R u26 Z882 26)⟩,⟨Z1825,(R Z5290 u109 109),Z1825,Z1825⟩,⟨(R u120 Z2860 120),Z6028,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z271,(R (R Z4049 u20 20) u84 84),Z7197,Z271⟩,⟨Z1125,(R (R (R Z4910 u20 20) u84 84) u102 102),Z1125,Z1125⟩,⟨(R u71 Z2013 71),(R Z5501 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6400,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4240 u117 117),(R Z7434 u28 28),(R u26 Z443 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2251,(R Z5627 u109 109),Z2251,Z2251⟩,⟨Z3445,Z6733,Z3445,Z3445⟩⟩,⟨⟨Z679,(R (R Z4539 u102 102) u117 117),(R Z7648 u28 28),Z679⟩,⟨(R Z1654 u128 128),(R (R Z5178 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2620,(R Z5755 u107 107),Z2620,Z2620⟩,⟨Z3641,Z6889,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7061,(R u1 Z45 1)⟩,⟨Z943,(R Z4814 u76 76),Z943,Z943⟩,⟨Z1846,(R Z5426 u91 91),Z1846,Z1846⟩,⟨(R u57 Z2945 57),Z6104,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4108 u117 117),Z7234,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z4958 u91 91) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5531,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3255,Z6472,Z3255,Z3255⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4338 u91 91) u109 109),(R Z7491 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨Z1497,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1497,Z1497⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z5668 u117 117),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3501,Z6785,Z3501,Z3501⟩⟩,⟨⟨Z703,(R (R Z4592 u107 107) u109 109),(R Z7716 u116 116),Z703⟩,⟨(R u65 Z1701 65),(R (R Z5218 u91 91) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),(R (R Z5791 u107 107) u109 109),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,Z6913,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7084,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R (R Z4851 u76 76) u102 102) u109 109),Z1054,Z1054⟩,⟨Z1876,(R (R Z5450 u91 91) u117 117),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z6212,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4150 u20 20) u84 84),Z7274,(R u7 Z339 7)⟩,⟨Z1210,Z4996,Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5577 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,Z6572,Z3328,Z3328⟩⟩,⟨⟨Z551,(R Z4391 u109 109),(R Z7544 u116 116),Z551⟩,⟨Z1564,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1564,Z1564⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z5697,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨Z3550,Z6818,Z3550,Z3550⟩⟩,⟨⟨(R u48 Z777 48),(R Z4647 u109 109),(R Z7749 u28 28),(R u48 Z777 48)⟩,⟨Z1740,Z5245,Z1740,Z1740⟩,⟨Z2729,(R Z5827 u109 109),Z2729,Z2729⟩,⟨Z3738,Z6941,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,Z7003,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4751 u20 20) u76 76) u84 84),Z7799,(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z5272,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2836,Z5980,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4018 u76 76) u109 109),(R Z7155 u47 47),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z4882 u76 76) u109 109),Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R (R (R Z5477 u91 91) u107 107) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6308,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u1 Z398 1),Z4197,Z7349,(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,(R Z5609 u109 109),Z2213,Z2213⟩,⟨Z3390,(R (R Z6704 u47 47) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4467,(R Z7596 u28 28),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5156 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u58 58),(R (R Z5730 u102 102) u109 109),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3611,Z6874,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7041,(R u65 Z33 65)⟩,⟨Z909,(R Z4774 u76 76),(R (R Z7846 u47 47) u116 116),Z909⟩,⟨Z1829,Z5302,Z1829,Z1829⟩,⟨(R u120 Z2907 120),Z6044,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z290,(R Z4062 u91 91),Z7203,Z290⟩,⟨Z1129,(R (R Z4915 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u71 Z2021 71),(R Z5508 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R Z6412 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z453,(R Z4315 u91 91),(R Z7449 u28 28),Z453⟩,⟨Z1461,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1461,Z1461⟩,⟨(R u48 Z2255 48),(R Z5639 u117 117),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,Z6744,Z3452,Z3452⟩⟩,⟨⟨Z685,(R Z4555 u107 107),(R (R Z7685 u47 47) u116 116),Z685⟩,⟨Z1659,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1659,Z1659⟩,⟨Z2630,(R Z5762 u109 109),Z2630,Z2630⟩,⟨Z3647,Z6893,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7068,(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4830 u76 76) u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1853,(R (R Z5432 u91 91) u102 102),Z1853,Z1853⟩,⟨(R u121 Z2949 121),Z6144,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4123 u20 20) u84 84),(R Z7249 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z4967,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5541 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3259 u128 128),Z6492,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z500,(R (R Z4354 u91 91) u117 117),(R Z7510 u116 116),Z500⟩,⟨(R u126 Z1535 126),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5674 u107 107),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3517,(R Z6790 u47 47),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4608 u107 107) u117 117),(R Z7735 u28 28),(R u7 Z713 7)⟩,⟨Z1713,Z5223,Z1713,Z1713⟩,⟨(R Z2664 u116 116),(R Z5802 u107 107),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,(R Z6922 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3990 u76 76) u91 91),(R Z7097 u28 28),Z141⟩,⟨(R Z1074 u117 117),(R (R Z4858 u76 76) u102 102),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1893,(R (R (R Z5455 u91 91) u102 102) u107 107),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6232,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7279,(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),(R Z5010 u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2166,(R Z5587 u102 102),Z2166,Z2166⟩,⟨Z3341,(R Z6592 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z559,Z4404,(R Z7550 u116 116),Z559⟩,⟨Z1572,(R (R Z5136 u20 20) u84 84),Z1572,Z1572⟩,⟨Z2507,Z5707,Z2507,Z2507⟩,⟨Z3566,(R Z6840 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z4691,(R Z7753 u28 28),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1753,(R Z5250 u109 109),Z1753,Z1753⟩,⟨(R Z2740 u61 61),(R (R Z5833 u109 109) u117 117),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3758,(R Z6957 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R Z7014 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R Z7810 u116 116),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R (R Z5277 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2842,Z5996,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4030 u76 76),(R Z7167 u47 47),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z4899 u76 76) u117 117),Z1109,Z1109⟩,⟨(R u7 Z1984 7),(R (R Z5483 u91 91) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6332,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4212 u102 102),(R Z7367 u47 47),(R u65 Z422 65)⟩,⟨Z1359,(R (R Z5067 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u48 Z2243 48),Z5615,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3422,Z6715,Z3422,Z3422⟩⟩,⟨⟨Z652,(R Z4483 u109 109),(R Z7616 u116 116),Z652⟩,⟨Z1635,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1635,Z1635⟩,⟨(R Z2607 u116 116),(R Z5741 u102 102),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3616,(R Z6879 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7048,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4780 u76 76) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1833,(R Z5308 u117 117),Z1833,Z1833⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6060,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4080 u102 102),Z7211,(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R (R Z4920 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5513 u109 109),Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z6432,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4322 u91 91),Z7463,(R u26 Z460 26)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5101 u20 20) u84 84) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2259 48),Z5652,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3469,(R Z6754 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z691,Z4567,(R Z7693 u28 28),Z691⟩,⟨(R u1 Z1674 1),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,(R Z5767 u109 109),Z2635,Z2635⟩,⟨Z3663,Z6897,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7075,(R u65 Z69 65)⟩,⟨Z1032,(R (R Z4838 u76 76) u102 102),Z1032,Z1032⟩,⟨Z1862,(R (R Z5439 u91 91) u117 117),Z1862,Z1862⟩,⟨(R u121 Z2954 121),Z6168,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7255 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z4981,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R (R Z5551 u107 107) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z6516,Z3318,Z3318⟩⟩,⟨⟨Z514,(R Z4366 u91 91),(R Z7523 u28 28),Z514⟩,⟨(R u126 Z1546 126),(R (R Z5121 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),(R Z5681 u109 109),(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3524,Z6798,Z3524,Z3524⟩⟩,⟨⟨Z758,(R Z4618 u107 107),(R (R Z7739 u28 28) u116 116),Z758⟩,⟨Z1725,(R Z5231 u117 117),Z1725,Z1725⟩,⟨Z2674,(R (R Z5807 u107 107) u117 117),Z2674,Z2674⟩,⟨Z3716,Z6926,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3995 u76 76),Z7114,(R Z164 u20 20)⟩,⟨Z1079,(R (R Z4864 u76 76) u117 117),Z1079,Z1079⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5460 u91 91) u102 102) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6248,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4167 u20 20) u84 84),(R Z7288 u116 116),(R u71 Z363 71)⟩,⟨Z1235,(R Z5030 u109 109),Z1235,Z1235⟩,⟨Z2175,Z5592,Z2175,Z2175⟩,⟨Z3355,(R Z6620 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R Z570 u28 28),(R Z4408 u117 117),(R Z7559 u116 116),(R Z570 u28 28)⟩,⟨Z1581,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R Z5712 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R (R Z6845 u28 28) u47 47),Z3572,Z3572⟩⟩,⟨⟨Z811,(R Z4719 u117 117),(R Z7759 u28 28),Z811⟩,⟨(R Z1760 u102 102),Z5257,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2772,Z5856,Z2772,Z2772⟩,⟨Z3763,(R Z6972 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37819 ok37819)
