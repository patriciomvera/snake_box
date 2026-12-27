import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848888547098652) (lf 90117) (lf 90117)) (node (lf 11879637157) (lf 8486484160886587736122) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 1103473178237517846) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 8191102054232423186464) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017446539126980612) (lf 94566456148012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 9150539935839179931724) (lf 11879702701) (lf 11879702701)) (node (lf 69825498701903) (lf 134702523793446) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277151) (lf 8781650082664010203198) (lf 3277151) (lf 3277151))) (node (node (lf 99516339626131) (lf 8412634130898297126964) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956063) (lf 136354743648356) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805726941351) (lf 134703731245130) (lf 135805726941351) (lf 135805726941351)) (lf 1117012563415990362)) (node (node (lf 14966841503) (lf 112158642372662) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1130491476527284232) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 7969885229540465754124) (lf 811059) (lf 811059)) (lf 1035933474257109016))) (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 1597575) (lf 1597575)) (node (lf 12550774947) (lf 1116994970625966138) (lf 12550774947) (lf 12550774947)) (node (lf 1728595) (lf 137999715434522) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 828753601907441700) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723245044590002182) (lf 9150539918246993887276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 9150666036628746534988) (lf 3557187603) (lf 3557187603)) (node (lf 53332622901280) (lf 1130511270421233712) (lf 53332622901280) (lf 53332622901280)) (lf 131950455947288)) (node (node (lf 10256632915856606773254) (lf 136351522422836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 1008926171754922074) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098148) (lf 8191020976244990836744) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 126452897923174)) (node (node (lf 123705863954589) (lf 16643981366) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613961) (lf 1103500665089097736) (lf 1613961) (lf 1613961)) (node (lf 1859763) (lf 101165002719252) (lf 1859763) (lf 1859763)) (lf 116556688949272))) (node (node (node (lf 10000343173) (lf 10470015004) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 131954281152576) (lf 15906218125) (lf 15906218125)) (node (lf 119311307415701) (lf 1130494776672829472) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 8781505954281794551846) (lf 3277089) (lf 3277089))) (node (node (lf 2214731785) (lf 8855446056262632734764) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 8855446078252865290324) (lf 101716973625493) (lf 101716973625493)) (node (lf 15369789635) (lf 134704671424600) (lf 15369789635) (lf 15369789635)) (lf 125353386082358)) (node (node (lf 50031738724379) (lf 8855473082258443518004) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8855473106447699329120) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929871) (lf 7969786148149640167432) (lf 62129856929871) (lf 62129856929871)) (lf 810742494416699416)) (node (node (lf 1351843) (lf 125351439925302) (lf 1351843) (lf 1351843)) (node (lf 113263389532354) (lf 1103489670241091596) (lf 113263389532354) (lf 113263389532354)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929)) (lf 123152416636952))) (node (node (node (lf 1630343) (lf 9150666010240467468316) (lf 1630343) (lf 1630343)) (node (lf 1433767) (lf 9150611986836148224064) (lf 1433767) (lf 1433767)) (node (lf 16711950553) (lf 1130534359092019232) (lf 16711950553) (lf 16711950553)) (node (lf 3195205) (lf 972886383511928902) (lf 3195205) (lf 3195205))) (node (node (lf 1812127763) (lf 12080037940) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 123159932829786) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 1103500669115629636) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 14228185172)) (node (node (lf 1302559) (lf 1116994970222805046) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 1117019159479009382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131957436039342) (lf 6124985642184786214924) (lf 131957436039342) (lf 131957436039342)) (lf 116553870131224)) (node (node (lf 15369347237) (lf 8043645209526441345082) (lf 15369347237) (lf 15369347237)) (node (lf 13758931085) (lf 1103478675661520916) (lf 13758931085) (lf 13758931085)) (node (lf 69826438225983) (lf 7969885235038023893014) (lf 69826438225983) (lf 69826438225983)) (lf 6641602571436743295004)))) (node (node (node (node (lf 286731) (lf 1026906483658768412) (lf 286731) (lf 286731)) (node (lf 11879637129) (lf 9150593969139103825978) (lf 11879637129) (lf 11879637129)) (node (lf 1695949) (lf 134702523662358) (lf 1695949) (lf 1695949)) (node (lf 3178765) (lf 972878685319921696) (lf 3178765) (lf 3178765))) (node (node (lf 95118293049477) (lf 8043645201829859950636) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 136353133035596) (lf 11879686289) (lf 11879686289)) (node (lf 105785658228184424664121374) (lf 1130512369261789222) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342697) (lf 909835983359918150) (lf 3342697) (lf 3342697))) (node (node (lf 117108525670533) (lf 8265096207105371308084) (lf 117108525670533) (lf 117108525670533)) (node (lf 96111964126363120197550110) (lf 136354877866086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846502) (lf 1103503968992739416) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 123153758814215)) (node (node (lf 35736342749209) (lf 1026937269984591926) (lf 35736342749209) (lf 35736342749209)) (node (lf 1468229558850871302) (lf 1130494775062216712) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 2056437) (lf 7969669061156398088212) (lf 2056437) (lf 2056437)) (lf 954875276826345496))) (node (node (node (lf 873787397950718084) (lf 9150503880653881835548) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12483674284) (lf 8486421113790339317824) (lf 12483674284) (lf 12483674284)) (node (lf 14295916739) (lf 16845832218) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 7969903257133114802212) (lf 3211543) (lf 3211543))) (node (node (lf 1695889) (lf 125355869110316) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (node (lf 15101321433) (lf 1130514568956166192) (lf 15101321433) (lf 15101321433)) (lf 1008900883591462956)) (node (node (lf 10604437638) (lf 9150566944242804670516) (lf 10604437638) (lf 10604437638)) (node (lf 4362584096) (lf 8855473103149164445786) (lf 4362584096) (lf 4362584096)) (node (lf 7382851658) (lf 7010438362724686807048) (lf 7382851658) (lf 7382851658)) (lf 131950456062064)) (node (node (lf 123708011454621) (lf 1035947767908483126) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 7453376399873705295892) (lf 2007269) (lf 2007269)) (lf 15435874328))) (node (node (node (lf 13221601413) (lf 1008892085552283676) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 8412697187890150195264) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070629994644) (lf 138001058627616) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3309863) (lf 8781559997477323096102) (lf 3309863) (lf 3309863))) (node (node (lf 10805715085) (lf 1026915280154820652) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296204436) (lf 1026937270387376212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1035953273856082082) (lf 134706147819630) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136347495350283)) (node (node (lf 1286173) (lf 1080962875072053300) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 123153758896224) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 7969849198544423469064) (lf 69826438324327) (lf 69826438324327)) (lf 1035922479140667416)) (node (node (lf 1351717) (lf 126450951569462) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 8121139288) (lf 747680008495218710) (lf 8121139288) (lf 8121139288)) (lf 125351439925272))) (node (node (node (lf 1188959098322862084) (lf 7822230229749414133804) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452263) (lf 9150620994035402981440) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905947) (lf 134702523777060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211591) (lf 999917876880851032) (lf 3211591) (lf 3211591))) (node (node (lf 14161191059) (lf 1116991671687888948) (lf 14161191059) (lf 14161191059)) (node (lf 4161232946) (lf 131956025983066) (lf 4161232946) (lf 4161232946)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (lf 15033491552)) (node (node (lf 6375612447) (lf 981890277923356726) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 1117019159881777254) (lf 15369543875) (lf 15369543875)) (node (lf 62129856913457) (lf 7231790286609372577804) (lf 62129856913457) (lf 62129856913457)) (lf 126450682740760)) (node (node (lf 125906229502117) (lf 864793390150582330) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (node (lf 69826371108926) (lf 7969903249436533407766) (lf 69826371108926) (lf 69826371108926)) (lf 94568469331996)))) (node (node (node (node (lf 548899) (lf 1116978477548355612) (lf 548899) (lf 548899)) (node (lf 12416491657) (lf 9150611983537613340730) (lf 12416491657) (lf 12416491657)) (node (lf 1974477) (lf 1130512368188047382) (lf 1974477) (lf 1974477)) (node (lf 3293453) (lf 7453376406470775062560) (lf 3293453) (lf 3293453))) (node (node (lf 918820095555379332) (lf 8486421102795223040044) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953460881) (lf 9150593979034708475980) (lf 12953460881) (lf 12953460881)) (node (lf 1008928926708908190) (lf 134701315325990) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3252619) (lf 999907975907491910) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 9150539922645040398388) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405487) (lf 1032298) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870067985174806694) (lf 134705073422430) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 125351439925259)) (node (node (lf 35736342700049) (lf 1117009263874179126) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035941177349128326) (lf 138001058430984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 738671709728833556) (lf 2056439) (lf 2056439)) (lf 1117004865827602456))) (node (node (node (lf 2483101701) (lf 8855392004271011168284) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 8043735284817523802176) (lf 26941055082509) (lf 26941055082509)) (node (lf 981901281160872082) (lf 138001997414426) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231))) (node (node (lf 1433759) (lf 11543756844) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (node (lf 123709958062240) (lf 134701986414640) (lf 123709958062240) (lf 123709958062240)) (lf 98965106638900)) (node (node (lf 18143619768329) (lf 1008905279691817012) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691323553) (lf 1117012562409242714) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177901) (lf 828750301493461000) (lf 16175177901) (lf 16175177901)) (lf 864776894657298456)) (node (node (lf 1008911880453079196) (lf 119855223881782) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979623499) (lf 137998104739852) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523817079) (lf 1071938082557460500) (lf 8523817079) (lf 8523817079)) (lf 1032216))) (node (node (node (lf 7231862348606289805445) (lf 9150611967044938924060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 9150566950839874437184) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 1103490771094913056) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 8781650069469870669862) (lf 3244337) (lf 3244337))) (node (node (lf 1187977) (lf 1035922480751755308) (lf 1187977) (lf 1187977)) (node (lf 65425170161703) (lf 8855473099850629562452) (lf 65425170161703) (lf 65425170161703)) (node (lf 55531981545509) (lf 1130512370872401982) (lf 55531981545509) (lf 55531981545509)) (lf 12886007872)) (node (node (lf 18143888187405) (lf 954865381221548086) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1035953265735155812) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 891787499989942280) (lf 69826438291535) (lf 69826438291535)) (lf 954862082686615576)) (node (node (lf 55528357404677) (lf 131948912394294) (lf 55528357404677) (lf 55528357404677)) (node (lf 42336164282380) (lf 1103512759985618956) (lf 42336164282380) (lf 42336164282380)) (node (lf 1121531563521802424) (lf 891813891356016662) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1117019159478976536))) (node (node (node (lf 1187977) (lf 918828887084285996) (lf 1187977) (lf 1187977)) (node (lf 35737416605713) (lf 105561572851776) (lf 35737416605713) (lf 35737416605713)) (node (lf 51683154083866) (lf 1103490771363348516) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342663) (lf 130854232637544) (lf 3342663) (lf 3342663))) (node (node (lf 1220629) (lf 7822284277342989189172) (lf 1220629) (lf 1220629)) (node (lf 12819325107) (lf 126458870415456) (lf 12819325107) (lf 12819325107)) (node (lf 57731273252903) (lf 1130525565549002822) (lf 57731273252903) (lf 57731273252903)) (lf 16107233392)) (node (node (lf 4228112407) (lf 105560230330422) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 1117024657439916144) (lf 15369609413) (lf 15369609413)) (node (lf 16175194349) (lf 8191020978444014092300) (lf 16175194349) (lf 16175194349)) (lf 864793387331960856)) (node (node (lf 10846928735012479320070) (lf 116560715481146) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731143) (lf 1103500665894404116) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 8781623039076013375510) (lf 3227907) (lf 3227907)) (lf 7822230220953321111580)))) (node (node (node (node (lf 1335429) (lf 8265006121918684200988) (lf 1335429) (lf 1335429)) (node (lf 101166211170440) (lf 1035930177333149754) (lf 101166211170440) (lf 101166211170440)) (node (lf 1974497) (lf 134700241584150) (lf 1974497) (lf 1974497)) (node (lf 3260687) (lf 7969903254934091546656) (lf 3260687) (lf 3260687))) (node (node (lf 385041) (lf 8265096202707324796972) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 1026932873683042380) (lf 1466419) (lf 1466419)) (node (lf 122610177917086) (lf 134702523875376) (lf 122610177917086) (lf 122610177917086)) (node (lf 1105944) (lf 1071967769371410506) (lf 1105944) (lf 1105944))) (node (node (lf 954862087519248516) (lf 125356405981236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565935583390) (lf 8412724223781565628506) (lf 105565935583390) (lf 105565935583390)) (node (lf 66528037642341) (lf 138004682096744) (lf 66528037642341) (lf 66528037642341)) (lf 125353386295396)) (node (node (lf 87046200935750735069642768) (lf 15301640246) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1777863) (lf 1103490769484300296) (lf 1777863) (lf 1777863)) (node (lf 2056419) (lf 747678908983590932) (lf 2056419) (lf 2056419)) (lf 1026937269984591896))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (node (lf 26391299260428) (lf 123158187999296) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216547348) (lf 16442523674) (lf 48384216547348) (lf 48384216547348)) (node (lf 3277083) (lf 101166210678822) (lf 3277083) (lf 3277083))) (node (node (lf 1187857) (lf 9150566939844758159404) (lf 1187857) (lf 1187857)) (node (lf 3557179412) (lf 8855419056655101018196) (lf 3557179412) (lf 3557179412)) (node (lf 7181492323) (lf 134703329247300) (lf 7181492323) (lf 7181492323)) (lf 105562176487478)) (node (node (lf 48930482233365) (lf 8486529193584326639668) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115624206496) (lf 1117012562812010586) (lf 106115624206496) (lf 106115624206496)) (node (lf 1080994217999302828) (lf 720650714149552136) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035913683047514136)) (node (node (lf 2617548835) (lf 1080987063388209206) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 1103478675124649996) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800631) (lf 8191075027137100775446) (lf 8523800631) (lf 8523800631)) (lf 1117012562409111576))) (node (node (node (lf 581639) (lf 9150620974244193681436) (lf 581639) (lf 581639)) (node (lf 1450159) (lf 1008911876761583680) (lf 1450159) (lf 1450159)) (node (lf 1549304248486494232) (lf 1103503965234642976) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3277119) (lf 7969903263730184568880) (lf 3277119) (lf 3277119))) (node (node (lf 1204243) (lf 9150666019036560490540) (lf 1204243) (lf 1204243)) (node (lf 531454995955236886) (lf 116556689129556) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 55531914428452) (lf 1130525565012131902) (lf 55531914428452) (lf 55531914428452)) (lf 1026932871938015243)) (node (node (lf 10738704532) (lf 1026922976333217846) (lf 10738704532) (lf 10738704532)) (node (lf 55531042086981) (lf 9150666049822886068324) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058031) (lf 5534689831825006821388) (lf 132507192058031) (lf 132507192058031)) (lf 1116991671687872536)) (node (node (lf 125905692565667) (lf 131949851967542) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980237) (lf 1103469879568367636) (lf 13758980237) (lf 13758980237)) (node (lf 2056429) (lf 7969849206241004863510) (lf 2056429) (lf 2056429)) (lf 8456585240))) (node (node (node (lf 1155085) (lf 1008900880973873196) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 8265096220299510841420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 137453652033738) (lf 134701181108260) (lf 137453652033738) (lf 137453652033738)) (node (lf 3178841) (lf 891817186803892286) (lf 3178841) (lf 3178841))) (node (node (lf 46732801155093) (lf 9150449850652492824628) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244527) (lf 15033417824) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143526599) (lf 1130534361642156102) (lf 131407143526599) (lf 131407143526599)) (lf 1106046)) (node (node (lf 12819112095) (lf 13690830902) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 1103464381204840456) (lf 125908377247941) (lf 125908377247941)) (node (lf 974947) (lf 7969669056758351577100) (lf 974947) (lf 974947)) (lf 12885426200)) (node (node (lf 88859811120685952352403462) (lf 125356808634426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 137998775828502) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 1071965570347876378) (lf 3318163) (lf 3318163)) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 155653) (lf 10469425180) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 981886980462428218) (lf 12416508069) (lf 12416508069)) (node (lf 14966972615) (lf 1130494776001740822) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 747685506053357600) (lf 3260681) (lf 3260681))) (node (node (lf 81000834017453136398098442) (lf 102266124582956) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 954875279644983372) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701855) (lf 138001058676774) (lf 69825498701855) (lf 69825498701855)) (node (lf 3318163) (lf 1071961172301643838) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 918833287144243252) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576148527) (lf 15301853284) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 138002266128458) (lf 131407143297191) (lf 131407143297191)) (lf 119855828156506)) (node (node (lf 999903581619609750) (lf 14227767350) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1468216364241534982) (lf 1103472077786349576) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 679987) (lf 8781541968785162420236) (lf 679987) (lf 679987)) (lf 105560230330392))) (node (node (node (lf 1335443) (lf 864776898818342940) (lf 1335443) (lf 1335443)) (node (lf 12550791331) (lf 112163071557696) (lf 12550791331) (lf 12550791331)) (node (lf 6107603027) (lf 137999849668634) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 972878685588357156) (lf 3227925) (lf 3227925))) (node (node (lf 1187975) (lf 954857687458938924) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1117004866230616140) (lf 3959873587) (lf 3959873587)) (node (lf 6510329888) (lf 1103490772168654896) (lf 6510329888) (lf 6510329888)) (lf 136348502523928)) (node (node (lf 86871553228934) (lf 12080627764) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356162593) (lf 8486529214475047567450) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099)) (lf 136348502524010)) (node (node (lf 123708011454623) (lf 1032246) (lf 123708011454623) (lf 123708011454623)) (node (lf 14564237449) (lf 1130525561388253192) (lf 14564237449) (lf 14564237449)) (node (lf 1728691) (lf 1071957876316946452) (lf 1728691) (lf 1728691)) (lf 14630469656))) (node (node (node (lf 13221568645) (lf 981870489130188828) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109380) (lf 1103478676466827296) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162407) (lf 7453376409769309945894) (lf 3162407) (lf 3162407))) (node (node (lf 3288473609) (lf 9150593961442522431532) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296319140) (lf 9150593983432754987092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15369789603) (lf 134705074077790) (lf 15369789603) (lf 15369789603)) (lf 9060565046)) (node (node (lf 85231410240267290920763402) (lf 1035926878798266420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 9150621011627589025888) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929839) (lf 855785093397463048) (lf 62129856929839) (lf 62129856929839)) (lf 954857684640038936)) (node (node (lf 1368227) (lf 1080989262411497526) (lf 1368227) (lf 1368227)) (node (lf 119860593524939) (lf 1103490769752735756) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528440295513) (lf 7305658333195195957270) (lf 66528440295513) (lf 66528440295513)) (lf 1080987063388209176))) (node (node (node (lf 1122313) (lf 1080949680932519964) (lf 1122313) (lf 1122313)) (node (lf 1564847) (lf 1026926276613275712) (lf 1564847) (lf 1564847)) (node (lf 136354476007636) (lf 1130494776941264932) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227973) (lf 999907981276201030) (lf 3227973) (lf 3227973))) (node (node (lf 5570224147) (lf 1008905279020384308) (lf 5570224147) (lf 5570224147)) (node (lf 136352328261812) (lf 125358956118106) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099004218327990436) (lf 1103503967650562116) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1117009264881107028)) (node (node (lf 2214846491) (lf 102263037575222) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 126452293779558) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1080995317645164718) (lf 6493920523659648335884) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 442392)) (node (node (lf 12148056197) (lf 8265006138411358617658) (lf 12148056197) (lf 12148056197)) (node (lf 15906480269) (lf 134702523645972) (lf 15906480269) (lf 15906480269)) (node (lf 69826908110942) (lf 8191246163922941165590) (lf 69826908110942) (lf 69826908110942)) (lf 774704901438930972)))) (node (node (node (node (lf 548875) (lf 1035913683047727132) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 1008908579568877626) (lf 12416508041) (lf 12416508041)) (node (lf 1843407) (lf 1130507970141470742) (lf 1843407) (lf 1843407)) (node (lf 3195149) (lf 101165808025632) (lf 3195149) (lf 3195149))) (node (node (lf 112710479093893) (lf 864785693569187884) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 13691240524) (lf 16174686381) (lf 16174686381)) (node (lf 123710025195727) (lf 1130514568285077542) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244399) (lf 8781560015069509140550) (lf 3244399) (lf 3244399))) (node (node (lf 117110136348821) (lf 8412670159695316156468) (lf 117110136348821) (lf 117110136348821)) (node (lf 96114251527134608856825886) (lf 15436071014) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1071983720075411622) (lf 134704670769240) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 123154363039840)) (node (node (lf 35736342732825) (lf 1035944469373550646) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 1103478674856214536) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007267) (lf 8191029990041315360788) (lf 2007267) (lf 2007267)) (lf 13690830872))) (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (node (lf 12483657890) (lf 9150503900445091135552) (lf 12483657890) (lf 12483657890)) (node (lf 14295916691) (lf 138001460477978) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 1302663) (lf 11543593004) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 126458065109076) (lf 12148170915) (lf 12148170915)) (node (lf 123710025179297) (lf 1103500667773452336) (lf 123710025179297) (lf 123710025179297)) (lf 1008900880973791243)) (node (node (lf 18143619768341) (lf 981883683269722164) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362469408) (lf 9150621008329054142554) (lf 4362469408) (lf 4362469408)) (node (lf 7181451338) (lf 7969669054559328321544) (lf 7181451338) (lf 7181451338)) (lf 136348502573176)) (node (node (lf 123708011454609) (lf 119853881704502) (lf 123708011454609) (lf 123708011454609)) (node (lf 50033081294923) (lf 1103463281961631756) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007253) (lf 891794097059708948) (lf 2007253) (lf 2007253)) (lf 868376))) (node (node (node (lf 11074183301) (lf 8855446047466539712540) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8486484164185122619456) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1103486373048336416) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 8191327237512327004198) (lf 3326247) (lf 3326247))) (node (node (lf 11879456909) (lf 9150611975841031946284) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 8855464092651374805076) (lf 34638307680295) (lf 34638307680295)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (lf 8456159239)) (node (node (lf 18143888236565) (lf 1116991672091082804) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 9150666047623862812768) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 8191210127429340741640) (lf 61030076833871) (lf 61030076833871)) (lf 1080958476085461016)) (node (node (lf 29140078338083) (lf 1080990361923141686) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336231399437) (lf 1103500665357533196) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121024600) (lf 7305703369191469744150) (lf 8121024600) (lf 8121024600)) (lf 1080989262411497496))) (node (node (node (lf 1188963496369373188) (lf 8412526040109193527340) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040583343) (lf 1035933475868033088) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 118759604682840) (lf 3227975) (lf 3227975))) (node (node (lf 12013723795) (lf 98964502659124) (lf 12013723795) (lf 12013723795)) (node (lf 34088820293658) (lf 136354072559706) (lf 34088820293658) (lf 34088820293658)) (node (lf 61029942616163) (lf 1103492972668338246) (lf 61029942616163) (lf 61029942616163)) (lf 15301927012)) (node (node (lf 2080595991) (lf 1008911876090232886) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1117024657037197418) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584202856) (lf 7305577262904345001996) (lf 7584202856) (lf 7584202856)) (lf 131948911968280)) (node (node (lf 125905692565637) (lf 9150449853951027707962) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 8191264178321450680342) (lf 3162371) (lf 3162371)) (lf 8412490002516081475612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770363125788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 1026922978078392378) (lf 12416589961) (lf 12416589961)) (node (lf 1679505) (lf 1130514567211335702) (lf 1679505) (lf 1679505)) (node (lf 3162383) (lf 7969885240535582031904) (lf 3162383) (lf 3162383))) (node (node (lf 918828891648401540) (lf 918828890439909420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174817457) (lf 8486529206778466173004) (lf 16174817457) (lf 16174817457)) (node (lf 123160269373598) (lf 137999850209318) (lf 123160269373598) (lf 123160269373598)) (node (lf 3187075) (lf 8781650087062056714310) (lf 3187075) (lf 3187075))) (node (node (lf 954862087519248530) (lf 954862085505450036) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115691405471) (lf 136355548954736) (lf 106115691405471) (lf 106115691405471)) (node (lf 62129454243941) (lf 138003608305758) (lf 62129454243941) (lf 62129454243941)) (lf 1080989263955099748)) (node (node (lf 53330676293657) (lf 116556688949302) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630405) (lf 1103486371437723656) (lf 1630405) (lf 1630405)) (node (lf 2023651) (lf 828753600833699860) (lf 2023651) (lf 2023651)) (lf 14227767320))) (node (node (node (lf 4630585349) (lf 9150539909450900865052) (lf 4630585349) (lf 4630585349)) (node (lf 3221594148) (lf 954868681233039424) (lf 3221594148) (lf 3221594148)) (node (lf 1744981) (lf 138002265882650) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 909828290939273254) (lf 3162395) (lf 3162395))) (node (node (lf 1695903) (lf 8265123224305089069100) (lf 1695903) (lf 1695903)) (node (lf 837768498751226002) (lf 14228111444) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1859683) (lf 138000521297968) (lf 1859683) (lf 1859683)) (lf 12080701492)) (node (node (lf 48930482233367) (lf 8855446060660679245876) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288670369) (lf 119855224012890) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676941) (lf 7010483398720960593928) (lf 15906676941) (lf 15906676941)) (lf 918820090991050776)) (node (node (lf 1008911880453079184) (lf 1026943867054456886) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979639883) (lf 1130491476795719692) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 828750302432985110) (lf 8121147495) (lf 8121147495)) (lf 1008926169741606936))) (node (node (node (lf 73735) (lf 1026906485403975708) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 981890280339488832) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769369) (lf 1103492970118201376) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260721) (lf 972878686393663536) (lf 3260721) (lf 3260721))) (node (node (lf 11879587985) (lf 1080958476085968940) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161687) (lf 9150621005030519259220) (lf 65425170161687) (lf 65425170161687)) (node (lf 57731139018789) (lf 1130514569895690302) (lf 57731139018789) (lf 57731139018789)) (lf 981890277923356679)) (node (node (lf 17594132365324) (lf 12482723894) (lf 17594132365324) (lf 17594132365324)) (node (lf 8338874188302428700867) (lf 1035953267077333092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291503) (lf 8191327221019652587528) (lf 69826438291503) (lf 69826438291503)) (lf 12080021528)) (node (node (lf 11611185315) (lf 136347495776310) (lf 11611185315) (lf 11611185315)) (node (lf 5167939596) (lf 1130534357749841932) (lf 5167939596) (lf 5167939596)) (node (lf 136905573990584) (lf 972878684648833046) (lf 136905573990584) (lf 136905573990584)) (lf 126452293746712))) (node (node (node (lf 106507) (lf 954857684640120876) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 1080969472141819968) (lf 62126769446957) (lf 62126769446957)) (node (lf 50033282596890) (lf 1103492970386636836) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162443) (lf 7969876249829001691198) (lf 3162443) (lf 3162443))) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (node (lf 137451705688242) (lf 15033253984) (lf 137451705688242) (lf 137451705688242)) (node (lf 61029808365607) (lf 134703462809670) (lf 61029808365607) (lf 61029808365607)) (lf 16643981319)) (node (node (lf 6375596055) (lf 1116998268757737526) (lf 6375596055) (lf 6375596055)) (node (lf 15369674949) (lf 1103458883646619656) (lf 15369674949) (lf 15369674949)) (node (lf 16175194289) (lf 666609717644263436) (lf 16175194289) (lf 16175194289)) (lf 102261695397912)) (node (node (lf 10847144907794593103878) (lf 9150539925943575281722) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 134700107366420) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 1071939182069088278) (lf 3252619) (lf 3252619)) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 8412580074508629049372) (lf 1597573) (lf 1597573)) (node (lf 101166882275464) (lf 1080966172667363386) (lf 101166882275464) (lf 101166882275464)) (node (lf 1843345) (lf 137998776467478) (lf 1843345) (lf 1843345)) (node (lf 3293455) (lf 8191327234213792120864) (lf 3293455) (lf 3293455))) (node (node (lf 647185) (lf 8412670155297269645356) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 8855473095452583051340) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 1103486374122078256) (lf 1843297) (lf 1843297)) (node (lf 125351036649483) (lf 1071975465952804952) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 8486511200076538052698) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1621357445551800420) (lf 5460866824533992112136) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 125352782102539)) (node (node (lf 87046201075363972919820304) (lf 15435874358) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630345) (lf 1130512367248523272) (lf 1630345) (lf 1630345)) (node (lf 2056403) (lf 828759098391920660) (lf 2056403) (lf 2056403)) (lf 116555346771992))) (node (node (node (lf 4630683653) (lf 10469851164) (lf 4630683653) (lf 4630683653)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (node (lf 46734747664404) (lf 16845176858) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178785) (lf 1071957877524906022) (lf 3178785) (lf 3178785))) (node (node (lf 1140957193) (lf 981879285223211052) (lf 1140957193) (lf 1140957193)) (node (lf 29140413874196) (lf 981901275455766612) (lf 29140413874196) (lf 29140413874196)) (node (lf 7181459523) (lf 134703463465030) (lf 7181459523) (lf 7181459523)) (lf 1105974)) (node (node (lf 48929945329673) (lf 1026919678201331764) (lf 48929945329673) (lf 48929945329673)) (node (lf 869299194036617376) (lf 1026943867457142880) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1957999) (lf 828753600028393480) (lf 1957999) (lf 1957999)) (lf 85769020735512)) (node (node (lf 3422871587) (lf 1117015860944044086) (lf 3422871587) (lf 3422871587)) (node (lf 120410282221763) (lf 1130500272888872972) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 720658410730946582) (lf 7986798647) (lf 7986798647)) (lf 119855223881752))) (node (node (node (lf 1122439) (lf 1035913684658733084) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 8855446067257749012544) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 1130525562998865952) (lf 15101272277) (lf 15101272277)) (node (lf 3309887) (lf 972881985465417790) (lf 3309887) (lf 3309887))) (node (node (lf 1543675923) (lf 1080958477025542188) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 9150666041026793046100) (lf 12953526453) (lf 12953526453)) (node (lf 57181383196708) (lf 134702925938750) (lf 57181383196708) (lf 57181383196708)) (lf 112157300195339)) (node (node (lf 10738704524) (lf 1035930175722176566) (lf 10738704524) (lf 10738704524)) (node (lf 55530505150469) (lf 1080989263351119972) (lf 55530505150469) (lf 55530505150469)) (node (lf 131957436235982) (lf 666609712409772044) (lf 131957436235982) (lf 131957436235982)) (lf 102258474139672)) (node (node (lf 125906229436579) (lf 136347898544182) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 1103472078591655956) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 855766399552307222) (lf 2007277) (lf 2007277)) (lf 1117024657037197336))) (node (node (node (lf 42334217805837) (lf 94565113970732) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 8412670172889455689804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1126021967331868874) (lf 1103512761596231716) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277145) (lf 8781541996272953114686) (lf 3277145) (lf 3277145))) (node (node (lf 29139004465157) (lf 7822338320538517733428) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956091) (lf 126459138850916) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143526567) (lf 1103500669518282826) (lf 131407143526567) (lf 131407143526567)) (lf 1026940570868416602)) (node (node (lf 14966595743) (lf 1035940071326974006) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1130485978969063432) (lf 125907840311429) (lf 125907840311429)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931)) (lf 981890277923356696)) (node (node (lf 15503515811) (lf 131953878499386) (lf 15503515811) (lf 15503515811)) (node (lf 1958095) (lf 1103469879702585366) (lf 1958095) (lf 1958095)) (node (lf 3326211) (lf 972888576092618778) (lf 3326211) (lf 3326211)) (lf 837755296490635292))))) (node (node (node (node (node (lf 286725) (lf 981870486713974812) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 981886981804605498) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 1103478675795738646) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 7969786161343779700768) (lf 3293449) (lf 3293449))) (node (node (lf 95118293082253) (lf 837764095804915756) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 123158993305676) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364451407) (lf 1130507971215212582) (lf 69825364451407) (lf 69825364451407)) (node (lf 3228009) (lf 7969903275824812474438) (lf 3228009) (lf 3228009))) (node (node (lf 117110136283283) (lf 918833288486420532) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 15435907174) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 1103512764146368586) (lf 135805189808295) (lf 135805189808295)) (lf 1080987063388209163)) (node (node (lf 1318945) (lf 981901273039798326) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1130493675550572552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 64877763379250) (lf 7969903243938975268876) (lf 64877763379250) (lf 64877763379250)) (lf 1116998268757737496))) (node (node (node (lf 1597587) (lf 112160655638556) (lf 1597587) (lf 1597587)) (node (lf 102266259734690) (lf 8043699256020504772672) (lf 102266259734690) (lf 102266259734690)) (node (lf 6107586627) (lf 134701985955866) (lf 6107586627) (lf 6107586627)) (node (lf 3326229) (lf 7969849213937586257956) (lf 3326229) (lf 3326229))) (node (node (lf 1302673) (lf 119858310889516) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (node (lf 53332622901280) (lf 1130512369932877872) (lf 53332622901280) (lf 53332622901280)) (lf 9060728856)) (node (node (lf 86871553228934) (lf 8265123228703135580212) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738289045536) (lf 1026940568922259546) (lf 35738289045536) (lf 35738289045536)) (node (lf 60480320979018) (lf 6493929528659879837704) (lf 60480320979018) (lf 60480320979018)) (lf 9060728938)) (node (node (lf 106113677893777) (lf 1008926169741606966) (lf 106113677893777) (lf 106113677893777)) (node (lf 1777801) (lf 134699302060040) (lf 1777801) (lf 1777801)) (node (lf 9224480056518695862450) (lf 7969849205141493235732) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15033171992))) (node (node (node (lf 10000375941) (lf 8412724189696705167388) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 12885934144) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098997070630109332) (lf 1130500274231050272) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227943) (lf 8191246172719034187814) (lf 3227943) (lf 3227943))) (node (node (lf 3288604689) (lf 1008900882987483180) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319124) (lf 1008922873220038740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15504007363) (lf 138003608961118) (lf 15504007363) (lf 15504007363)) (lf 131950455947318)) (node (node (lf 85232590831888008332066826) (lf 1116991671688314932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 1035951068054077536) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 972878683709308936) (lf 69826572574823) (lf 69826572574823)) (lf 11543085080)) (node (node (lf 1466531) (lf 1117018059967332406) (lf 1466531) (lf 1466531)) (node (lf 119860459299010) (lf 1130512367516958732) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528373178456) (lf 7969741119849947774998) (lf 66528373178456) (lf 66528373178456)) (lf 123153758814232))) (node (node (node (lf 9739988966106397196292) (lf 1116978477951549468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1958063) (lf 1035933474525855808) (lf 1958063) (lf 1958063)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3342661) (lf 108864000032838) (lf 3342661) (lf 3342661))) (node (node (lf 10134659219) (lf 1035926877187260468) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 134703328591940) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 116557293273172)) (node (node (lf 2214846487) (lf 954868679756480566) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 9150666050922397696102) (lf 13758931139) (lf 13758931139)) (node (lf 131407076245678) (lf 828743704692031500) (lf 131407076245678) (lf 131407076245678)) (lf 123151745204248)) (node (node (lf 15369412773) (lf 8412580091001303466042) (lf 15369412773) (lf 15369412773)) (node (lf 1062962225558880396) (lf 138001058529300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826908110910) (lf 891795196571336726) (lf 69826908110910) (lf 69826908110910)) (lf 7527046286976412385308)))) (node (node (node (node (lf 286739) (lf 85769020948508) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 1026922976736215098) (lf 12416589989) (lf 12416589989)) (node (lf 1974479) (lf 1103489670912180246) (lf 1974479) (lf 1974479)) (node (lf 3244301) (lf 7969849211738563002400) (lf 3244301) (lf 3244301))) (node (node (lf 112711552966797) (lf 9150449846254446313516) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 8412724216084984234060) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195679) (lf 1103500667102363686) (lf 123710025195679) (lf 123710025195679)) (node (lf 3285391) (lf 972886378143219782) (lf 3285391) (lf 3285391))) (node (node (lf 117110136283269) (lf 954862084163272756) (lf 117110136283269) (lf 117110136283269)) (node (lf 96114251527134608588390430) (lf 16107044970) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108012517094375590) (lf 1103512765085892696) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035953267681312868)) (node (node (lf 53328528777241) (lf 116555346772022) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 1130500272620437512) (lf 15503777987) (lf 15503777987)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251)) (lf 1008918473160097816))) (node (node (node (lf 872488965) (lf 8412670146501176623132) (lf 872488965) (lf 872488965)) (node (lf 12483674274) (lf 918839885556187200) (lf 12483674274) (lf 12483674274)) (node (lf 14698569923) (lf 134703328296986) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 1433735) (lf 131952938975276) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 14227947604) (lf 12148170899) (lf 12148170899)) (node (lf 15101321377) (lf 1103503966308384816) (lf 15101321377) (lf 15101321377)) (lf 94565113888779)) (node (node (lf 13745439023113) (lf 8412724202890844700724) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389105) (lf 1035947769519194202) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175177957) (lf 8191029983444245594120) (lf 16175177957) (lf 16175177957)) (lf 774704900767711256)) (node (node (lf 864779649745649808) (lf 1080983764853276726) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829174317131) (lf 1130484879725854732) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007221) (lf 8781541973183208931348) (lf 2007221) (lf 2007221)) (lf 16107044888))) (node (node (node (lf 13221666949) (lf 9150593952646429409308) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 981890278997311552) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 1130507970812559392) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 972868785957175334) (lf 3178801) (lf 3178801))) (node (node (lf 1187981) (lf 1026915281496997932) (lf 1187981) (lf 1187981)) (node (lf 34638307680279) (lf 1026937271729553492) (lf 34638307680279) (lf 34638307680279)) (node (lf 57731139264581) (lf 1103489673596534846) (lf 57731139264581) (lf 57731139264581)) (lf 8456159243)) (node (node (lf 18143888236557) (lf 864793387331960886) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1080987064327864416) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324303) (lf 855758702970912776) (lf 69826438324303) (lf 69826438324303)) (lf 1116987273641295896)) (node (node (lf 29140078338053) (lf 1117019159478976566) (lf 29140078338053) (lf 29140078338053)) (node (lf 5167988804) (lf 1130525561656688652) (lf 5167988804) (lf 5167988804)) (node (lf 136905708437720) (lf 7969786155846221561878) (lf 136905708437720) (lf 136905708437720)) (lf 125352782102552))) (node (node (node (lf 1188963496839159814) (lf 810742498040643628) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1450033) (lf 1080969471202246720) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260743) (lf 1071975470918910040) (lf 3260743) (lf 3260743))) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (node (lf 4161232922) (lf 14630764634) (lf 4161232922) (lf 4161232922)) (node (lf 61029942616135) (lf 1130514570432561222) (lf 61029942616135) (lf 61029942616135)) (lf 15436144742)) (node (node (lf 4228112411) (lf 1026926274868150326) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 131949851967594) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584202800) (lf 7453151215494289850380) (lf 7584202800) (lf 7584202800)) (lf 136347495350296)) (node (node (lf 125906229436549) (lf 864793391492759610) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 1103490770289606676) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 8191327228716233981974) (lf 3187075) (lf 3187075)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1106053) (lf 9150422815860589019164) (lf 1106053) (lf 1106053)) (node (lf 101166882275492) (lf 1035930175990972474) (lf 101166882275492) (lf 101166882275492)) (node (lf 16175079629) (lf 1103500666028621846) (lf 16175079629) (lf 16175079629)) (node (lf 3211535) (lf 891800694129475616) (lf 3211535) (lf 3211535))) (node (node (lf 918828892453732493) (lf 116559775957036) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607889) (lf 8855464088253328293964) (lf 132504104607889) (lf 132504104607889)) (node (lf 1008928926708908190) (lf 1103512761730449446) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3219847) (lf 8191327257303536304202) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 119858847760436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864796144299262110) (lf 16107159664) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755045) (lf 1130534363252768862) (lf 66527500755045) (lf 66527500755045)) (lf 1080989262411497483)) (node (node (lf 53330676293649) (lf 14630469686) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564253893) (lf 1130507969201946632) (lf 14564253893) (lf 14564253893)) (node (lf 2023635) (lf 7969741118750436147220) (lf 2023635) (lf 2023635)) (lf 981901273039798296))) (node (node (node (lf 1409392645) (lf 119857237147676) (lf 1409392645) (lf 1409392645)) (node (lf 3221594124) (lf 954868682575216704) (lf 3221594124) (lf 3221594124)) (node (lf 48933972254741) (lf 138003205521434) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163))) (node (node (lf 1695919) (lf 981879283881033772) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 8486484175180238897236) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 1130534360165761072) (lf 6913040483) (lf 6913040483)) (lf 12080021515)) (node (node (lf 48929945346057) (lf 9150593965840568942644) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624272048) (lf 9150666044325327929434) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676909) (lf 7969714090555602108424) (lf 15906676909) (lf 15906676909)) (lf 10469212184)) (node (node (lf 1008911880453062800) (lf 1035951066443415606) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99739700883462732043010058) (lf 1103472078054785036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 7010483406417541988374) (lf 8121147447) (lf 8121147447)) (lf 1026940568519524376))) (node (node (node (lf 188423) (lf 1035913683316555804) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 8412724209487914467392) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297300) (lf 1130514567882424352) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3309873) (lf 7969849220534656024624) (lf 3309873) (lf 3309873))) (node (node (lf 1319057) (lf 1116987273641803820) (lf 1319057) (lf 1319057)) (node (lf 531458844581576742) (lf 1035944470984310868) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 57181383442500) (lf 1103500668712976446) (lf 57181383442500) (lf 57181383442500)) (lf 1116998269764829248)) (node (node (lf 88521223348365) (lf 981886979388424246) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 1080989262411546724) (lf 1613893) (lf 1613893)) (node (lf 110621361578709332299202606) (lf 972852293282758664) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1026919677798285336)) (node (node (lf 12148056227) (lf 8456585270) (lf 12148056227) (lf 12148056227)) (node (lf 13758980293) (lf 1103464382010146836) (lf 13758980293) (lf 13758980293)) (node (lf 2056411) (lf 101165136936982) (lf 2056411) (lf 2056411)) (lf 131948912394264))) (node (node (node (lf 221195) (lf 11543167020) (lf 221195) (lf 221195)) (node (lf 62125695672337) (lf 1116998269160849472) (lf 62125695672337) (lf 62125695672337)) (node (lf 137453853434066) (lf 1130514568150859812) (lf 137453853434066) (lf 137453853434066)) (node (lf 3195211) (lf 8191237178713918963774) (lf 3195211) (lf 3195211))) (node (node (lf 29139004497941) (lf 8043645206227906461748) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 65428391780391) (lf 138001997692998) (lf 65428391780391) (lf 65428391780391)) (lf 16644104312)) (node (node (lf 6375858207) (lf 105561572507702) (lf 6375858207) (lf 6375858207)) (node (lf 14295801989) (lf 1130480481410842632) (lf 14295801989) (lf 14295801989)) (node (lf 16175177905) (lf 8781316788803793485836) (lf 16175177905) (lf 16175177905)) (lf 1116994970222805016)) (node (node (lf 10847144912192639614982) (lf 954865384040333370) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695947) (lf 137998642249748) (lf 1695947) (lf 1695947)) (node (lf 3260675) (lf 101166210138138) (lf 3260675) (lf 3260675)) (lf 8412526031313100505116)))) (node (node (node (node (lf 1204359) (lf 8486367050803601473564) (lf 1204359) (lf 1204359)) (node (lf 101166882259080) (lf 102263037968442) (lf 101166882259080) (lf 101166882259080)) (node (lf 1974417) (lf 1130534358420930582) (lf 1974417) (lf 1974417)) (node (lf 3326223) (lf 972865487422292000) (lf 3326223) (lf 3326223))) (node (node (lf 647199) (lf 8486457131592242069548) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 9150621000632472748108) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018337) (lf 1130507971886301232) (lf 53332690018337) (lf 53332690018337)) (node (lf 126452897726488) (lf 1071978764487688286) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 84022336846697872777953286) (lf 12080463924) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935485086) (lf 1008926170412744794) (lf 105565935485086) (lf 105565935485086)) (node (lf 1621361843598311524) (lf 828743704423596040) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1080990363466727526)) (node (node (lf 87046201075363972919787536) (lf 868406) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564253833) (lf 1103492968507588616) (lf 14564253833) (lf 14564253833)) (node (lf 2056371) (lf 855785094202769428) (lf 2056371) (lf 2056371)) (lf 1080980466318344216))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (node (lf 11879686285) (lf 126456722931776) (lf 11879686285) (lf 11879686285)) (node (lf 48384216432660) (lf 138004682096666) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211553) (lf 7305766428382346068006) (lf 3211553) (lf 3211553))) (node (node (lf 2214731789) (lf 8486511174787770613804) (lf 2214731789) (lf 2214731789)) (node (lf 3557064724) (lf 8412724220483030745172) (lf 3557064724) (lf 3557064724)) (node (lf 7181459491) (lf 134703731900490) (lf 7181459491) (lf 7181459491)) (lf 123151745204231)) (node (node (lf 48930482233353) (lf 9150611980239078457396) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115221553312) (lf 9150612004428334268512) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129856929895) (lf 7969741112153366380552) (lf 62129856929895) (lf 62129856929895)) (lf 1116978477548142616)) (node (node (lf 6644097059) (lf 123153758814262) (lf 6644097059) (lf 6644097059)) (node (lf 120410416439491) (lf 134702523580428) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130791) (lf 7305649325995941199894) (lf 16712130791) (lf 16712130791)) (lf 1026943867054456856))) (node (node (node (lf 1237127) (lf 1080949679992946716) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1008911878103760960) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 134700912672800) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 104465953521726) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 1116987274044571692) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184565) (lf 1080980467258097748) (lf 136902151184565) (lf 136902151184565)) (node (lf 130307497435301) (lf 138001460822078) (lf 130307497435301) (lf 130307497435301)) (lf 1080976068271767563)) (node (node (lf 10537304204) (lf 102261695397942) (lf 10537304204) (lf 10537304204)) (node (lf 55531042021381) (lf 1117018060370149476) (lf 55531042021381) (lf 55531042021381)) (node (lf 131957436235950) (lf 5903624713299868942348) (lf 131957436235950) (lf 131957436235950)) (lf 105557411676184)) (node (node (lf 12148121765) (lf 7822284280641524072506) (lf 12148121765) (lf 12148121765)) (node (lf 130305886871693) (lf 1103473178103300116) (lf 130305886871693) (lf 130305886871693)) (node (lf 16779215084) (lf 8191237156723686408214) (lf 16779215084) (lf 16779215084)) (lf 131949851967512))) (node (node (node (lf 80999653353768227677749252) (lf 1080958476085542956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 954875278302806092) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826911) (lf 1130534359360454692) (lf 1826911) (lf 1826911)) (node (lf 3342681) (lf 972881980096708670) (lf 3342681) (lf 3342681))) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956087) (lf 15301689444) (lf 69823350956087) (lf 69823350956087)) (node (lf 127008828350631) (lf 1130522267282505802) (lf 127008828350631) (lf 127008828350631)) (lf 1035947770123173978)) (node (node (lf 12819095703) (lf 112157300195382) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 137997836304392) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 972878683977744396) (lf 974899) (lf 974899)) (lf 1008911876090232856)) (node (node (lf 15503581351) (lf 136351925076026) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 1130491477466808342) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 828753601639006240) (lf 3178761) (lf 3178761)) (lf 864776894657511452))))) (node (node (node (node (node (lf 548869) (lf 1008892084880850972) (lf 548869) (lf 548869)) (node (lf 12416589991) (lf 8412724206189379584058) (lf 12416589991) (lf 12416589991)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 855785095008075808) (lf 3326217) (lf 3326217))) (node (node (lf 112710479126669) (lf 105564659515436) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 125358016593996) (lf 12953460909) (lf 12953460909)) (node (lf 12913153249393756454942) (lf 1103490771497566246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309929) (lf 8191264204709729747014) (lf 3309929) (lf 3309929))) (node (node (lf 99516339626117) (lf 116560312827956) (lf 99516339626117) (lf 99516339626117)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (node (lf 1108016365720846534) (lf 1130534361910591562) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1117015861950873696)) (node (node (lf 35736342749213) (lf 1008922871206674486) (lf 35736342749213) (lf 35736342749213)) (node (lf 1468229558381068294) (lf 1103473177297993736) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669)) (lf 105561572507672))) (node (node (node (lf 1597603) (lf 8412634117704157593628) (lf 1597603) (lf 1597603)) (node (lf 11678351522) (lf 8412634137495366893632) (lf 11678351522) (lf 11678351522)) (node (lf 14698586323) (lf 138000520839194) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 7969885242734605287460) (lf 3162391) (lf 3162391))) (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 123159530176596) (lf 3959840787) (lf 3959840787)) (node (lf 6510280736) (lf 1103492971191943216) (lf 6510280736) (lf 6510280736)) (lf 1008900880973791239)) (node (node (lf 10134634630) (lf 8486484157588052852788) (lf 10134634630) (lf 10134634630)) (node (lf 4362584112) (lf 1035947768177016922) (lf 4362584112) (lf 4362584112)) (node (lf 7382851682) (lf 828744803935240200) (lf 7382851682) (lf 7382851682)) (lf 1117024658043895920)) (node (node (lf 123705863938193) (lf 1026940568519524406) (lf 123705863938193) (lf 123705863938193)) (node (lf 118760544960648) (lf 1103512759717183496) (lf 118760544960648) (lf 118760544960648)) (node (lf 2040053) (lf 882786897804951572) (lf 2040053) (lf 2040053)) (lf 15301640216))) (node (node (node (lf 11074117765) (lf 8486511165991677591580) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 8265123235300205346880) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098995421161226388) (lf 134702523744288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260711) (lf 909818391173873702) (lf 3260711) (lf 3260711))) (node (node (lf 9731940489) (lf 8486529189186280128556) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 8486529211176512684116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504007331) (lf 16443179112) (lf 15504007331) (lf 15504007331)) (lf 136347495350279)) (node (node (lf 85232590957989897410068490) (lf 98964503085108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1117015860944126048) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897103) (lf 101164197412872) (lf 62129856897103) (lf 62129856897103)) (lf 1026915279751708696)) (node (node (lf 1859747) (lf 125352782102582) (lf 1859747) (lf 1859747)) (node (lf 119860593516738) (lf 1103492968776024076) (lf 119860593516738) (lf 119860593516738)) (node (lf 8121139304) (lf 8191102048734865047574) (lf 8121139304) (lf 8121139304)) (lf 1035953265466703896))) (node (node (node (lf 9739988966106397196292) (lf 810742494550982700) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 8855473088855513284672) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905995) (lf 1130500274499485732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439))) (node (node (lf 12013707411) (lf 98963160481844) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115739) (lf 14630600794) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099008066820014244) (lf 1103512763743715396) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 14630838362)) (node (node (lf 4228128799) (lf 12885426230) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 1080990362862747750) (lf 14295802051) (lf 14295802051)) (node (lf 1974385) (lf 7010429357724455305228) (lf 1974385) (lf 1974385)) (lf 125351036895256)) (node (node (lf 15369281669) (lf 8486367067296275890234) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 1103486372243030036) (lf 1695823) (lf 1695823)) (node (lf 69826907979838) (lf 8781541974282720559126) (lf 69826907979838) (lf 69826907979838)) (lf 7822194192156302082076)))) (node (node (node (node (lf 548883) (lf 1080949679992520732) (lf 548883) (lf 548883)) (node (lf 11879620745) (lf 8855464078357723643962) (lf 11879620745) (lf 11879620745)) (node (lf 1843405) (lf 1103490770423824406) (lf 1843405) (lf 1843405)) (node (lf 3260685) (lf 855771897110446112) (lf 3260685) (lf 3260685))) (node (node (lf 774704907479523460) (lf 112161729380396) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030833297) (lf 8855446073854818779212) (lf 132503030833297) (lf 132503030833297)) (node (lf 123160269373646) (lf 1130525563401519142) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309935) (lf 8781623065464292442182) (lf 3309935) (lf 3309935))) (node (node (lf 810733704834072708) (lf 8855392017465150701620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96114251522628260181950494) (lf 16643981418) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108016365720617126) (lf 1130534362850115672) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 125353386131556)) (node (node (lf 53330676293661) (lf 1080980466318344246) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843527) (lf 134702523547656) (lf 15503843527) (lf 15503843527)) (node (lf 2007219) (lf 8191075026037589147668) (lf 2007219) (lf 2007219)) (lf 1026932871938015256))) (node (node (node (lf 1409359877) (lf 954848890023739420) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 138001863180314) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 882806693175001126) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 136350985551916) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (node (lf 15101272225) (lf 1130525564072607792) (lf 15101272225) (lf 15101272225)) (lf 1116987274648551468)) (node (node (lf 48929945346069) (lf 8486511179185817124916) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389089) (lf 1080983764853407834) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175177933) (lf 675614717875765256) (lf 16175177933) (lf 16175177933)) (lf 85765531074584)) (node (node (lf 1008894837821505680) (lf 1117012562409111606) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 50032947060803) (lf 1130485979237498892) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023543) (lf 7969903248337021779988) (lf 2023543) (lf 2023543)) (lf 16643981336))) (node (node (node (lf 13221798021) (lf 1008892086894460956) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 8855419045659984740416) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 1103489671583268896) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211569) (lf 999890383721447462) (lf 3211569) (lf 3211569))) (node (node (lf 10805715081) (lf 9150620983040286703660) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 1035944469642133588) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139264549) (lf 1130511271360757822) (lf 57731139264549) (lf 57731139264549)) (lf 102263641948218)) (node (node (lf 15944730714125) (lf 918836583665713206) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1117015861346893920) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324271) (lf 7969885227341442498568) (lf 69826438324271) (lf 69826438324271)) (lf 918833285130780696)) (node (node (lf 55528894341157) (lf 126452293746742) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167988748) (lf 134699570495500) (lf 5167988748) (lf 5167988748)) (node (lf 136905708437688) (lf 855785094336987158) (lf 136905708437688) (lf 136905708437688)) (lf 1080990361923141656))) (node (node (node (lf 1122437) (lf 9150395803058917769260) (lf 1122437) (lf 1122437)) (node (lf 35737416622125) (lf 1116998268758081600) (lf 35737416622125) (lf 35737416622125)) (node (lf 51683154083914) (lf 1103489671851704356) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293511) (lf 122058139566174) (lf 3293511) (lf 3293511))) (node (node (lf 945853788350218387) (lf 837768493851426868) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3959832602) (lf 125359358771296) (lf 3959832602) (lf 3959832602)) (node (lf 61029942616103) (lf 1103500669249847366) (lf 61029942616103) (lf 61029942616103)) (lf 15435874315)) (node (node (lf 6375596059) (lf 1035933474257109046) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 136347898544234) (lf 14295867589) (lf 14295867589)) (node (lf 7584153648) (lf 7969660049559096819724) (lf 7584153648) (lf 7584153648)) (lf 8456159256)) (node (node (lf 8412526040113556504708) (lf 9150503897146556252218) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 1103492969312894996) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 972859989864153110) (lf 3195139) (lf 3195139)) (lf 810733698457960476)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (node (lf 96768164659336) (lf 8855473085556978401338) (lf 96768164659336) (lf 96768164659336)) (node (lf 16174915729) (lf 1130525562327777302) (lf 16174915729) (lf 16174915729)) (node (lf 3244303) (lf 8781541979780278698016) (lf 3244303) (lf 3244303))) (node (node (lf 918828892453707908) (lf 8043735273822407524396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855301943827497320592) (lf 9150611993433217990732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123160269275294) (lf 1130534359494672422) (lf 123160269275294) (lf 123160269275294)) (node (lf 9060139032) (lf 8781623067663315697738) (lf 9060139032) (lf 9060139032))) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935583406) (lf 16644030584) (lf 105565935583406) (lf 105565935583406)) (node (lf 66528037642343) (lf 134706147213416) (lf 66528037642343) (lf 66528037642343)) (lf 1117018060974129252)) (node (node (lf 87045020344130017658339344) (lf 15033172022) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277897) (lf 1103489669972656136) (lf 13356277897) (lf 13356277897)) (node (lf 2023603) (lf 8191102047635353419796) (lf 2023603) (lf 2023603)) (lf 1008922871206674456))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 3020193804) (lf 119859653066816) (lf 3020193804) (lf 3020193804)) (node (lf 48384216547396) (lf 138003608223770) (lf 48384216547396) (lf 48384216547396)) (node (lf 3244315) (lf 999900283486847014) (lf 3244315) (lf 3244315))) (node (node (lf 927837191354318982) (lf 8855419034664868462636) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3557179428) (lf 981901274113589332) (lf 3557179428) (lf 3557179428)) (node (lf 7181475939) (lf 138001461477438) (lf 7181475939) (lf 7181475939)) (lf 1008905281637974068)) (node (node (lf 18143619751945) (lf 1008905281033994292) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624272032) (lf 1080983765792981082) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906480301) (lf 8191075019440519381000) (lf 15906480301) (lf 15906480301)) (lf 1026906483658555416)) (node (node (lf 1335331) (lf 123152416636982) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1130494775330652172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800679) (lf 7969714098252183502870) (lf 8523800679) (lf 8523800679)) (lf 119853881704472))) (node (node (node (lf 319495) (lf 8855473069064303984668) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 8486511185782886891584) (lf 7449600047) (lf 7449600047)) (node (lf 1549291054346960920) (lf 1103500666699710496) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3244351) (lf 7969885249331675054128) (lf 3244351) (lf 3244351))) (node (node (lf 1450129) (lf 94566456573996) (lf 1450129) (lf 1450129)) (node (lf 531458844581576726) (lf 1080980466318524500) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 57181383442468) (lf 1103503967247908926) (lf 57181383442468) (lf 57181383442468)) (lf 1026932874287022156)) (node (node (lf 87971467526284) (lf 1008908577555300406) (lf 87971467526284) (lf 87971467526284)) (node (lf 55531042021443) (lf 125352782151780) (lf 55531042021443) (lf 55531042021443)) (node (lf 132507192058063) (lf 8781623031379431981064) (lf 132507192058063) (lf 132507192058063)) (lf 1035926877187244056)) (node (node (lf 15369281699) (lf 1117024657037197366) (lf 15369281699) (lf 15369281699)) (node (lf 15906480331) (lf 137998641610772) (lf 15906480331) (lf 15906480331)) (node (lf 2056379) (lf 1071957876451164182) (lf 2056379) (lf 2056379)) (lf 136347495776280))) (node (node (node (lf 614411) (lf 981879282806997036) (lf 614411) (lf 614411)) (node (lf 62126769446929) (lf 116561923440716) (lf 62126769446929) (lf 62126769446929)) (node (lf 137453853434058) (lf 1103500666968145956) (lf 137453853434058) (lf 137453853434058)) (node (lf 3293515) (lf 8191246185913173721150) (lf 3293515) (lf 3293515))) (node (node (lf 46731190542357) (lf 8412580087702768582708) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244535) (lf 136354475212896) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 1103512763877933126) (lf 61029808136231) (lf 61029808136231)) (lf 16643981323)) (node (node (lf 10805829783) (lf 954875276826345526) (lf 10805829783) (lf 10805829783)) (node (lf 15369543813) (lf 1103463281693196296) (lf 15369543813) (lf 15369543813)) (node (lf 132507124990128) (lf 7305586270103599759372) (lf 132507124990128) (lf 132507124990128)) (lf 102263037575192)) (node (node (lf 10847144912193109417990) (lf 123157785346106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695943) (lf 134700240945174) (lf 1695943) (lf 1695943)) (node (lf 3293443) (lf 909835981346619418) (lf 3293443) (lf 3293443)) (lf 8855247889082935050268)))) (node (node (node (node (lf 1335431) (lf 864776897476165660) (lf 1335431) (lf 1335431)) (node (lf 12550791341) (lf 9150666026733141884986) (lf 12550791341) (lf 12550791341)) (node (lf 1080987069697327248) (lf 137999446966298) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3178773) (lf 1071944679627227168) (lf 3178773) (lf 3178773))) (node (node (lf 647215) (lf 954857686116761644) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 1117004865827848268) (lf 3557187619) (lf 3557187619)) (node (lf 6510329944) (lf 1103489672657010736) (lf 6510329944) (lf 6510329944)) (lf 9060565016)) (node (node (lf 10256524826167014998022) (lf 131953475846196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015844126878) (lf 8855446081551400173658) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621361844068098150) (lf 7969660047360073564168) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1117019160485757030)) (node (node (lf 106113677910173) (lf 16107044918) (lf 106113677910173) (lf 106113677910173)) (node (lf 1777861) (lf 1130514566271811592) (lf 1777861) (lf 1777861)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795)) (lf 1117009263874179096))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 12885770304) (lf 11611185293) (lf 11611185293)) (node (lf 119311307530389) (lf 1103473178908606496) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 855775195645329446) (lf 3244321) (lf 3244321))) (node (node (lf 3288473613) (lf 1008900881645305900) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1008922871877861460) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504023779) (lf 138002266783818) (lf 15504023779) (lf 15504023779)) (lf 123154362794038)) (node (node (lf 50029725442067) (lf 1026919679543509044) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 1026943868799320160) (lf 1597507) (lf 1597507)) (node (lf 69826572574827) (lf 8191102041038283653128) (lf 69826572574827) (lf 69826572574827)) (lf 85770362912792)) (node (node (lf 11208532131) (lf 1035953265466703926) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300482) (lf 1130507969470382092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16645021926) (lf 7969732112650693017622) (lf 16645021926) (lf 16645021926)) (lf 1035951066443415576))) (node (node (node (lf 1368199) (lf 85770363551772) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1026926275271098432) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 137999447556128) (lf 16711885013) (lf 16711885013)) (node (lf 3178821) (lf 1071961177267748926) (lf 3178821) (lf 3178821))) (node (node (lf 5570207763) (lf 918833285130797108) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 1117009264277127252) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260036) (lf 1130534361105285182) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 112158642372619)) (node (node (lf 87971467526284) (lf 1080966172666970166) (lf 87971467526284) (lf 87971467526284)) (node (lf 11953868503918561476612) (lf 1080990361923174502) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1080995317645164718) (lf 6051198665889813790732) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 112155286749208)) (node (node (lf 11611185285) (lf 105565599039546) (lf 11611185285) (lf 11611185285)) (node (lf 15906480325) (lf 1130494775867523092) (lf 15906480325) (lf 15906480325)) (node (lf 69826975227967) (lf 7453376400973216923670) (lf 69826975227967) (lf 69826975227967)) (lf 136347898544152))) (node (node (node (lf 81000833945388945089052676) (lf 1116987273641377836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333678096) (lf 8855392030659290234956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701915) (lf 1130500274633703462) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211615) (lf 999903577860980798) (lf 3211615) (lf 3211615))) (node (node (lf 83418980732527781374738436) (lf 8265060178308352278580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823350956079) (lf 131956697071716) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805726941383) (lf 1130525565817438282) (lf 135805726941383) (lf 135805726941383)) (lf 1080983764853276683)) (node (node (lf 14966579351) (lf 1117004865827602486) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 1103469878763061256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811091) (lf 8191210129628363997196) (lf 811091) (lf 811091)) (lf 1026926274868150296)) (node (node (lf 1035923583015338118) (lf 12483280954) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 1103472078725873686) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 7969741125347505913888) (lf 3211529) (lf 3211529)) (lf 918820090991263772))))))
set_option maxRecDepth 524288 in
private def p26944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8aa152c2ef054a0a8c11785d50bae08ac1148019004e07040e180a7016a092c12c8265078e30846118c27187a30cc118805703e201dc1f68bb10c92024c34183c90cee0edc1a183e1185d3f2601980689f8f09ac12e88569f8b0a8c18282ea9eb303247ac46218c421a542ff4fc38846161275dcebb16f93f062cc85911f7f14342b24fbd87f602da7b5cf6b06793ea61f783eb1f513e260638f889e1f02947874fbb873614327dcc05d02fa048a7dbc26d10ad3ed614e82b6978b175476d8bc5182200b409880649f6717541e18bc5079200b403f4fb18d2219127d7c63f1f5b1a443004fa180ae3e827d5c5d507da0fc47d4cc8b1db632227afc05501423d7c0904fa781c2308a7d2c22f1e313df606a8f49895e06ca659c0c3017e3c945ba485790ae3ddc2eb85d519663df46094cb390ae32cc7aa8ccb0bae17547a48f7d84c63df27cfc0b3063d3df618f80b31ea33df41e34f498bae322c13182291f3a08bc62a80c502ca30cc18f807503023d441f98cfe978b175476d83c307b22f125afc0c501862e0254dca6514ce151453848579e323d241178fa51f3e332c1f6807719663d542ec85d50b3216441318f9d1f4e3d440628c1f0aee142462f856909de2ca442b8b5f0762023454d4fa782ca05ac60f4fa59f3e332c1f680771eee32cc2eb826304523e741178bfd018a2fe40b18f509f4715a42778b5e9f4300bc0324f9f99963d546598f77180601541f6807704a2175c1318229045e308c0b58f9d1882031478a856919253e762eb8f6a99db322c27b8cec8c171a543054f159e2a09ea7cdcc891f3313b46494cf589ee13bc67a4f978baa308c61984f71db630c27cac047011d3d767ae86449f2706a419e4f9188063db27c7c53f16593e360b1814d014201fc7c5c6130d2618227c4c03f011d3d6e2eb8a190a7e285242bc5d70baa2ca450b814110ad3c961fa8f248bf30fb41f88cec8bdb190c32485ed0bf217f43378f5a9f0f185c05045f38142184c30b85ed0be617f43358f5b9eb601a27c2c0a1070a185c7c1c6910cd53e060be8f229eff1924341866e9ef7015c02c8c889eef05f47b0c05d02513c962ea8f2499673c1c7bb8ccb1ede3d5463f8255016202cc0bc8c4501822e347b08211196613bc7bd4f618bae3d827bdc0570bae319c0dc81f30c9217e43378f7b1efb009c1164f7b8baa0f1c1cd8ca9194a3de61a2838a9eef332c7b78f5518fe095402b85d71e0e02c40b08c2700ea028430b85f30c8a32cc2778f7583e63dce0db822c9e0f175c7834f7189de32ca7b7c5d507da0fc46548edb19493db62ea84989ed705e418f4f699db633c27b3cc311db630ca7b2c0650006047213ec27d0141193e03e82790c161a543274f6387ea02da7b0c33d062d29ce348862a94cf29cc536854914cd3d7e3158f5d8d22185a13ec61b04fa19562fc86549eb7001c1c24f5982aa3c3a7abc6930c4d3d561338f3a9ea70194788c0a11e2217f231cc68d0c713cee2eb8f3a9997175c66582671e77070c1164f278bae3cea665c5d719960584783c263063d332e6658cb50bae3c9c18b4ccb992e3c641178263187a01d47838f51018a318479c8cca9e0f175c131822d003e3c1c1f38f0d016e060468a4f51849a015c2eb8f1706420c5a795cf2b0c853d3e0b5811c9e9b1a4c3214f4b8d2a18d27a4c5d90bae09241318f449e8f09247a2c1c104593d0e1ff84988ccf1a4c3334f41828a028431a8f3f8d2a185279ec1790bae0974198831a9e770cb418b4f398bae05e4197831a9e6f028430b8f358be618ac08f4f3381ca048a798c62d0d1a191a797c11d00ca3cb63138f2b8d2617f2794c6950c413c9e1968cca9e33175c78c4f2587b20f0a791c5d7063d3c862fc86489e3f12dc2924f1d8c9202842fc861a9e37175c18b4f1984c608a278bc2791e2b0284789c64d1e231a4c3094f0f808a023a786c5d507de0fac785ccf91db6341a784c5d7015602b418f4f078bae0294782c0a7063d3c0e2db85e49e03079476c4eff8806126277ec5b10b8d0c662cc85910a110c5e18c80b1062d37962d5836f0885370e6f38dc309de37922e7c5a705c2173a2e6c5a708be173277dc18d09413be62d885e69def169c2e74ef58b72179a779c19306513bc60c783289ddf035419e4eed8b4e173214ac5d705e60abc1134285852a0a1405b4eeb804600942644ee9838e09941134ee7834a021c0ad4ee58b32162c2ee4ee384c60892770c261044d0b562dc82fd05a93b7e17981c11dbb098c1134ebf869a3afa76dc3fd069a0f1a76cc5ad05b60b0a54aca95153b3b64289851915393b66550851515352a5654b8a950a2e2a4a76bc6430d26193276ac40302fe1242769c66d1da31a343164ecf85520b0a766c0af00513b2e160810e9d9301842e685bd07213b1e20380b69d8b033c761c177035d06d60728110836306d405281b08ba711842e94ec18b4e174a50ec5d714393afe1fe83be9d772e7c2358ba289270d2475d448f892602cc2474ebd82f612b41fc84949d770f541fa83be83b707b40ed80289d7316d422985c89d6f0ec42374eb583860892759c5370bb93ac61d884729d5f102c20d80b69d5b2bd42268aae9d5716d42e44ea9885210ac0144ea78b9215f415b45418a82150c0504ea584e615ba751c2a305ee0ba2750c1c304c207fa74fc2730465) (q (ReplayFast.packedGroup 6 0x15845e94bdf814a2eec7f58ca092e305840608131032e05245ef85d7062e06144ae833d00a625c4610811f01b2036c5eb804b1d952f7e2eb895d026203040588053060617f430086930d22189c3288971184e09347e6827892e30584070811e92bb04c4060816100a63c9c61480e11eaa31ac18185eb8bfa1a4c313811e8607014c7f0418397d204c4060816100a6060c1818fe50bd630ac64e80e1142a25c43138149029a1a4c5df85fd00ce25740188c6c8bd705840c18303026203041298f2e8607060c5f48131018202c46118c8501c23cd44b88bdf176d060e0c2811b03062fa409880c1016217ac6118c851e6a2edc1818bdf8292052c5ef8f0f045e014c7c5823f18fe318c127803104f20194633cfad0ca10c0e79a8bb718462fa409880c102c202c42eb819718ce1904181868d0ca608a47c5822f04f231fa79acc2300ea2fa409880c102c202c42eb814d032e1904346860f045208bc016807c98cf038403a8fe3028517ae09880c102c2014c1678c2b01c217ac0a48f35032d17ae16785ea97d3175c1908c67062e3f741678fdf0bd73fb461580e100ea061408d81830262030405980530baa3fbc03385fd0d2617ac009833f078e123c669849b17d13fbe052802b005a00cc5df8feb199d2fa661580750182058402980670bfa180434986910bd618fc009819906862fa46674fed8162175c7b94be9814a052c0a68be9177e01147f5c3e101213f7e2eb8317059e30ac07081310182058402981491fbe066479acf350c7d3f7e0c285d7062e046c0c185d51fbd3fa609880c11fcf014c0364fe38baa18d434a863d03323f7e24d848e9fbb0c842eb8c67062e04c464282f705fa1dda633c131018205840298fdd18ce308c50a86270d2617f47ef8c631fc300c40324fdf818202940298065005600b45db823f011d3d960168fde98cf05847f28c67184e3d947aa8c209ecb04c40608161016602c402981b91e5e3d9412a8683187a19247f04c6782c23f9463381310182014c50a86270d2617f47f18bbb005a01927f2c131018209347974fe380a604c40b08a150c5a1a3432386270d2617f406080b301623cbc0328255000a00c463e8fe183ea13a42b24fdf829a01f263ecf5518f93f767ee818502b6319e029813102c23f7c50a86270d2617f409880c102c202c40298f2f00ca09340188f8b18cd3f7e09880c102c202c4797824d1f16309a7eec18502b6052409880c102c2014c611807501c22854316862b0d1a1a4430c8637028605147ee8f2519153f7603a816108d6323c0c08c8505de0be41d980a09fb7140c2b24fd980a600cc0334fa98baa3ea27ebc32304fd232605888c89e5f014c7b286830c9207c400680051e5d3d9602986050c5e3d92786c3f31e193d767ae81f69fa717542eb89b105f625527e7c88518393f2e7c58bae9f8f17541f583ef18263b6c6084fb9993a0b3c6034f4594e618da79fc01301423cfc2f74c678bae3d146334f5583823d527d2c05d02fe0492331c6910cc53e560728fb88ce319743384f8b8bae08f41144f819f1602827b5c61501413d562eb823b04553cee7d78196943b272c1828b6694373eb43064a1581c20472506c2fb064d27a62eb88ee92e3014c0608165032e0474539863e92bb032c1218f9491df070c130822c91171a3430c48858ae615823b9c42308a210e2367c61b01411b0e09582b8876f0a7415c42ef8642175c17742a58ee6175c61582a506420bbe4428fcf14390a961db877318561c9419c833505b60a941328c3d0d9e1b0c4a3829d05dd1b0e2ea86c28e4b175c44546cf987a175450e86c38bc23af461b42a58ee630ac1db8f3b184623bc15286c306710a961db877311de0c8415283388d8717540bb817b03462fe461b82cf13aa26ac23f89b6854b0edc61387731856093c15285d50d9e1b0c4ea88d30c861a4c3268279017202dc1fd8ebd187a178461b46cf8d9e1dcc61585d7060a0b3c39289708d9f1dcc61585d70d9e2574167897197f2048c011822c91df1dcc61585d711de3f4c50e48ef8ee6221461548d380ae23262eb8f7303e1222e44289e88ee7175c18b83b7054a309c7aa88571f8e175c1908f6b1846093402b8fc70baa3c8c79c80b302c2060460f8fc1186e031476d8c3300ee0fac78b43b7854a0edc2eb8317065a30a21dbc773076e221414388d7060a21ea442c88505ee0c14538488593aa0bec4b843b7910a09b466e83270b32162410685d909c2232410385911116297c145828114da144c1db8a6491930a1c170829311a6232428c88d4910b1dcc442828711ae23bc43d48858ee622144b88a7111df0c1465b48858ee632dc17d82f713a91dce2eb8a1d110a0a2c143828113d21dcc7d285d7143628742c485990b221764103820d09c2257450682fd19ba144c50a83b78a1214342028560854b23bc1db82a50ee730a479e8c1f1f8e175c1098f811f961dca477c3b7054a28742c4859d0b3217642eb8c2b1852083461084e1141a073c4778ed91fa53f5617e83269fa727a47e7c2fd12b93e964ae82fd196d0ede61382a51f4a30ac2eb8a1d045e17547e780a7016202d41db8c2104622ec41158265003230f4049808f0bc230dc24a8415143609cc4f48fd183520ce21dbc5d7045e0eda7e7c5d71f9b08bc1144fcb97f204c45be467799a60fb466f43b78382) (ReplayFast.packedGroup 6 0x175c12c822b01063c945dd4083845e28142ea82d1078e0d242348f0d02de01d402985d70142184c34985fd1792178479289ff00ea014c05086130d2618242ea83c30792050417380831f662edc27b81bc9793014c7e48ce88cb3060c2eb80b9045a007c7b143858baa0b442eb822d004e0c3e1fa83c6861700b404042d1870a092c05380ad140a11ac6838f0d02de01d40c1805304c627a412c8cd3191632a42f080c30142185430c86950d1a18d432c82d1061e0c2c16783210646234c62a81ad0246052406c814285a32814786807502de0e14125805308d6096465480c313d2322c683826319a611a417381bd09de340a0dec0a10c2e1a44322854703ee06f416885849433341c2cc85910bae28621c2ca0508d6341c786816f00ea0e1406180bb19523e2c5e44a198a2233b450c438580a6175c4f4822d1916070412a8c75014200c41c24c1b81860fa41694c17865a3312603c1831e452eee06180bb17752f1606183ef09e20b4a4f0c5d7045a007c2ec85d7045208b405b81c113c128165e280ad14092f162eb8a05003e08b254dc021016d28160c185d90bae0994114822d03820fec2b080b70ae62786066824892e3175c132822d004e175420083c692bb0fec2cc859113d209947df461d8c3a0282469cc1708d6304a2f8c6910be1150602985409193175478548438baa334466c8edb08d6334a32bc0530262047a2f9c5d50bc211ac421418393d2060a169c0530be50b3616982cd0b09192676d8cfe8bf317e467c83e91a0d191e30980a08c8717541f583ef1ecd18be05083231e2609fa315cedb19a1186e30d825504ae321230dcc9704a6337a308c03100d1152e7b48cfe8a8302841c2c6130d2617f40344183830602c405585d7045a008c093432589ee0e12165c2cb0b09060e192818302c202c402985d717f2300c60b80751fda3f1c11680270a82307412a854b0a8e030c05d8fcb180d152e05980ab09d213dc1c88c108a83060c5fc8325182e02cc2eb80b1180608a47e38fed00ea058402985650ac213a42a08547049a0a2c60345479e3a07ca2a0c0c30ae6301a192c18302fe300c0c08c0b02f62ff405980b1064a0c8c1778601180e3f3c7f68bf900ea094c06081610166014c2a086490d06186c30280a107660fc45e28c128a83094c0f984ef18350c960c1817f18063fb45fc80750302302c129817b17fa03040b080b30162014c2ea832503e613a42a08565180e307427b8c111db6304c1f680a10c261a4c30485468a833fb45fc807517fa0304605816100a609b419c872517be30742a58a9a864b014c0c1817f0302302c5fc8c0302f62ff4060832500ea094c0b080b30162192432186830d26186c32686111f720ce413f87250ace15042b08c1c8c23060c32486830c22151e0bf8bf900ea05ec5fe80c10162175c1148f8b045e3d945d7432580ea094c0b080b3016217542eb88c90c92190c34186930c361934050822d0452009c11783c704f2304c60383ed1f9d0c360b0862e8307060c2a383250c56094c167895d04a6058405980b10c5a234c32186450d261a443268657061a178461e85610ace191c61380c304fd191e05980b1110918ae3158c2b030631342a38fed023602c44b88647064a014c4f08cb718d6281466f8ecb1f72030c5ef4ecb816602c42b085d719430a2c1144a05985601d47f6811b02c202c4029825507e62a6c7dc8a0503e61924341861b014202ec7c58bbe9537095402980c30142184c30b86930d221934322827f03e6159c29e84e9153531ae61580751fda058405880530bae0ccc7dc80c3049a2f7c66f83f317d33f3478b4bdf849a02cc05885650ac213a42b381f31dae09fa315c0b103060c942a380b31f3a3c6c315824d04aa31146308f19051a1582315c0b30162014c2eb8c49065a3114061862b18c215942b084e90ace09fc32886910c8a3dd2315c53b10ad0c960c180b10c5625c41928c2b1f3a307a4b8c17b03023132192c0b10236060c31586470642151c05985d71e362784192824d04aa25c47dc43259fda014c5ef81f30c921a0c3378be919a60fac1924be98166175476d83c719a20cfc1f7838a97bf02cc05884e90aca337c502c4ef19b90c9603a816100a6186c05080c3064927867f680e102c2014c4f0862f03e1278605980b10bae093412a8c9d12e3337c114828b0ac1257602980e102c22324317c6490d0618bc090464799b23e7462d462b8c56151a316cc3702f6307a315c2cf0c560bec4d1462b8bae254a2a3c183016602c42ea85d7184631047ce817b190a323c2a3860108d63d4464546018baa175c7e982f705fa28122a3c183188205ec6478fa901623e746428c2300ea058405980530baa175c2a38c970ac2159c1168229004e08bc1e38c8b08d617ac1468c7f0186093c13e45eb8baa175c4b48a53060a27822a3c183188205ec64780b11f3a32142f082571f52308c03a81610166014c2ea85d7045a08a4013822f078e322c2358a5319060ccc63f80c31e2d060e0c18be90a8e3e9c09880c102c201b602985eb00d9151e09880c100a6151c31f86910c0218ac032813102c2014c001811e8a8f257409880c102c2014c0cb814912e2189c31686930d1a17f432686190c8e01940158001000a00b40198bdf02c202cc05280b1049a09e413f80a103e608bc2b38547011e))) (q (q (ReplayFast.packedGroup 6 0xfdc618413f816a060c1c2808303f20c6c30d83e7016a020c2eb8c3d184630cc03b830b045a2ec40db80bb027d1bf62f082cf139d184633385fc86370fec44241f982ea30da041c18303f202e4041831b10ae09ac1fd8ce88637020c0fc80c10635020e04181f90186281406085d50c22337c64e8cb5195e27a42f08c7f0dfa3dc459646fd940a0c664f483188c2307e405d8bbf13d207e405d8bb701822ecc5028ccb0306020c30886fd1e12018442146fd8baa16642c8838109ee144437e88428c23020c50285990b220fdc2888ca109ee17545938b2d0a7e103478946019e9619a22a5c50d140107e60fc854b17a6215a2f5c6010bd5152e30883e703f2020c0c18bd31e1a18d43bd83f107da1c0c2a548c9864617aa2a5c5d50a951dee0c185d5037a345424a8ebd09520ce46308d0f064604f43bd46359ede32d2279c3e709e518460fc861110ae301c308c9e90c2118562b48b368c231844652807500a62f4c30d80a10c261a4c2fe8ccf0c222f4c0fc80830bb2185464b8bc91e4e323a30ac611194a01d40298bd30c36028430986930c9a2a6c0fc80830baa176476b86150c6a2ccc29e8577166d18d62ea85d70a92151431a8a028c2b2a6c03a80530142184c34985fd119218540344ed78142184c349864d0bae151c0db8601045608bc13c46118b222f4c2cc83810a22186c6528a9b010601d402985d50bae184464281bd09ee2c9c2a38b2d036e14fc5e6c22b045e3c52308c08317a616442cc83810a22329403a80530c3602842ea8ed7192e18445e68f19191d184605a86109daf020c5e98ca500ea014c30d80a10c261a4c3268a9b1dae3c942c885990702144404185d51e5e13dc7918f129e5f01d454d8bcd1a2a2f1468c4ed797a6329430d8a9b0bae02d479a4ccf99a20e4c7e48cce994b05b40b18ed70c912a6e0fc8a9b10ae301c54dc1f917a62a6c65289e907ee327465a80830bb22f346578f278bc215dc2ea8b330b32164459b853d1e3b14245964a9b83f22f4c04189e915363c725e9c1f90ceb0fec793463585f609fa30ac07500a6028430a86950cea18d4041802b000e000c01683b5028a3cbc5e983c9029208bc04b4f35845208bc797c07500a6020c3008f169e4f060c2794f258ace180413f4f239f1e2c9a78ec3810b22166428885d5193a31fc65a8caf1e37178427b8b2c9e27175459b8b2f0a922ca20fcc9e903f11c0e7c88702989302847898614982f035c05b464982da05bc66c431b830609742eb831b065a3cf4624462b9eba02820fcc1f90306097479141f98106060c2ea81f901ae19241f388850cee305c315464983f2060c2ea864913c23362324c1f901ae020c0c1816f0c92221460b8cd100c23c2a60bc1bd190a17542cc8591070213dc28886fd1e1519260fc8c8500ea014c1fa83f707f6334c668861b037a0d1427b8f8483f3020c0c185d503f20f9c24c86488e0717541f38183092a305c2fc464987ce17543818f0d1a2a0fc41f686491e111c0e1f3888483f32a6c0fc428f851a08a20fcc083030617540fc8885051e323c64b85e101ae1c0c785428f82da01d402981f9110a186c050828f00c2060c421c0d71e1517ce0a685f2851f020c0c185d50b3216442888f09108613dc37e8b27165a14fc1478b28910b097c44241f987f6186c0fc83f7194107e604185d50b3216441c0851103f2323c64b8f198bc23e6459641f982da01d402980a10c2e1a4432280b5010617542eb8f1909ee280459683051ee607e278cc16d00ea014c42180a09e271a5433a4f0b84b202da784c5d50b3216446788cf90a2217845968b330e0614f459b828f84b20a3a77fc0530142184c34985fd00d200142a3428f8bae08a414780b6994302d404185d50b3216442eb8cf119f214442f08b33165a14f46508b36976f0c2c5db4bbf86162efa603c26b180d3b5e2ea8ed698eb028430986170d261a442fe866b18ea0e0a76bcebd18993b2e2ea83c699d33c2405b4a178bae3d6c50b4cdf8baa3af46224bb38baa3af41858bb299970c2c5e94c6b8b3216446354c7d84d23f6a234c16d00ea11a263ac00700d131ae12f8fbe982f103c1e14bcd83063db2041ca9b01052f260c185d51dfe3222308c6130d2617f402985d7045a07043088c62977706dc2a3413f80a604fa54dc1830baa27861fc84989087185c348864513d2325c17a861b0306014c2eb8c7d04b206e411681f1003e008c1678123183919661678f2e89eb093c1298c7e89e709944f0446981c20b3c7af413f89ee151a041ca05010634542ea813f1db633c41f8807513d2323c12a84f709e60b2c66c816d08d113ce041813f0186196412c8cae88d3175476d82d319e104fe041813f018602ec6578bcd061709647c5413f810633fc09f8cd9140a020c42b81830bae097460b831a8597060c783413f93d2020c6478a051a2a0fb403a816d00a6095c050846d027e32bc16585691a250b2e12b80a10c2e1a4432285d71e2a08bc11581b70a8e07c427a84f3059504fe30a86950bde184c3498609010601d402985d704b23e2c114822d179a08bc0db802d061601f41d7813f0025104e20980b6870b17541fa80d715360f1a041c9e9140a020c0de8f0d02de01d41c2824b04c609644218c85193a13dc168c0c305a506f66658cde810727a416885d5070a02d41e380270496) (ReplayFast.packedGroup 6 0x285a173c5d508d617847898b330a7a2cb2168c0830b1217542cc85910bb22ea464b8d15042211ac2bb850909c2346417382cf183a05dc16842e7935226b428989a685a3020c5d4805b02510b3665a8caf08d6178465a8c7f0baa16642c88f711e3909f6165818309ea05b403a85d706720e1405882cd191632a46838c5500ae0c8c06285df19fe05fc6098725059e25d42a6853f1f9a09f2166c3850162060c19c82cb0bb2175c185847d02fe17ac114830d059a31046308bfd059e0b9c17783b1064a258c2bb853f12bd0b3611785eb08da13d40b6807505a20c8c0628725076617c4291848918060b3417345f1992e122602b8f1685a317ac23685d718fe32d47dc82e705de3adc192894f12c602342a482d10ef50c962f5814105f61fec046898085cf17ac23685d705ce1c92185c18306720b2c1928c7f188a18d465a8caf00ae0c2a1c2c18306720b2c27a816d00ea17541c28c8b1952315402b8323018a177c67f849907ce12222efc083173e3154683816d00ea17542eb8f0d0bc2028452989ed0c260504349863b033612741d28cfc870b060c16585d5070a278419242e78a46253417389748913015c2eb80b517d10c960c183390596175424485df06460c9464b8fab191e11ac369830a8bbf17542ec8c6118b611ac2f085770c2a317a192c3390bbe05b403a80c500ae13d41f680a10c2e1a44335833906160e6c1f6805719e20d1419245df9a2a11ac4644489810617545d48b811d762e8c19185e114a50e1619c85d518fe311431a8cb500ae0c2c4f08cae83e7015c0f9430d8bb2175c7a38228861713d40b680750baa11ac2f08a530f76064c0c884890142222c34042cb830617642eb8265045208b400f81c104920b2c0648fbd030609942eb822d059606dc27a85990b2202cc2b284e91f7605dc0418b8916f6015c0f980e1059e0c32165c18304ca175c11681b70b32164416580b30aca0b447dd808317122e045af805706462f7a168c0830b3216447dd8b8c8597176413285d7045208b40e08249003e08bc27984f502da01d416882cb01062e245c08b5f00ae0c8c78b42d181062e34165c0c71f7907e61fd80cf036616642c8839b083207e2147c619014107e6286855a8307175c0fc80b102c2060c6158c33184601dc02b8253063630f47aa830b04520fb46108bb1045e00dc1478645017a18b460f85e102ee2fe416789a2851f020c5be83cb074230ba0c1c28f0306020c5cf8213197d060e18d861b030607e416582d102f63d54185815b073601d404185d517122dec5d48b81170a2dd402b82cf07da00dc0a680bd101a3e341d8880485a30b2c18d81830736020c2ea8b8916f62ea475d8ba3059e0b42165c31b030607e40bb817f0736020c5d48ba317020c2c0ad85f316e9060e0c1828f81060b2a0c1c59103f202cc63585990a2202c42eb81831916341c676828f016631ac6838ced0b22166428885d502ee05fc67f85e114322cb40a0885b0616056a0c1c1f9016631ac30d85910b3214442fc8f7b00ea058405885d703060e140bd85df1eaa0c2c114822d02b608bc0db8813110a32246018c41176e318c1a280e1029a00dc05e80130be201f2442c2cf18222ff45d784f7017a151a409c77b1f3633d43bdc5d50bae256c4d481411015177e2c885990a2217542eb8c97183a33e41678d1909e2256c4d481410616056c4054385830607e40598c6b0162175c1c28228830707e40598c6b02ee05fc3bd8213066e060c2f5428f98260b3c4ad89c9139e0bec29f896f051e272a0fcc5df010607e22efc5d704b208b400f87030bbe2efc7aa8c6d006e321402b831b0cee06f466980750bae096411681b719a20d1427b88851816038400985ef0d2a19a47bc45df8bae0964116801f0bbe1c0e06b86fd87ee02da2efc5d704b208b400f8a010b22221418d85990a22177c6458c131a0e33b437e8cfe8bbf175c12c8229063622141c2c5df070a1c0a2efc5910b3214442ea85df192e32246478c9308d613b44d445df8baa26542eb846b08da345467a89c912b6273c29182e785ce177c2c247fb8bae204c3fd82fb0ff9280606b88d387f202da442c5d704b219d4116477b8b22166428880830baa2e245d48b9b1d763c6c5d14703850e17aa2f8c5f10c1919d6011801f024519167c08080870b11ac46982cf191d0b2e1658b9485a317844d842cb842632da0fccb7d042630a20c1c46b198904fe23585ea81070b2c0418c2b13d217541688083030604fc7a181f8827f17541688edb010630c409f82d109ea25c41d4808300a630f46138c231f2e0fc40618eff0bda00240f942d193d20b4433a813f0c36020c0c18c3d184e30cc6188c2300ee0fb41c28f9103f10e160618083054a014c2eb80a10c26185c34986910bfa1934322838517f20b3c31581f10a7a06dc5e643858186020c0c185d7070a008c072822b045a2f5c11780a71f4209e409b813b0642307c7a48c34870b060c030812485a327a416843818646065a168c13f0cea186c1c085f90106175461e8c3318460e1427b807701060b446134675827e19d21c2c16703f23af460f413f810630ac4f48385027e020c0c185d71862018412c8229051202da1c2c13f0306175424c831b027e16442cc83810a22020c0c18c3d184630dc06b85e109ee096439080b6827f27a404183f9027e)) (q (ReplayFast.packedGroup 6 0xa4c2bb4c8986e61122642c1e5059131fe14d82fd05ad31f623e84748a5314fc2944c6d83520cda635c2f505e5318e2d885c898c30a4c19e4c5f8872316e2bd85c898ab064c2534c4d898613040144c45884e11ea620c0770a5130ee0d381a1016d30de08582c6846b09cc11a4c3583ca0b0a617c373088530ae1328c298382089a613c077183d30862d785c8983f12dc2954473884611ca60ec0570cde3e0c7908f87001207ca60dc07707da191a609c0c9016d3046024809098170d14603c38b180718440344bfd82f60354469412180aa1a14769812097f3054403e4be980660c26061806885df093c19186cf05de0c225efc033071618440334bd7807e02425e9c25f0ae62f361fd855e979302a40538560978b0c8c0b38064977f05c4167811c9777161c2ee4bb782f206ca5d9c03100d12ec61fc8496975f3d640aa8045048a090c5be8b278b561772236cf2b03e507c6167846d1e6207c2464c245119107d659381f4975301740be80b69747286c03f41bd80ba06f25cfc0b103592e6e2b98296972b12d426c45758aea17725c8c465028d2e360bc81ac97130c4c05b4b8584ba06045004b8183022dd25bec1110232039c1614b7b86820e0a2f8c17d00ba17c250ac40714292dd61358ec6964f3dfc1c44a9b9d2e0fcc74a4a6794e6047a50ec29d05d128662d385dc942f192c3388386942b09ac2b14a05804607ba4e5c43501fd0c56172831492bf12ac049494f8b5a169c171494d87ee0c92464c3e30125222e0b580e1023d221620280b690b709ac18e4813804603ac16281ee900b0dc42998ee509bd1fee7d680668ef7058c0a5802f00c91c9606683e10125023e02280cd011d1c0e2fe8f57023d091e12385dc8d2b02fc01b82310c9d1a4e0fb86919efe0e2a327c0730c9d151e02b85468d1f015c5ef462b80ae18aa0fcc04103f11a3603b8c1a8d1309345e245ed80b217b2343c24f1fad11a612984688d0b0fac7bc46838b4e3b22340c5d71dbd19f603087028caf059432b467b82ca3f9233bc0831d75174e2d385d280d3014c034406b80a601aa033c05300cd050e03a814283e3015c0f8408180e602020a2c0750289051e03a8146870f01641c3407d80e601f21c1c05907050e2e02c838a871301641c441f580ae07d20fbc05703ed048602a8120823f015408f411d80aa04721dac077076901fe039807e8ce71a4434246238d22188a323c6930c8d19ae34986728cbb197434446658cba19f2330c65d0cc9196e341868e8c9b1a0c34346458d1a1a02321c68d0cf5190634686408bdf1a542f745fb8d2a1982009c5fb002517de2fb80128beb17d400945ef8bde004a032c0c100a6019231ac0e100aa3d3a2c4c1630b1118ce2de85cc89c316a427042c78b5a0b1a0ffc05f03fd0bce2eb82f2888b16ac22244758baa11d223bc5d508ed11e62ea8478824b017409244df8b52137a273c5a909cd138e2d484e289cb16a427244498b561122221c5ab0885111e2d58446858b16b416242c98b5a0b22161c5ad058517462d385d088f7175423d462f8b7a3bb2316c5ad1d9d189e02f8ea08c37020c5d1461981062e3230bc083171118560418b848c27020c5c045f981062df22f9c083172917c61358fbc8bbf04f40cc40659e7601922cdc17700ba3cca2c4c07501ba052c0a144f581ca049e02e812689570f8c2ee412380ba048a244c24f018a0c8c13c412980ba05dc094446d82da015c1678a1487671a4c3138656872312bc0d8438582f612ac0d7432580c20e42186c17b092d0bbe341865a85cf1a4c31942cd80e602fc118803700f90a96012837e84fb020c5c841f98b12166c1d08115074a110a091c177024506f60bb80b68307009c1bf40a193d2028209fc40518f902862ea80a11d7a028409f8183185630dc0de8c3d0bc230a461e8c2701062df42c485990bb208441d08c210aee30ec2708c2f0ad2134c5ad41bd837a0fec0418b7d03f20e6c0588fc0837b308c0418b7d0b1216642c885d9066a08441d08c21185e139461d839b09a630c428684f115f5028609f8c2300ae30cc03b8183185613d461382a50bae0ce460f8167064603140de827d187a0fb405086130d26193478b8fd7045e14f45dd822a84fb30ac61182a504fa0ecc464427d80ee0b34062816700ae18ba0dec183027e30ac61184f5184e307c0628c3300ee059c02b8c370c86028430986930c9a3f5c2b381bd187a15a461d41bd87f606ee1328560827f060c2ea813f19a606ec75e827d05dd06ee09f818319a6313413e8677037a32740628163190a093402b80750b3216442ec85770a123374173856909de3e8c2368b670a8e18ac29181bb061716e42c242ef99b211ac173c1bd193a16642c885d90aee142466e85691e250b461328564859b101c2ea85670ac202c424c427d81062e541cd895c827f175413e8ebd027d0b2e2368584827f0b2c0c1813f1a0e33fc2f08d071952322c2cc85910bb20bba09fc2d10596060c09f82cd05ce323c2cc85910bb215dc2848d130ad213bc5338a1705f62d9a173c5990b221764173413f827e3452168c2cb030616642c885d905a2322c6548d0719fe1784177c5770a12340c2b484ef16cd0b460c1833504fa0b2c2cc85910bb20b441778c8f05cf15dc28482e685df0b4416685990b2217642bb850905ce344c2b484ef143a) (ReplayFast.packedGroup 6 0xb6c64246b5819a232233bc0750baa01dc6198edb186227a46118971187a16642c886b48c3702ac02d85d5015e19dc24c861a9d6b098475a4ffd8dba1c6c0494ffb8692111a7fcc3c307820d3c23a471b8032006c38ac227016a0f02388c4f70bd91b7e1fa83c08dbb029c0548227004e0f0236dc4070db3099405b46b589ee144437746ad8d6a1ab403b8073079d1ab603b86ad0a5a14cc36d86dd0a521b7a356c6ad0db214bc38a871100ee14a438d46ad9ff61ab429b8ff89ff701cc613c1cf046d1ab661386ac9ff3309c36d4ff78b7a173a7fac45f088616547764ff38b4214327f8c1310a1d3fbe06185ec9fdb0aa41794feb819a02527f2c40104ca157a2f6cc070bd93f8e1ac8ea09fc30d646744b7580b6031c5ba4bd7818e2f5a7efc42708e93f7626380289dc3070c770455d837e07fa2adc55b016a15727edc5b30b8d3f5e14d85849f5313dc7d44fd3884610da7e7c475078d33d60b280c519e93f3616786ba9f97182403f4fc982ca3f1e06d811e9f8305cc08f4fbf84e60caa3fdc7fb0c7d3eee2ca84448cef11f4057805b0042175476586770dcd19ee167867a810308c40404fb98a5a3dba7d9c54505fa3c0a74ec0c3049a191c67a85fd0006019a36ac72704e61b52748c5310bb939be2be82b89cc712fc2704195832a151a287c2530cb1142e28785930a15393e2ba821a9c3716c42f14e0183723eca6eec0af004214bc1e04c07802200146034db98a5a137a6c7c5fb0bfd355e146833c9aa7112c0c284a09a9f14d42ee4bdf86822f7a69fc06100b6355c27b8d4e9a6f319c13d46b99b161ae2696c05f00ba016c69e8dc5026237fa35cc6b91b1e016c3748d3f1b72354c69686d10d3202ac051805b032606cc69b4d2d80ba016c69686990d7604cc748832f1a6d36e66c782e11b71371e2b0850e9b731ba43688dc70d3202ac051805d032606cc6dc4dc78d721b4437480ab014606cc34c8193026a386a69fc05d00be016c7258d3f1b8e04d434c4d8f8d72362c6c74d978b6e15142f14d8f80c2017c7318e370ba216f437684f11cdd362e05780ab092d34866a281331a4d1ae634c80af0156028c22f84971bba1ae472782e103651ae605580af092e007400a8d21022a0b7435c4d2180ba016c6c58d2d025634826c5c05d1b1e04dc6c546b9815602bc24b8d97015a017400e8015063a1ae47488d8f026e38046c54e9180ba016c69682cf1a95393e02e805b1a6e363c6dc4ddd9bba1a6422f80ab015e125c6cb806100be016c7a886ed1d2239162b9821a9bbb02ac05784971c8a37747a886ec9bbb02ac05784971c8a016c30d85a70146018402e8e4f1a5a378c1cf841f1bba00cc17081b31b7203046058deb1ca30f5c2ee4e4f815602bc24b869908be016c00e80151b1e393c16e81151a421b8407c86b29c9f02ac05784970146016c00e8015036634dc0958e011a41363e05580a3003a0054096813105c206cc6c78e0185be04526cbc0ab0146017c02e805b003a005469f8dc7025a04c471b8d971c02045416e81b29c8b02bc056806100be13a42b18e911c9e39142768e509d233a7474884ef1d253a7627884f71d391afe17e8ef48d731afc0c986b8894b064c2524fb3849a151a2f6c5ed03e53eae0dc8fa984aa07ca7d3c0b3015206ca7d1c0a9014e15927d0c46b028d3e761a885a49f37070c1134f9988020d441e04f978b6a267a7c8c3a908ed3e3e7c78f910e6e03e44164f9181ea03f43cc4f8f8eaa1fd407b890a8ecf1da428a87669f1b01ec0a94f8b8bae17727c2c94d074d3e0622f8de49eff135c7bdc5790b8d3de60bc8cfc9eeb3da42bf85249ee716c42e24f7182b6056402280929edf12fc26f4f6d855a04141634f6988fe11ba7b3c53d097214927b2c36906ee00a2152c01705493d7e17e83289ebb0774164446d88da01a2665c53319953d6e2dd84b90b093d661518f55860a0ba27a8c5bd1ded3d3e1ac84d49e9314b42ee4f4781f20ae27a2c0f11e613d0e22d84429e7f0a6c79ec0f505713cee14d82b89e6f155432d86ce875f0eac1d78f3e9e6b12dc26b4f338352056a798c44d18bd3cbe2278f0c9e5703c40ae4f27876214aa792c423089e03e421c4f23884e11e278ec02d18170fa46054f1b8b5a1772238c47f08e13c6617b83289e2711347554f0d884610e2784c04901253b962a48f02838b071476fc1c70b493b5e24b80a5083d3b3e06b841e9d9301dc1f586469d8f094c0ba8f869d77032c11e80929d1b05e405b423b82f602da112c259047607041124e4d9d36393427b8e8c89b7146426d4ea1896e136274ac627042d346613983269a2b35bc09a8d589a2719943034d0f88d60ed2683c04b0229340e28181fe99ff05ac0708142939700ec4e54cfd84c602da67cc43508ad03fe21a80ff00cd188606d80e11ab503fe31080fe8bdf17bc2ff4cf580aa3cda678c16b02863d1408f4ced87e213b41c54ce980f60f4a122c24519bf032c0494485890a15342f14cdd970a0cf266cc4b509ad334e143833c99a30b84760411983ba0b0a089c119002e044a667c53f0bc9332e1b884de998b167c26f4cbf884e379265ac263063932be17083351dee0bd42d785e49953109c2214ca5819a107a650c0cd01253276776859309c1325e14d82b69927109c2224c8f884e111a176c2fb05d907a60f482c69917)))) (q (q (ReplayFast.packedGroup 6 0xea484b871b14f62ab442a90411312073c64b887094f71c6c846497d8b3e142242fc5a90a663e2a42aca7b11ad20be0e484e28e37429484b83a910aa20bc1d4883b01fa217c38d88aa90bf3cec4be482f913e29f438d882e90ab41cc84b90a5157e14cc42a903a90bb09cc2b648558a663bf4226885d10aa415c42f48558a663dcc834851701fa40b442a485d90ba41a277ecad71dfa2b6255fd0a5212e2afc42480fd1e7626da853c4bf09c5429684b90a506f71c54299837a959f2adc84d8ace9dfb14cc77e8c630a2e11348168acea14b16a42eb85dd0a661cca820d0411665404e8098158a147063c19550a1992e203284bcfdf212d427e11882bca12f1ccc1b79096a13b073c26c509795e6425c2218ae70896127c23f8b10a12f0ea45738421212d426e23f8d96a13316c458850979ed22c4284ac351061d424e1bc90918a66137a818c3790a6640c2847c47f0bcd423645f8b3b211741bc4db50898a623e2a842c3490dbd41ce8429072a10f11fc57150859fbe0f42839d0730e65317e0e78c5e935f26bc52882fd1671420e23f86bea10341bc4dd507f88fe2bda76ecedd05e541d62978f8aa0e70f44831c52f209141862d98b0aa02f112c2e450158886111c2258e6f81e239ba62fc2bb18be1362809c0f11e7539be73785c89e6b14b480a41d9898607642704c5f86aa03c42234b43969e3e845a14b498096111a592cb25113d2b265648b25839e325c4c64a9988a61e52549c52f14312a3607c87ba94f722d480f88be93132c9480f8b3a920312dc7eb88789137251c46b8b6f11362d22466c359086d22762a485b70bc5226e22681cf1d4d224607c8c5e90e3407c4d5441587ea10541e14827839e3cd23fac5870b16141a1e8c3d108221cca3f5c5970b42141a399c3f507850f461e890130a5e14b429887150e661fac53e882f113e01ec6138ac88fd71ccc80985310a5e1c541e887eb0a5a20b429887e7039e41fa3f2c7e513111fae39983d1202614bc29687eb075229ea3f5c5310a5a14bc3f590530752228c78f889d0a7624023f5c3a914f6226a399d0130a6214bc38a83d110d223ec3f8807b0a5e41cc47d43d1a02614bc29883a90e2a1ccc41d852f0a5a14c457e908107a11cce1d48c1f202614b4298852f0e2a1ccc3fa88090fcb0a6c7c782b88e671ccc83a87e48cdf193433747338fca1fd480985310a5e1c543f5852d0a5e209c0e782bd01f21cca3f5c7f50fca404c297852d0fd641e407e83a91f422a3454947eb8a5e14b43f5486b8b060aea3f5c0fd15311f963f588cd202614c429787150fea1f9407e8f3b10e11fae80985310a5e1c543fa886b0a5a1fac07e889120c2232a448c419202d21ae1d4886b112223361ac88c787520f32448c52f0a622244831889290d714b429888cd1f42231a3fad0130a6214bc38a852d075221ac60f87f492033b8428547f592021fd403d83cf120121ae8098531075214b460f886aa10303f483680fd1e7621ea83fcc971001227644d9063113941f614983348ce719cc7c3437ba0b60ee423a859f0b461a0417984e504c60f6c1bd822702b6021c00f8f78a0f716843405069887210f42c1835520d20aea81ac2f50bcd021e0439034a0f3073c800443b857a0ae42c1857d0876134c2e35017a02e2bba3aac4510ea92e560e78b94a0ef1184776507580f641ce1d483ce812f011c04b4a7b8e3629ec0e782b7053625da838c29b05a90c2e14d830aa0df073c64b4f9d886a3a8254bc34f1f392a4e54b906115252a3620c8a8c95332a64836c1cf05792a3607e9017057a073c5465015a02a1b7a7d0c4b90a92149238dc07b079d1c5638a871b1ffa40d249dc53b0a15240e7d0822690db01ec11b47158046009438a43d190da24ec481835900f60f42835c047012141a60e484e6a0cf03f4832c2b90b0610ea831c5491e3d4186317844b1d8d417e0e482b6a0bb08745eb8248a0b710bc23a505986b210f282bc0fd18bd41562268c62a0a70d341fe83c0a0a30f541fa84430852109c1e3504f8b7a1442826c18f03161ef2825c103005141262d58f8aa08f06342534fdb9fb6206a39dc18f0e7541160118025045a02d41e35043889a2bba820d01f162140fe07c8772a07b03c415c503b8bae286458750398516092281bc5b905fa179281ac11502b940ce012801b022940c61fa84df06a20f1a815c1b302b540561a8902a9f4309647d041c7838e4052817c2fd13a540b61b88f6e9eeb175c7ba502b8692137a814c4010ac1409e28c85caa04b12fc5365023831e054a536c5bd0a0d2996536854514c9217642e80fd15ad408629f85491681250629f85491281407e2118f68a03b02c40d9501b85f627ea80cc2870491405e07e8f30a02b0704270501388ea1634808c5d50bb9403e79d899ca01b03f479d500b81fa10e2804c5451e05401e0e482bca00b146477e500381fa0ae2800c0fd05793ffe0f084e69fb706343bf4fa184ca15da7bac5a90bb93b5e1cc850a9d8f10e42c182b89a073aac4754cf1889a113c3ac481381ca204a327c0bf0c9d336628a8fda990b015c76345df8182177a0f8c3f91dad04860b981208103094c0f84037806e020261ec53f1ee930ce0b78fa0986303846784bf9806a2fe23bdc1370ef51a1e06286868d0b01643424c238a2633624b8c2691a05216e0c0885a9193) (q (ReplayFast.packedGroup 6 0xa6c15c82b701e207248598a9986ee138a4c4c5a3085e3b7400c90ac8f43341c271470b87623e8235bd0af0a5a3fd4270829920bd17a629e8b44875b14cc1b88c1286d3022c42f814305de0da4488893519e226221b4c08b0286217c1778369120e11344c44369922e0bbe42f808b02860da41bd847d0d6e1c2c85782e5161e1e841778871162d0bbe4bf89db0d8e21fc364853f094617a42f1856d02ce15e413a82ef075a14923d0cb7113ae3bd444e85b905ea2d942f182f30a763b842d185970a22414c23c470b968e2d2c4dd8871169d1ade045814306f611f442f83690e16022c35b844d094206147a281588d6f1e8435b88550946264c0c290128d6f3ab435b47a1931a0a6c54c84a28e17050c045885f06d22bd4857837b08fa2bcc42a89bd0e160a6c3d082b7055e0ac40e48f6509c52a6644f82b89313129c24f818508fa056c7fe847692670ffc1e048ff81e20562417c29b04e6262235bceab131d0da6857852d1b723fd41bb83690b460abc1588ecd078211e21bdc37b08ed050e0a189210286245c0458907089a42a2339c8fb079e244a2fac9310d6e23fc2948933059714b47fa8c13055e0ac47b2414390be050c1658aea897719cc28e42cb89760b2c5878a8907620f3421a9014897b07ec2864473905e2a22165c4bb1fa60d5425e85f508e60b2c417c3b1203e2c5a2faca91169e0ec42948b431f722d2a25ecb470bea2dba25dc08b1561050e0a18ae10976113475589948977022c570898515323aaa0e6c4511121050e42f84bb028611347e98355089a42bc4178ea682872bcc5428ffb114e108c758807502920b9481f8c31132e0a6c2c282b705720b6425e81cd00ae050a54fc52d1cc51e8676e8019057203c485944bb811612ec556898305360adc0e48a5b06aa42bc27146398a5a139a291c9930f423aaa25dc08b14ed050e75b85851d6205bc25d80dd028510de62d843685972a7c551897f0afe16e423f829b0596148c2f145f588fe127a0a1c1430c7217d2859c15902ba0324049447388e211cc55183b116dd42c62968ff488e3108c238500f83ce139a56bc4c30982403a562cac50f43114c3d04acf95ae2b3c56c50af8b42130c76e50ad822a40c2111c01f044602da820d041201d41862d8906081170dcc04550ab8d6e403a7fac1c71db9022e7fa808aa14b040c223408b81160aa408581e5058d022e04590a51242022c854d0970b91429681d8920a1433fec2e450978b6a238284ac5b50b8942361ff8496a0f7143428381fd0ac141a6491847f1229415e05180af083d412e61085a4a08302b4113503b922e40d62298752a063401c179902d82f20562812c6d505e5405615c829b1341403e76e86d5855e0ac401446af8daa1aba3d5c7ab07621e2a803c15902ba03240d9430f861e0f927fdc5b5132d3d262d48f488117022c7bac4271fbe3da623c83ff1dfb1c6c24b48718a7e16e42f148558a7e386a1e7c3b10afd0b5e1d88c3c8117215416b808b15da0d545888a5b06f22a2a045c08b079e2bb4438844b0892042422584430b3e1be475481c109c521c64388b1105762a2c1d88b17162a3d9c7fb8b0a9cdf080c77b42bb8576129a438c5d716822c5a1e7c08b0a66175c50c8b16857729140c987b081170dcc588808b15da32bc54583b1094e0f3c0c280791cde057a045c53305760f9437c808b0a6621c2657c4530f6121561b988548faf064c3eb4ae78972152429348559ed23bf442a8ae915ce14fc57588a50ada09b41398caf146d3da616b847f0946127c0c2844b02b2110c07885a305720bcc2be90349dfb0b5c77e8f2b98c6114c3d14efd88fe3be417a90150b460bca16bc2d715f12d062968a1885af0b5c5704a8f8b2a10fc776487189be167c26184c12096111a16bcefd06f22bcc43888551e560de454782d716960ec47d08ff716813bf657988551dfa2bd4795c52915093bf62998c1389be41ec273487186e621c252dc3b1079914a61d8852890e3318c80a844b0b3e112427180f1200d21562968f74892b40dc4d242bb85760ffc24a871b8162060414a42bb856a0aea242c53320590aee839871b090a3f7c15d8fdf20620f141a78349088e03c4382cf3b13450aee1d48fa10afe1c1429f90310a4a0f142598581069e0d2422380f1105e0aea382c9ad16520a6c81884bf056e0f140e4834909c515fe7b4857f0a551396102850a890b41cc7ef871b090a0ea42728ff70e0a2d347b38b448e0b3e8457844e589ca2d3c4de85b50536172415c844b01e23222272c3a910aa0a6c382829b0a660de484a905f09c9215629489b8890b3f7c1d482d7090a14a452e448587523f7c16b8f671db6121442a8b45097e16f4812850d080209a42b0485590e22152242c5a90bae12142ee829b0a661c1615c83c501e20d3c7fd44858b52175c2ee8533078a0d3c1a4901513750b5e3828b1f169a296c4dc829b0b720bf416b9037090a0c9c15c832901b61b0c2a78cf490e30bf44cb48558a7e14942bc85e48e3722ac84b871b10aa21c457e81cf214203f415d829b13392b260ae81591ffa0ee46094abf853629f2043c3fd20a6021c05b4a7d857608dc03c8f2a94f7073c64b899c93130ae4195889f81e206140ac48719592227a42ad0970e2a425c42a905b077211d42d182f31dba006400f80871ef20564078900e90ab) (ReplayFast.packedGroup 6 0x11cc1bd8d530ba123f614a85d71452289c512906914622a4c48e88fd113a3fdc49348fd879e23f2518c8850bc6247429f891e944b0a545148a27110a2892514c923144f19cc14a4a2590be168c213842f1dba007c00c82f306220c4c17a81151592281623b88f588fa179a444c2b11db912560258a0488e70bcc76e832f00460dea14ac08b028611cc14a849515c62c0c53c8a86892b297c5318a27079e292214ac473052a125444488f514f222c44918483839e120a47ac88914e22a2a444ca4514460f3c51f4495852a11cc0a18889092a22ec49581cf192e26c2444c8f514a628945268889039e1edc44e8fe3149618cc518429588e60a545148a4f14e229e623f86bf079e2672538c47f0d7e25e2527ca8b1622291e1d88c1e946703c40e482c6945b064c7af4a29852a050c5768495892a1afc4ca44958fb2064c7af8994852b28a42398a23092a28bc0858294892b12543694a29828628da4e8cee10a1126ae29f85269353113c2bf498d81f20af24c4c2df0ba125ee0c987cc926f0d5426c48b988fe2ba245bc2fd1381227e2dc8998912f14fc42e48858b72238243bc1cf14f91f6623f87a28f6f11fc51b447388e6165c776847305520ac43db429582b20a5480347b788be1f641bd8295816205e414a447390ee1a042398f810f6d21de81881431dba009c0118a8f086117d62eb8edf1db9050e2fa885f0b46050a38ac71508ed217e7b484748287050c38d8a648beb17d442f84271311217e23c847507723bf242ec4b70a4d17d615485f48fb33df41bd47b793a23b72209c40908251e6e03088848e57073c15b470181f23cea372c1cf1fc51b7683789828da70d647e945f58d0211ce16f862c875b006401182ee86f705640ad804502290da61cf8db8828711dc7fc8ffd0dba02cc815408b875a11cc0a1808b06f61c6c1b48a650b4614a6846847886d3022c1bd83690e36125c05a80a907fe0a547b88479065e165477b447390ee11cc0a14495889e1de2239c2a90d023fb431683cd1fda0aa461843cd86260cbc7b880a90dba125c23b42cb81da049a15dc0d503660656059841e8287217c0ca85c102860aa485882bb032a17040a182a905962c745908b1f079a3c0452343cd8a7e1252165c2bb032a17040a182a905962d341e68f0114b90f3646282730e550b2e15d8af30576022c1658a790a522b02165c2bb0116065416585b10b921144294878c859716c475685c88577217c0ca85c10286022c15d82a9079a0b2c55b844d08e63c04526447398aa1eda1e6cad9089a0f347808a70879b31543ec42cb855211fc82a8f011466128c0c9879a857706542e08143055242c404581950b82050c15482bb05960f3455d844d08e63c04529447398aa1eea1e6c2a90a7e415444b885d1e0228c2165cab920aa2cda15dc08b032a17040a182a903da0b2c15d8a830dca0ec456b889f07990aee1548f01089a0aea165d05508fe21543698a7e832b0b2c5878195116e2472165c4730bea050c45c8b390e0224dc1658b34926f0aa429f885d1e0229422fac195116e2452239c85f08e617d4548870705962d3c2948b4a8beb065445b85f5126d1cae19382f51fd911ce42f84730e56050c1548f008e5711cc0ca86731246175c3958b41123d1cae61e83b111f919ce15482dd0f4111ce42f84730ce6050c53a872b11ba3fb416582f51a322dc2339c195011619cc45b89128ce7065421188b7120a41a475b4473811619cc2398a810dc60ec461e82cb15b511ce2398673832a022c45b8673084611fc75b88fc916f0aa445b496987fe0f0a45bc2df1869227e1aa889383ca138a43bc2a90a663fd2417cf290cd11e8634082c283db041c0f682c68dff0064011811485df04548594195856a0bbc0ca90af0b9e0b8466885970d023b7427181c307460862369cadd079e2ae22bfc0f91d8d13ae4b384bb85360ae43bc80f9145d09d6024815c832b022c0ca837b215e1c6c1d68a650b460ac423c83ff0782006c1a487a1216506565a18369011613ac4c6897b09d216f4242819504ea26c455d829b151a0ae213ac4e9097e16f40ca8b1504ea0ec41e6835509c60724241cc97134509d64c08a2d105e224a0cac5c1099615fc0ca853f18821bfc44489690da616e443885e5090612042b5856d060e09d425d46ffa06e217443b4195935a22dc37f8a4f0536065464b457f8afe11fc1d8889f14fe21c44bb497b931a13ac5a1808b075a25ec6cb89ab084626a45b388d114d620bc4e749a994520a6c4d44a299eb626a64ec8cb5130125ee4bd8ae7135112e625c852693532ca44d48a4b139314fc81b497b8afe11fc1d8889d14521afc4bd49ab966e2cb445d8a530a7a21724c6c3690bae2d0245ac2030a19065681b86bf05aa3d7c0e5854f0a9a120c0ca46b78b2e3bda275cb4306d2022c35b84eb116a29c446b8b6d105e275245ac5bd131a227c5978a4d116a20bc4d5489f884611fc776844b0872227c25044eb8d6e022c56789c914e2235c5b68b631666275413985bb084615bc2b684eb1fad272660989c9165e293441788b4939311fc4e4498d956e28cc841898c9b2f2a0c55d8ad515ba32d61d88f6698b70bcc618ca65014a05e47b84a65996a0bca4e8c019004642b24e4c9c90b721afc53285e2939327446cb89c8982726ac4e8909b13912d0e42f90af132e))) (q (q (ReplayFast.packedGroup 6 0x24021dac46707690f761ab84b70286021c154829911c624242da85231f8624921e8c3572142050e04382b1055e168c0a183d1098e0f742258445088604242a1845306ce1a7c36a45438e4612f61b3802887bb021c1e884bd0a860a6415b81cf07b9150e25e83d10286235426380870b46162225ec3d1010e0aa40a184bd1289131e1e8808705520d5c263844d164a2432263c35707a2131a291ca4d010d131e7558c6313a912f675588e688e7073c7504471889640f422243d188e20f4411a84b7010e0a642d18c5f0a861912238c235010e0aa481a90a887a311c411a808705321cac1e8864488e308d404382a902861b4c4838c6308e108d60a188af046a0d5c25b80870532168c62f4235810e0aa45024087810e229c11a808708e5120e2628fdc88cf073c2f443b5a0de261a1aec4c7097908d61da823520760d721dac48307690ee634082c6876b08d4043835d0a562a9a1aec35d18c608d21b5c36b088d0d760438af8846b021c0a18935010e050c1ab810b058e1c1c11a8466810f021c44b83b4810f148c043835d08fe0ee22a1c4530e890ee62d88c6b0bcd0d7629183b908a60ed41ae87450896073c15e8ea101e2150a1eeceab10f50ee61da86730a450ed629183b9076a40d21dcc523076a42a2043c523010e3dd47958608810f0f74291835d010e19ac63140878a460d741da82350d020bcc76e8019003e17d4043844d0dba0f42043c85f0b1a021c7558f730a320ee443e40879dc20c4c18882f510be167c2ca80868da733c4483466b889a2a921e8c44d1129021e0e785b110ee179c2c0847d09ae179423b85150a3214ec1e880870a222c1a2fac2f51df211f448e8f91183d0f762fa866b0bea0ed41ee8a268beb0ed42fa83b5122a0f762eb885f05e629942c6871b02f211dc38a815b07ba1772304c60906ba19ae7ba8a268c130d741da85f59eea24522c4c1cf057a0adc0788581126e111a2a1c3550891148e0a183b50a8628121dac48306ae0d7482a83b48907042c16381e303aa08d423380212081119e0f181d5087a3aa41b38446887b07540f18028879b0e3428643b586ae0d7414a8c6286bb0d5c21e835d076a148c2268483079a209c84a88ea879b120c28c83cd039e41bc7f18466879b24ac4a486d3082224121dac35d087a0ed41798681079a148e46b89d520de251a1e6c85f0b1a0d5c22683cd0906209c49144839d5622021e6c3570a320ee44a489d920de236a1dccee120ea0a4c1e6821486bb10f41da835707721134241842305b60d7416244838f763ae44d843b98b5a10f41da83570fae0bcc76e90751dce0c4c00f8cfd10be0ee42ca8477113e2e0428a85190bea2d9a21ec3b5114628cc489906f13250ed61ab8143076a148c226843d1136120c45586d3120a10448138948890722ec47e892a88e3340c75588fd110110f62918b11089a172c28c843d1d56119e4c0841113b10f3e13582670a150ed61ab8ab3089a0bcc532871b02f211d40ac842106bb03c421c4357944a050c1ab88c308ce420449a435786ae050c4574357911e119c1ab82990b46050c1ae872b0286251447484b70b72217c7e1892886bb0a64395894a86af223c23381430906293c1ab8b3108fe0bcc4e982f51de90d5e0a18a4f02920b9450283cf039e3a841ae8357096e307c2938c270466153405f807f0c120b9c33583b508fe11c42518589057928160a189208907294450289450906274a502c2f305ea248443b8c1f0afa0ea45024a519296120c4ed43cf879e3f8c0e78928949f252c59c8f250fbd29362d1885e8faf0aa47f68681079a18b2233c4670fae292e1548a328faf050c44789a11fda1f5c15482f50d020aa416380f1149616e452683290bce064c23f87b8949b1e147978a5094971f7c7798a748faf0aa47f68a6505ea1c6c23b83a9183e1f5a519c6811db128c6755899894533b8410b4a25811627460a18b0091fb073c8368f9d1d4d22b628c8ea4915711347538fd309a6172a2bcc57909ad10f61ac8fe3146610f22fac2a90b5a17d42cf89d0913f11342e547d794de1f5c194488f82862ac2384ceab11c519ce75381cf0c8b3aac43a45e99d4210d415e4543934241bc457452b88a21e92233c14315ed0a5622987928287050c14a828f81162bba0a1c143052a2bca0e8c28f0c8a121a0a1c143052a07445708a471509074614a814303a22be42eb8a9315c212dc4cb891715ea16e414d853f10e216142338f1e83a319cc14a88a7052a074448b8473839e325c4cb423580463b720e8c2a903a230c47f641d1852a229c14a85d7152628e41e484b7029211cc295885d15ea3efc29f85431d3e08d40b3870903a202f460d8fca88e7346457a4143852a169c04581430ce63e2c512885f0a72167c2d18ee705e63b7418983111dc2007c05b83b908ee101c201904f10ba40842f48b4c852b022c2398afd011611cc14a8b03113e421c57185d7079e178c29f8a8715262bfa239c8fd08e60a54447889794f622aa447c5d7144e225c1e788ad1526223c8378978915b22b4837899e944f22948378994944b217c2d18edd084e175c54983ac8907073c55f447391fa120c458429591fa0a5404585d710be16542d18427085e0bcc2398a93079a3bda239cedd003e0bcc18985a71f1614e47738cfd077211dc23e8472924f073c6114473856a) (ReplayFast.packedGroup 6 0x14643d64d2b852a114422684190f490a562d485ab155214645578419052a2a9a692c0f90f5d348622887a69a3f15642bb4d038b5616b43a9873501fa1e4a65ac6d30f61329628b85c699430b6c83e4c7f81ce00a2270c1e10a6a1382633c37908853186171821498bf0c8c1278694965f2cbc1814c5b88fe386a063c03f018d31060238ca0987b12dc7a74c35809a110a5b1c2a305d124c629a8930880f101c5b14c318a66139a613c3d9008a3282610c0e908e929ae13289248d2713c4129869293cf29ac4f3830512dd30760db82268e230fc43884c13817601a25fcc26504592e2622e8eec96eb290480d8b1496db2db47238e8909ee3a625b6cb6d1c8613b47244b6d89e213bc7454b6384d61582329c19b0c82194a5a6cd21027a04c46e94b43968604f40988dcc968734940998d409683008c0874b3984ce085a59ac0e7021d2cce0708144966305940988064965f319c13c4b2d868a0fa41c54b29805a019a592c45b0889211e0bf8f60903b19543434739908e1ce40c9881c964305dc0d94af3a00e05dc0ac484f80820452192c3fd069a0c92411c4ef1f56192c32e851a801730741c5800b0a8f00442a347c58f8a064c0c787348f8b1de40c688168e7f1cfc52e8787031a208a39fc73f109e062c3e2473f8326063c39f4adb869224ca56cc52d19150b6602a805705b129ce5398fc695af122c1fa847a959f030c69b8068959309a42ae4ac1809e07ba55fc2df03ca1ade35b82c29577142c1cd821a88e714642394ab78baa286233fc609115d121e24381451e9619fa438c53f1c3621c44dd4a93819e06ba547cea9088515961498a9f0aee139c1fd856504d22a361d082169517140c1d34a879fee0b84313821495070f646524a8189ee13bc7324a7f849a3fba009c671002523ae01780dd029603040a288eb00cd29f61f78b7a94f30fa41a2838294e312740b485de81ff00bc07f4a539c6a0b3c72d46e786e614d47b746b98d721b9c459c6f90b62405a373c6990dea0f5c77b86e90df21bd417086d114f63bca35cc3d70dd2294c35c86e70ba21bd2373c05d00b61a64229890c8d731ae437c8c6314f21ae645986e914a61bd435c86e719261b8422786989167294c02e805b0d661bd435c86e719261b8434c80f91b1222cc05580a300be1a640d980f9065e36947e68d9494a71be400e8015022a02bc05584970dd229f437386b90dea3be435d8a5314e129f605780ab092e3f7a53dc6d105fa1aea348c3f103721a4253cca530dd129c602f805d1c960b3c6f64a67815e02b4298855e87af1ba453383d681c7038c06d843894cf294c61042eb853a0baa529c4530d310f5e1eb86f494a313c46f743d78b2a186c35c8d8b0dce11ec50c8ddd07ae415a373c6e90df211fc3734a4f80be016c149821a949b0dcc6dc4a338896209a001c003023d289e14e85848bdf17bc0344a258a620a342bb4a05812209224f8c06100be142a4eec52d13b30dcc7b749d582563f224e8c5351ffd26c60c08b74806f02fc01b4951817a2fe20ecc53503b10ebe03b83ae928f04bc533494598060e0a348c4f70d223ea249bd09f065524c60f08e629257116c258492989be071c7b2492581aa3ef2211c42301ee10e2486cd9f1a8a04b46e9490588fe3bd2480c0b10166158247ec5950b2e03ba063c0c701250df61be900e91d73d2c2ff45018a0216920afc1a902bd1d6e17d875a91d3156411648e7814e4072471c04d0229223e4478a7491b71ccc05048d78a5a138246ac18105e522fe15482c48a472bac2918b0e91770d2401448b39166363468f81311b1122ce4598d2b026e36da459c12b025a34d2455c2630459228e76580a0869f0d3c1df489fa0fe2baa1abc0a506ad226e1358564913305640bb80ee912f16e463f488f94420bdc4ed487d85f60ca23ddc42f08ea24cc23c469f8d3e1eea43dc02f00cd21de080802890bf0aac1568028904f41842e4472580921c923ecc0571d391f5e13481fe8f7727ac18289728eef071c11646458c8a290a395cea90052040c222472385f60bf44a9471b889a254238ac2fb13e11c2617d82e88e0f0bdc3bb46dd9a86367409b8e068da71f643d246a993ba0c144b2469f85fa0bec4b040e781ce03a42d243dd8b620f72339c29d0536255a335c3111711191651784510ef1182644a84510e8917d66318eab134517a607882bc8b8b029c052831c85330a3c14c457986de112214cc299010e16ac2eb85438bba103c29c452387622a2214cc28f0531131e83085c4897b0b6c630425d84ba0c7214cc29908ce409c14c44738af21712238c43d0585119e7cb85c8875b108c51b4299875a119c154829912422ac415b82b9039e03e43a64467810e165c83b43ad8116316c3408edd1db20eb21eec5b913410f462de9076876b0b842e9435781521262147c419010d022e2078087810e022c14742b188a61e9a157cc63127d050e14d84711d55022e0a1808b010e266475c87a6846b40d4518414381162744043c143010e0aa411a8931211622fa11ac143010e0ac415785a306ae08d42258445088604241aa83b508e61aa425e43b586ae021c2d1823508961114084844302860aa41578367215508d611a8357096e050c04382990b46317c4534235810e0aa40a1870904690d5e1ee83d106ae050c29183b5113221e445985b50846)) (q (ReplayFast.packedGroup 6 0x8b4125801d03ee009400b8023175a2eac36a836303fe13ec2804363804a0b940fb824b01b2008c006842f078e356c6b681ff09d2140c6b58601093235c20fbc01d1ac207d612a8d75001a0fec421417d84be3ef2059c0c1027a019a003c64b1e9a19c42fe838b000e01aa040c1331add00360408d63001a2f2468d40819ae6003468d81bd1aba18846b08161049a03141cd83a11ad635a427883410016285c059400d9ae618846b0817d018235740bb81791ab2356c6b382cf001a3dcc0408ed1000a180c035400d8c423584006817d018235740bb8d5902f2359c0fa8b911ad507d616784f10d2600440fa417d801a18846b0816103ee35ac278800b04a6359c0be8f9b1e5a3f9a0bec17902fa35740988d5883ef0d8c6b680770c4235840fb8d71001a0e647b78fe70bfa3eb47ab8c851f36359a1b1c6211ac207dc006816107320e4c7b78d691fce00cc2fe85ff0c0a0b9c2fd864d08da35d4795824d1ac60d8c5e94f2b9ede18846b0805702c23d4c6f6c0751ab511b612a846c86c713a41c98d69073235bc8298edb0792103c2428f2b038237b428e904306c53cae2328161016208b41728d5b08ea051c2d180e105e605f46ac41c5838a08b2006c09b03ee35c41f78d6b001a17f47f38b9187323dba0fbc6211ac205840bf818102f635647bd8d668167027c3108d6109e20fbc0fb8d7102fe06046ac82cf1acd00367a682e71eae027c3108d611e5613a40f981f7036e00340598d59059e359c0bc86571ab902ce0b080b3016205fc6ad8d7107d635b41a6822d078e0b945c84f2b813618846b081611e8a359c7958d7102fe05ec6ac8f7b9fe235727a2c1811ae23cae1f583251ad918860b086211e8a35740de817702f605e468d8d151ab635c46b380751aca081c1018d631abe030c1278f2a9e8b3d14310816102623dbc0608d591aca05f40bf8203040e359c6ad8d711abe358c12780751e5700c41cc8d6b07de1502310c6211e5d2cbe06280c31aba06f468d4621816235941058d1b1ef6181432a8f9d1ace18846ac81771aba3cac24446219aca082c5978d711f223d5c3108fc09f3b3e447ab8f9b82c205f46ac8621023d3e462fe8f7b1e893be61288ef89ef73cbc7bac0c31fcd3dce0bb8d590c6a356a597c18102f62cbc6ae4f6f9ade345409e81771ab93da61f88f67873235aa7a2c6851a353cbe77e8d62965f3bf40588d6313cb346c6b38323049e03044f28d5f165e3cae1178f9a9dfb081c6b24ef98ad209fa4a2c06119f9208e04f809904960d1441184e90aba357c01889449047026460580311dbd101613484050abd19be6b483410cdd06f60de8685841635920dec8231ac235cc067805b074235a41fd839b1ad60d047bc82651ace2ff40de8d711ab20fbc3424823874235cc6b08d751df200244114ef99ae615a467b48239abe37b441149e793ce0672773c32d10b5279e09889e69dbf35941018d5e908709344218d629d9b0fec25484969d97058c6ad4eb189e235ca704c16f1ab534c61998d6499ef358c5e4c2131ac92e0627881f2957b09942008fe50782009c1169089044d19be2768ded19da19bc28d4a639ad2284e1ea908488db13bc0008cf6801308446b240018002002423646599ab2345432c49e7824a35624f2c2031ac9105e1f88d7517023e6420b8bc893c705847b0465389120c8c0b3865292b711442298abc92b3271c53182f71425223e447896d060a2792447c2fd05f625623c3c9e705fa0bec4ad47078eb61c1c3c3476f8aba08723adc75b0edd1f867048d31026a36ca34fc69f111d1c6e3f082fb146a0bf438d47e18d5211343a1c96b0e830c144f1472d8e5a1d043f380f90fc11d0607a80f710d11cb63a1872d01fa1d02752c34119d93a8668b8cf309ee3242027c04f06fd0f6e02485a90b560f6a08bc04d022d0f6e1a483da830716a42d58019030533de12a8efe992b33bc14a8bec990f321c27784f119ed321e64a84ed190d3a7600783828eb71d6c3ae4a3585f60bf44ab49f5932627d417b8a3493ff27fc4d182f714893a66149821c9d13079454f4c8988b63222737c45318c53996298828b0aed18460168611182519760168521182619743034e079c0e04c46e74e63897e16f42868e6f1cc5392e0e48fb49c93082c2864e478b2e3fca721c3a51d81386e1d084429bdb357c2698d689bbb05340cc4685859e1a4a300c6850c0230ca6dbc53114313676216847885430a8407982b88f9f14543e74d038b020ada26ac6670cf10a566818295086a367407c8db70b521e9c7bd84d49b6f169c3d74da58c2229e26cec5a70b5a24842d68d9788a21d4a681cd030b4e16ac6cb84531561365e2d587929a0716ac55385ab0f26340c14a85a70b5a04e46638c5d03520b8a695c1a90961340e2d585ad1a0634ac228882b01ea241a6cac1b9049a07ca6c6c61100d5362e24d841e87b70f6c1bf4d53874e304606683e1182135161c98ce49a57169c2d68d2a9a8306042584d2b9242169c2d58ab101fa20fa565c5a91a5611446a0841915961f1c28b87ca9a8311442268d250a2a1ef2695c5a90b562aac28a8aa89a4b113422887be95a320cc07c87f895972b2c28c851508a21f3a565c5a90b562b2c28b8519158d2b2e2d485ab1596145456842958b4e16ac2d68295124234945584295852a11442d48d2b0f4e) (ReplayFast.packedGroup 6 0x341f38693013a05c467e8d66813b3d9c005c001001a08dc04e8125001508de0048d1b02422cbc0be8d61049a3ac42f6400b824205f46b0824d0012346c597800d1ab208dc274800b1aea0fec2f683ef1ae203bc2568496801704840be8d61049a2cbc0054237824205f46b0824d165e08dc6ba800b87e2002a11bcd59024205f46b0824d0012346c0068d7309e21bbc53f868d0d1235b46b880ef14d63f940108411126507de0298c7482fb098402f800d1ec635b40fb817d1ad507de02f800d0df905f602f800d02fa234c6b8417d80be35cc09080091a36003405b83fb1aea13b41288e090d1904866b18d73142e048400684ef09e235d46b5825f0f3504860048d1b0242017402f806102fa35846b58d65041a357c0dc803100d217f43338f4d03e6027c1c44121942e04846ba800d1e1609540048d1b001a02d41f381f70bda19f46b541f78012346c349817c8243003409041bd84a23e1a004ccf7001208dc6ba805b01a200340fb83f7016e357c3428d730ad2092c0de8d5d09de06e40f98fb10ca21a1c18a423780b6034400681f707ee1b620fbc0d100b600340fb8d7507f61b620fbcd6b1ae615a400483a10cdd07c65978001001a3eb411b8fe682e335640b8865882fb07c4006817d0182357405c81f703661a6475741f7965e358c0608d311ab907c60608d5d165e358c0068d151a623df20becb2f05a5051e1c98d690732346c0298061001a35840fa81471ada05f46ba81211ac62fa42fe81f11ace07dc5358d5c83ef2cbc000800d02ce049432c41f1801a01840908d63165e0fdc1358925016e104c7578d5d083a07dc0f88d7083ef05a4764417d828e35b40308d611a360fdc00683ed02fa02dc05c80d508da3b2c6ae417d9ac20fb468d800d014e25146b382591ac62cbc236817113c635620a3c0611ac207d41c98d6902fa35d40a381f705a709646b14237824a34520fbcd731a3609b45978be90ad2085c30281c90caa08dc13d414780c200340a3417d80c2003413281478826414a090c0d702f903be6ae8d1b026203bc0908d631aca0e5404d809d00be143c6b040ef801a03bc12f8a00824304c404d809d0002003402f8d610cf6359c7f3885b0c060c8432089e709360482077cd631aba346c1f3800d01de125c0068eae82430f9c24b40ef84d209ac6b0867b1acd00060008d5a810313a40ff400b89ee002a000c0011ad61a4c6ac805503ee01d40b580811ac203bc6b1832d165e13a40908d7107de1874338854682430b4c6b3801d065a020434988fd000235ac09083e91ada105c286412185a6359c0778d63024200740068b2f06c602dc3498d5902d601d402a81f701b23dac7a5831f05ca051c232835685a703bc1698d6281df03bc6ba801d001a097c1b18c16872b3b9c6b3436381de0fec6ba432d81de35d41fd800d01de35d4090801d1f4602da169c121165e02046b086931ab211a43498d59003a00341f380b701a2035468d867b1ab9048607782651ae903be0408d610d26356407782d31ac62cbc09082cf062b098c6b342d384b203be0008d6b0102358427b86931ab2036400e800d05a602e459780ef016e358c16783f907ea359c6b28d711ada0cb418a860085a700046b583f10102358427b86931ab205ac03a805503ee1b3c30e8f210ce23ea4008838a824300046b583f10d2635640b581f700ea02046b084f70c5503be0008d6b0d26356406c801d001a02e405b83f907ea35c40908d6c8103008c04080ef165e358c08ec25b03fd03be04080ef0d2635640b58075000235ac0fb811d1aea35941058d731a3613b4169411d8102008c3eb40ef800235ac01183f10fae35d2040c693000202040778267023a1a4c6ac816b01b2007400683fb124a02dc6ae84fb01a217f41d98d1a823b00043498843010103be00086931ab20074006808104d203bc1f380b701aa035c0688d5d1ac6346c09889e481df1a4c000808104d2210c27486931ab205ac03a80011ad607dc6b2820b05a6346a040c8fd0fd6141c2cf80ee80031a4c6ac805503ee02041ca84e90e0600046b085031aea35cc6ad807502d6047436786550cb60d8c6b38efd1ac615a477c82fd0aa90d8e3498d5900aa1c0c5d58bad072a00046b08d5b02d607dc03a811d1ed63d2c0fe80d9004a005c00e800d063e0b9436a84fd085e051c2018edb09320f1a08ec395000235840fe801d001a02e437e40018d26356408e86931ab202041678d6704c60034000867d1ac500061b18d1b0e060e5427481f7165e000477f436381021a4c6ac894d001a098c1b1494d9ace0b3c342c6851ac11c0e381839b1a351c0e1f380810d26356400e8023001a1c0c68a81311ed235746ba89711ac20b3c6b3826b01aa02da381c70301363f9a381c0d9013a1a4c3818d58872b00944a640818d26020476886030736346c5c88d63179234541ca8be91ad12f265978fe681031a4c6ac8081023b05ac6ad40818d26356406c811d0102346c1cc8d14810306f41ce80811ab92e4612c800d0cf9285e77e8d608807100c1fe8d7108d635b2236c46d1ae5210e00e800d01723ef22a3c54707151a4e0068f608c970bcc11644fd89fa14142d246218262140606a8d5c89f703540688d5d1a3604c47f34363803a034437e41f783ee0d8c6ba82511e5d0f1e6b88c331ad90d8e1fd824b0046))))) (q (q (q (ReplayFast.packedGroup 6 0x16c35187170ade1b8c0c986e908320a5c3578b428adf016c0d684e900be15bc10b81dd05c515be136828b0e4e1ac42b746e38e2e12d402d86d100be1b8c10b826d06551b8e38b805b00c20e9c1aa81c909b11ace38686b30de91aee030805f00ba37145288de08d671b8c02d8061074e0dc405180af083e41dc2c981ad015a017c16f84e1052e085c0e486b3192e1aea371c06100b60e9c1b9870d08320f5c05580a303661ba4368806100be1a8c3718193089e1c721ebc3d71dd922467418e4109e239ea386c5b30e1a3294378470d8d321b4405580a300c2106437481b308a6064c3868d2c8e3b37fc386ce1309e23872370c05f00b634fc69e44db8e3a136c38646b18a32144c38f42cf8b3e1654030805f0a1909ee0468537049106b634c82cf035a1b8437a805d00b6005400e8433022a09ec2258b6511221ac25b2c05d00b6005400e8433022a09ec5b0c44b1d551b8637081ad00ba016c5b0827b01e21aec79d86b296c3116c35c4a5394a6374a0d6c2cf0dea06b435d8eab169b114437041ad8156028c02e805b169a06cc0d6845b021609ea5a6c2cf0dea017402d88b303792cbe75586ba9653042c22385a305892b4623086b8859f1b4405680ab0146017c02e805b063a174c37486bb0d3206cc0c9862b0cde0b3c6d94a99815e02b4030805f0b7a371a541c5311e35208e030805f1c9909d6026827484c7098c4114a818b2a117c6174a71a0d2245a03dc07b0001298e22d844894b33aa42234237851a08da50bc38d0fd528065008ddf07d6378a500c3ef07d237aa4f3c43509f90d8621a803b06c127962ea85a5085f10bc216802893c7387c70a84f71c0525c67568b1280db04d4036440188020f024acc1b9170125360618d3717d1251e8398c44928b016c0208c7e925339c45408e38921f260c3b18451134124365b48b710a262d7247ecadf089e2d3a475ced3111519ee01780c1026e019a338c67b0ce1234e5bd80331b1907ae29a81eb03b23d9245dc5a3085210ac21e8c36911f10ac087485b8b6e423a424c1411f8907ae26f8c4d03d6139a0e8c07508d60fac0e8475983a6077c01440f78eb22b4407b80f512211d663cf873d01fa1d623e0c29d1e8d1cee39d8a591092062c3e04843911e2562411c5970b1e16742d181c48b6316d42d889a28f1b058c3c6468d81aa1a322aac1630aa911b6019846c903f060476643bb877636722b2c52d0ac90a662658298880b140c202400b81ae002a409c1771ef91fde05d8b288fc300b460947d987ea2a0a0ddc401037503260aa80c88faf036c4a347a185521e823cdc0c318151e4600b88128edf1dbc10d478d817a37722f0c1750bc23cda3c1c1090206120a39dc73b031a064c40f473b8e761e0a3c4c531164d1dc636780868eb73e042ca85cc85230a440d2833c8e0f0fe405284968e07117422246fd81ca03b422246ef99ba31b236cc537164d1b566548a1318891b3e29b8f8a8d2716a46a7468d87f60482345c45d19a11a26134821a8d0b0de47dc467b8cf62d942a48b6a8cf714fc2a28b608ce32da45b8853d16dd19be7038d42847301ec11c465b8832118a32ccab308a21ec20f4c54503d118ae6fe8dc1026234ea310c26703fd187614283388c030a4419e45ed82ca06622b5c1391395155609b88ea89930c0c2648eeb0032043a2a3c371186114ae00c80230221143e0538b9e8a030b0468344fd87de12741c184d508ad13ee269806b1b1e0d82236ca711f5e02ca07fc0dd01fd11a61f58d0e882f012c023815c8807300c53c43f780a609347a940c981920f1e022809087671c8c4b34395804e08aa1c4cc4d09c50d8e29881df20710d5e49481c7189a3d94807434789c61684163432d897e2a6218ac18b06510c0e012801b021d0b9617280f701f21fda172c83101ea243a146c28d08a2114c55342d39a4a2aaa11dc3ff04750a3657b844f156108de11b87ae84f7243413d8d870276349a13dc135025e347211bc2370a561e5a11bc44d0f2507d63c4878d089a1e420f8c28d066907a6289856a837b2d343f0417d855a04040f44171888a0e7c22341478302125a090c26b1d1903be06281bc81731d6c38382fd060a1dc204ec15118bd002e12f8b9a80130f647fe40018242358477e81211ac21a4c6ac80091a3603bc6ae81310002027c00580b91ac602746b58627104613a46b68bdf14c50486000800b014607d2077c0d50015027600082511aea093409f8d608003002c06a8001001235740778d6b028e3b7c3498d590012346c098800b01720c0c3028655013a358c00080ef1ad6002c05c813f1aea35cc2b4827b045e3b82077c6931ab2002c00483f107de03546ba80ef1ae100063498d590016002468d8621000100ae15482c6800305f40908d611bda02746b1800b0172002468d80531ea600ac0198031000235a2090c6931ab2002c0048d1b0c421a4c6ac800b1bda05c4090417d80161a4c6ac817182ca1402090c09d1ac61a4c6ac80090fb2346a04ec0d7001500066af81bf0016029c05180091a3600040ff84e9005222ec1a38d6d0d1a35aa006c44d145d002e0058d6b00c200341fb86d91aea002c6b583f7013a04840be8d61049a002468d8b2f001a0e640f8846d1ae61944345856909de251477c85550602359a04ec00b1ad60184090817d1ac209340048d1b165e) (q (ReplayFast.packedGroup 6 0x1724631857d21321b344e386cb1102258c4de826f04e20ba40c784a110ba0fcc2f044258bee0c9c38d84248bef318c212d0a313790b660e584250dca16d42fb85c905b23bd4225869b88fa1b5434d46e592ea25ac737875c8d371edc51c45f781723ae43a08a5c884b10942da800d0b9110964ba896b20aa259216cc9ed16c625d20e5c1cb01e50abe3698eb9106d072e25e8ca102f2106420e81ae81970aac06540f381e612147dc835503960abc16c84190b6a27742e4843b11e10b660798a9f15b2156461442af91be1fbc6748866839703cc54f81c90396325c40141cb81e62a7c0e48fb906aa12144ee8c97039240044398ce912ed03ce07988e10b6a172420c903a81f711f435f40f381e620e407980fb20de1fa207dc80301e70abc20c86e5053616d420884e90ace1c3428d85c90c9a0ae422580f101ea03cc07d82d9056e324c3e6842503961d1a212c78f0f921ef434d87b508fe17dc2128eb68e1b0a6c2da82b7099e16164f885848dcb10444cc8875039e0af407a886d0ebd0abe20882af0dca242c3f8886911f633a4269886c8dcb0abc3728801105a41bc3f346e5855e1f9415786e5192e0af407a87608dcb073c38688728877113448b42af8876238415787551d550abe157841108761b94228891d1fc61d3a372c43b21510abe21d82af089a293a157c2af09a610da21dc43b08221b9464b841108761c34372c7ff1012203437287e28877403421d486b81fa21ac805443b81fa10ec4cc48f1922623c44f289088e1b0a6c38682b8949f106448b4a498b9216d44cd4a0f85363d6c4f8c421028526fe75589be93cb1afc17e849d06511b5e17e86d692db25b44048ef113652496480831e920b3a9c0e4890482bf1c940af4905a14e0d5421b48bb8726142a459cf59141d120e241850886db0db484840e781ce044243bc37308b6130a42fc1e5068d130e2618443085210ac3ac4823850e3e4a3dfc0f91e611e0e25985268eb3079c0eb802883b70cdc0ed84b08987138c2cf8442868f138c1a384c10986180239cc0a7016a107a396cecf1dde107a395c44d15091ca67538912801b003451c47278e72062c0c787be8d1b0de46628c6683e3355c512868d03e11c8677580e68e3f3484554471d955611443d447198f7a11343cc471786ce15ba387c70f15dd1c4e7ef83ff1e451c3e84385e68993132459a43198b56067c19c8573063215d2386cf8f039e1cb20d6c1ad1a3e02b2351c59f0d4605c237dc40d083a02b237cca5518b62922300c10d0c011bd661a84448de3365c48346ef995e2be2376c3a918891bae57a84530f5918060828028835706ac30046e985520b6c08c46e383163d7a370c30512091b6e0bc8f05035d1b5e19481850dad1abe08586ae8daf23d425846d1811a056a362c3051dea11f47ef46af8d5e1112350c1a90d4234aa360cdd91a9204c470646bb8b56422235cc789010d1ade045844485130a0414480ac8a57042c45f40cb8a560b1a04ac0cb0129005600a8a588d67005436d46b1802a2792217c015085d1abe00a88ba8d4b00543ac41eb802a07aa351c0150f051a3600a868c8d4300543774389802a0e2211dc0150475120e00a84828c3b005430e469d802a3d8a090c01502411a6600a8c4c8d2f00545474691802a29aa335c01512490d5e00a83568c370054335456f802a1caa2b1c01510bd104e00a8412887b005421e44dd802a409226dc0151ec911c600a8f7887af005478542dd802a33f2167c01518750a1600a8bfc83b700545c241ad802a0a1205bc01503b502b600a80b6815700547574029802a00a2045c0151d5101861d88f1e80bf1b3c045405d802a11c202dc0c902aa043c08980e91bc9007e00a810710ed005602e8015003e005402e8cd115a2005200fc2dd0d6e017400a82e1002a072400f8ad100ba00547a886ed149e2afc3788c230dd5007e00a8cd100b9005600a805d050e02b400f822680430d041af401d86821a4200ac6f5035a22cc35c806100b60e9c02f821700420054207801d06fe16a426e83d6803b1064030805b074e0d5402f82170392186c00e8015003e16ac1b98ac107ae091c0558563021e324c22282cf09b6299c66c8b6d0dae1bec1d8870e8ac73ccc02e44a3830a128a1ebc61b0bb906b602e805f00b60b6c10d40af8a5e2c9a055c0af004214dc1e040a3971211747dd405d835a017435c82df01461bd202ec0a300ba118437a40a39166017602e80a315321bd4378806100b62cbc37c8699074e2d3480283730dd5017602e86ec814701740d6806100b60f5c05587210d4a0e9c20c89f10ae6284c05140ab88321ba402e80af00c2017c01084110ac6142c1e085730d32028e05580a303661ba402e86d1032615bc22986f48adf018402d8d2d1a6a384c70c8e0507d229fa2b1c69d1cde1c7a1ebc41905be1ae202ec56f00ba10641eb405d8d661b4402e87190e263ecc360405d8d2e1a8405684e9015e158c351805f00ba208c35786b11b9213dc6f946b1815a02ac18e805b026a353453d86f88d5f018402f805d00b6354409a8dc28d471b4428987291ebe1b12350c0ad09d202bc2b1806100be017402d86970d461aec6e1813d1a5e13c46914697815a02ac18e84e9015e158c36886a10d4a1a5c289854505fa3a0a351c13302621b822b7c6b30e1a1b4405680a300ba) (ReplayFast.packedGroup 6 0x17de22d86ae88cf168415582ad09b6224a121c24319bd10ee23381cb001a15847cb85f7001a10ec2e445f7801a119c0e5856107a63aaa2b0c37310bd119e006883d001a267c00684670ac229040c58f5f1629170e37e81268ac300343d64467801a20f4006899f001a072c2128467099e15822c2c45b195232fc2138ad71e460d9c1e04561962a27ec42486c515d1133e22d82db0b5a3e2c374862d0a7207540f1808b1bc912ce3e787ca88cf00341b1c6eb06c510ee4c784510ed5109600683d306c50cb60f3832c8843146438f43d3955e11443d6410b821611344c143cd8a2e26fa1b8c44b08410c1e755876a85b30b6421d890885b3113448341cb83960b642428533060e28cc346430783960b641b890910966151c0e4800d081e12141838517079a24744d58942879b325c405898b084a21aa183c1c9060e24744a489410f050c1e183883110963c4c4074307992e26e44c7844d10d50b660e583070b620dcc16c4307860e241c2d88d970b910c1e1e685b108ce133c7558f3b192e210441d853f199e15b481b83070d2a20ac21a83d31049133e14d8f3b200603d43c94467934617044878c62879b00344cf891f1e760b9441e900d0f39072e0e585191332246441c8f3f0f4d072e0e585b1001a267c48f83cd1e7e20f21e6c29b0faa1f2c25b858485631464158437d960e145457f42b185622bba1b1c00d08cd0d7629f8b5286570dcc4e843198b2a0d7404542d19b9e04d46a141cb801a17d438f8519123e1eb40e68aae835b0fec2b0400d835a003420682d0801b399400641ad8822003414581cb0a6210742fb85c306c628940f881ad06561a8c59383190b2240b408181f908a6080c1e686a486570a2c298832b11d10d8e00685c10bee0a2c0e5837d06c6133c2d881d3011605c408186a506ce405c34b437d8bee003420e81cb0b821a6c0ef906b03a6022c1be88ef0a163b5c1c984428d370a2c26745f7801a1aec0e545e1a10e2bba2e1c5310516077422988ef0736142c4ae8f1a8afb175c541455d851614c449881e11ffe189c546454f958a113457c44e5873613921b1c08906c5133e4778c60839710640e544bd88f211dc2d188d488a723bc10b437d851614c412481d311d10cae00c81d314090c2e012801709b90b6680b84c2855f14b4526837306fa167c8528698801b00342d4852d1f1608d60e3822a82171d94228898681532b9423f8af0801b0034054841d06560c2c26782d90896104408582350a2a2d5c507893e846b153c46840a988320c2c267800d20c2021c16c844b082202a42ae84bd083a042c2298afb046a03c4649870e8217042c15740a9899e0b6422584110616021c00680a9055e12f4078810b08a62bec11ac235125a0edc50344538a2a15f43a48453117915f6837892f1cde1d5a2bdc2db03e9133e006857b099e0b622bdc419001a0b4c6314563a0a6284c1d3455d908614543c3430b88320c2a2a7cb5320de250a267c4cf0a2a2b3422887cc899f2b5422887d286170034830830b0dde1722195c9c70a2a273a185c32b18c6112c185842186e6130a185cc63001a0cac18584bd099e14542108fa1113a15241d4847d206e311437c44cf899e1e042298a56899f0bf439383288617003463184bd06160cac2678515046a21144968f3f0f7908d62298235141e1f22267c4bd15f60c2c26784530e1a24ba267c70d0ead12f63b38453136a14544d942d385a6145418f4421884222dc52f4425936a11344c5442192da2cec4f28a5e8657170411b82d8863f256c38c430b897a0b6c65081791526061a16cc00d104d061e1498143843a086c2ae82670669003620c800d030e17d422586af030e17d400689dd02861bbc043844b0b8640ec16c83b71f6a03c464984450842289c26788430e1d0b664fc895320de220a0a1c1870bea112c208800d010e02a437782af01e240ec1db8142855f1124784815c828740ec4ee89f9028610844a98c97099e0c2a0a1c1430b1221d20fac10b16520b140e8c37506ce158a083c10703c607540e841878832061c2e08236830f061c7dc8a9f06aa07240f28c63086e1ca20c3c411030d041e16182c9020e158a0c3cc630b923aac2bd8187138d074600f85630589072e2e082370be906b60d685571915061e4c088cd132503ce149907d067a05e418f855903fa2aea054c0a7014a02a40d2831f0c3900360798e890832003442081870b820034631844b046e072c35f847d0daa0aba0e5c8071cde1cba0c3c1cb001a1ff440c8eb90e61003620c81cb0b8203cc0c382a9001a074422582370dde07d4635832a83a30aa4631873f18d60ca2006c1cb030e1b942da85c90896003437781d105ea1a6c77a41d19fda03ca0c3c1cb05b2061c0e88eab089607d439f832905ee02e475c8a0a83eb1afc7af847d03161b5436941d185b2072c274856703a20cac05c81f508a626f2195c3291de2062c3b241f58172114c51a41d18afa17da0c3c2d9039613a42b381d11d560cac0c381f51de23a8c50541f585ee27d42268a0a830f16d42b386bf05fa27942f28f5f07e609440628187082207d435586a71e2907d60c585c103ea1e5c7f0904c86573f54193832b05ee063c50541d1884a15f42e185e106523bc44b680c5030e26f44ab89b70d7a179c2f282ed0a9e074460f45e18e3627d422689bc8afb))) (q (q (ReplayFast.packedGroup 6 0x44407480f103b612b423a8b13162e4024158856c83b7039c0e481e5003e075402e82db016e083c141833d0ba6078c08880e901e212b423a81db098e098c07381e5003e075402e80f10a0a318c4318b3708462b72141c01f05b6039c05b820f066a0cf40d584370242139205bc0e703ba292c05b42638af612ca05bc0e703aa077416d80b71dc60cd20edc2b107a6308c38f40b7803e0b6c14180b70d7a076a05bc0e7003e075402e81e503ba0b6c05b826d057e06d425785d30896072420782ab04c61eba155c3cd098d098e1e68466816f039c00f82db040209b422585d304c63b5a02ec0b700ba3d0a073c01f05b616b476c85a30b3a165c2d082ab02161aec073806f0d320b6c10e4699803e0b6c34c86c50662076a362c283066e1af60d180aa8d330b6c00f85ad1db216842d182ab0216165c2ce86bb01ce01bc141826d0d320b6c76c85971dee0e6422587eb04c714ec2fa82628d7706ac7c98287020b06a42ee815b07c63dc200fc2db003e04140ee88bf0d73075411546af8b42165c1c687eb07f641ea355c1d1088d13ee5b78aa315be3f8c5ae4225891e13ea00fc10503ba08940438225020a07740ea8395003d0d7629e835c8a5314a423a45058af6131a27dc1eb1cd112fe10d8505074d089616d822509f612fa34dc18d11b913ee08281d503ba13ea2fbc8fd0fbd0636432818d1f1a2a8a2bdc5190a2e1f1c5638773164515b65958f0d15a5119e6a38e0b026237521e6ca9508ce15b41e688cb047221422b6c5130a32216411c88ce88cf209c430823911b1089608281dd149608921a9c3530152144c8438b02815302a4585435386a6144c577435381522d12112c2250209098e2b68b12820b0b6c31682c3055604141498ca1042a03cc3104105820a0b6c13182c283d7227c58b410586a615ec16d82c3020a16b4164859d0b2e168415589450bee3bdc23182371cd600340f5435385b6041403782c305922df40e885a308860b6c16185971dee041403782c916fa07442d6859d0b420aac4a285f708ce168c1ce835307521a6c0068671161e3c7c580469b85b60b0c08285ad059216742cb85a1055625142fb8ef70896156c263869a8bef0e342fb410585b63a6416d810504391a9e50f89d71eb22dc2116c3fb1d9d041616d82c30b2e3bdc1168185020a08dc00a84a715ed08b616d822d020a118c0de82ad802a1eba082c2db05061a6416182ab055a04141c681ad0fd51a8e4e188b316b51a6e3388e708d330b0c10c82ab03fd1a562eb8fd10c32133c7db468d82c617e2329c5d511b518262ba821c84c7098c19a45f78412391a2f7c46b15c117662ca83528b8f38d409a8dc08b6b16d427784f11ccd16d671884ed1c7516161ee85e48ac338746aa81311bdd14565be82c889f70aa476e41c58122029c0e244cf84d62492261c0c1033912fe19e86db0669121e1fc84b0887710ec57a44518b420d4a21ec53d0a7e2c2a0c6c7df169e0634432443b91722c5221bc0b51f3d06d616182c5009606d20f5c67103d5013602682c8875b0eb451741038212040c34c442b8a922172210cb5516a23ecc5ab41eb8ab639b20bec17d03d503ae0938f6101d62262140c281209a3f6c52a43f78bae1ae21b6c0250f750bc6260836c84c70bc4131436b88520daa1c4c0530bdd0dc601884fa86c7030c1fb434782de121a196c033080503fe09d80fe858f031432942b18e3a2c2212ac2550e210a0640d873703262112026c04d16f908b627a8127055a0b120f6c249050208b20ebcf230e260f020e6c04d06fd072e1548680821702dc7a141058c0210f41644101846e118c735405d85b6168c215842900b900560068014816f0dd41b3860101162c9200ac5b10b8d00361b18517016e003400a8877020204144c588e5039a1da2082c105016e0054080800d10ee072a082c015001a02dc43b81048203003400a8363016e145c43b810113161da42288a488203003405b801510ee0404082c5c1121d00561b18517001a0054082810b131626d447287bf0ed1042e0068015020a02dc08581cb8b92425c4828982820b003400a810b06c6145c05b8105136a1da40f284671db231544b74105802a003405b810b020312fc4498355086e260a00ac3630a2e041452480b706e6429c08081cb0dce021c4ec85d9097e04142d4832d03ae022c00a81030566412a082c371016d04062b080b786c614644cc800d8b6a17241b180b70562040405b845b0b6a0d8c28c800d03962bf45818855199e11f417e8d2b147500361b18101016e14642fb800d020a20e458186e3147500361b18519016e040400685f7099e16144fc88391606212457141058f921dfc4e487cc820302dc755842106c502de08080b70b8208dc755410186e62d8426140b7816e072c08085b510ee172422589310b821bc479d8c9701e20724853815f0c8a1b5c32c410190ee0d1a05bc105016e079423382c7020207b41c484db1e0217041a381fb1d56112c32286590d7e11f425881a10d2222ea1a3c3630a2e1c747554105816e119c78081e506c61704755810512620cb416380cb022222243228609089616d436b89ff1a3104161b185170e3902de1b98c891e860d1c0828429016d10965ad851516cd0d8e0068363001a267c212800d0d1a10ec2fb8f97161a2bfc48f84b713e23f5a346c8770849) (ReplayFast.packedGroup 6 0x6341ee8106821b076c744841905521a0400f804d05be00540ed82a91dc2142c580838f071a107401580f101963db4300810d0906088c2d788d508220f0462281eb020a041e00a818d0bce041c08c8a47135d032e15480cb1db905f60f285470b5a14d40be89d109c207641bb859f0b2607140f642738fa22734371885884b3007c02682df04b508ae5378ae714d1080628b837c83b7013416f8015162e007c02682df002a080402682a905be005458b8c6b002a076a100c69f03b507d60fa813d026634a20facd33026a36d20f1c8150eea0c544f5408b83c6022c0b841ab87a62c4a08ec1311bb504664bf8a2b05fa2a8a085c0d704b20a5a083d02f14dd041643f888d0d7e2372073c5770d121dba02ec0190221013602e8419009a041c15481190c5a007c07381e500ba174c00a86710ab614ac738810502160ac4322890f1f662c4a085c2991601041e073805d003e0c5c00a855b0ba6108a073c0e7055204643d040e784e60134357810680bb013402e82a90232021a038cec1046d0176026810700ba0e540ee828b11de085202ec07106ca0a0403882f101ce007c0d5805d023a042c351411d803e0a0403883170356039c02e80150ce204741cc8ec0823b0bc41dd848f023a39dc73f8e7509da134c26682bf1615047621d80a90a7a4024588405d85e20c5c74183bb00ba123c740410b86ba297c21089c081cf01c4140804d098a0d941c6822b14da042a038c027003e0c5c03880e7035607d40ee811d050507d603880e7003e0e6c26387390cfa1dba08ec11d058506ae00f81bc823b165c088839d1311039e1c68071804e013403881ab01ce047408c81dd0b2e04441d18988823b01c40d5801f07420472073c025004e136c0fa801f01cd06ae012802700e2136c1a5804d03ea007c00a828114da285c283869f058616bc35381c9035613ea038c07104010a8e27784ed1c79047639c811d0edd08ae26285d90a0d08060138201023208aa100c5a308a101c61408351040229b415180710e660ef420f42a387ea3b3c39c876e840301341a48b2906a2007c140889301ce042e1a48b2906a2142c50b85070586118c1028201097d039e00a869f0216039a140c04d020e009c5fc427382321ae416142639416297417b89bc84b7005452141bd837a27fa119c01b004e1ac41e141cb8ae217720dec3b3060a1c8c4ef41b591aa125a08ec0d7052d042e00a86710d3e042c7818b6f15be041461e8aa28223087408e8218821700543388b6914d240dc4e640e79422271415182e91421013600f810b009a174c0da82a90c5a22fc13181190392139417988d505ea106407381110fb61d3474f87848223007c2e9862d03ca07241548119022219fc3228d1907a5044608883070b9611cc0de87cc82231d2c239874681cf007c15481190c5a078c45f811120b605e417a80f10396103c07341bd8b0a15a411940e78ba60724073825b037a08141cd8b1304e619fc68c864484b7174c589844b0392039c12d8585050208141ce893a81cf039c46e42738b0a24ec140425b915e039c2c282330ad2119a0e5c62d055204640f285d3003e16c42e4867f0c8a0f4c456871e836b01342e9801f036a04642d181cb017200543ba876d0fbe1cf442485b90bce31f43dc41cb809a042c2e981b503ba3d7428a806f003e0c5c00a869f09ea096c257866e836b013420c810b039607240f281b50f5e09cc1e9871f200a1962139c30708e628c20edc1db162506d60e581e50556007c08581c9058a0c5c0da825b041e081413986451b9e04cc1944273862e294c72a85f504e506d6085801f039607240f282c5089606d42fa8205073a2c5c2c2853b0a162c4c8048b08836b007c0e581c903ca042c02682c5062e12bc0da42c590861a7c1628645121e0bf432c42c588e62dd2141c0150ab60f32082c1051219096e1688e5a8397007c085851500de013410e82190506096c055404d809a07740e5804d03ba1ae215fc4d700ba07462f38ef50b6e266a0dac66f036a0afc36e404d82160b24161804d03a21452140d0090ad9074603785a11126007c31683170b2e06c427a81d1037a262405c82371c4a39cc7068e7d09a60a020e8c5971dee118a085c1d103aa078c162808b02150b160e8835303aa078c2a182c5011614122a1c5a3057e11121a9c35303a207743d0435386a60b142d186aa86a70e9427a845f003e0c5c0d8801506a61a7c33745058c020d9c2214195814a06520e8c2c303a20b0c2d1844305860b2422d845f09ea14142a1828b0a62104482e4543803e06c43168317002a1a7c3d7866f1cba0e7447780151c8e156c2a14505858616742d683a50c12087406b85048a8716d45844505803e086410e825b052d13961548a6484e721fc4b9827313ad131e05882830edd12ce00a869e884b27d438a86a888471a7c1e6c6711cbd0d4e00a82db8eea1db4151801501720ba43ba42ab8f22049a141c0b1014a0a5a131cf9505e5076e1ee81ab999e2c3a082c4250a2e14645a940e7954621b4432405d86a610ea00fc05d0832007a02ec2db003e16b402e88c91eba0b142ce8542816f15142f2405d81ce077416d801f035616b402e8f93041e09f4082405d803e039c16d80b7041e0cd419e817900ba0c44055405d8506007c16d80e7016e083c19a833d03aa01742e982f503c6)) (q (ReplayFast.packedGroup 6 0x46675e80f79c6e036600a81ea80e7008471a8433002601cc6fe836f1c5e32a41a084fd1c6e1024248816102fe37d46e080e1023e18c433280d7802a1162039c021190601cc1ef8b26818f36943fb4073802638bc6548ebd0b3638dc6fa8dc111d629f2010c3c90866004c64183a5088234ec717803300e60e6471880210cc2181c3fb80671af6030c5d78e2a80e738bc1d28d3b00e637f2007ce35079210cc01980b30bfa17fc7ab85fb06be003c32b4073818200cc009839900ce38c42ff85fb0041004e06b8dfd002634ec1bb80c71af6004c69d80d71bfa0344039838507320e7c718821d06ba38ba039c14901ae37f425780c71af6004c69d802d01763204641839f1c5e393c1cc87e11c72086c71885fd0bfe0d04333860b19da01fc71d83c90459004e1d283a1002601cc2248041003e0862039c01301ae37f403984ad1c6e38d41d08e2f073610642e98e391c620d0453e86690bf6007c0898d9305ca0d8428c80f6802738d41d08e2f0026364c21a807301ae37f42568e3709360e6c71c8e3114fa19b4321800d08a9004e0a480d71bfa01cc2568e37074238bc020839b081e007c6fa8e3102de29f40098669109e40cc7a580d918420f141c6814480e70e8408c8d9300820e6c00f8e310432004c71a8ec10519004e06b8dfd1bea38bc1a08059018e35ec01c807304c632a40db8ebd0b3638dc6e08a7d01c2004a10cc113021e03a4221411981e2035c6fe8e35025e3704762815d018f031c1f18c8119061772063c0c7023206be02382188233035c6fe81af02aa364c0638d3b027638d41cc8e31073e38bc1a08e39025a3704423821d1bea0e540bb802f00ea037471580c307121504603824b0cd616d2063c11901ae37f40d781551b26034401f83a1018e0e942248e351c7204bc6e08ebb15e638ac0f8841f06fa0fec2b48e3a8233035c6fe81af02aa364c6408c83095e12ac2ee8e35023204ec69d803f048a08520d7c0d71bfa034412c8d3b076606bc2578e350276364c20780c88767096469d8053182238bc06b8dfd190605840bd817902ee37d471b8e2d1b8201d40968d93175e032471583c907b2030c1278e3306860fac624846884b3035c6fe803f17ae0e9400f840f1c6a09640898ec51b2604bc6e0439582de211c71b438d88d638ca1becead1d822c4a1bbce350b8e04ec2cd8d928247048c6e040d781ae34ec1be8dc102660dda1bec0d71a7613d46c9813906ef0e9471a436b803e044a1b2c01f02290d761a086110705035e0318185026e364c27a862a81a3034406b821a86a705a40b38e37103e38b21a5cbf517e6177205bc2fd016d0c56346861282a724dc0a94223830a088a136ca0d04da392c13d430f802a03da183c5bb0b6e276a182c20d1d810c0e01f86b50bb9004600c8b40800f007c48c400587e213dc0038fa9002200146c6838a85ef26c40ad42ed802a275a141c28310dd069630e81a501590bae0c082dc85d3153c2fb42e39b72130436f42df80b201dc1f48f8685b7178458142d1803e0b8a164c133026a34e2162ca250a762172161c6930b32138215fc31701410aae0178c0a85533d5c33383ef1d3a3f0208cc247023107d60fa86c0854f2a5c36f42998046005c0f7421d9c620fbc71b409788961a8411b40959f12025404b821c852f3bec430428f88fa416c538428b83de2b045a44283914203f43f64281839e26320a0c14105d509ce181836a821304241ba8446838b07140ea426f926a33c448841df8e5629da025c04b03dd014604481df00de0dd4084805084c71c5c34b42599bca223c2bc424394361f8211ac591177508ae072837a844723fc1db41ed9f2a05620f2ce7909ee38fa0f1c5ff00d5077600f88e083b7007c48f41d99502173202dc04500b5075621385288207167c0818446838b05fc7ef4191850e215a0c6c5dd0b32235a0c4c359115105f658b89fd0dc2268208cc4172165011e0238242820f26842dd8b08820b2cf4428818f14c1032e5618359152102be2698b00811f2c4c580851316110136047830e805714641be401f809a007c0f281db11ae1664015817c809b00ac0ed801f0a5a08d200fc01f015e00ac02682df096502be057801f00560c5c0ed80cb0a62041a065c015009a0b7c58b804d05be00ac00a8259015e007c18b81db019604140a481070a5e04644bf86c712c21b244e2887f13a60ca40c48191064e21741748c1f04de153415383b11e820bb208ccf59009a00ac16f810d802a27f2083c5ad1e36404420a80a0820b032c12c804d05be005408283151021041602682df0056005400f8b6303c5032e02682df002a00ac00f82da815f013416f802b002a09640658259009a0b7c0158015015e282475189ba815f096400f804d05be00ac00a869f1de6013416f8015015e3d643b640af84b2007c02682df0056005434f80ae8197288475189da815f3bcc3ba408b84c628d43a1402b805615f40ed402b83b60a3c0ed80af009a0b7c00f80cb0822106408280f1005607540454105802a1a6c115827315ce274c39d8f5e81970aa41dc804d0582032a057c5d703b616b474881db051e076c05781dd051614c40158249083a10441e340af83b63a242eb804d05be007c08685590aae30a4113802b0196009c07880af0782106400a8b01020a311425e87070d65041600a81eb020a) (ReplayFast.packedGroup 6 0x24e78880b280e301c403a8e2d04ae059c02a8e35004238cc03b80911a76024c02cc0590459024e0108e3300ee015471a80751c5a059c12b80911a76024c05e80c51af638ac71c81230cbe199c752822c824700847198343001e364c21a803b06c20d7c26983c9008e3882049c0211c6601dc0b38257012234ec1a1800f1b2610d401d80131f0e306c331863b06be0f241e58d7b007e2f5c0a480c71d7638aa048c05301823c4407b40759c6e03440c083f905b901ce06e8df480ab38dc1cf80211c660e6471883e900b201dc0078d930026034471783f9074a34ec71c80c117be3f642da85fd06a6191c12580ad02fe37d46e0814b00a900860398dfd00420e6410e4073801e364c0398e2f007600840688c81190601d46bd83f507b212bc1cc841f1c620e9471c81cb1c763a9469d80131b1901d6007802100e6364c6fa814f074a34ec717803b002606dc1e4828a80e70e7c010c073004201d41cb8e2e80eb02440a48021069a0ff46fa80751c6e05bc0078d9301ba05b46bd8e350026272c30f82e7028a11941ec83be812305b46bd8073007e0344048402182da35ec039803f01a20084048c3d90121008603a8e371c6a38c4039800f1b2637d406e801302920084038407380ea38dc6fa816d1af638d41d480d11902320c69d828d018638ac1fa83d9035e38c40398149012615d46c54073801e364c0098c11002a38bc21a807314f901d603a816d07b235ea03ac075003624ca03acadb1c5e0ffc0078d931bea03740b68d7b1c6a004c06880910292272c30f82e700ea37f41e1836d08ca05140b5812280eb003c6c98e351bea037400989cb0c4601d40bf824482db37d40b68dfd05b238dc0078d9302a238d4122817f00ea188c12f40758c7e01d20b6ce35001e364c00982e31a7602ec3fb8df5029e03fc0b6826f1c5d0b8e71a800f1b26004c1d08e2f1c7210d47608449001a1e7a16cc3a905b2003c6c98e35002602f40b48151093a06641d0863f1c5e3e0c53e822c85b334ec05d828c835f0f641cd8d3b018606bc715428d9c66003c6c98d3b005e004c14680670bfa199c5098e2f14fa414c718428d9902320c728416d801e364c0a780dd0bfa0b9c0b681448517003c6c98df5029e34ec06e80130fee17f4173816d028a1194399416d81a205bc0b68e371c5a0ffc238421d801e364c00983a51a7600bc06087fb1c620e9469d80c1001e364c0178df50296004c1cf80671c5e17f47d686671eae01d44458b7b1b8205fc10e425f801e364c0a580dd002638d414589cb00e234ea03ac0d107ea01d41eb8e2a80eb003c6c980dd02c618dc0a2846501a21a7412f8e3b00ea3b6c718407582c601d402c83f101dd097e009825f04d638ac0638e2c8517003c6c980c101fe38bc24984650aa909160b1800f1b2603746e082451a7603043eb80ff0c6e38bc0a2826f88ca124a122c00f1b82364c06e8013074238bc4e5861f1eae2752116c39b1c61031e06283808127003c6c980dd07de004c1a38465092638bc010ca7d105e272a007c0931c62031c717800f073634ec019822c801f0344010800f081e0f1c6bd86030c8209146e0849b0026166c6fe878d1be909166fa826f1c6a0084007849b0026222c318866508ae10cc1b540f7806602ca049c26f1c6a003c24d8013012610cc07b8dc108ae19e47ab824481ef024c063826f088603a42198e2f068238d4009859b1bfa13f407b40c78042004c1c98e31182235ec5098e330742031c69d426f801e116c049c36b004300846bd8c81190612ac0108d7b008a03440498c81190609042ee411f874234ea010c02100f2056a010c0211c5e05240078df5023e004c0b584ad1c6e222c3148f4b1666119423584931c6501c61d08e2e8043003c0688021017e02f47158dfd0342102c1eb4021801e01c471a826f1b820e940a4849b002634ec2578dfd004217b2137c0711c6a003c0a4849b002603947d28e3704de34ec2578dfd02d20664010c0210c7d09be22d811880e3112c0388dc104de34ec2e1811884df37d4007849b00261fdc30186410f1a166c6fe4071801e00e40a4826f0cda183c038807f1c620f241e590531c6509be00982599da209164458df480e30d0401c849b0026320453e8387070629e471b84e907e238cc2568e3b1bfa17b431e860b00fe0f2455e400f9902320c0388e51001d06de3fb80bb1745003e03883f501a2107c0078c81190606dc1d28e4e84330b6413740719c6608640388e34843308647178013074a0e6469d8e3107d2234a02ac0331c62015400980c102ca2cc47ec8bdf0bfa16d41738647103e38b417c8cff1be901c6225800f00e108b669d801300d50866007839f036f01c471a411f8b36370208cc0e500820d92010cfad1fb1003e01081191c66047c654800f00261eac3d1411f823210fc23c811e8233003c36f81191c6a0e9469d801308660084717800f01a20fd471c83991c620d041b88e21083e0b8c21f8c83004e007c3c4828a823f004c2478cb51c6d046600783f50042112c654834f088503de7d28e368043284c00780d1072638c471983451c720e842208e350866004c0068021083e0fec71d8ced00e7135422c40219c8a38e4760850b0b6a0034584400f804201cc71883931c5e110c65485950ba20e6c69d800f1daa03da007c5950ba2370408c800f1bf9)))) (q (q (q (ReplayFast.packedGroup 6 0x2204fc339129d026e23e83e707de0fac04d822f07323ba413282271dc2009c20084111fca055c286409b8732049c0728df71b5204a43bd8e1081070dec089400987d6002472c80831b5e026c03f8e1881370fac3bd8dfa810708bc04d8d85019a33ec041804512bd026e1178231185638a203fc1770d21002603f8cab045e00245e58231185631da03fc3ef07d6054423e832507ce0d3403f85a31f9d01fe82984f909fe020c2d280ed08222404092407980c611f41f383ef07d6031c03c822f064a027c1f983ef0012360c016809b00d217fc30580a507ce0f041e4840f00fe05247618e17029a37e2063ca9b0732031a03cc22f00f2055e2ca8fcf013f009c01282270162049203cc22f1dc201e44be8fce80f30d341a8851080c70fbc1f98063033237c2031c3eb08fa018c0ab8de880c7020c1f7822f00f237846078dd100c6372c2b9820d1ca23e641cf85dd09c614e2031c22f00c501e6192809b013e08bc274850300f200bc1cc8dc500d217f47a68265183a07ca03cc22f073236246138d79063637341188c2b1b7d00d628082c10929002e00581af006a0fcc1f78e8f07d63a5c1a680791cd900d619083ef07e608bc23e88130732385c06384f51b5a00d40048d82835f002c1f98df107de0fcc0ccc3991bcd055e1cc8a0080c730ac0048dbd046235da005c00b00c608bc0ab4035826e00d203cc32107ce01e20abcc2b145105461178e851cae05446c082311856389a0a8c22f0011002e190822f001502f62b380a789d2003428f40798d060b42032c01f123900d60a8867b0c0619040b480bd033200d4032832100f2061407881570f89029605280a70cea089a0a1c143074a33420a1cf51050e050a039c9170ce601ca0d1c531156d016638f8b00809b0de4299805905e23f7c02640f3802a03ca0cfc45b04c503ce07986f6830f03e4553416f82b63f7c0bd81d481e719dc00f80f2822b03c405140f38d5a2862074c01f11e500fe01f907d06260c4437d403f81e6061c14980e9042a0e9401f40e981d20404102839b081a024444d907c8203005458440e99ea2390c0c340cf8bae0afa04bc8291456063c5484029844200a2039c2b7122d01be2b082c902dd01061108086807f082c01f81f11dc100fe31380410412082c00f803f03fa0e84037833d0346104a037c33d08923344037819f082501be1878072807f081431382090416007c02081fb007e3b82021cbe317ca177201fc097019e010c3508cd100de092401f8237035e1a8421780e90676067c0db40e9a05a14a2037c0430d42052404b84e919a20cd419e8291001a11c41f3806f071e08dc7298e231cc203a419f838b0cd2182c16682411af903a6014836d0449033e6688335067a010c0678471061e366c1fd8da30ad2247c79d82ec812f33446d0809700860c3a04bccd10d420404021c44900861ada020c20904160cf4020801f012e03a408a8429038600a20e0c3b713f9025e1058041040a386c5be819f0d42334404b81b799a214a40d7c0150449065e1ee8b1682ff0054457416f9a5e04f46dd416d809e3e12047c08f005700ac1008afa82d71464584414f9a0613620a5c0f920c9051617e8fd5065209dc08f4107a0c2041a091c5a31db9047e14d90370d7e325c16a83f302d2380208ec28703c22a1a081c5e308fa1bb429240ff926e408a075cc970ea503762de8b8881a3139c26f84c10eb1031e06383eb07e63a2a063ce8707da3a4a04cc751192e1d82049c33305a102462da892880ef0704481407594ea2d3c0c7886480e708dc6cf407189ea0b2c0754059a1260de40814055804e006c0f7403b9a9a0474707402188c608dc68540138b660c1a007c03b00e2003c6c980551a7600bc00981e3001e364c02c8e35086a004c02a8d3b004238cc1a1802f1c720dc471080d10bf63ca41af83c9079635ec835814900e6272a02cc399007501561cd803b807637f40948dc1004238cc7188a7900260964336403b80aa05a40108e33001e364c00980591c5e00ec03a8077074a0e6469d8e310182019c7d682de80ef38d40108e3300ee0164717805507d605a403a80911a76003c6c984350686004c1cd84fd1c6101d604c80751a76003c6c980591c5e00ec0108e3300aa0fac00980670bfa180c333864316f638c41cc8e35093a33e203ac0211c660164717834300aa003c6c9801307360e9471889e71c6901666fa8055004238cc0078d9308d6155408f4055804238cc02c83e91c620154038c3931c5d015602a80211c66016471a800f1b2601c469d802f016617fc2fd843506860d7c1d585551be901c60108e3300b20fa4116405980e238ec03a8e2d02ce015471a80211c6601dc0078d9300b234ec01780c10166024c2ff8603049e182c3208e2b028a35ec6fa823d029603fc3928e2e80b301d471680551c6a0084719800f1b26048c02c80c7049e38ac1078e211bea03740a583a11c7238bc26983430ad60d8433086248247320464180bd018a35ec1818e2a818f01c471d80751c5a015471a800f1b26031c0a58df4818f059c0108e3300ee3dac30586470c7605146bd8f870cc6004c0638e2b074238e40918e2e828b059c0078d93002605444a880c7032e08bc71583210015024e029809280e301d4716825702ce015471a80211c6601dc0078d9300e234ec029802f0182) (ReplayFast.packedGroup 6 0xdc0c48894817f0fbc07640bb8056030c04b80c9052a2f82021c0430ab600140158ba5196231e466d8d111a2e030c018824f02ea0fcc076409d848600da04bc02b018602ec5dc40938056085a021c3f9000a00ac021803d19ca2e946588c790186024c06a84ad083e0f2403485ff0c1617ec01b8bcf0fb234041a1835f012e0e641968cf2812f176c2d68d0b086a016c1a54093805632c45d280050186010c01e8c5d00d2181432a821700fb00ac6588cdb0b1e122411782f31d6901c609e80c30b52169c2d5824f02ce0c8c5e2819d145e02fc0a4849b089a01c4082809709a23d3a038cccd17822f142448149045e3faa01ec093172e00f45c14043872600140158ba5196231e466d8cf3018600c401c8285095a1ce403483c907c217fc5e7860b006d00e65d28031005632c412785a90b56176c62e816700720fa468083db06920f545e781cd013a0d2a01ccba5005632c406180ec800b010c00282030b0e162c1c9850d0b4e0054584855b006b321c75040058086001401a8038809f13c45844039809e05ea01ac039008600ac2d485a70b560e645d08cab19c2030c5f486050caa01c45f88203006a3234117824d00f901c62d385ab0b5a0c3c0388c15025a0ab201cc04302da034c5cb803916ee04bc09c8b7902522dfa01cc02b171616a42d385ab0b5a080c280803502262e1c072822f029209345bc813316fe05545b980390332193a069c16d005616a42d5813501b6080c280803501ca08bc6028c01049a034a06dc16d027a04ec09a8bd502522f62069c0d30ca23eb47ba8be9026a3032069c0c30b4e01f60cc8278800b010c0e4802b0b56176c2d68005073235145d28cb11a1600cc03e834b061217f47ab850101ca306461c813501d618d203ec0050732342c5d2813b1a8a10d40e485a90b4e16ac3cc8f7f0f5d001602185db174a3394019807d0696001460c8203005632c40618cf31922095468b85a700fe005462e81370f5d01f60158cb1018616a42d585ad006a044c1178149061217fc305807d047e2f3a002ccf3009e00141018c90800b04b40158cb1018621ec2fe82a91a223d5c06d8005177e345c50a8cda809f162c2c388b4809716a42d5834907aa0dfa021c04b171e32e40b18cc7072632ec02184e909da2b24664404399720e4c65d802b1932030c2d485ab0bb616b4069804f069232f415590330085034e0158c99018632e41ea80d31e3a32f20b1c02b0435012e0b1802b0b5216ac2ed85ad19322e3c66482510066086c66381bf0ad22fa456785fd045e199c0258ea5008632ec1cc8cc1086a04ec3ce41638056086c13481bf02c606ec0ff84e9005632645c78cbb197a00cc3cd41638056101410d40d399720f845de4093806600c46374083863e2c02015c5a70b5616b404980d3040e0834109816d010600ac089830f17b62f745ec8b7700620304098813d00d206345f885fd1eee3d345f3825312b20e645f6402b81a6084c103816301262dfc0b680830b4e16ac0ac817916f204cc5d08463170e16a42c585870b4e0e6420c802b1731058e04980d3042605b404182070b52162c2c385a70b56058c61f815902f22fec09a8c5708c60e6420c8c5100571434278802b1611058e04981590126034c0b6813d0262030410685a70b5605e460a8bff08c62ecc24d86030c8203040a485a717ee058c0cd819986420b420bcc5ab0b5a08aa041c5ab0bb616b462e8ba5033204dc60c80830695034e04985a701a60ab45c78c470b56176c2d68179026e010c041c0e5010505b62d382ac81a7331c2c585870412003c1cd8cbb09e21434054409381a6024c0b683d7035e0e3c1fd87f4835f034c049816d198e0f5c05a86fb02f716a42d3808e82db16340bd8cc308ea05b40d081ae8127169c04940218b4e16ac01041af8b4e03620bcc179181106660988213174905b62d385ab0bb616b4089816c831b169c2d585ad061e2f520bccb8f0262311a0b6c30f0085055e17d8a1c81bf16dc25a8fd7206e3cec17e889706523f5406f85530aa204ac05240f39f6603ca05fc0bf046209e20a8c41703dd047e00a8ab080ab01540b640e783be2a22068cb13115e249c580407380e614b40e3841908220d5c2478f35002e10bc23c40998152054444840738a5a16a40c6852d00e602641068ef70b260da2063c17904b902661828c9c80e7047c1d2811f0732047c2968e6301ce0b84225801f0aee0fec2ae85c1083216a4265856702ae139c26f81c90b3e104422f8c411f1611d444d80d1013201cc0de80c7051e03e465a4073803e10640cc8073003e0af43a98a71094906661d684388133007c04c8a2f18aa2a9a0abc39f023f14b42ae80771939031e6bf8d4b0cba39fa054c0a91615031681b86bf07e60bf414d83270652325c16a80c502d2031a054c0a9147a266c17e801f12360c9c19480c5023d02a600f87a90202266c0ab891b19a2112c170803f160e066457884a7093e1c04582855b0d8602a4555843d038a375a0ccc101003e33443d4845d1556246c07c82b902af007c48d829b133500fe170803e82a30a8c0f241459cfe127470740f381e6051208fc0f3023d049e079836281df03cc077412581e607da076c0f30a81031e0798e00814b03cc67a409b81e6191a03cc0f31e2d018e7da89f6801703d43d740098016018c03c831b0136)) (q (ReplayFast.packedGroup 6 0x3352010c5ab0b4e16b414a8219002a0702006c5a70965002600285a70b56196c002802d001a002401b802b1a1232ac66a8cef0186093c0ba83ef024900360048005081a107401b802b0bb615dc2f88121005e30546848c5719de04c47f482a90bf9002601b800500560e4c004800d004230346718c9f19c205cc061806d01c230b2010c02b0bb615dc135858d081a104420c841d02421bec0b084751d7e00846568cab18863094653849d0bdd0086208858d08ea3afc019802b0bb615dc0168c151a12315c67d813107d6049c09f8c8c801b0014006802d19a900360028393001a00b4670400d800a00dc004800d02ea104420c8053005616a42d385ab006600846858c19196204d404180e70186093c1ac806715662a9c2fe8481013500860028411083200ac2d485a70b560084655808301ce0d6408f4021806e00cc002800d02ea163420884190ace16a42d585ad0186093c5f4894d01da181411783eb0c9a02f402a832518e611ec26982da801b00b46844009800a00ac2ed85770726106420e80370ace17c40048cad19c6335c061824f17d2181432a827f0d0e0c845908c58801300142b38037083a106401585db0aee00341c9840d0012333464d8c4b01862fa40bb8ec30c0a06cc0d286550642092c13f4009800a159c01b841d083200ac2ed8577001a046c0ba8021006600e465580c3049e2b3c00480ec8073001401585db0aee00e403f8c5c807300dc002802b0bb615dc2088419007201fc6214039806605d42b380c3049e2fa407686050c9a02f42d485a70b560ba4169848101961482010c39300fe313a006c393005603040068c9f19c204f42f88fe7199a2074302400d805600346558be90be2181440e8cd4801b00ac2d585ad093a04f407b846d154e245c301814901fa1904010800d17c20c8c2f88be6806f00142d385ab005e196c5d0402f800a00b62d385ab083208da010c169098500362d585ad0225001601585a9000a0084038802d005e2e2c0498217001a2a2c5d3856915fd0036002802b004200b40178b8b0126085c2d485a7001a2d642b4807d174d00be0388021005a001401e802b005e32ac6328c9f09a601ac302864d042e189c2d485ab09d200da017c0050056085c0178005005a00f4061802100d2181432680710b5216ac31384e91516029c2b48c7b19ce134c01bc71f0a3900c6289816a805f0014016803d0186008403486050c9a01c463b8ce109a6010c31384e91516146c2b48d0c805b01c40168a1319f601c40168ba1005632ac0028c7700620c242fe8667072633bc0218021068a1e6c67684e900fa3432016c393005600e4024802d030600bc01b80c10176310a017c005072601c42d485ab005a0a940248039018600bc0188403192a16ac2d688e2805f030c1c985ab0b5a31c4201802f11c62f6a01bc005008609840158ca318ca00c40408c0a805b012401c800500420e4c0218261005616a42d385ab0792103c20483e1012e00b46518c650062302c4b88513010500b604b803718e22ed40168402806f00c418485ff0c1600dc5e1879b09d213b42af8bd0809300e4002802b00920f241ea83e118e6329c04e8bc6809300e400280210726010c1308071005616a42d5804b019a354c1ed8049029233ac6398ca706fe00c4184833f0bfa180c333864119da34141fd841f015a126c16781610bbe314a025c5a90b560a9401c80050b5a012c08b80151426176c01582490b4e16ac2d68c73194e2f1c5f782310505012e04b802b0292012c6398ca7178e2ecc50d82cc809709d40254039800a010c1308039173a0f6c1ea804b04ea02fa01cc0b300562e2c0388393007203240668d530e4a107c0568149045e126c1678b7f09620b1c0c08b92819300145c1802b1716169c2d585db04922dcc118867e817f2e0c0158b8b16e608c42ed82490b5216ac15285a70b5a045c00a828316ed02ce1c98b99068a00e40028b8300562e2c021802107920f845b980370c1a3e0c6768b2d174e13a4134855e81272e0c2698b9680e3010c0388269035901f61348bcc80e30e64021858b0b0e141c3134043800a024a010c021174a00141cf803d005632c418485fd0cce169c2d580430952118a021c39919e60e7c67283411a220fbc1c140218b4e163401083f507f2102c23d801503d63442010cba5000a010c010802b196231e41d38cf3018600c403485fd0cce2cb45098d008043010c5d28021000a00ac1c98cb118f200f406180690bfa17fc7ab8f4d0c163654648826718f200ac658807101aa033462e8bcf059a053461c4071975211c460c806f111630e2021c00509d200ac74a40398b4e16341fa83f908122e7423d80150a4500865d28021008613a4015858b0b0e00e41cc839f0a1a33cc3fa8ce5196209a41a080c3176617f430286670caa0e2c1f78d11050a01f462e4039800a31e2010c00518f22e940108cf30062010c01084e90056162c2c380b31962336c28687f50186093c01c826900d201c406a85fd1a22199c11d8b2d1a0102ce01083a680e305d405f406b805616b403480b300d6025c621813b00b62f82010c005174a342c1c98d45004231e4018802b1962030c03486050caa180c32085ff0c16103c63c8031005632c466d85db052a0d2c06980c9067201c462e40d398f200ac65885a90b56176c1248bcf0462) (ReplayFast.packedGroup 6 0x175419788da801f0a1c007801f0bae0ce44558f07004607e4816400f803a0a1c4f4827b045e0c8430c827d0c2a185c02b824d0372003c18a833916be3edc03c868f09e5003e2ea8321065e02842fc83c312d232cc324800e803b00741078211067a0cd4148819107f6048200ec27d003a02842ea87330baa175c010808d208a14040ae401d865e08fc0ad400f87ce01e2000c2c30352003c1438fd1000224ac22d80510302098c4f0802703ad00060d48419050e000434a80431fa2056c042801d030200c42458b39015900c60d482871fa2056c042801d0062102c30d4031830210dc24c401d8352007c20c828700021a54021800f10463f441708d2b0896106c205861b042e099c055902d01e217d45808a8920b227cc1db8910800300041d28d2a8003208c1058211083206a41438fd103da0b840078407030206440d483a1003e0004055839b079e0074819884f0dbe0db400680150f5e2c04584867116da00c44f18df302663a6a018c031153a0ec45b5401d83520072000c1a9073a142c2df8001003b00543d78b01161219c400e80311625007600e89e3025637ca000c001109d01ae0c580f502a501a679d899e8087010c0ad405f80d229042088a3f00d22904511805f110e007c479806b0152096c522870b03460032035c25b0c6613aa02fc96700be28ec00f906f11e501a60348a23081e28e40348a23004228bc00f88f313521de2034c25b00d228e402f8a3b07a202a40f48a4480d32914074805f147628fc25b853f05ae00344b387790b721c04034405f84b6007c4798a4500be205c03589310b7a259c14d8f5513be021c5c484ba80d7096c0398a41147e291429f84b9015101a60818a2e80bf007c47989671e7e1de202dc531164e16442e6405987a202a2000c0010e41015600082a680a70004119404f80023a42026c0011d6501260009088808b00042ba40438002091a01ec0010b4900863ad8020806b0c5c0de80988043103c01a8021001a00540be8af6807300043b840358002017c2078015209214bc01081eb0f5e00e422580350af100e601c803d1df620fa01ecb4f10e22d1a01ad04906de14dc2218123003e0042010c021090a109c01e8f2307520054580817f003e162401a403d8baa1b62010c021197e116c01e4021800216fc00f8cbf08b60dbc64785d504e60044022804313a214dc39080210d4a406416881108087007c0248cbf0822041c22585c900862c22024c36f197e116c00f8c8f04e6151c299804d03ce10245d88147016213743bb40458002007c64785d5008a13240ea89d11e1d010e0688920807b109c0b783d908f100e614b8b4a806b247460f893c805f248407a883e803b369c6cc8dab1b2200746d8402187ca0e94828400f83521b42006c01f122a00d400681d90041003600f8915006a0034668845f15c61e8c5528281114a0b840a1400d946e007c48a802f0f46003c0c9849b00720a040e78c971f6a26140068fbf1359003600683f712a900be3d1800f03262bb47af87a3001e064c01c80351f7e00ba007c0350086003c01e81d9134d00f6007804315da00d401e80490097045479d4049806a2c6458d80731f662c7a01ecaed001e010c01a803d163201cc58f89c9163900f606e8034801f010c01a800f00e62b8a007c035007a0f44576800f15722ad47d98984807b2bb401e89a4801f003c4ca404380861e8c01c81cf009241bc15e80f91309012601c81cf006a117477685950bd21c0a021c039039e325c4d24039914a00040068aed056a0c8402185371d66017c13682350b3217ac067831700720ea476d85f3196e3e84105854a808700d419080431b6e1ccc0674043932a2ba40798aec807b0a6c17e803d145a1e5444b82d5064e0ca435f824d0902127407180a4807b2a9c38087b280730034501826d123900de084819e806b00545754033839e053a017c9a700e626b2016c0df018900ae00086ce8017002c79d4021932a2a94007c7010f45003600f8915132a20d479f87a28013007c47b4005803e24fa000c00500020e6c3fa802b0bb615dc00485a70b5606ac15880350416332464c8569198d0026000802b0bb615dc00080050b52162c2c385a70012342c660820b0a12023a004c005001a0844004400d800200141ce87f50b52169c0478cc6801300141ce83a3000200340048d16801b0004002839d0fea05ea004c00519e6339463c820b003a3242000c0050012084400283a500020a5468580150012001400680210416003a010c00d001200142c585871c9216a42d3802d011d00361cd80048003005400480050002082c006839b001f3234685858b0b0e169c677850d009d00361d280048003169c2d585ad001a0004089815b046e068434840018bb600ac00682490b4e16ac000867e801b169c00a87af0b520084007802f001a02bc5ed400d8896169c2d585ad0226016c00684b1046d00be002844b0b56176c2d6834b00b6046462e8133183100861d08004801f001422585ab0b5a2fac02d8119189e04cc606400180562f6c5f0823100010036004800500560bdc04f4009800a162c2c385a7074a0e6c6638cc119760024007850d09e22b2c5844009800a331c1d08cb9074a33042d485a70b56081463484d300b10016002841900120fe4015858f0b4e16ac0da830d028e0ce400680210cb6))) (q (q (ReplayFast.packedGroup 6 0xa7c06f83af08dd002e0208055002a009c04e802d0026002c030800c804f004c005801f00a10036006817f002a001c01385890081003603580cd000e009c7a18367005e0032035c0130016043402a809d05f60ab477980548087010c02a4051813a0434065805100a901860de807480ab004c02f4043803e004c02180bb00c201f2021c2ad03163efc035891e803b004c02f807901ce0ca2009c0010086004c069809d000e038c29f85e308fa037c00e402f8042001a009c0550026001c8318685002a00bc00f806381ea032a02ac09d000e00bc02a801f00c60a4c03680d901c600540388917017e02f40e7886c80e3179c17a84a3067101b6031801f00aa005401780c90196073c036886d00e101b604e8f590219018e003801f00aa005401780cb039e03ea017c0eb02fd004e017801300ab03ac29680770ac900be080809d008610ac00a40138002010c0808013000e037c23e811907523e8404e4013813a038408080130bc50036013800c800f0104003811f00c601e407e8080800f00bc000800700aa02647ac80ae80ab0154003c007021900ae6a0802a80c700040174051844621f2017c02f01a60104028809b00fe0ab2028c04300be2724068402f803e032c028802f053a1c2404e402f805e0214086402f805e047c833807880a3007c0598a2f00a200be02f801f005e0214031808d0162055c04c4063808200bc0428063082201b41ac82c3002901b60508157012d018e017806d010a020c20c806281070d540e48639002a073c0bf406d82fe126c003835501da07240e78639002900be017806d08320d540bf801f0112032c04180788113007c48b80bd015641e48008015039218e2036c02f003e02b403680f7016100be005810d003e032c1db801f0196055c01740858bae3d24014408381fa0392040c2371d8d01563e082ac800f001c043400d820e24cc006400b8092007c06580070102010c00580551e7a0ab2040c061017501fe380809880c301fc03880f3010100be017809880ab160414d89ab0135002e05d800b05d901460a582ac8053034400a802920de0102015c4b1090e045a014c17f000f175c0278083002a00a402184b7009a149c79380068053175c0158029021200342ca85a300a900a6030802902b601440d3808e80a30bcc10f85a3059e0414006402980c202240428029020a040c02840298062003407f8028811f018408282ea80c300e40248061013a0f7404982f5011e23d4084408f80c2087c021809d0752414c8148fa10202023c2ca859f0a0d024e0218061013a0bcc2d18107011e0ea47d0810080c301240698039013a020c00a80430a7e024c03080be8127010c16b80c8811f087c083800d20a640a41ff87eb0369020e2eb869280eb01c40a0809280030ed400f800101a23cec0654041803e032a017c08301fa01fa000c01f005e00041da830e805f03c40d48158800f030c29f80a0800303c453180010d16007c01782ac800b0014003839f0c5d001e1c98375000a0c6401083550192001c0838a5b0085001e1aa88c6800b00140038373011d001e07480050202001c00f808301d6029c1aa8373172a0052003c01f01d20014041810106aa029400382af002a0e7c1ba84b500824274053404184c6007c020400781d20014052801f000e020c080835500ea046c00a809b172a3c640538049013d046e03f835506f20b0c0508ce9014d03ee1fb80ec81d300140808ae70085012e0e98e94808308840744009803e00b43a94005808200141cf8009000e0d54054804b003e248c5ca805b1161012e2e685910096007c48b8b950f12229a025ccd100be0bf442d80fb00390106002839f19a2002400380730f4e017c5778a2d160500160038009000a0e84010839f19a2065439c831d1ec20aec020805f05fa2c52020c1f50f590026002899f00e6266405483550b9a16443c481dd172a21d2002c123000a0dcc4cc4005800e0e7c1ba837306ce048c668800500be00240628b52801333447d98b3f0012210c3e68f3f10a601042b7400992f60ca2002c009003e00147d98938800f0dcc08d804b0242001c091c5130151048620c81da80971064025808e82370dcc20c80a91332144c4cf40df81be027208cc0270045045e2328498822b1194218400d88ea0032084c4770019041e23c800c820b122c0064103891a003207fc42d00190006000815e818f0cc4063405386a2014a07bc06b055903d60e780ed856e0a7414d809281d7010c16182c50029036623e894701b103a604e80cb02ae0432073c18b055903960c780fe802b0054580402f802a00ba071c015032d01d600a807481c3005433840df802a41fa06ec0150de5036e00a845481a7005458940d1802a2682066c01515ed032e00a89208193005454440c3802a2a8205fc015152102f600a884c8177005443040b3802a23e2058c015122102be00a8990815b005445040ab802a230a053c01511b9029600a8a7481430054551409f802a288204ec015162d026e00a89da8133005456f4097802a27ba049c01512c1023600a89f2810700544a54081802a208203fc01510c901f600a87f880f3005441f4071802a2042036c0151065002e00a800a80a3087c0564043802a2c3a018d05b0019009e213800c804711ec006401d9fbe0032007c01d050e27a413d800f042a) (ReplayFast.packedGroup 6 0x455340058026003c00580050f6200b400e4005800a003c0058015003a003420c89a915f10056000800f00c200345594013801e002400e800d1605003e007801180122662007c0050016003c0008761012e1064553400f801e1044002400f92f20d64005814b0ec5003600890368017002c491801d0ea6245c0c9803280171064002400980e6001600287b1001200143ee801d003e1d4c3b582fd0faa3b940624009803e00143a9801d01e61d8a002c01f0002001400480f915660004004800501f22abc0008009000a03e4030800313920004556400991c2248c00482fd003900260048923123e40240234009800a245c0098001001a241a002c01f000a24740048923110a333c48f40099246010400e400780022aa2002c0690e0a3cec4ce82b90b0226aa001c983000301c400180050012106403e859700a2121c258800111aa0a240444003800a1064010800b00a2000c22183a10002001c8248037009614e2003c009000a0084028800308860e842b1800f0dea000400f810f020e00ac1854005800e018c0358005000201242cb85d70d02011474a400580c601ac2cb80210002065403a40038b2a018c035400180120004001807108fa02140e8801d1de61ec2001c06300be000c2e18085000e07d2001c00100be0204031806b000616540028442800f018c1d080068027315400e4003828a39f2000c0010116000c028806b001e165427a8f43000a0e8400940038002022c02880028013018c001c009000d000602f8063086601ac2ca8171088613d40008005074200ec73e8ddb1a9a383c06d80c102ca19e401c8f570005001e0038442802701bc0404011802215244ce4011802215240324011803a0bf4193855120e2015c44b829b1e760bf419481650d8629cc077400d889e00a2004c001088a001e2ca806a80030e4c1d08009000e081c006806b17a6165c00080c705e5001e008841900ba02441fb800704510046010806b0b2e0354046801f0026020c00880950c95004e004800d0ab6068403a845304060002006c0430126010c257800d002600d400a8653009d0056006808d00270054026400d801a1044021844b030a004a00ac00900f202440338599011e3ce4451834d082241ea006c00900f20244033800d0b3a023c79c80531145003600a8025002e007c021806300f2112c0c28035061a1374018800d004e128200ac04300c601e422581850032167c262808707820c340068023002a01fc1948060802b007c2508f0d002a11fc07c8922801b007c006891713ee022c3e0802e803300fc021806300ce0062009c4a7003e004c00640198036006400f8079010e0f04159803d061a0454084403f8086007c03182ee805f0ca402c402788fe0054017828e8027245c00980590e020152009c917004e00fc00988c0807f3efc38087c2804f26e47df8878801b01b40318aa68013007401380a9001a007c00489231346018c3d88701156500260048073007e016c57a8fb3132d016e004800d00c601cc02d89831f662aba02dc00900e601ec02d87ac80f701ec7d989a90ec501ee00f80090b6e01cc48f80b703b90026004801d0136007c01f809900f6245c0148f3a8137007c4708099007e265c04bc9a91305002604b87630f4e002400e409980c6003204bc03f003a1ec457c807b8326003422584a680b728b44cf403f80da003201ac07b007d001e02d80068003000401a407380e6001a04ac0011719024e000839081230004473408f8002033a046c0010575022e000808a811300040854085800206f2041c0010a1d020600080b880ff0004212407d9712001a03dc0010b8901e60008fa680ef0f44003407580022992038c633000d01b6230800680d73bb400340678b7a001a031c45f000d01860008a2e80bf000418b405d800206c202cc0010ef90156000896a80a31174003404780b2001a021c62f000d010617e88e0807f00045db403980ce344c06b40339ebe238200ec00100bd003e05180068003001c17080070082334422580010afe00e401980a90f62003c0f487a6801f001c0208001001e1cd407e85cf0b26007c00e8113023a332c3a2809500f61e2a000c01d0f260074007882b000e00740008aa719a2112c823403980861eb4003803f133e00e479f80408073001c01f800f107900be7928ab2801f001c6688ef7007206a41d28f510086007c11a80470e5a003c40283e302ba00bc0a88110808f001c6688ef7046a165c1cc8f51016a0fec02a82f3008e057401781ff00a1015600380b519a20e947a88039018e1dba023c007081233441d28f51086e0cd435a804700b900e6669803905223dc201cc007003a007c19b800f076a00e44028f51008633440ac837b005e0a643108111099e0e74028c0910151010e01f80068083001c00f8753076a245c668844b208e1fcc170814311c2248c0438f5911d9003e007804c80673fdc003402f803e007437f4029830e245a013cf51000d0076003845f19a100563d8847f0f49004e43c80f311890036760800680170764003c00700160cac00f801300be05fc00680cb000e002c15780f700f1003604e80cb01a603cc068400b803e002c0068029002a018c0bf400d80aa027400e82ff0602002c00a800d005e0374064817f00f2010c00f80cb039e0a840198239056e0d6c20c82710b06)) (q (ReplayFast.packedGroup 2 0x1dc021844b001a15fc0094001800a01dc0008af8800f001c00f801d001626a40074001803e002c3d889a90001001e00f8009000a01dc0058011167e001c4d487cc80230014009801d002a28b40084015801201dc57740138012007400f800b0f4e003e3d8802d0ec50016054801f000900060008ab2801b) (ReplayFast.packedGroup 0 0x7003e0074000800b000a13a40628002800f001c00f800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26944 : (runProg 6 (evenMask 217) (s26944,get4 s26944 0) p26944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4956 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z997 84),Z5561,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),Z6182,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7420,Z3353,Z3353⟩⟩,⟨⟨Z270,(R (R Z5221 u91 91) u127 127),Z270,Z270⟩,⟨(R u84 Z1209 84),Z5715,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2409,(R Z6410 u28 28),Z2409,Z2409⟩,⟨Z3754,Z7795,Z3754,Z3754⟩⟩,⟨⟨Z472,Z5367,Z472,Z472⟩,⟨Z1563,(R (R Z5805 u43 43) u107 107),Z1563,Z1563⟩,⟨Z2657,(R Z6666 u116 116),Z2657,Z2657⟩,Z4642⟩,⟨⟨(R u71 Z751 71),(R (R Z5463 u91 91) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5972,Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z7018,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1054 85),(R Z5586 u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z2083,(R Z6240 u77 77),Z2083,Z2083⟩,⟨Z3413,(R Z7491 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z317 7),Z5275,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),Z5750,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6504,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4038 u76 76)⟩,⟨⟨(R Z519 u43 43),(R (R Z5388 u43 43) u107 107),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,(R Z5822 u127 127),Z1606,Z1606⟩,⟨(R (R Z2692 u20 20) u36 36),Z6745,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4706 u127 127)⟩,⟨⟨Z788,(R (R (R Z5479 u43 43) u91 91) u107 107),Z788,Z788⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6014,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u121 Z2962 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4867 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5028 u43 43) u107 107) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1112 85),(R (R Z5622 u43 43) u107 107),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2177,Z6300,Z2177,Z2177⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z339 7),Z5295,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1328,Z5771,Z1328,Z1328⟩,⟨(R u121 Z2541 121),(R Z6554 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4346 u91 91)⟩,⟨⟨Z609,Z5409,Z609,Z609⟩,⟨(R u1 Z1663 1),Z5844,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2828,Z6835,Z2828,Z2828⟩,(R Z4768 u76 76)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5495 u91 91) u117 117),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6070,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5641,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u100 Z2285 100),Z6348,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3633,(R Z7750 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5318 u43 43) u91 91) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1438 84),(R (R Z5789 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2608 u116 116),Z6614,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨Z705,(R Z5429 u91 91),Z705,Z705⟩,⟨(R Z1736 u36 36),(R Z5864 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6888,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4803 u76 76) u91 91)⟩,⟨⟨(R u84 Z903 84),Z5513,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1963 104),Z6126,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3231,Z7274,Z3231,Z3231⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4960 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1002 84),Z5570,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6194 u28 28),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3372,(R Z7449 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z290,Z5239,Z290,Z290⟩,⟨(R u84 Z1220 84),(R (R Z5723 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2425,Z6424,Z2425,Z2425⟩,⟨Z3800,(R Z7821 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z484,Z5375,Z484,Z484⟩,⟨Z1574,(R (R Z5809 u43 43) u107 107),Z1574,Z1574⟩,⟨(R Z2661 u116 116),Z6690,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4669 u127 127)⟩,⟨⟨Z764,(R Z5467 u91 91),Z764,Z764⟩,⟨(R (R Z1790 u36 36) u43 43),Z5980,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u121 Z2950 121),Z7049,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),Z5603,(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z6256 u28 28) u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z7553,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5279 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R (R Z5755 u43 43) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2485 104),Z6512,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4226⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5395,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5829,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6755,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,(R Z4726 u127 127)⟩,⟨⟨Z800,(R Z5483 u91 91),Z800,Z800⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7152,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4871 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5038 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z5626,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u110 110),(R Z6312 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3505,Z7622,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z362 71),(R Z5299 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1340 u94 94),(R Z5775 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2556 u117 117),(R Z6566 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4363 u91 91)⟩,⟨⟨Z652,(R Z5416 u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5849 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,Z6852,Z2836,Z2836⟩,(R Z4779 u76 76)⟩,⟨⟨Z864,(R (R Z5499 u91 91) u117 117),Z864,Z864⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7225 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5198,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1174 71),Z5645,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2308,(R Z6362 u28 28),Z2308,Z2308⟩,⟨Z3644,(R Z7763 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z422 65),(R Z5325 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R Z5793 u43 43) u107 107),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2613,Z6628,Z2613,Z2613⟩,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z5435 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),(R Z5868 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2885,Z6893,Z2885,Z2885⟩,(R (R Z4808 u76 76) u91 91)⟩,⟨⟨Z908,(R Z5517 u117 117),Z908,Z908⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7279,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,(R (R Z4928 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4964 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1010 84),Z5575,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6208,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3378,Z7468,Z3378,Z3378⟩⟩,⟨⟨(R Z295 u69 69),Z5263,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1225 84),Z5736,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2449 u107 107),(R Z6442 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3854,(R Z7830 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z488 u76 76),Z5380,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1581,(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),Z1581,Z1581⟩,⟨Z2665,(R Z6702 u116 116),Z2665,Z2665⟩,(R Z4679 u117 117)⟩,⟨⟨Z775,(R Z5471 u91 91),Z775,Z775⟩,⟨(R Z1817 u107 107),(R Z5992 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2954 121),(R Z7093 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5018,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z5609,Z1088,Z1088⟩,⟨(R Z2131 u107 107),(R Z6268 u77 77),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5284 u43 43) u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R (R Z5759 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6526 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4254 u91 91)⟩,⟨⟨Z551,(R Z5399 u117 117),Z551,Z551⟩,⟨Z1640,(R Z5833 u117 117),Z1640,Z1640⟩,⟨(R u126 Z2813 126),(R Z6783 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4738 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5487 u91 91) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1879,(R Z6040 u77 77),Z1879,Z1879⟩,⟨(R u57 Z3019 57),(R Z7172 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127)⟩⟩,⟨⟨⟨Z87,Z5045,Z87,Z87⟩,⟨(R u7 Z1139 7),Z5630,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,Z6322,Z2258,Z2258⟩,⟨Z3547,Z7631,Z3547,Z3547⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5306 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1359,Z5780,Z1359,Z1359⟩,⟨Z2570,Z6576,Z2570,Z2570⟩,(R (R Z4434 u43 43) u107 107)⟩,⟨⟨Z663,(R Z5421 u91 91),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5853 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,(R Z6867 u116 116),Z2842,Z2842⟩,(R Z4789 u76 76)⟩,⟨⟨Z883,(R (R Z5503 u91 91) u117 117),Z883,Z883⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6098,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z3120 u128 128),(R Z7250 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5211 u91 91),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1196,(R (R Z5649 u117 117) u127 127),Z1196,Z1196⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6374,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R (R Z7768 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z440,Z5342,Z440,Z440⟩,⟨(R u85 Z1484 85),(R (R Z5797 u43 43) u107 107),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2623,Z6644,Z2623,Z2623⟩,(R (R Z4610 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5439 u91 91) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1750 100),(R Z5872 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u104 Z2907 104),Z6898,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4813 u76 76)⟩,⟨⟨(R Z938 u20 20),(R (R Z5542 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1996 7),Z6154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z7289,Z3321,Z3321⟩,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4984,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5580 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6226 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3386,Z7475,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z305 7),Z5270,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R Z5742 u127 127),Z1235,Z1235⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6494 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7842 u116 116),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5384 u43 43) u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5817,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2677,(R Z6712 u116 116),Z2677,Z2677⟩,(R Z4690 u127 127)⟩,⟨⟨Z780,(R (R (R Z5475 u43 43) u91 91) u107 107),Z780,Z780⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6002,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2958 121),(R Z7105 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5023 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5618 u43 43) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z6286 u77 77) u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3446,(R (R Z7595 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z334,Z5290,Z334,Z334⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5765,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2518 57),(R Z6538 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4318 u91 91)⟩,⟨⟨Z559,Z5403,Z559,Z559⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5837 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2821 u117 117),(R Z6791 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5491 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,Z6058,Z1899,Z1899⟩,⟨(R u57 Z3031 57),Z7199,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5634 u117 117),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6338,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3610,Z7719,Z3610,Z3610⟩⟩,⟨⟨Z387,Z5310,Z387,Z387⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5785 u117 117) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6592,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4531⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5425 u91 91),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1729,Z5860,Z1729,Z1729⟩,⟨Z2858,Z6884,Z2858,Z2858⟩,(R Z4797 u76 76)⟩,⟨⟨Z897,(R (R Z5507 u91 91) u127 127),Z897,Z897⟩,⟨(R u104 Z1954 104),Z6110,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3197 126),Z7261,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5215 u91 91),Z247,Z247⟩,⟨(R Z1203 u20 20),Z5710,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6394 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3725,(R Z7780 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z456,Z5350,Z456,Z456⟩,⟨Z1555,(R (R (R Z5801 u43 43) u107 107) u127 127),Z1555,Z1555⟩,⟨Z2651,Z6652,Z2651,Z2651⟩,(R (R (R Z4618 u43 43) u107 107) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,⟨(R u57 Z2939 57),Z6913,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4829 u43 43) u76 76) u107 107)⟩,⟨⟨Z943,(R (R Z5553 u43 43) u107 107),Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6172 u77 77),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3326,(R Z7382 u77 77),Z3326,Z3326⟩,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R Z5562 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2021 71),Z6184,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R Z7421 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z271,(R (R Z5226 u43 43) u107 107),Z271,Z271⟩,⟨(R u84 Z1213 84),(R Z5716 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2411,(R Z6412 u28 28),Z2411,Z2411⟩,⟨Z3756,(R Z7796 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z473,(R Z5369 u117 117),Z473,Z473⟩,⟨Z1564,(R (R (R Z5806 u43 43) u107 107) u127 127),Z1564,Z1564⟩,⟨Z2658,(R Z6668 u116 116),Z2658,Z2658⟩,(R Z4646 u127 127)⟩,⟨⟨(R Z754 u77 77),(R (R (R Z5464 u43 43) u91 91) u107 107),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5974,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u57 Z2947 57),Z7021,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4990 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1060 85),(R (R Z5599 u43 43) u107 107),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u57 Z2089 57),(R Z6244 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R Z7527 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z319 71),(R Z5276 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5752 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6506,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z5389 u43 43) u107 107) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1614,Z5823,Z1614,Z1614⟩,⟨Z2731,Z6751,Z2731,Z2731⟩,(R Z4714 u117 117)⟩,⟨⟨Z794,(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),Z794,Z794⟩,⟨(R u100 Z1859 100),Z6020,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2963 121),(R Z7136 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4868 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5035 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5623 u43 43) u107 107),Z1114,Z1114⟩,⟨(R Z2183 u110 110),Z6306,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3498,Z7612,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z340 7),Z5296,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1336 u94 94),Z5772,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6558 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4354 u91 91) u117 117)⟩,⟨⟨Z620,(R Z5411 u127 127),Z620,Z620⟩,⟨(R u1 Z1666 1),Z5845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2829,(R Z6839 u28 28),Z2829,Z2829⟩,(R Z4774 u76 76)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5496 u91 91),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6074,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z3079,Z7220,Z3079,Z3079⟩,(R Z4886 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5055 u127 127),Z141,Z141⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5642 u127 127),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6352,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3635,(R Z7751 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z402 1),(R Z5320 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5790 u43 43) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2610 u116 116),Z6618,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4582⟩,⟨⟨(R u7 Z707 7),(R (R Z5430 u91 91) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),(R (R Z5865 u117 117) u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2876 u127 127),Z6890,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107)⟩,⟨⟨(R u84 Z904 84),Z5514,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1966 104),(R Z6130 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7275,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,(R Z4922 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4961 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),(R Z5571 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6200,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3373,(R (R Z7451 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z291,(R Z5243 u117 117),Z291,Z291⟩,⟨(R u84 Z1221 84),(R (R (R Z5724 u43 43) u107 107) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2429,Z6428,Z2429,Z2429⟩,⟨Z3821,Z7822,Z3821,Z3821⟩⟩,⟨⟨Z485,Z5376,Z485,Z485⟩,⟨Z1577,(R (R (R Z5810 u43 43) u107 107) u127 127),Z1577,Z1577⟩,⟨(R Z2662 u116 116),(R Z6694 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4670 u127 127)⟩,⟨⟨Z770,(R Z5468 u91 91),Z770,Z770⟩,⟨(R Z1791 u43 43),Z5986,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2951 121),Z7050,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4850 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z5012 u43 43) u107 107),Z35,Z35⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),Z5606,(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6260 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R (R Z5756 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2487,Z6518,Z2487,Z2487⟩,Z4227⟩,⟨⟨Z547,(R Z5396 u127 127),Z547,Z547⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5830,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6760,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,(R Z4730 u127 127)⟩,⟨⟨Z804,(R (R Z5484 u91 91) u117 117),Z804,Z804⟩,⟨Z1873,Z6030,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7156 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5039,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5627,Z1129,Z1129⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨Z3506,Z7627,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z363 71),Z5301,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,Z5776,Z1352,Z1352⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,(R (R Z4365 u91 91) u127 127)⟩,⟨⟨Z653,(R Z5417 u127 127),Z653,Z653⟩,⟨(R u65 Z1695 65),Z5850,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,Z6853,Z2837,Z2837⟩,(R Z4781 u76 76)⟩,⟨⟨Z869,(R Z5500 u91 91),Z869,Z869⟩,⟨Z1931,Z6086,Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7241,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5202,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u71 Z1175 71),(R Z5646 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3645,(R (R Z7764 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5326 u91 91) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5794 u43 43) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2614,Z6630,Z2614,Z2614⟩,(R (R Z4598 u43 43) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5436 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5869 u117 117),Z1743,Z1743⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6894,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4810 u76 76) u91 91)⟩,⟨⟨Z909,Z5519,Z909,Z909⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z7280,Z3317,Z3317⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4965 u91 91) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),(R Z5576 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6212,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3382,Z7470,Z3382,Z3382⟩⟩,⟨⟨(R Z296 u69 69),(R Z5267 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1226 84),Z5738,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6444 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3866,Z7831,Z3866,Z3866⟩⟩,⟨⟨(R Z489 u76 76),(R Z5381 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1582,(R (R Z5814 u43 43) u107 107),Z1582,Z1582⟩,⟨Z2667,(R Z6704 u116 116),Z2667,Z2667⟩,Z4682⟩,⟨⟨Z777,(R (R Z5472 u91 91) u127 127),Z777,Z777⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5994,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u121 Z2955 121),(R Z7097 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4859 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5019,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R Z5613 u117 117),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z2136,(R Z6272 u77 77),Z2136,Z2136⟩,⟨Z3441,(R Z7591 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z331 71),Z5285,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u91 91),(R (R (R Z5760 u43 43) u107 107) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2507,(R Z6528 u116 116),Z2507,Z2507⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨Z553,Z5400,Z553,Z553⟩,⟨Z1649,(R (R Z5834 u117 117) u127 127),Z1649,Z1649⟩,⟨(R u126 Z2815 126),Z6784,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4740 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5488 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u57 Z3020 57),(R Z7192 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5046 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5631 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2261,Z6326,Z2261,Z2261⟩,⟨Z3548,(R Z7693 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z368 71),(R Z5307 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1360,Z5781,Z1360,Z1360⟩,⟨Z2576,Z6580,Z2576,Z2576⟩,Z4437⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5422 u43 43) u91 91) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1706,(R Z5856 u127 127),Z1706,Z1706⟩,⟨Z2843,Z6878,Z2843,Z2843⟩,(R (R (R Z4790 u43 43) u76 76) u107 107)⟩,⟨⟨(R u84 Z891 84),(R (R Z5504 u91 91) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6100,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7253 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R Z4897 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5212 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R Z5651 u127 127),Z1197,Z1197⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6378,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3661,Z7772,Z3661,Z3661⟩⟩,⟨⟨Z446,(R (R Z5343 u43 43) u107 107),Z446,Z446⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R (R Z5798 u43 43) u107 107) u117 117),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2626,(R Z6646 u116 116),Z2626,Z2626⟩,(R (R Z4613 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5441 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1752 100),Z5954,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u104 Z2914 104),(R Z6899 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R Z940 u20 20),Z5549,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6162 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,(R Z7292 u116 116),Z3322,Z3322⟩,(R (R Z4943 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4985,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5581 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6228 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3388,Z7483,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z306 7),Z5271,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),Z5744,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,Z6498,Z2454,Z2454⟩,⟨(R Z4027 u76 76),(R Z7851 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨Z493,(R (R Z5385 u43 43) u107 107),Z493,Z493⟩,⟨(R Z1603 u127 127),Z5818,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6713,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4691 u127 127)⟩,⟨⟨Z782,(R (R (R Z5476 u43 43) u91 91) u107 107),Z782,Z782⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6004,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2959 121),(R Z7118 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1103 85),(R (R Z5619 u43 43) u107 107),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6288 u77 77) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R Z7596 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z335 7),(R Z5291 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5767 u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2524 57),(R Z6542 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R (R Z4334 u43 43) u91 91) u107 107)⟩,⟨⟨Z561,(R Z5404 u117 117),Z561,Z561⟩,⟨(R Z1657 u128 128),(R Z5839 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2825,(R Z6808 u28 28),Z2825,Z2825⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u1 Z825 1),(R Z5492 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1902,Z6060,Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R Z7200 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4882 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5050 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z5635,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2279 100),Z6340,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3611,(R Z7737 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z389 1),(R Z5311 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1431 84),Z5786,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6594 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4539 u117 117)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z5426 u91 91),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1731,(R Z5861 u127 127),Z1731,Z1731⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6885 u77 77),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4799 u76 76) u91 91)⟩,⟨⟨Z899,(R (R Z5508 u91 91) u127 127),Z899,Z899⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u126 Z3204 126),(R Z7263 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4901 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5218 u91 91) u117 117),Z267,Z267⟩,⟨(R Z1205 u20 20),Z5711,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2347 u77 77),Z6398,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3729,Z7781,Z3729,Z3729⟩⟩,⟨⟨Z457,Z5363,Z457,Z457⟩,⟨Z1557,(R (R Z5802 u43 43) u107 107),Z1557,Z1557⟩,⟨Z2652,Z6658,Z2652,Z2652⟩,Z4626⟩,⟨⟨(R u71 Z740 71),(R Z5459 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z5964,Z1757,Z1757⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4830 u76 76)⟩,⟨⟨(R u84 Z947 84),(R (R Z5556 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6174,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3327,(R Z7384 u77 77),Z3327,Z3327⟩,(R Z4952 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4958 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R Z5565 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2022 71),Z6190,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩,⟨⟨Z287,(R Z5231 u117 117),Z287,Z287⟩,⟨Z1217,(R (R Z5718 u43 43) u107 107),Z1217,Z1217⟩,⟨Z2415,Z6416,Z2415,Z2415⟩,⟨Z3795,Z7819,Z3795,Z3795⟩⟩,⟨⟨Z476,(R Z5372 u127 127),Z476,Z476⟩,⟨Z1566,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1566,Z1566⟩,⟨Z2659,Z6670,Z2659,Z2659⟩,Z4663⟩,⟨⟨Z758,(R Z5465 u91 91),Z758,Z758⟩,⟨(R Z1788 u36 36),Z5976,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7023,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5003 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5600,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u57 Z2100 57),(R Z6250 u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3420,Z7535,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5277 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),(R (R Z5753 u43 43) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6508,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5390,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5824 u117 117),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6753,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z798,(R Z5481 u91 91),Z798,Z798⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6022 u116 116),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u121 Z2964 121),Z7141,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4869 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R (R Z5624 u43 43) u107 107) u127 127),Z1118,Z1118⟩,⟨(R Z2185 u110 110),Z6308,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3501,Z7615,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z342 7),(R Z5297 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1337 u94 94),(R Z5773 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6560 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4358 u91 91)⟩,⟨⟨Z621,(R Z5413 u117 117),Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z5846 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,(R Z6844 u28 28),Z2830,Z2830⟩,(R (R (R Z4775 u43 43) u76 76) u107 107)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5497 u91 91),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6076,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7223,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R Z4888 u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5056 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5643 u117 117),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3641,(R (R Z7752 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z415 65),(R Z5322 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5791 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2611,(R Z6622 u116 116),Z2611,Z2611⟩,(R Z4586 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5433 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),Z5866,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6891 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R u84 Z905 84),Z5515,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1975 u110 110),(R Z6132 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7276 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4962 u91 91) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5573 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6202,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3375,Z7457,Z3375,Z3375⟩⟩,⟨⟨Z293,Z5245,Z293,Z293⟩,⟨Z1223,Z5732,Z1223,Z1223⟩,⟨Z2431,Z6434,Z2431,Z2431⟩,⟨Z3823,(R Z7828 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z486,(R Z5378 u117 117),Z486,Z486⟩,⟨Z1578,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1578,Z1578⟩,⟨(R Z2663 u116 116),Z6698,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4674⟩,⟨⟨Z771,(R (R Z5469 u91 91) u117 117),Z771,Z771⟩,⟨(R u100 Z1794 100),Z5988,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2952 121),Z7078,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5015,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R Z5607 u127 127),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6262 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5282 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2489 104),Z6522,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4239 u117 117)⟩,⟨⟨Z548,Z5397,Z548,Z548⟩,⟨Z1637,(R Z5831 u127 127),Z1637,Z1637⟩,⟨(R u126 Z2809 126),Z6761,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4734 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5485 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1874,Z6032,Z1874,Z1874⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7157,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R (R Z4873 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5040,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5628 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z6316,Z2254,Z2254⟩,⟨Z3545,(R Z7628 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5302 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1353,(R Z5778 u127 127),Z1353,Z1353⟩,⟨Z2563,Z6570,Z2563,Z2563⟩,(R (R Z4367 u91 91) u127 127)⟩,⟨⟨Z654,(R Z5418 u91 91),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5851 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2839,(R Z6854 u116 116),Z2839,Z2839⟩,(R Z4782 u76 76)⟩,⟨⟨Z881,(R Z5501 u91 91),Z881,Z881⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6092,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7244,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5204 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1182,(R Z5647 u117 117),Z1182,Z1182⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3647,(R Z7765 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5331 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R Z5795 u43 43) u107 107) u127 127),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2619,Z6632,Z2619,Z2619⟩,(R (R Z4602 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5437 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5870 u117 117) u127 127),Z1744,Z1744⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6895,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R (R Z4811 u76 76) u91 91)⟩,⟨⟨Z910,(R Z5520 u127 127),Z910,Z910⟩,⟨(R u7 Z1993 7),Z6142,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7287,Z3318,Z3318⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4977,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5577 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2070 104),Z6218,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3384,(R Z7472 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z5268 u43 43) u107 107),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1228,Z5740,Z1228,Z1228⟩,⟨(R Z2451 u127 127),Z6446,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3868,Z7837,Z3868,Z3868⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5382 u43 43) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1600 u91 91),(R (R (R Z5815 u43 43) u107 107) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2668,Z6708,Z2668,Z2668⟩,Z4683⟩,⟨⟨Z778,(R (R (R Z5473 u43 43) u91 91) u107 107),Z778,Z778⟩,⟨(R u100 Z1846 100),Z5996,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2956 121),Z7103,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5021 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R Z5616 u127 127),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z2151,(R Z6280 u77 77),Z2151,Z2151⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z332 71),(R Z5288 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z5763,Z1288,Z1288⟩,⟨(R u57 Z2509 57),Z6532,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z555,Z5401,Z555,Z555⟩,⟨(R (R Z1654 u94 94) u128 128),Z5835,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2816 126),Z6789,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4742 u43 43) u76 76) u107 107)⟩,⟨⟨(R Z810 u76 76),(R Z5489 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1893,Z6046,Z1893,Z1893⟩,⟨(R u57 Z3022 57),Z7193,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5632,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6328,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3550,Z7701,Z3550,Z3550⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5308 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5782 u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6586,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4462⟩,⟨⟨Z689,(R Z5423 u91 91),Z689,Z689⟩,⟨Z1712,(R Z5857 u117 117),Z1712,Z1712⟩,⟨Z2850,(R Z6879 u116 116),Z2850,Z2850⟩,(R Z4793 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1951 104),Z6102,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4898 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1198,(R Z5652 u127 127),Z1198,Z1198⟩,⟨(R (R Z2344 u77 77) u110 110),Z6380,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3663,Z7773,Z3663,Z3663⟩⟩,⟨⟨Z452,Z5344,Z452,Z452⟩,⟨Z1553,(R (R Z5799 u43 43) u107 107),Z1553,Z1553⟩,⟨Z2631,(R Z6648 u116 116),Z2631,Z2631⟩,(R (R Z4614 u43 43) u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z5442 u91 91) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1753 100),Z5956,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u104 Z2920 104),Z6900,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4824 u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z5550 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6164 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3323,(R (R Z7322 u28 28) u77 77),Z3323,Z3323⟩,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4986,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5583 u117 117) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6232,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3390,(R Z7484 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z315 7),Z5272,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z5745,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2461,Z6500,Z2461,Z2461⟩,⟨(R Z4030 u76 76),(R Z7852 u116 116),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z514,(R (R (R Z5386 u43 43) u107 107) u117 117),Z514,Z514⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5819 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6738 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4698⟩,⟨⟨Z783,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z783,Z783⟩,⟨(R u100 Z1853 100),Z6006,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2960 121),(R Z7128 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5026 u43 43) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1105 85),(R (R Z5620 u43 43) u107 107),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6292 u77 77),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3470,Z7598,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z336 7),Z5293,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5768,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2525 57),(R Z6546 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4341 u91 91)⟩,⟨⟨Z564,Z5406,Z564,Z564⟩,⟨(R (R Z1658 u94 94) u128 128),Z5841,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2826,Z6814,Z2826,Z2826⟩,(R Z4749 u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R Z5493 u91 91) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1908,(R Z6062 u28 28),Z1908,Z1908⟩,⟨(R u121 Z3046 121),Z7208,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5051 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5637 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,(R Z6342 u116 116),Z2280,Z2280⟩,⟨Z3613,(R (R Z7739 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z392 1),(R Z5312 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1433,(R Z5787 u127 127),Z1433,Z1433⟩,⟨Z2605,(R Z6596 u116 116),Z2605,Z2605⟩,Z4543⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z5427 u91 91) u117 117),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1732,(R Z5862 u127 127),Z1732,Z1732⟩,⟨(R (R Z2873 u117 117) u127 127),Z6886,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4800 u76 76) u91 91)⟩,⟨⟨(R u84 Z901 84),Z5511,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1960,Z6118,Z1960,Z1960⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7269,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,(R (R Z4902 u76 76) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5219 u91 91),Z268,Z268⟩,⟨Z1206,(R Z5713 u117 117),Z1206,Z1206⟩,⟨Z2401,Z6400,Z2401,Z2401⟩,⟨Z3732,(R Z7792 u116 116),Z3732,Z3732⟩⟩,⟨⟨Z459,(R (R Z5364 u43 43) u107 107),Z459,Z459⟩,⟨Z1560,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1560,Z1560⟩,⟨Z2655,Z6660,Z2655,Z2655⟩,Z4630⟩,⟨⟨(R u71 Z748 71),(R (R Z5460 u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z5968 u77 77),Z1758,Z1758⟩,⟨(R u57 Z2941 57),(R Z6997 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4831 u76 76)⟩,⟨⟨(R u84 Z950 84),(R (R Z5557 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2016 71),Z6176,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R Z7413 u28 28),Z3351,Z3351⟩,(R Z4953 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4959 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1001 84),Z5566,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,(R Z7444 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z288,(R (R Z5238 u43 43) u107 107),Z288,Z288⟩,⟨(R u84 Z1219 84),(R (R Z5719 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2423 u43 43),Z6422,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3799,Z7820,Z3799,Z3799⟩⟩,⟨⟨Z483,(R (R Z5373 u43 43) u107 107),Z483,Z483⟩,⟨Z1571,(R (R Z5808 u43 43) u107 107),Z1571,Z1571⟩,⟨(R Z2660 u116 116),Z6672,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4666⟩,⟨⟨Z761,(R Z5466 u91 91),Z761,Z761⟩,⟨(R (R Z1789 u36 36) u43 43),Z5978,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5006,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),Z5602,(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6252 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,Z7548,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5278 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),(R (R Z5754 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6510,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4225⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5392,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5828 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z6754 u28 28),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,Z4722⟩,⟨⟨Z799,(R Z5482 u91 91),Z799,Z799⟩,⟨(R (R u100 Z1868 100) u116 116),Z6026,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7150 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4870 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5037,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5625,Z1121,Z1121⟩,⟨(R Z2187 u110 110),(R Z6310 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3503,(R Z7621 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z361 71),Z5298,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1339 u94 94),Z5774,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4361 u91 91)⟩,⟨⟨Z625,(R (R Z5414 u117 117) u127 127),Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5848 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2831,(R (R Z6846 u28 28) u116 116),Z2831,Z2831⟩,(R Z4778 u76 76)⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5498 u91 91) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6078,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7224,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5193 u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1172 71),Z5644,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2306,Z6360,Z2306,Z2306⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5323 u91 91) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1459,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1459,Z1459⟩,⟨(R Z2612 u116 116),Z6626,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4590 u43 43) u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),(R Z5867 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2878,Z6892,Z2878,Z2878⟩,(R (R Z4807 u76 76) u91 91)⟩,⟨⟨(R u84 Z906 84),Z5516,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7277,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4963 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1008 84),Z5574,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6206,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3376,(R Z7459 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z5259 u43 43) u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1224,Z5735,Z1224,Z1224⟩,⟨(R (R Z2448 u107 107) u127 127),Z6440,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3824,Z7829,Z3824,Z3824⟩⟩,⟨⟨(R Z487 u76 76),Z5379,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1579,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1579,Z1579⟩,⟨(R Z2664 u116 116),Z6700,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4678 u117 117)⟩,⟨⟨Z774,(R Z5470 u91 91),Z774,Z774⟩,⟨(R u100 Z1797 100),(R Z5990 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2953 121),Z7079,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5017 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5608 u43 43) u107 107),Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z6264 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7589 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5283 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R Z5758 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2498 104),Z6524,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4246⟩,⟨⟨Z550,Z5398,Z550,Z550⟩,⟨Z1638,(R Z5832 u117 117),Z1638,Z1638⟩,⟨(R u126 Z2812 126),(R Z6762 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R Z806 u76 76),(R Z5486 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1876,Z6036,Z1876,Z1876⟩,⟨Z3018,Z7159,Z3018,Z3018⟩,(R (R (R Z4874 u43 43) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5041 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5629,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,Z6318,Z2255,Z2255⟩,⟨Z3546,(R Z7630 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z365 71),Z5305,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,(R Z5779 u117 117),Z1358,Z1358⟩,⟨Z2564,Z6572,Z2564,Z2564⟩,(R Z4406 u117 117)⟩,⟨⟨Z657,(R Z5420 u91 91),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5852 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2840,Z6865,Z2840,Z2840⟩,(R Z4788 u76 76)⟩,⟨⟨Z882,(R (R Z5502 u91 91) u127 127),Z882,Z882⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6094 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7248 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5206,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1184,(R Z5648 u117 117),Z1184,Z1184⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6370,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R (R Z7766 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z436 u77 77),(R Z5336 u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R Z5796 u43 43) u107 107),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2620,Z6638,Z2620,Z2620⟩,(R (R Z4603 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5438 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R (R Z5871 u117 117) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6897,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R (R (R Z4812 u76 76) u91 91) u127 127)⟩,⟨⟨Z915,Z5540,Z915,Z915⟩,⟨(R u7 Z1995 7),Z6146,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R Z7288 u116 116),Z3319,Z3319⟩,(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4982 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5578,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2072 104),Z6224,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3385,Z7473,Z3385,Z3385⟩⟩,⟨⟨(R Z298 u69 69),Z5269,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1232,Z5741,Z1232,Z1232⟩,⟨(R (R Z2452 u107 107) u127 127),Z6448,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R (R Z3990 u76 76) u91 91),Z7839,(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨Z491,(R (R Z5383 u43 43) u107 107),Z491,Z491⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5816 u43 43) u107 107) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2671,(R Z6710 u116 116),Z2671,Z2671⟩,Z4686⟩,⟨⟨Z779,(R (R (R Z5474 u43 43) u91 91) u107 107),Z779,Z779⟩,⟨(R u100 Z1848 100),Z5998,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2957 121),Z7104,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5022 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z5617 u43 43) u107 107),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6284 u77 77),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3445,(R Z7594 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5289,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5764 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2512 57),(R Z6536 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4286⟩,⟨⟨Z557,(R Z5402 u127 127),Z557,Z557⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5836 u127 127),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2818 126),Z6790,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4745 u76 76)⟩,⟨⟨Z811,(R (R Z5490 u91 91) u117 117),Z811,Z811⟩,⟨Z1894,Z6052,Z1894,Z1894⟩,⟨(R u57 Z3029 57),Z7198,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5633,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6334,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3609,Z7714,Z3609,Z3609⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5309 u117 117) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5783 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6590,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4530⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5424 u91 91),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1720,(R (R Z5859 u117 117) u127 127),Z1720,Z1720⟩,⟨Z2857,Z6880,Z2857,Z2857⟩,(R Z4794 u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z5506 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1953 104),(R Z6108 u77 77),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5214 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R (R Z5708 u43 43) u107 107),Z1202,Z1202⟩,⟨(R (R Z2345 u77 77) u110 110),Z6386,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3668,Z7779,Z3668,Z3668⟩⟩,⟨⟨Z453,Z5346,Z453,Z453⟩,⟨Z1554,(R (R Z5800 u43 43) u107 107),Z1554,Z1554⟩,⟨Z2632,Z6650,Z2632,Z2632⟩,(R (R Z4615 u43 43) u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z5454 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1754 100),Z5958,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6910,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4825 u76 76) u127 127)⟩,⟨⟨(R Z942 u20 20),(R (R Z5552 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6170 u77 77),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3325,(R Z7377 u77 77),Z3325,Z3325⟩,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4987 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1051 85),Z5584,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u104 Z2080 104),(R Z6236 u77 77),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3412,(R Z7488 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z316 7),(R Z5273 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R Z5748 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6502,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R Z515 u43 43),(R (R Z5387 u43 43) u107 107),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5820,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6744,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4702⟩,⟨⟨Z787,(R (R (R Z5478 u43 43) u91 91) u107 107),Z787,Z787⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6008,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5027 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1108 85),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2166,Z6298,Z2166,Z2166⟩,⟨Z3471,(R Z7603 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z337 7),(R Z5294 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,(R Z5770 u117 117),Z1322,Z1322⟩,⟨(R u121 Z2535 121),(R Z6548 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4342 u91 91)⟩,⟨⟨Z606,(R Z5407 u127 127),Z606,Z606⟩,⟨Z1659,(R Z5842 u127 127),Z1659,Z1659⟩,⟨Z2827,Z6815,Z2827,Z2827⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5494 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u69 69),Z6068,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7211,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5053 u117 117) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5639 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2282 100),(R Z6344 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3632,(R Z7740 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z396 1),(R Z5316 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1435 84),(R Z5788 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2607 u116 116),Z6600,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4551 u127 127)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5428 u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1734 u36 36),(R Z5863 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2874 u117 117),Z6887,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4802 u76 76) u91 91)⟩,⟨⟨(R u84 Z902 84),(R (R Z5512 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1962 104),Z6120,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3229,Z7272,Z3229,Z3229⟩,(R (R Z4903 u76 76) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5220 u91 91),Z269,Z269⟩,⟨(R Z1207 u20 20),Z5714,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2404,Z6408,Z2404,Z2404⟩,⟨Z3752,(R Z7794 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z462,Z5366,Z462,Z462⟩,⟨Z1562,(R (R Z5804 u43 43) u107 107),Z1562,Z1562⟩,⟨Z2656,Z6664,Z2656,Z2656⟩,Z4639⟩,⟨⟨(R u71 Z749 71),(R Z5462 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z5970,Z1763,Z1763⟩,⟨(R u57 Z2945 57),Z7006,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4832 u76 76)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5558 u43 43) u107 107) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2018 71),Z6178,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,Z7419,Z3352,Z3352⟩,(R Z4955 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26944 ok26944)
