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
private def s28677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981901276059746388) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 112162266251316) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 1103492970386636836) (lf 13356277897) (lf 13356277897)) (node (lf 16712130791) (lf 972878684514615316) (lf 16712130791) (lf 16712130791))) (node (node (lf 106507) (lf 918820090991050776) (lf 106507) (lf 106507)) (node (lf 837765199746654346) (lf 16107044918) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1974497) (lf 5534689829625983565832) (lf 1974497) (lf 1974497)) (node (lf 3227941) (lf 882793494874718240) (lf 3227941) (lf 3227941))) (node (node (lf 1450129) (lf 123152416636952) (lf 1450129) (lf 1450129)) (node (lf 132503030833297) (lf 1117004865827848268) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070879) (lf 7453250292487068925960) (lf 14967070879) (lf 14967070879)) (lf 112159514787864)) (node (node (lf 17594132414484) (lf 9150666010240467468316) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 1103472077786349576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1621357445551800420) (lf 6272631652368769122316) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1026919680147488820))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 8265123228703135580212) (lf 15369347237) (lf 15369347237)) (node (lf 120410416455883) (lf 1103512761998884906) (lf 120410416455883) (lf 120410416455883)) (node (lf 16510730462) (lf 720658410730946582) (lf 16510730462) (lf 16510730462))) (node (node (lf 112710479126669) (lf 98959670804504) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 1117024657037197366) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 6493929528659879837704) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260721) (lf 828755801064947750) (lf 3260721) (lf 3260721))) (node (node (lf 46732801155093) (lf 8855211860285916020764) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9150593983432754987092) (lf 1482805) (lf 1482805)) (node (lf 7181475939) (lf 7453340364479616499720) (lf 7181475939) (lf 7181475939)) (lf 136348770959384)) (node (node (lf 6375596059) (lf 94565113970732) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1103489670241091596) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 5903633724897170210836) (lf 62129856929895) (lf 62129856929895)) (lf 123154631229494))) (node (node (node (lf 2483134469) (lf 1117012563684425818) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 12482723894) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1103490773108179006) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326217) (lf 747685501624123418) (lf 3326217) (lf 3326217))) (node (node (lf 647215) (lf 136347495350296) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 954868681233039424) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332377) (lf 6125039683181291503624) (lf 53332287332377) (lf 53332287332377)) (node (lf 3342667) (lf 7010555475006696325162) (lf 3342667) (lf 3342667))) (node (node (lf 7822230220957683957892) (lf 85769020948508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 531458844581576726) (lf 15033253984) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 55531914428452) (lf 7010429357724455305228) (lf 55531914428452) (lf 55531914428452)) (lf 1116978478823964700)) (node (node (lf 35736342700049) (lf 123156845821996) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042086981) (lf 1103500665894404116) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584153648) (lf 101165002080276) (lf 7584153648) (lf 7584153648)) (lf 102263910383674))) (node (node (node (lf 188423) (lf 1080989262411497483) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 112157300195382) (lf 101166211170440) (lf 101166211170440)) (node (lf 1958095) (lf 1103512765085892696) (lf 1958095) (lf 1958095)) (node (lf 3162391) (lf 93465468026906) (lf 3162391) (lf 3162391))) (node (node (lf 7600842271574581133446) (lf 1026937269984591896) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 9150666030031676768320) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154083866) (lf 7969732104954111623176) (lf 51683154083866) (lf 51683154083866)) (node (lf 3252619) (lf 118759604682840) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 119857237147676) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550815914) (lf 1117012562409242714) (lf 12550815914) (lf 12550815914)) (node (lf 127008828350631) (lf 101164465209356) (lf 127008828350631) (lf 127008828350631)) (lf 94567328989228)) (node (node (lf 1008894837821505680) (lf 1026919677798301748) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543813) (lf 16442523674) (lf 15369543813) (lf 15369543813)) (node (lf 2023651) (lf 720657311219318804) (lf 2023651) (lf 2023651)) (lf 1116998269764829248)))) (node (node (node (node (lf 286731) (lf 116557293109332) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 116560312827956) (lf 29140078338083) (lf 29140078338083)) (node (lf 1777861) (lf 1103478676869480486) (lf 1777861) (lf 1777861)) (node (lf 66528373178456) (lf 972858890352525332) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1155211) (lf 1035913683047514136) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1026943867054456886) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069697327248) (lf 828743704423596040) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3260711) (lf 6272640672762163413028) (lf 3260711) (lf 3260711))) (node (node (lf 1812127763) (lf 1080989262411497496) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510329944) (lf 7453277314084833198088) (lf 6510329944) (lf 6510329944)) (lf 1138712)) (node (node (lf 87971467526284) (lf 8043591158634331406380) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362584096) (lf 1103486371437723656) (lf 4362584096) (lf 4362584096)) (node (lf 60480320979018) (lf 828753600296828940) (lf 60480320979018) (lf 60480320979018)) (lf 1080962875944468532))) (node (node (node (lf 1335435) (lf 16107233392) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 8486511179185817124916) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 1103490772168654896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3187075) (lf 828753600967917590) (lf 3187075) (lf 3187075))) (node (node (lf 6346382602072256233604) (lf 1026919677798285336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 9150539925943575281722) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216432660) (lf 7969669054559328321544) (lf 48384216432660) (lf 48384216432660)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935))) (node (node (lf 83418980732527781374738436) (lf 7822230220953321111580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557064724) (lf 1035944469642133588) (lf 3557064724) (lf 3557064724)) (node (lf 7181459491) (lf 8191246156226359771144) (lf 7181459491) (lf 7181459491)) (lf 837755301926486044)) (node (node (lf 10805829783) (lf 105564659515436) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1103512759985618956) (lf 13624713411) (lf 13624713411)) (node (lf 16175194343) (lf 828744804740546580) (lf 16175194343) (lf 16175194343)) (lf 131950724382774))) (node (node (node (lf 4630814725) (lf 123154631311456) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 1080966172666970166) (lf 12416508069) (lf 12416508069)) (node (lf 130305886822541) (lf 1103503967650562116) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260685) (lf 891800691847462938) (lf 3260685) (lf 3260685))) (node (node (lf 1302673) (lf 954868679756480536) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 1549291054346960920) (lf 7010483398720960593928) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3342681) (lf 792726999885283370) (lf 3342681) (lf 3342681))) (node (node (lf 30238650343447) (lf 105563585773596) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 15301689444) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260036) (lf 7969660049559096819724) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 864785695783780396)) (node (node (lf 87046200935750735069642768) (lf 131952938975276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940565910645915652) (lf 1103472078725873686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177905) (lf 972858889278275604) (lf 16175177905) (lf 16175177905)) (lf 918839886428602432))) (node (node (node (lf 1237127) (lf 1080990363466727526) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 981901273039798326) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 5534653800828964536328) (lf 14966972615) (lf 14966972615)) (node (lf 3293463) (lf 828752502127362080) (lf 3293463) (lf 3293463))) (node (node (lf 3288473613) (lf 1117009263874179096) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8855392030659290234956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14899962058) (lf 6494001586253917896712) (lf 14899962058) (lf 14899962058)) (node (lf 136348770959367) (lf 8781560015069509140550) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 48929945329673) (lf 131951865233436) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576148527) (lf 9150621011627589025888) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805189808295) (lf 972854491231764492) (lf 135805189808295) (lf 135805189808295)) (lf 98965106638900)) (node (node (lf 1008911880453062800) (lf 1116991671687888948) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172895966150788) (lf 1103486373048336416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763)) (lf 1008918476045942860)))) (node (node (node (node (lf 548899) (lf 1117009264881107028) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 8855392017465150701620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118760544960648) (lf 1103490771497566246) (lf 118760544960648) (lf 118760544960648)) (node (lf 136905708437720) (lf 792716001010728982) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 24740957921293) (lf 94561624227864) (lf 24740957921293) (lf 24740957921293)) (node (lf 26391299309604) (lf 1117015860944044086) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916739) (lf 7453151213295266594824) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 7010528450110397169700) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 136347495776280) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 136353669906516) (lf 3557187603) (lf 3557187603)) (node (lf 6510280736) (lf 882806691161735176) (lf 6510280736) (lf 6510280736)) (lf 125353386082328)) (node (node (lf 87971467526284) (lf 8855247897879028072492) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389089) (lf 1103500665089097736) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175177957) (lf 7231889365801174908940) (lf 16175177957) (lf 16175177957)) (lf 112159514787894))) (node (node (node (lf 1597603) (lf 16643981323) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 8486529193584326639668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 134701986414640) (lf 1679437) (lf 1679437)) (node (lf 3260675) (lf 7453250300183650320406) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980775231620) (lf 116553870131224) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 9150611983537613340730) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 747672307484540936) (lf 119311307415701) (lf 119311307415701)) (node (lf 3342661) (lf 972878685722574886) (lf 3342661) (lf 3342661))) (node (node (lf 99516339626117) (lf 8486313007608072929308) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 1117009263874359380) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (lf 10470088732)) (node (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1103473178103300116) (lf 14161600707) (lf 14161600707)) (node (lf 16040911055) (lf 7453160227091591118868) (lf 16040911055) (lf 16040911055)) (lf 918836583665713163))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1008911876090232886) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 1103500669249847366) (lf 6375989323) (lf 6375989323)) (node (lf 3244303) (lf 765702099425329178) (lf 3244303) (lf 3244303))) (node (node (lf 1433739) (lf 105560230330392) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 8191075019440519381000) (lf 15101272277) (lf 15101272277)) (node (lf 3342687) (lf 7453340383171314171946) (lf 3342687) (lf 3342687))) (node (node (lf 86871553228934) (lf 9150449837458353291292) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 136354877866086) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 675616911664529420) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 11543863340)) (node (node (lf 106113677910173) (lf 9150593961442522431532) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543875) (lf 1103486372377247766) (lf 15369543875) (lf 15369543875)) (node (lf 974899) (lf 6272613642368306118676) (lf 974899) (lf 974899)) (lf 12886040640))) (node (node (node (lf 9739988966106397196292) (lf 131950724382826) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 116555346772022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101190349) (lf 6124949611188743929864) (lf 15101190349) (lf 15101190349)) (node (lf 3244315) (lf 747685506053357600) (lf 3244315) (lf 3244315))) (node (node (lf 9731940489) (lf 15435874328) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 136353133035596) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690034719) (lf 7453232278088559411208) (lf 53332690034719) (lf 53332690034719)) (lf 94567328481304)) (node (node (lf 85231410240267290920763402) (lf 1008892085552283676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 9150621013826612281444) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108012517094375590) (lf 6272613637970259607564) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 918833289358835764)) (node (node (lf 2886000675) (lf 7822284277342989189172) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558850871302) (lf 1103500666699710496) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 2007269) (lf 7010528441314304147476) (lf 2007269) (lf 2007269)) (lf 112157300195339)))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1103478677137915946) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007277) (lf 82470351618070) (lf 2007277) (lf 2007277))) (node (node (lf 81000833945388945089052676) (lf 981879282806915096) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 126450951569462) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 5903633718300100444168) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326251) (lf 8781415881189735350308) (lf 3326251) (lf 3326251))) (node (node (lf 29139004465171) (lf 7084324429206577840156) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 9150566961834990714964) (lf 12148170899) (lf 12148170899)) (node (lf 15101272225) (lf 999900281473581064) (lf 15101272225) (lf 15101272225)) (lf 9329000472)) (node (node (lf 4228128799) (lf 11543167020) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272032) (lf 1103472078054785036) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906676909) (lf 8781415867995595816972) (lf 15906676909) (lf 15906676909)) (lf 1105974))) (node (node (node (lf 1409359877) (lf 1026940571136852058) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 9150620987438333214772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167939596) (lf 134704671424600) (lf 5167939596) (lf 5167939596)) (node (lf 3211529) (lf 972878684648833046) (lf 3211529) (lf 3211529))) (node (node (lf 385035) (lf 125351036895256) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 112163071557696) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 855758700152045576) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260743) (lf 7453376409769309945894) (lf 3260743) (lf 3260743))) (node (node (lf 810733704834072708) (lf 954848888547098652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 131956025983066) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 55531981545509) (lf 6124985642184786214924) (lf 55531981545509) (lf 55531981545509)) (lf 1026906486276390940)) (node (node (lf 53330676293663) (lf 8486457131592242069548) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 1103486372243030036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856913457) (lf 738671705165348884) (lf 62129856913457) (lf 62129856913457)) (lf 981886982677020730))) (node (node (node (lf 13221798021) (lf 125353386131556) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 1116998268757737526) (lf 12416589961) (lf 12416589961)) (node (lf 7449862223) (lf 134703731245130) (lf 7449862223) (lf 7449862223)) (node (lf 3178773) (lf 101166210138138) (lf 3178773) (lf 3178773))) (node (node (lf 1695879) (lf 1117004865827602456) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 828752500516749320) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244399) (lf 104465953521726) (lf 3244399) (lf 3244399))) (node (node (lf 18143619768341) (lf 8486457122796149047324) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276715) (lf 9150593986731289870426) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731273252903) (lf 738667307118837772) (lf 57731273252903) (lf 57731273252903)) (lf 1026915279751708683)) (node (node (lf 123705863938193) (lf 9150666019036560490540) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 1103500666028621846) (lf 15369609413) (lf 15369609413)) (node (lf 2023669) (lf 7305631310497920057364) (lf 2023669) (lf 2023669)) (lf 1035933476472012864))) (node (node (node (lf 1188963496839159814) (lf 1117024658312331376) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102815948431523) (lf 15033172022) (lf 102815948431523) (lf 102815948431523)) (node (lf 1974477) (lf 7305541231908302716936) (lf 1974477) (lf 1974477)) (node (lf 3211553) (lf 891813892027105312) (lf 3211553) (lf 3211553))) (node (node (lf 10805715081) (lf 1080983764853276696) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 8855464088253328293964) (lf 11879686289) (lf 11879686289)) (node (lf 15101321435) (lf 6494019600652427411464) (lf 15101321435) (lf 15101321435)) (lf 9328574488)) (node (node (lf 18143888236565) (lf 8855464061865049227292) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 1103458883646619656) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045)) (lf 12080734260)) (node (node (lf 15235063971) (lf 8412580087702768582708) (lf 15235063971) (lf 15235063971)) (node (lf 15503843527) (lf 1103478676735262756) (lf 15503843527) (lf 15503843527)) (node (lf 8121147495) (lf 7010555462912068419604) (lf 8121147495) (lf 8121147495)) (lf 1117004865827602439))))) (node (node (node (node (node (lf 155653) (lf 1008922873824018516) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8265060178308352278580) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 1103500666968145956) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 7969849205141493235732) (lf 2023655) (lf 2023655))) (node (node (lf 221195) (lf 954848888546885656) (lf 221195) (lf 221195)) (node (lf 837764100167843978) (lf 16643981366) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1843345) (lf 666607513386516488) (lf 1843345) (lf 1843345)) (node (lf 3162407) (lf 7969885240535582031904) (lf 3162407) (lf 3162407))) (node (node (lf 1204243) (lf 1080987063388209176) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 9150666036628746534988) (lf 12953460881) (lf 12953460881)) (node (lf 1008928926708908190) (lf 8191120055436793167880) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 116557292929048)) (node (node (lf 15944663597068) (lf 7527082324569524437036) (lf 15944663597068) (lf 15944663597068)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 7453223273088327909388) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1026919680415924276))) (node (node (node (lf 1335431) (lf 15436177510) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 8486484157588052852788) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 134702523875376) (lf 120410282221763) (lf 120410282221763)) (node (lf 16510730430) (lf 6272631657866327261206) (lf 16510730430) (lf 16510730430))) (node (node (lf 112710479093893) (lf 918833285130780696) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 105565599039546) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547396) (lf 828744803935240200) (lf 48384216547396) (lf 48384216547396)) (node (lf 3309873) (lf 7453250308979743342630) (lf 3309873) (lf 3309873))) (node (node (lf 46732801187861) (lf 9150359765465805717532) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179428) (lf 8486529211176512684116) (lf 3557179428) (lf 3557179428)) (node (lf 6778806339) (lf 7305793433487435923464) (lf 6778806339) (lf 6778806339)) (lf 774704907143184412)) (node (node (lf 4228112407) (lf 1080958476085542956) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1103490769752735756) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 6124994653782087483412) (lf 62129856929871) (lf 62129856929871)) (lf 125353386082358))) (node (node (node (lf 4630618117) (lf 1026943869671735392) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 1008908577555300406) (lf 15503581351) (lf 15503581351)) (node (lf 15906480325) (lf 1103500668712976446) (lf 15906480325) (lf 15906480325)) (node (lf 3178765) (lf 765699900402040858) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 954865381221548056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 9150539929242110165056) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865689) (lf 6272613635771236352008) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178841) (lf 7231916403891613597738) (lf 3178841) (lf 3178841))) (node (node (lf 954862087519248516) (lf 1080949679992520732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 531454995955236886) (lf 131956428636256) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 57181383196708) (lf 7231790286609372577804) (lf 57181383196708) (lf 57181383196708)) (lf 810742500255236140)) (node (node (lf 53330676293657) (lf 125355869110316) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565911115702338) (lf 134700107366420) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175194349) (lf 855765297221812244) (lf 16175194349) (lf 16175194349)) (lf 1080966174479351866))) (node (node (node (lf 319495) (lf 1117018060974129252) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 1080976068271767606) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 134705073422430) (lf 13893198023) (lf 13893198023)) (node (lf 3211543) (lf 101166881308698) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 1035944469373550616) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 116561923440716) (lf 62126769446929) (lf 62126769446929)) (node (lf 51683154018330) (lf 8191093033839028895752) (lf 51683154018330) (lf 51683154018330)) (node (lf 3187075) (lf 122058139566174) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346057) (lf 123155772080156) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 9150666044325327929434) (lf 1564735) (lf 1564735)) (node (lf 135805726941383) (lf 855760899175301132) (lf 135805726941383) (lf 135805726941383)) (lf 1080958477897957420)) (node (node (lf 1008911880453079196) (lf 1035926877187260468) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 1103473178908606496) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023635) (lf 6272631656766815633428) (lf 2023635) (lf 2023635)) (lf 1116998270033264704)))) (node (node (node (node (lf 548875) (lf 116557561544788) (lf 548875) (lf 548875)) (node (lf 29140078338053) (lf 8265096207105371308084) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613961) (lf 134702523793446) (lf 1613961) (lf 1613961)) (node (lf 8121139304) (lf 1071938082557460500) (lf 8121139304) (lf 8121139304))) (node (node (lf 1400971) (lf 85769020735512) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1035951066443415606) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7010429355525432049672) (lf 1728595) (lf 1728595)) (node (lf 3309863) (lf 828753601907441700) (lf 3309863) (lf 3309863))) (node (node (lf 10134659219) (lf 1117018059967332376) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 53332622901280) (lf 7969786148149640167432) (lf 53332622901280) (lf 53332622901280)) (lf 119856096296984)) (node (node (lf 10738704532) (lf 8264952087519248678956) (lf 10738704532) (lf 10738704532)) (node (lf 35738289045536) (lf 1103489669972656136) (lf 35738289045536) (lf 35738289045536)) (node (lf 60480320978986) (lf 6494019602851450667020) (lf 60480320978986) (lf 60480320978986)) (lf 1116991672963498036))) (node (node (node (lf 1597579) (lf 16107266160) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 1008905279691817012) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982156300426) (lf 1103492971191943216) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 7526974222789667537028) (lf 1035926877187244056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 131953878499386) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 675614717875765256) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178821) (lf 882806693175001126) (lf 3178821) (lf 3178821))) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 8855473099850629562452) (lf 101716973740197) (lf 101716973740197)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779)) (lf 864776899690758172)) (node (node (lf 12819112095) (lf 8265006130714777223212) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1103464382010146836) (lf 14161584323) (lf 14161584323)) (node (lf 132507192058063) (lf 7010438369321756573716) (lf 132507192058063) (lf 132507192058063)) (lf 136348502523958))) (node (node (node (lf 9463472261) (lf 1080987064931844192) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1116994970222805046) (lf 11208532105) (lf 11208532105)) (node (lf 1062962225558880396) (lf 134703328591940) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3293453) (lf 909815090625380378) (lf 3293453) (lf 3293453))) (node (node (lf 1433745) (lf 12885426200) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248486494232) (lf 7305631303900850290696) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3211615) (lf 8781442906086034505770) (lf 3211615) (lf 3211615))) (node (node (lf 84022336846697872777953286) (lf 8412580074508629049372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711688377) (lf 131956697071716) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260004) (lf 8191020978444014092300) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 918828887084204043)) (node (node (lf 87046201075363972919820304) (lf 136350985551916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940565911115702276) (lf 1103473178237517846) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 132507124990128) (lf 999880487445151764) (lf 132507124990128) (lf 132507124990128)) (lf 954868683179196480))) (node (node (node (lf 1368199) (lf 1117019159478976519) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 1008922871206674486) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714439) (lf 630578716367486984) (lf 16040714439) (lf 16040714439)) (node (lf 3326231) (lf 7969732118148251156512) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 14630469656) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 9150539935839179931724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698561738) (lf 828753600028393480) (lf 14698561738) (lf 14698561738)) (node (lf 85770966892568) (lf 1071967769371410506) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 48930482233353) (lf 136349911810076) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576148511) (lf 1117015860944126048) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108016365720846534) (lf 76972793479180) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 98965375074356)) (node (node (lf 1335331) (lf 8412553066105004310580) (lf 1335331) (lf 1335331)) (node (lf 1468216364241534982) (lf 1103489671583268896) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1728691) (lf 7969741118750436147220) (lf 1728691) (lf 1728691)) (lf 1026932874287022156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009265149542484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 9150539922645040398388) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1103500667102363686) (lf 1663051) (lf 1663051)) (node (lf 136905708437688) (lf 101165136298006) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 42333143932933) (lf 864785690750451736) (lf 42333143932933) (lf 42333143932933)) (node (lf 26391299309580) (lf 1035953265466703926) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295916691) (lf 7969660047360073564168) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 7305676355290286866468) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 1117024657037197336) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8265123246295321624660) (lf 3959873587) (lf 3959873587)) (node (lf 15101321433) (lf 891813890416492552) (lf 15101321433) (lf 15101321433)) (lf 125353654517784)) (node (node (lf 1302559) (lf 9150395803058917769260) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 134699302060040) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177933) (lf 7305676342096147333132) (lf 16175177933) (lf 16175177933)) (lf 116557292929078))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8855464075059188760628) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 134703329247300) (lf 42336231399437) (lf 42336231399437)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 442392) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 1116994970223198266) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 765686706262458376) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439))) (node (node (lf 117108525670533) (lf 8855247889082935050268) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 9150666041026793046100) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15504007331) (lf 666609712409772044) (lf 15504007331) (lf 15504007331)) (lf 10470121500)) (node (node (lf 14966841503) (lf 9150503889449974857772) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1103475377126588436) (lf 15235342531) (lf 15235342531)) (node (lf 16040911023) (lf 7969669061156398088212) (lf 16040911023) (lf 16040911023)) (lf 918836587893719098))) (node (node (node (lf 13221601413) (lf 1117015860944044043) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 1026926274868150326) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 134703462809670) (lf 7449731147) (lf 7449731147)) (node (lf 3260687) (lf 792723697592205338) (lf 3260687) (lf 3260687))) (node (node (lf 1695883) (lf 1116998268757737496) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9150566950839874437184) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 720650714149552136) (lf 136904298930389) (lf 136904298930389)) (node (lf 3228009) (lf 909828291610361904) (lf 3228009) (lf 3228009))) (node (node (lf 86871553228934) (lf 9150503880653881835548) (lf 86871553228934) (lf 86871553228934)) (node (lf 34088820293674) (lf 16107044970) (lf 34088820293674) (lf 34088820293674)) (node (lf 1892455) (lf 5903633720499123699724) (lf 1892455) (lf 1892455)) (lf 981879286095626284)) (node (node (lf 123705863954589) (lf 8486529189186280128556) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 1103489670912180246) (lf 117111747289283) (lf 117111747289283)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059)) (lf 981890281211904064))) (node (node (node (lf 9739988966106397196292) (lf 136348502524010) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1080980466318344246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843407) (lf 6272523563778688778248) (lf 1843407) (lf 1843407)) (node (lf 3277083) (lf 828755800662294560) (lf 3277083) (lf 3277083))) (node (node (lf 10805715085) (lf 868376) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 9150566957436944203852) (lf 12953460911) (lf 12953460911)) (node (lf 12913153249393756454942) (lf 7969741112153366380552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 98965106622488)) (node (node (lf 85232590831888008332066826) (lf 8855446047466539712540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 1117018059967381604) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108016365720617126) (lf 828750301761896460) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 954862086377865268)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 134700912672800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007253) (lf 7969759133148945661972) (lf 2007253) (lf 2007253)) (lf 112159515033676)))) (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 12080463924) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979639883) (lf 134702523826218) (lf 58829979639883) (lf 58829979639883)) (node (lf 1999084) (lf 6493974572352735019030) (lf 1999084) (lf 1999084))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1080990361923141686) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 6051207670890045292552) (lf 1744981) (lf 1744981)) (node (lf 3178801) (lf 7453277329477995986980) (lf 3178801) (lf 3178801))) (node (node (lf 46732801122323) (lf 7822194192156302082076) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 8412724220483030745172) (lf 12550824099) (lf 12550824099)) (node (lf 123709958062240) (lf 101164197412872) (lf 123709958062240) (lf 123709958062240)) (lf 131950455947288)) (node (node (lf 6375612447) (lf 1008900880973873196) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 1103475376589717516) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906480301) (lf 7010555458514021908492) (lf 15906480301) (lf 15906480301)) (lf 1138742))) (node (node (node (lf 2483101701) (lf 1035947770391609434) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 1080962874132480052) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980293) (lf 16443179112) (lf 13758980293) (lf 13758980293)) (node (lf 3227913) (lf 101165136936982) (lf 3227913) (lf 3227913))) (node (node (lf 385031) (lf 126450682740760) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 9150503900445091135552) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 891787497707880456) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293511) (lf 909818391173873702) (lf 3293511) (lf 3293511))) (node (node (lf 954848892909928580) (lf 10469425180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296204436) (lf 136354072559706) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (lf 1035913685531148316)) (node (node (lf 35736342732825) (lf 954857686116761644) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1103489670777962516) (lf 1613893) (lf 1613893)) (node (lf 7584202856) (lf 747678904554307604) (lf 7584202856) (lf 7584202856)) (lf 1026922976333217803))) (node (node (node (lf 7231862348606289805445) (lf 125351439925259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 954875276826345526) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695947) (lf 1103512764146368586) (lf 1695947) (lf 1695947)) (node (lf 3195157) (lf 792726996127137818) (lf 3195157) (lf 3195157))) (node (node (lf 1433759) (lf 14227767320) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 9150611986836148224064) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 7010501413119470108680) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 108864000032838) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 954848890023739420) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155454634) (lf 8486529214475047567450) (lf 104466155454634) (lf 104466155454634)) (node (lf 61029808136231) (lf 747674506507796492) (lf 61029808136231) (lf 61029808136231)) (lf 1026915282369413164)) (node (node (lf 123708011454621) (lf 954862082686631988) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931077) (lf 134700241584150) (lf 13758931077) (lf 13758931077)) (node (lf 2007267) (lf 7453205263087864905748) (lf 2007267) (lf 2007267)) (lf 1035933476740448320))) (node (node (node (lf 1122437) (lf 774704900767711256) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 15301640246) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679505) (lf 7453115184498247565320) (lf 1679505) (lf 1679505)) (node (lf 3244321) (lf 972878685319921696) (lf 3244321) (lf 3244321))) (node (node (lf 1187977) (lf 1117012562409111576) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 9150611993433217990732) (lf 16174686381) (lf 16174686381)) (node (lf 15101321423) (lf 828755799051681800) (lf 15101321423) (lf 15101321423)) (lf 102263909990424)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 1103463281693196296) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642343) (lf 7453205258689818394636) (lf 66528037642343) (lf 66528037642343)) (lf 981883684142137396)) (node (node (lf 11476983971) (lf 8486367063997741006900) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 134702523777060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 7969786154746709934100) (lf 8121147447) (lf 8121147447)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286725) (lf 1008922874092453972) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8855355988668131672116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630345) (lf 134701181108260) (lf 1630345) (lf 1630345)) (node (lf 2039929) (lf 882786897804951572) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 10469212184) (lf 352267) (lf 352267)) (node (lf 837765199679471754) (lf 1035947767908483126) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974417) (lf 5903624711100845686792) (lf 1974417) (lf 1974417)) (node (lf 3211559) (lf 909815092638990368) (lf 3211559) (lf 3211559))) (node (node (lf 1543675923) (lf 1117015860944044056) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 119860995244116) (lf 16174817457) (lf 16174817457)) (node (lf 1843297) (lf 7010555456314998652936) (lf 1843297) (lf 1843297)) (lf 116557561364504)) (node (node (lf 17594132365324) (lf 7822230229749414133804) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356162593) (lf 1103478674856214536) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621361844068098150) (lf 738667311682322444) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1035926879670681652))) (node (node (node (lf 1597575) (lf 1106026) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 8855419039062914973748) (lf 15369412773) (lf 15369412773)) (node (lf 120410416439491) (lf 1103486374122078256) (lf 120410416439491) (lf 120410416439491)) (node (lf 16510599358) (lf 828752501456273430) (lf 16510599358) (lf 16510599358))) (node (node (lf 112711552835717) (lf 12080021528) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 9150449853951027707962) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216547348) (lf 7010438362724686807048) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351))) (node (node (lf 46732801122309) (lf 810733698457960476) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557179412) (lf 8855464092651374805076) (lf 3557179412) (lf 3557179412)) (node (lf 7181492323) (lf 7453376393276635529224) (lf 7181492323) (lf 7181492323)) (lf 810733704162213916)) (node (node (lf 6375596055) (lf 1116987273641377836) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1103492968776024076) (lf 5033746499) (lf 5033746499)) (node (lf 110620845065368920025317422) (lf 6272568606372032331796) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9329000502))) (node (node (node (lf 2483200005) (lf 1035951068658057312) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1026922976333217846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 134702925938750) (lf 13758931085) (lf 13758931085)) (node (lf 3195149) (lf 101165807435802) (lf 3195149) (lf 3195149))) (node (node (lf 1187979) (lf 12482723864) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 6493974564656153624584) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227993) (lf 7305703380186586021930) (lf 3227993) (lf 3227993))) (node (node (lf 1237015) (lf 1116978477548355612) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 136354475212896) (lf 12953526453) (lf 12953526453)) (node (lf 125909316706469) (lf 7305577262904345001996) (lf 125909316706469) (lf 125909316706469)) (lf 94567328563244)) (node (node (lf 53330676293649) (lf 126455380754476) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953868503918561476612) (lf 134700240945174) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132507192107185) (lf 891794094777647124) (lf 132507192107185) (lf 132507192107185)) (lf 1116994971498381370))) (node (node (node (lf 581639) (lf 1117018061242564708) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 1117004865827602486) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 134706147213416) (lf 14966972619) (lf 14966972619)) (node (lf 3227927) (lf 12348882970) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 116555346771992) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8265096220299510841420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033282596890) (lf 8781388844198808289288) (lf 50033282596890) (lf 50033282596890)) (node (lf 3219847) (lf 130854232637544) (lf 3219847) (lf 3219847))) (node (node (lf 18143619751945) (lf 125354795368476) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244535) (lf 8486529217773582450784) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941351) (lf 891789696731136012) (lf 135805726941351) (lf 135805726941351)) (lf 1116987274648551468)) (node (node (lf 8265006124671624773776) (lf 98963160481844) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289221) (lf 1103478676466827296) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023603) (lf 738671709728833556) (lf 2023603) (lf 2023603)) (lf 13691347020)))) (node (node (node (node (lf 286739) (lf 1080980466318344203) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8412670159695316156468) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237449) (lf 1103486373450989606) (lf 14564237449) (lf 14564237449)) (node (lf 8121139288) (lf 720658405899059222) (lf 8121139288) (lf 8121139288))) (node (node (lf 1663115) (lf 1116978477548142616) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 123152416636982) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 7231790284410349322248) (lf 6107603027) (lf 6107603027)) (node (lf 3326247) (lf 6494019616045590200356) (lf 3326247) (lf 3326247))) (node (node (lf 12013707411) (lf 1080990361923141656) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 14227947604) (lf 3691421747) (lf 3691421747)) (node (lf 6510329888) (lf 8191147077034557440008) (lf 6510329888) (lf 6510329888)) (lf 123154362794008)) (node (node (lf 10738704524) (lf 8412526040109193527340) (lf 10738704524) (lf 10738704524)) (node (lf 4362469408) (lf 1103490769484300296) (lf 4362469408) (lf 4362469408)) (node (lf 60480320782378) (lf 828755799320117260) (lf 60480320782378) (lf 60480320782378)) (lf 102263909990454))) (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 8855446060660679245876) (lf 125905692565637) (lf 125905692565637)) (node (lf 981896882577490058) (lf 1103500667773452336) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3227907) (lf 6494019608349008805910) (lf 3227907) (lf 3227907))) (node (node (lf 7527046280383705464964) (lf 1116991671687872536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 136351925076026) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 720650709317664776) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195205) (lf 891813892429758502) (lf 3195205) (lf 3195205))) (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 9150621005030519259220) (lf 101716973740181) (lf 101716973740181)) (node (lf 15369789635) (lf 8191264170624869285896) (lf 15369789635) (lf 15369789635)) (lf 918820095219302428)) (node (node (lf 14966595743) (lf 9150449846254446313516) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 1103469879568367636) (lf 15235326147) (lf 15235326147)) (node (lf 16175194319) (lf 7231799298206673846292) (lf 16175194319) (lf 16175194319)) (lf 136348770959414))) (node (node (node (lf 10000343173) (lf 1080987065200279648) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 954868679756480566) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 1103512763743715396) (lf 1695823) (lf 1695823)) (node (lf 3162383) (lf 972865486348091418) (lf 3162383) (lf 3162383))) (node (node (lf 1695889) (lf 1008911876090232856) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 12885770304) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248956297240) (lf 7453205256490795139080) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3244383) (lf 855785095679164458) (lf 3244383) (lf 3244383))) (node (node (lf 10256524826167014998022) (lf 8486367050803601473564) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261812) (lf 136354743648356) (lf 136352328261812) (lf 136352328261812)) (node (lf 1099004218327990436) (lf 666609717644263436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 918828891312324652)) (node (node (lf 87046201075363972919787536) (lf 9150566939844758159404) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931139) (lf 1103478675795738646) (lf 13758931139) (lf 13758931139)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947)) (lf 954868683447631936))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 1630343) (lf 1630343)) (node (lf 58827831861283) (lf 1026937269984591926) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 5903588682303826657288) (lf 16040845519) (lf 16040845519)) (node (lf 3162395) (lf 828753601639006240) (lf 3162395) (lf 3162395))) (node (node (lf 3288473609) (lf 15033171992) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 123158993305676) (lf 11879702701) (lf 11879702701)) (node (lf 122060489244874) (lf 7010510420318724866056) (lf 122060489244874) (lf 122060489244874)) (lf 85771235328024)) (node (node (lf 50029859676187) (lf 8412724189696705167388) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732417495893935505438) (lf 9150666047623862812768) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1108016365720846502) (lf 6051252709085342334988) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 837768496066019380)) (node (node (lf 2617548835) (lf 9150422829054728552500) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1103490771094913056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1108019663920054450) (lf 6494019607249497178132) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026932871938015243)))) (node (node (node (node (lf 1106053) (lf 14630871130) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 123157382692916) (lf 12148056227) (lf 12148056227)) (node (lf 50033081294923) (lf 134701315325990) (lf 50033081294923) (lf 50033081294923)) (node (lf 1121531563521802424) (lf 855766396733440022) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 42334217805837) (lf 954857684640038936) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 125351439925302) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698569923) (lf 666607518621007880) (lf 14698569923) (lf 14698569923)) (node (lf 3260715) (lf 7453250307880231714852) (lf 3260715) (lf 3260715))) (node (node (lf 945853788350218387) (lf 6641602571436743295004) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12550840499) (lf 8486484175180238897236) (lf 12550840499) (lf 12550840499)) (node (lf 123710025179297) (lf 909828288926007304) (lf 123710025179297) (lf 123710025179297)) (lf 126452897726488)) (node (node (lf 2214846491) (lf 864785690750533676) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 1103512759717183496) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175177901) (lf 7453250294686092181516) (lf 16175177901) (lf 16175177901)) (lf 116557561364534))) (node (node (node (lf 1089541) (lf 1008926172627337306) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 9150611980239078457396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167988804) (lf 134703463465030) (lf 5167988804) (lf 5167988804)) (node (lf 3326211) (lf 882806692101259286) (lf 3326211) (lf 3326211))) (node (node (lf 385041) (lf 119852807667736) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 9150666026733141884986) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109332) (lf 792708304429334536) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211591) (lf 101166210678822) (lf 3211591) (lf 3211591))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 123159932829786) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1035953273856082082) (lf 5903624713299868942348) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981870490002604060)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1103478675661520916) (lf 14161633475) (lf 14161633475)) (node (lf 1080995317645164718) (lf 675621314945531924) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 954865384912748602))) (node (node (node (lf 11074183301) (lf 1117015862219309152) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 1035933474257109046) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 1103512763877933126) (lf 6375989319) (lf 6375989319)) (node (lf 3293455) (lf 101166075904026) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 954875276826345496) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 6272631650169745866760) (lf 16711885013) (lf 16711885013)) (node (lf 3309929) (lf 882809992917844030) (lf 3309929) (lf 3309929))) (node (node (lf 10134634630) (lf 116558702215196) (lf 10134634630) (lf 10134634630)) (node (lf 34088820293658) (lf 16643981418) (lf 34088820293658) (lf 34088820293658)) (node (lf 61029942616135) (lf 6272568601973985820684) (lf 61029942616135) (lf 61029942616135)) (lf 1008900883591462956)) (node (node (lf 123708011454623) (lf 9150611975841031946284) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 1103490770423824406) (lf 125908377182403) (lf 125908377182403)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987)) (lf 1026926274868150283))) (node (node (node (lf 1188959098322862084) (lf 136348770959466) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96218878664867) (lf 1117009263874179126) (lf 96218878664867) (lf 96218878664867)) (node (lf 1974479) (lf 6493884492663606050824) (lf 1974479) (lf 1974479)) (node (lf 3293467) (lf 765699904562872352) (lf 3293467) (lf 3293467))) (node (node (lf 11879456909) (lf 16107044888) (lf 11879456909) (lf 11879456909)) (node (lf 16174686383) (lf 9150593979034708475980) (lf 16174686383) (lf 16174686383)) (node (lf 1576312102422429726) (lf 8191102041038283653128) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 98965375057944)) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 9150666049822886068324) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12080701492)) (node (node (lf 11476967587) (lf 8043645206227906461748) (lf 11476967587) (lf 11476967587)) (node (lf 13893165251) (lf 1103473179177041956) (lf 13893165251) (lf 13893165251)) (node (lf 2007221) (lf 765693307493105684) (lf 2007221) (lf 2007221)) (lf 1080976068271767563)))) (node (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 131953475846196) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 1103500667370799146) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577716415) (lf 828750302432985110) (lf 16577716415) (lf 16577716415))) (node (node (lf 81000834017453136398098442) (lf 1026915279751708696) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 131948912394294) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972369429) (lf 6124994647185017716744) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211569) (lf 792723701350400036) (lf 3211569) (lf 3211569))) (node (node (lf 29139004497941) (lf 94568469331996) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 8486511196778003169364) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 1071957875511640072) (lf 1859683) (lf 1859683)) (lf 131950724382744)) (node (node (lf 2080595991) (lf 1026915279751790636) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 1103478675124649996) (lf 106115221553312) (lf 106115221553312)) (node (lf 1080994217999302828) (lf 792710507210866700) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 119856096297014))) (node (node (node (lf 4630585349) (lf 119856096428122) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1116991671688314932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906480331) (lf 134706147819630) (lf 15906480331) (lf 15906480331)) (node (lf 3260681) (lf 972859989864153110) (lf 3260681) (lf 3260681))) (node (node (lf 385055) (lf 7113981976) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 116561118134336) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 909801896485797896) (lf 1777753) (lf 1777753)) (node (lf 3342663) (lf 8781559997477323096102) (lf 3342663) (lf 3342663))) (node (node (lf 954862087519248530) (lf 1026906483658768412) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 57181383442500) (lf 6493920523659648335884) (lf 57181383442500) (lf 57181383442500)) (lf 85771235967004)) (node (node (lf 53328528777241) (lf 8855392013067104190508) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 1103490770289606676) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129789796400) (lf 765693303332225044) (lf 62129789796400) (lf 62129789796400)) (lf 1026922978950807610))) (node (node (node (lf 1105927) (lf 125353654567012) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 13690830902) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695943) (lf 1103503968992739416) (lf 1695943) (lf 1695943)) (node (lf 3227925) (lf 101166478606362) (lf 3227925) (lf 3227925))) (node (node (lf 1695903) (lf 981901273039798296) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 7305649318299359805448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935))) (node (node (lf 48929945346069) (lf 8855392004271011168284) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752216242) (lf 9150612001129799385178) (lf 12752216242) (lf 12752216242)) (node (lf 131407143526599) (lf 765688905285713932) (lf 131407143526599) (lf 131407143526599)) (lf 1035922481624170540)) (node (node (lf 123708011454609) (lf 12080037940) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369674949) (lf 134701985955866) (lf 15369674949) (lf 15369674949)) (node (lf 2007251) (lf 7969714097152671875092) (lf 2007251) (lf 2007251)) (lf 105562445267008))) (node (node (node (lf 1187977) (lf 810733698323546136) (lf 1187977) (lf 1187977)) (node (lf 6862972516324592599178) (lf 15435874358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079629) (lf 8190984947447971807240) (lf 16175079629) (lf 16175079629)) (node (lf 3277089) (lf 101165808025632) (lf 3277089) (lf 3277089))) (node (node (lf 11879587985) (lf 1026943867054456856) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 8855473095452583051340) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101321375) (lf 7010528434717234380808) (lf 15101321375) (lf 15101321375)) (lf 105562444922904)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 1103464381204840456) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 7969714092754625363980) (lf 66528037642341) (lf 66528037642341)) (lf 1008905281637974068)) (node (node (lf 12013854883) (lf 864790091615698996) (lf 12013854883) (lf 12013854883)) (node (lf 1630405) (lf 1103489671851704356) (lf 1630405) (lf 1630405)) (node (lf 7986798647) (lf 855785094202769428) (lf 7986798647) (lf 7986798647)) (lf 14228185172))))) (node (node (node (node (node (lf 548869) (lf 1026937272601968724) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9150503893848021368884) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 1103512761596231716) (lf 14564253833) (lf 14564253833)) (node (lf 66528440295513) (lf 909808495569223700) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 614411) (lf 1026906483658555416) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1080983764853276726) (lf 1417261) (lf 1417261)) (node (lf 16175079569) (lf 6493920521460625080328) (lf 16175079569) (lf 16175079569)) (node (lf 3227943) (lf 972865487422292000) (lf 3227943) (lf 3227943))) (node (node (lf 1812111379) (lf 1035953265466703896) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 123159530176596) (lf 16174686353) (lf 16174686353)) (node (lf 53332690018337) (lf 7305703361494888349704) (lf 53332690018337) (lf 53332690018337)) (lf 1105944)) (node (node (lf 88521223348365) (lf 98967589650476) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584112) (lf 134702523547656) (lf 4362584112) (lf 4362584112)) (node (lf 61030076604459) (lf 6272640659568023879692) (lf 61030076604459) (lf 61030076604459)) (lf 98965375500340))) (node (node (node (lf 1204363) (lf 1138794) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 8412724202890844700724) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 1103489672657010736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973728446) (lf 7969732112650693017622) (lf 15973728446) (lf 15973728446))) (node (node (lf 112711552966797) (lf 1008905279020367896) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 9150503897146556252218) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734747664404) (lf 7305586267904576503816) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277119) (lf 8781442903887011250214) (lf 3277119) (lf 3277119))) (node (node (lf 83417800140907063963435012) (lf 7527082315773431414812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 29140413874196) (lf 9150611997831264501844) (lf 29140413874196) (lf 29140413874196)) (node (lf 7181459523) (lf 7969885227341442498568) (lf 7181459523) (lf 7181459523)) (lf 85771235541020)) (node (node (lf 6375858207) (lf 9150422824656682041388) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 134699570495500) (lf 13356277955) (lf 13356277955)) (node (lf 13503521126143398363182) (lf 6493929535256949604372) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 131950455947318))) (node (node (node (lf 4630683653) (lf 123154362876000) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 102261695397942) (lf 11879637157) (lf 11879637157)) (node (lf 15906480269) (lf 1103500669115629636) (lf 15906480269) (lf 15906480269)) (node (lf 3244301) (lf 855771894291628058) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 1116994970222805016) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (node (lf 1549304248956297300) (lf 828750301493461000) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3277145) (lf 7453277332776530870314) (lf 3277145) (lf 3277145))) (node (node (lf 30238247673875) (lf 9150422815860589019164) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184565) (lf 126459138850916) (lf 136902151184565) (lf 136902151184565)) (node (lf 130307497435301) (lf 7453151215494289850380) (lf 130307497435301) (lf 130307497435301)) (lf 837764098019508268)) (node (node (lf 87045020344130017658339344) (lf 11543593004) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940561512599404548) (lf 1103469879702585366) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194289) (lf 909808493555564564) (lf 16175194289) (lf 16175194289)) (lf 918839882200645643))) (node (node (node (lf 1122439) (lf 126453166194790) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 14227767350) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (node (lf 3277079) (lf 118754235842586) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 1080980466318344216) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678124) (lf 8486457149184428113996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14899962066) (lf 6272640657369000624136) (lf 14899962066) (lf 14899962066)) (node (lf 85771235328007) (lf 909835983359918150) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 48930482233365) (lf 126454307012636) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356244527) (lf 9150612004428334268512) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143297191) (lf 909804095509053452) (lf 131407143297191) (lf 131407143297191)) (lf 1116987274916986924)) (node (node (lf 1008911880453079184) (lf 1080962874132054068) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 134702523744288) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 6272640663966070390804) (lf 1859795) (lf 1859795)) (lf 981896878281670732)))) (node (node (node (node (lf 548883) (lf 1080980468130512980) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 8486457135990288580660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777801) (lf 1103489671985922086) (lf 1777801) (lf 1777801)) (node (lf 8121024600) (lf 765694402843852822) (lf 8121024600) (lf 8121024600))) (node (node (lf 1155085) (lf 810742494416699416) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1080987063388209206) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 7305577260705321746440) (lf 14698586323) (lf 14698586323)) (node (lf 3162411) (lf 828755800930730020) (lf 3162411) (lf 3162411))) (node (node (lf 14161191059) (lf 1117019159478976536) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (node (lf 53332622901280) (lf 8781442887394336833544) (lf 53332622901280) (lf 53332622901280)) (lf 123154631229464)) (node (node (lf 10537304204) (lf 810742498040643628) (lf 10537304204) (lf 10537304204)) (node (lf 106115691389105) (lf 1103492968507588616) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830449360938) (lf 7010528436916257636364) (lf 58830449360938) (lf 58830449360938)) (lf 105562444922934))) (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 9150593965840568942644) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982089117834) (lf 1103503966308384816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3252619) (lf 828755799991205910) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980976582794) (lf 112155286749208) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 8486529196882861523002) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 738665108095582216) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227973) (lf 909828290939273254) (lf 3227973) (lf 3227973))) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 1080980466318524500) (lf 99517816152213) (lf 99517816152213)) (node (lf 15369789603) (lf 972852293282758664) (lf 15369789603) (lf 15369789603)) (lf 954848892238331932)) (node (node (lf 12819095703) (lf 7822338316140471222316) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1103472078591655956) (lf 13624729795) (lf 13624729795)) (node (lf 16175194287) (lf 7305586274501646270484) (lf 16175194287) (lf 16175194287)) (lf 864793392365174842))) (node (node (node (lf 10000375941) (lf 1117015860944044039) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 12885426230) (lf 11879637129) (lf 11879637129)) (node (lf 5302214727) (lf 1103492972668338246) (lf 5302214727) (lf 5302214727)) (node (lf 3211535) (lf 87967909806106) (lf 3211535) (lf 3211535))) (node (node (lf 1302667) (lf 1026926274868150296) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987481624) (lf 7969714090555602108424) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3318163) (lf 909828291207708714) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 864776897476165660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 8781316788803793485836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954857688331354156)) (node (node (lf 87046201075363972785569808) (lf 1008900881645305900) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14295802051) (lf 134702523662358) (lf 14295802051) (lf 14295802051)) (node (lf 974931) (lf 6125039689778361270292) (lf 974931) (lf 974931)) (lf 12886007872))) (node (node (node (lf 1122313) (lf 1117019160754192486) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1035944469373550646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695949) (lf 6051162634893771505672) (lf 1695949) (lf 1695949)) (node (lf 3195163) (lf 7969741125347505913888) (lf 3195163) (lf 3195163))) (node (node (lf 3288604689) (lf 15301640216) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 125358016593996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 7305658325498614562824) (lf 1826911) (lf 1826911)) (lf 94567060045848)) (node (node (lf 50031738724379) (lf 8486511165991677591580) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893667069982) (lf 1035953265735155812) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1071983720075411622) (lf 6125039685380314759180) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864790093830291508)) (node (node (lf 2885984291) (lf 7527136372163099492404) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558381068294) (lf 1103492970118201376) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 2040053) (lf 828755799856988180) (lf 2040053) (lf 2040053)) (lf 1035940073810214988)))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 125356405981236) (lf 15369281699) (lf 15369281699)) (node (lf 58829040083011) (lf 1103512761730449446) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905573990584) (lf 972859988789903382) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 80999653353768227677749252) (lf 11543085080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299260428) (lf 1080989262411497526) (lf 26391299260428) (lf 26391299260428)) (node (lf 14698569875) (lf 675614712641273864) (lf 14698569875) (lf 14698569875)) (node (lf 3309867) (lf 765702103586127908) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 774704901438930972) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8855419056655101018196) (lf 12148170915) (lf 12148170915)) (node (lf 15101321377) (lf 972878683709308936) (lf 15101321377) (lf 15101321377)) (lf 9060565016)) (node (node (lf 2214846487) (lf 954857684640120876) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 1103463281961631756) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676941) (lf 765688909446594572) (lf 15906676941) (lf 15906676941)) (lf 442375))) (node (node (node (lf 872488965) (lf 1026940570868416602) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8855473082258443518004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167988748) (lf 134703731900490) (lf 5167988748) (lf 5167988748)) (node (lf 3178761) (lf 891813891356016662) (lf 3178761) (lf 3178761))) (node (node (lf 647185) (lf 123151745204248) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 7822338327135587500096) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 101164196773896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975))) (node (node (lf 117110136283269) (lf 918820090991263772) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 125358956118106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (lf 1008892087766876188)) (node (node (lf 35736342749209) (lf 8043735273822407524396) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235375299) (lf 134702523645972) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 720657306387431444) (lf 1974385) (lf 1974385)) (lf 12483387450))) (node (node (node (lf 13221666949) (lf 1035953267681312868) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 105560230330422) (lf 12416491657) (lf 12416491657)) (node (lf 7449731143) (lf 1103500669518282826) (lf 7449731143) (lf 7449731143)) (node (lf 3326223) (lf 765703198936973338) (lf 3326223) (lf 3326223))) (node (node (lf 1433735) (lf 13690830872) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1008911876761583680) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 6493992579054663139336) (lf 16711950553) (lf 16711950553)) (node (lf 3342697) (lf 891817192172601406) (lf 3342697) (lf 3342697))) (node (node (lf 10604437638) (lf 8412670146501176623132) (lf 10604437638) (lf 10604437638)) (node (lf 32438948806682) (lf 136355548954736) (lf 32438948806682) (lf 32438948806682)) (node (lf 61029942616103) (lf 720652908340920332) (lf 61029942616103) (lf 61029942616103)) (lf 1008900883859898412)) (node (node (lf 106113677893777) (lf 1116987273641803820) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295867589) (lf 1103492969447112726) (lf 14295867589) (lf 14295867589)) (node (lf 64877763379250) (lf 7010483405318030360596) (lf 64877763379250) (lf 64877763379250)) (lf 1026926277485690944))) (node (node (node (lf 1188963496369373188) (lf 1117024658043895920) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102816082665643) (lf 14630469686) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843405) (lf 7010393326728413020168) (lf 1843405) (lf 1843405)) (node (lf 3178785) (lf 882806692772347936) (lf 3178785) (lf 3178785))) (node (node (lf 1187981) (lf 16643981336) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 8486529206778466173004) (lf 12953460909) (lf 12953460909)) (node (lf 123710025195727) (lf 8781397851398063046664) (lf 123710025195727) (lf 123710025195727)) (lf 9060139032)) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 1117019159479009382) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941)) (lf 12080021515)) (node (node (lf 12013838499) (lf 8265006135112823734324) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1103475378200330276) (lf 15503777987) (lf 15503777987)) (node (lf 2023543) (lf 828759098391920660) (lf 2023543) (lf 2023543)) (lf 1080976070084001868)))) (node (node (node (node (lf 1138823) (lf 15436144742) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 136351522422836) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 134701583761450) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040845503) (lf 7969714098252183502870) (lf 16040845503) (lf 16040845503))) (node (node (lf 95118293082253) (lf 1116987273641295896) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 136347495776310) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 6272568599774962565128) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244337) (lf 6494019617145101828134) (lf 3244337) (lf 3244337))) (node (node (lf 46731190542357) (lf 8264916049926136627228) (lf 46731190542357) (lf 46731190542357)) (node (lf 837768498751226002) (lf 8855446078252865290324) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6913040483) (lf 7305766411889671651336) (lf 6913040483) (lf 6913040483)) (lf 136348502523928)) (node (node (lf 4228112411) (lf 1035922479140749356) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 134702523580428) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 675621309711040532) (lf 1957999) (lf 1957999)) (lf 123154362794038))) (node (node (node (lf 1409392645) (lf 1080983766665396314) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 9150666023434607001652) (lf 11745419427) (lf 11745419427)) (node (lf 13758980237) (lf 1103489673596534846) (lf 13758980237) (lf 13758980237)) (node (lf 3293449) (lf 738678302235164698) (lf 3293449) (lf 3293449))) (node (node (lf 647199) (lf 131948911968280) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 8043735284817523802176) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 972852292208508936) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195211) (lf 828759099868315690) (lf 3195211) (lf 3195211))) (node (node (lf 954862087049461892) (lf 1035913683047727132) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 531458844581576742) (lf 126458870415456) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 57181383442468) (lf 828743704692031500) (lf 57181383442468) (lf 57181383442468)) (lf 1080949681804935196)) (node (node (lf 53330676293661) (lf 9150539918246993887276) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 1103492969312894996) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584202800) (lf 792714901499101204) (lf 7584202800) (lf 7584202800)) (lf 1035930178205564986))) (node (node (node (lf 73735) (lf 1080989263955099748) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 1035940071326974006) (lf 96768164659336) (lf 96768164659336)) (node (lf 1827023) (lf 134704670769240) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 855777391849848858) (lf 3326229) (lf 3326229))) (node (node (lf 1695919) (lf 1008922871206674456) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 1116998268758081600) (lf 35737416622125) (lf 35737416622125)) (node (lf 51683154083914) (lf 7453223270889304653832) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342703) (lf 111063023288394) (lf 3342703) (lf 3342703))) (node (node (lf 18143619768329) (lf 9150539909450900865052) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752216234) (lf 9150621008329054142554) (lf 12752216234) (lf 12752216234)) (node (lf 131407143526567) (lf 792710503452590092) (lf 131407143526567) (lf 131407143526567)) (lf 94565113888779)) (node (node (lf 864779649745649808) (lf 1008905279020384308) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295801989) (lf 134703328296986) (lf 14295801989) (lf 14295801989)) (node (lf 2007219) (lf 8191075026037589147668) (lf 2007219) (lf 2007219)) (lf 1080969473014235200))) (node (node (node (lf 1138699) (lf 85765531074584) (lf 1138699) (lf 1138699)) (node (lf 783720904639398026) (lf 868406) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101173905) (lf 8781280757807751200776) (lf 15101173905) (lf 15101173905)) (node (lf 3195173) (lf 7969876233336327274528) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 1035951066443415576) (lf 1319057) (lf 1319057)) (node (lf 132504104607917) (lf 9150621000632472748108) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070927) (lf 7305676339897124077576) (lf 14967070927) (lf 14967070927)) (lf 112159246352408)) (node (node (lf 18143888187405) (lf 1116978477548781596) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 1103469878763061256) (lf 12819325087) (lf 12819325087)) (node (lf 13282196226605860044900) (lf 720652913172807692) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1008905281906409524)) (node (node (lf 15235080355) (lf 9150449850652492824628) (lf 15235080355) (lf 15235080355)) (node (lf 14564253893) (lf 1103490771363348516) (lf 14564253893) (lf 14564253893)) (node (lf 2040055) (lf 909828289731313684) (lf 2040055) (lf 2040055)) (lf 14228217940))))))
set_option maxRecDepth 524288 in
private def p28677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3df2800c1952001402e30086109e6f022c79b4f3180aa3cc2213c08d084d02c604480b0815b0224056454b8be2152a19bc5f5066d0ce62fa83389dfb01ac77e4429811a10a2216c08d085909160358244850b022c142427d811609f213fc08b04fd3c160458f048507022c14144b58be612d2055c089015502a604480a8815f0224057415380d2054a2a4c5f10a9115462f885508a9b17c42a6454f8be2153a25dc5f3097512de2f984b6896717cc25944b98be612e219ac5f506690cee2fa833a866717d419950098c023d0278ec5f51e393bb60358eeca00f0b647d7468f8d1e09c2802c5970c353e960b581c880e33e94038500383523dce0348f72a003020c083817902e13ffe085815580d205527fec4470c353d8630d8597068a08c20a8c06902a1376e6ed817b02f2351a6edcd7b02fa376a34ec2b701de0e14172415780d206a40ab46918d3a1a425adc19f00c60cf45ad4f178a2e3c5a330c6e30cc23f4a28ac1ad0a2a07821fdc06d07f51a9607f81e686e30b040cf83511ec20dc4343c6870dc21a92360c6a90d8119b6371866c9eff3d841348f7e9ff70204074828f0082025a7fcc02f07d105460d481509fef06a40704f0780620fa2329c08b1e0d08de03182368187194c0614ff582023fce22e80e09fe304047f7c45f01c1190e321809a9fdb0bd40704feb870a071a7f4c0f703213f9e35986368d7f19bc35a464f81861afc3274fe5820203827c3cf8701853f8e15d8f609fc304047ef46bf8dca1afa7efc08b058e0382215c08d0855193602f80c30c9a1b8c31b8075000a3d8a35bc30101c11946061864d0ca21b8c37086370d6e3f7c1f5442f811a10ba7eec19f01063f727efc00700e91a2e19e868a9fbb042419e8f889fb711ec0704fd9806e026a349c63b0d253f5e076844f0c5d3f5607684550ab218ba32bc65701853f3e02f8fce9fa7017c0af814c8c5f017c3174fd18c9a030a7e7c0c30c9a1b8c31b80749ec73d8c11b407980be01e431b86e30cc205327e3c05f1f8d3f3631d869e9f97057c0758fc980be01e27e3c03b00e13f160af80eb056a1a2a7c7c05f007a01ca7b8c38505d51a2e02f8f8f0d9e1a2c11a800d000a3dc27c7c05f0c7e19a47c74f879f0e08ea353c6db0d4d3f0e33286709ef3004c0618f790c551a5e36786969f83042c7dfc0690362054a357c6e10d5d3ef60858fac8d7b1aa435e46438c86030a7ddc64f0185049e01c805f01d605e4039865b024d3e967d281c69f7318ec3234b5b8212052a137c35104dd2bde5ad841915ed256e042826e8c971a5c367864a91cb239408e812112b52396472812311153ede2468fb58986129232ac65501853c9e18783248d1f1a3c79382e49f670c3c1ab4fb183b60e6a7adc0f31eb5196e32d86e50c713ebe23080e08c6703c43194fad80d206bc0a84fab861e0c8a7d4c6e30d1d3e9e37086869f4b19ec31dc6e10c753e2603080c31f12053a34dc69b05d53e8e07f8fa18a32079a7cfc6910d3a0ba2322c6e50c893d7e7af82e89f2f1b943484f879f0e1a1a7c2c0631f2d1a0e0ca817b01860264321c64d0dc6190a319c089009602a2314c6830d1618a431986370d763e127cec651018518be061864d0ca218a431786370d6e3e167c2807487db030c1f686511f371b8435b4f998d161b3c35d4f9783e208da7cac1af1f2701a40ab4f91874a0fca7c7c0710006052a7c6c09705ca191434ec6e50d393e2e046845b01c1199637086649f1319947c3c6e10ca11a8e31986a29f0b001c1f64f5b8112061c7ad4f838dc619827bbc0611eed3e060388f5d81863d7431b46738db619ca7bfcf2905c93db67b686829efb06740a54f7b8dc61a0a337c6e50cdd1ace37186b29ef31b943274f7782123dd606186510c5e19940a64f7382160542333c6670db61a227b8c14b00e23dbe3308f6d8dc618da7b5c6791ed31b9432d428181160a027b3c6330d153d9629085889ec71a2c06186330ca90a0616882809ec307c411a4f5f81861a6c7aec6e30c993d6e02780a89eb312c409f4f57844a3cb27aac5a90c4507fe2f983d7096507f60fe81ff0bd93d4e2ff86138bde0d2c30946118bde13543084f51837a142a7a7c16f03013d362f786129e9707dc0194f4983860e227a3c1bf07113d162ff86229e8703fc1ce4f418bde184279fc35d06be0c6c13f4f3d805a00bc29a4f3b814207640c64f398bb6186a0e0c2e303820e3279bc2cf04fd3cd61ae8361011607d4168827e9e670ddc1ae4f31865e043409c4f13875e3c4a797c08d08c60ebc2174f2d8bea0d141994afd821604e257ccaf915fa15dc2be8afe95fb2c0c2bc8afc95f32bec57c857b15ed3cae1748f298d063c9e371869a9e4b11a40d885029e47033406e81e09e431ae478fc6db0ccd3c7618a833283f3034c06c803283ef07dc0fc85ec9e3711b40704f19821e126278bc45f1e2b06b428141e981f206a40f041e383d203240f1461789ae185a30ac5ef0bfe1852789c08d08c6109a788c5f5044a1542787c08d075210ec22d84269e1b08bc10d80329e1717ec262860c9e13106426f4f0785a60a02782c1fb04f93c0e20c858c9e03166c30d4eff8832139277ec5671dd93bee239848301c13be65a184bf161d3bde2fd860c9deb124424980329de71834778c5d106453bbe189836506a53bb60fd82cf0489) (q (ReplayFast.packedGroup 6 0x21228a3c4bf215d1c1638287951e1620128a2c4190b113a267488e23067a3a228a1c4c1225936ae0448117031d3696046913c8ee7369476883911b551cbe39787730dea048c3824773823e04743b9472f8dda1c94090872e9da3367c698817b1b4136966d283511b3d3a8e0138017027538c613484191da238c419e8ea2a283148413484190b1d44fe044818c9ca702240458d591ca20a2c729513d891e13aa895c089011644aa89dc595055536f6044808b1aba390c0bf8dbca27300dc840c44f210144ae17b82aa9c8f08741564dc3811235d66e1912b1bae05f46ba4dc39b86391a89bc5f50c351b6e01b80731f721b6a89ac795097e1e82899c365071144c601380cf02a544be25f8ef6a25b12342524dc39b8605fc6b1512b82f205ec6a0512982fa35f2893c0530159449613483528403080410185eca24717b41018360a24302141598654a23f0404244511d810e114436b511b8582069c7ce511981d203bc636511781ea0a64056511581fa444e0d580e0a22303f4887c1ad01c144360d582cb07260e02885c48d09c144262be8542a20f14842a051059dda097a881d0f106c144061708386a1ff35240b18d30a1fb0a244ad50fb89ba1072325c28b0c951a663548698a1f3015409f464b812e192c4ad50f78ace091287ac19d021205c2879cfb9012d40960239024a1e3022c16880e0a1df1284264465b8942196c03950ed820a0424699465b8cb604a2875c447015a165424450e98c5618e27bac0611ee93f0e0ce81711f860532343c1ef051a256a1b7c2bd03e20cf411e868706dd1a4615982e50d22256a873c2b303de0a2413850e588ae15541f950e3812a10e2151c2a321c303d405650dfa0820e7286ec51f0a7d436e1a5861482870874199413d8286006409e50d987b2152286bc5e70a91435624781fea1a7123c25950d181ee1222867c0f7015943367a085e10a95432e1868322a19317a42a750c7891e12d2862c31506c1430e24784b8a18308ac19c50bf860a172a85ec3dd097542ee112833aa17313bc27350b783b60e6285ac36306b942ce1858324a1630c141ce50af894a42b62e7860ca157070c28850a9826612e2853c52f0a5a00ca852c48f09d91ade17886b6a14716bc07041d983b2074c07050a1826a0ce284fc2e1052542761128332a1370f74259509986c60e2284bc2d3212b07d413f5093810e021484550918bee1832847c2f7072d423630e835c890f117c24380e0a11714842c7508980c61aec7cd8f671f3a002411b5087810e114c36b5085811203cc070508380a602aa840c3a520ff0fcc83ecfe700e941ee0d680ff1fdd41e603086e31e42053a83bc17f012d41d601e907381da01d2321c0e90866010c3215071807a0fcc7f38072a0df41bc66680e51af541be07580e718f541b602580aaa0d70b342e3906988c216d2833c59b089540de04b9037039141961c2819900e1418e0d1833d02953e7e14481ef1f3d41862ec861a8ac700ec03a455d8aba158c2f6505f872a3d6e7ad8187009e0a8c14f903d20bb17cc30d5039834240e21d9c3b3076217b282dc4430c3541667b6823696b70cf45ad86670469405615190149f3316b431042399f3208e282bc1ab0701415603481af01c1414e28b81e6a0a33ee404c4ff780d23fda827c0db03bd41362e38308a0970afc7ce50498b92186a823c4db02e941160d98380a087164c30d5041859606cc7f8503f83663c6a81ec13b02860434199503b87420faa81cc4551ec5401e0d78069200d40de3228678a06b0ad42ab85b90b493c6e16c8f1a9f333e641f850338cba191a818c665029940be1898354a05b17bc30d4f2b856a155c2dc8f2b046d40ae34686bd07dd40a629d8210a04f00b41185025894204a280cd0190701408e1a78380a04307dc118501f9eda3f8a80ec63b00e9406e2fa85ef0699406616c8620a02f11741fd5015888e02b2809c19d02120532808c2d9201f11ac0704f9f85663e7c1384f3987b2165c79c8548a01b0d3c1c183809feb18ec0394fdd81ee111405640a981ee02a2347c085051207bc34746938d2601d21d6c3ad075617b27ecc6371f060532152c2a50c353f5e0748041051e3e327eac23b1fa73e641f94f7f80c63dfa7e8c1a11eed1a3e159868e9f1b02047c646438102190a7b1c0631ec53e1e0318f868d07039c3414fc5810e3f5a7c8c2b51fa918a6032862886e3018c1b8426f810a09ba7b8c2b71ee11b961608fdc8dc711447c84127820e049a370c06d1fe91b7e0cb8fd28dbb065c7e246db81023f6230bc5ef0c2d01d602f807480ef017c03b407380be01ca0b8c08302e108d603182348137020404d4271810a09c20b9c08302e505d6041817487df01941f740978102025a1f5c06507d50fce03283f287e301941f8423980c608e211ec063047908ee031823a829f01840a7414d80c205320a5c06102951076043841c8133020404c409d81020272139c08504e518b6370862c8da71b8436946c58dc21b12340c6e10d011976370865c8daf1b8c7e846a98d521b7a36ac6a90dad1b4635486d08d931aa436446b18d521ac2367c6cf0db91b1e36786d48d5b1b6c363467d8db619f2315c6e50c5519fe37286ac8c6b1b9433f40138c6a004a318c631002518b631680128c5718ac009407181d6017c0384fe380c63f8a7bec10900c2) (ReplayFast.packedGroup 6 0x368e383806d00d601a40af81651b4636bc2ac8db48fb3211438a87d90386143a89ac06d00d616a42b950d986ee0e6a3e5c419086d1c0e381880303861f2a73cc06d00d2019c71b8d1302be39e2864c5990456432419950bf80da01ac82cc52b0ae13fe67a285ff071e3d327bbc2b51ec518a631482369ec3179c2f582049eab07b4767c2c3046d3b2e06e80cd03cd19d61a8828b0cea05c4001800d0c9519d633a86730d2e19241378005012d3b1626e81748c970acc325414f833a04240a74ec3876e17b2760c2bb04793afe0fd827e9d3f068c0a74e9987ce01542a74e9388ce0edc2144e918bf62a02747ce8f1d22221c09089569d23047409188e09d1f22a4497811f14192246448809510fd3a3604a81849d1317fc7a04e638b52397e30186209cbb405c2084e5b89aa07fa72bc5210a7939562e784a49ca714fc728c5cd0c1538c60d590f09c5b06340c5804f0159388e29585489bf30c6409783389be3168429285889bdb166c05382aa9bcf0f441f080329bc700647fc4d9b9d423abc2c38eb6902b20540484d918112022c2cc822b05592056044808b05ee201610e82a68f43087419d479d87ba10421b4d05900e902463db80910ea21dcc399869b06d205bc8a9808b1cb90da68a5881481231e6c18980910d36023404583690ece1e846d28841100a1fec3ce8874900b21d43b382691b4a21042f98089224a0d5c1b1816f0e82063c30d8397026a165c16e878b10ca083414847a181220da43b3879b0626204c3d0880510ea09a48928363176621bc30186230b3e162c28e852110ca36362cb90d8976717f429285d6904f180c7aa480b86c6188a402c08d0916123427588408f4302441b487670f36034c062848910ea09a4189869b0f42201416e8290900b0e5c1b183528f43024443a80910ff6204c3b3869b011200ac00b808b04d21e8485f85910b9221941f483c11d860a3c6c847a18112022c2e387a1051e36323d0c08b1d7d1cde04684e888fb18047a643698d360d562ff8f4c81231e6c3a8809122621a6c1b487a108fa0c4c044873702de0d5c6b08e1305160a341aa8e631caa0cf41238e588e6f1e846d2881488fb369439b873520ba17ec34d808d011611f4396879d0e7911f623e85970e7e1ce42be860a8f431d44048869b06d21ccc3d0826906260224013801701160d5c6c6817d027637ba3d0c80b0bf6183426187188e0b0f0429e436986d21c123cec26908323b3a382c773100a1c3c2618ef70f410dae2c8861a86d31dcc0468089011617cc6d28835031e04d41b4884904d23b3c20c90050fd10da63bf8017011600a44218231041a3a3c1348848812302441b4836b0e0a3c2c37647058112063c08b81351e163c9c37a436b86d21414897870486d314143938369226a1e5437c808906d606d40c6436b8a1613bc0468089031e13a408b91430f390da6044818f026a2eca048c79b22621a6c3a8808d011201fc0458f0b104e0c4c13491251cba38bc6c68ecf06d60da4048817b1eee1144286478d844a152a3b5cdd51b8205ec69f469b869620cc34d878d0ed61d426ccc1210649364e046848b091a13ac3a94d8f822e451a3b5c2f70ed5362e2de859f0c451dae6af808901160aac1538599040e1dac1a28fab0f11361e26884b28ed7081c3b54d818bf6182a3b5c3451b0217ec7d5876a9b03182c2be881c8f1b1a6c1a588330112022c3c687470bf6357c3e1860b0afa0bdc3de8d6384420a9a6afc08901160bfc89d4d55861a04741924d51861a0c923c8c089031d1a6e34d87b68ee702248a4469b869620cc898808901160d143b9913f072a0e443c88bb30d3639425d9c76b1b563c9a34dc345227e0e541c8879101a20234044807f011600a434d8d511766357c1478d55067a361a6afce2d067a3a7a5d9c24504a22eca6a8c08901163b041478d8e9767154c0cf83691aa236546aa8d8b1b2e31cc0308fc501da364c2b38d990b722eca6a8c553051e01047168cf91d8e018407290811d8a159c76590870c6e01d25d9c4530b4e1b3c32a469b868a44fc1ca83910f220e0c068808d0112022c0148bb31d223a247118d811d2a3a340cf8369048a094403080e91d2e154c66a8fc51d26159c74c85b9210e1a6a5d9cbb31f563c2c37a4bb3850e005c01482310be2092489f81db072202240138f61031e1fa409f8da51c611e46044826917660d446cd8790976709a46af87919f561e1a3b9c345050e44c40448027002e00a409c9155072a0e44399877304d21e445d98d631abe1cbc72985f304923d846a880950fe52ece0138017027202240b783511bce35041458df88f2309a43d2477387220e54013801702720a1c044808b00521dcc3b586f9023a2ecc69d8ded012a0a3c3c88f611bc51dce0138017027202240458e5102de45446f38d3b051e1dca6f3c72f1b4a1c2c08e877a8ee71dcc6f88de3067a09246f34e519aba383c72d8e5f067a0a3c72b82491ca145563998345004e005c09c8dbd22a709a44134dbf9b9a05ec69b4d63811234cc145828d1b7e094c6dc4d519aa2356c19e8d62a2a302240458d8b02fa37b26cdc28d0512366a6afc089051a0a246af514f8a4214fa8a6c2691b79452e0468dd189f213a26dec08b1b7a452c0bd817d1ba1452e6de8089011634ec0bc8d70a293076c0c64e31811a022c3d088351c62))) (q (q (ReplayFast.packedGroup 6 0x153e2a7827ea47b131446e523b891a2cea91cc6cf0d75153e297854ea46f0f0425152358bf21832857c121215d46d68da8588a46708348a752318bb2176c2b551bba37611e4916522f8bca17a42b5522d88b610aa8ddd1bb0b261fb23fad22d14d91fb63fa84670fd948b61868e8f064948ae36386baa45317541935227882610d2912c37f09ce488e2f18624a44312f4744521f897e28a290ec305072d1b4e3698f9ca43717a479a51cfa39e0c9a90cc329064a17542e884a70a76182a7f6c3071fd9229e0df81bb114d485e2ff8620a42b127419252138bfe484626b8f40a41f0144058520d841a432a761c3b51d85482e1e08434a413025421b520789161292902c0950529480e02880aaa4033d1c50551ff85ba0aa28fecd511521478e17d91e2a3f7048c8fcc3250baa129a8fbc0f7015547d61038322a3e709948f8d06d055d47be24b84e6a3db179479951eb811e0aba8f4c3c10951479e09190aea3cb0ebc2318428a3c70884154474b8e9618928f0c1bf037623f28efc12d0065477622d842ea3b706f428848cf919e252a445c1bf111542a61f290a8a3b312fc59e51d79dee2a728eac1211f6d474e08b8324a39b00bc00e813ea37b0edc8e64203840646f28e8c3d91c45473e2ea84a4a39b0ea42a451cb8afa183a8e4d1530c15471e1ec91aea38b06fc0c251c38a3e15dc29e51ad85ee46b28e0c6010ad5153e0fa854ea37f048c8a351bd83ea152a8ddc4e70bba186a8dcc1231aa146de09184a4a36b174c19251b382460c928d8c123065146be1108550a35b088415748cf837a233a8d5c1c310f946a60fd82cf0509469e201856ea34b17fc31251a3837e2b828d0c4a50baa0c928cfc4bf098222b28cec1bf0a2119d615b8674a06f039c81b4f8d81d23e328bdc57922f5192e074864aa237018c88d4fa581d63e921b7c1a306dd41e60d2907896b70b045ad4f1b81123c6a8b2c10722c9026e020809aa2cf018c8b34ec583423b12875c0f721d5445616591149f8704247e15077807e41da137c2bd04dd3dc60778f708dc70194371412782ca049a88cc0ed223143762bb90dca1ef0b5c87b5093868a42ea80ac0f720293c1618a835a90c30b3c78247b18f621fc4056485b885610a424783a909711fd62158429076a139a3f8c01b003a09fc06f84288fdb18842f184e68fab156c31447c788b610a23ddc4e70bd60d823d8c0cb019a09fc01884288eef11b416980e08ebf00c4122474b8bca0d6a1abc7770e960d5a3accf4d1e8215b42b583ff049215323a5c087010210da1abc087010202141ab85990b22165c3f887f50e9616346f8858f0b3e20842e986030c460a4c1b182e10f8e44943d843578ebe020404287ed0b36164c3ac886110b60a4c17087d50106021c042858d1be2163c2cf88210ba6180c311835706ee1eea3afd0930ebe166c8ce5093810a020410682948ebf424c3af519da1261fc23d8c3770f61466e3008612a333135425985e31e81465e2f48570a32b057c2b9519381da18a28c8c31506b9463e1d083eea31b03dc057518b85121a728c4c46705a616d2314d0710c513b060f88ec0955f15f42bd8aaea2530f048834e4d8782438a6b4cd69225239328c3cb2d07822bfa78dc06701e23c6a836c0f120d9461624784e6a30717b41d691818a6600ca79bc1fb1e6d45fe0f98244a2fb020c084819d1ef145ee2fc860aa2f30c342eb4ecf8ab63b3a8bbc48d0945448634282368d2f256c34b9120a2eb12642f64d6982fe05e46b45173832e45c6082814ca2df06940a6516d85c20e328b5c1a30ae545a60b28039032e01c27facff50cf5459e04281f10c55459601f817d025135e601f80e71af1211689a8844a2c70cf436e409b851e026a8b0c2691ddd3dd607682b50dae3dd431b800300e5457e0f88f628d0f0aec3434f8585763e128aec87705c21f828adc5950c3545661c08d1ea2af05840cb81cca2ab008400a85f50be604fa8a9c5d106494546295854a8d07020c341457385821a2a2b7c5730bc215ba819ce3502be39da724d04904c535e60bf90329acb3594724817d1af135960bf81791ac944d63019134995b32b46428c6702f6320a656d15118da05f4656515182fe05e4635513b80261af41f95033813240cc094507f8b2610a2838c011000a41fa715c5910a910f1e1e38dd78cfe18e26d8c2ff07391f6603480670fb136be2cc861a9b5b04842544da3874241c2679cfcd05d1143e2ff850f1e813346035806900ce33cc715815f1cdd332668b816119451f663cf87d9191201a4033815919451f66034879f00ce331a3cfc79f02be05946d4479f9baa056c70e47158b8e098a386c43d0c35143e25e850f0a121c32287c50f0e2a070c40b47158bfe184c3e7450f8a1e035406385ff06aa184c0f38349097a019c668871509aa1e7a38ac06700da332c669806b198215640348c990dee1c5419e85730c3e3322287c4bd1b461f64287870c8fb312f41aa83490bfe184c26a8da30f3f1e7c28788028f3f008400a813f01aa031c0f3806d00d61dd40908dd91bc2373c2ac87d90ae601ac0348ddf1b42373c30f8dd7067a142c3cf4da3804200541aa834909aa04fc06a80c70bfe184c0f384bd01b201b403480eb1b461f6489a870702be05946d78409091236b4218803d210201d46d88639087e19146988ed10131) (ReplayFast.packedGroup 6 0x23e444c82e10a120e1c27783632349237646e8631162e0b844db462d8c5a293c18683251196048455e462d9e723a2425e92c716b212348bb84a5077618b25accb0f16b2299a93ed2d124f7014c0c75277840e432a938c2490ae149a62f28f4ca47b10646f8522385c216f290dc01b005a4a6a90acf39258e29e418683250646045c10392d123ab0f842a650858bd6125c926801b25353bfe8ef92c70efe17c42f6928709ce0c7493b8de7254643e42a64b0da58e1644101854b061647d257fc59707b2486a08dc77f1e72046c0fc8aff142628bc8cf87b095ff1dfc08d8f3903f22bfc50484bf0f612bfe50a81f983f21fc61bb922283f31fc45688f39023607e43f88b5713962bfc54147b18a2214240da84ef031a1eec3d884e890d7119421447f182363ce43bf9289161a21ac25f87f11dfd3f0e08b818a9dff12fc950486b90d63be45338abd16b32bfc4da4b0da5121dfc947860d1df22b1c53c89c115ff0c34170927090d71fc477b8a4c8fe3454c08b92d10316006c0da924d071217ac1b184eb0fe20d7a0fcd2c70b2238ac10183e107a217ac18d831d03f2214e21484ea8237046c50f811b142a1dfc504884f897e4af2316c54d044e4b5a293cef713cd13c6277850882373ce4293811a877b48545d9411b96762c3408d8b5515e2106421a84a124f90496120857082372c342469177094a045c08d812523aa213c4e5848d0776214c0bb834f15062ecc57f8eff077a3c2404184ef09e24b140b885e50ce218b485f86210c4a062c0c785b10b660dfc842462d90d618b257fcfc315fd214e18592c4909f12343bf8177069e2bd4429884f13a22d641de8f0903424b140b8830b06464b4c33851d5961a12348bb83bb153e0c3486592690a3a14ac2eb85fd16ed2c363bf8b108a4f149c59a8b0d097e3bdc53b4fc38a5649ea586c77f166a29a491e8ef68a53130c85745279e722c3429384bf22ee0eec25f92c724d23bca293cb4115da4a3c4e0848d1dfe020c0bb834f23aa3f0c53c830d0bae0c8c19283430a52082c0318526a5bb13bc31252db8b22454296bc11725a12c363bf92d7161a299c1868323040e49e41dd92c70a994b662c88550a5af1dfc57148d591aa18c60e1838c8a4f3c242eb8eff0342149c08386308c5b18b410490caa5ab42b425152d3841218b2318c1710ce618c2962d24d00364b425accaf5258a2d6477f8b6aa5a3062c0c780f301594b3e2c88202a59b089c2a852cb8a5e14b48ae52c98bf617e453752c78bd214bc926529b827e4a6a962cb59091a2c82961c02d09324a1a953d0b306b54666953915c94a300a4926477f87ba29423bec77f0efa4572101d24d04060d82528d19914a14b062ff837725163d14236850324ef033c93b52bf88ca119c90b4a5194a20c5409a92bb844a0ce2528ca512576287c52892bda566183295dd2a5143d4ae629285a10b154ade51792b5a51e1832959c5fb13b94ac606d837f1e7d4abe1fb92ada45a0ee2955c0c701b21222954d0910bd94a9e06b827ea54b285494fc4c511494a6e951835d253306ac0c55297815a0642528c3dd14a14a561ae835f011642ca93ed27d06494a0e045835ea4fb0c3454151df818a033c0f3913ea2bb4934859c31b063a00ca528d297216613bc52885ff0a1e4574943929b097204cc09680d308ca11a40fc91df0771457679c8a512166179c94181b306ee140c74480cd095a079c0c880ad00a21532528ca5122b9488e1af835d0116179494a4a519e7242cc2778a5109164a0c1b181b306ee488c94f8adf15a63c2455d5223a546045c192830d24f942ce94485f1244612e408b812d02664a942ff91a5242e4a1c1be9299216617b2952d22322b949ae8f6928aa2bb12e408b915d064949261bb8398a2bb0c349248a828ecb45743b252238bc64a2c911837f24d63a2425692a291e723cc20c88d6a4fb0e240e188b2a4d7179c93e926b150549f62f1928b14a249f494fd2a1098a232a93ed289253e131447a927d112d4a8e0c5818f01e6079a950cef7149d4a7e2f18ef7253e0d8c312529f870e2a041708998a3bb47742254a5194a212e408b929d9aa229e294dcf150a0644fc93b4a51a5060ddc52852998a5a14ac0fc85b494a3179c1b1928924d62a3c4cd910114a14a5e2479185097213fc27581171e7210a401890b324994a561bb8f3f25270d7c948c2d30c454a3e2fd8a78a51b037c281528b86ee1892944c5f106d54a1e2f8831b0a5e17b2942c1d707354a0e2f5835ca50312f425d52758916175493a527f9e6a153293ec2e124920e1c2f590b4a3bf179c297852d23be12e293dd1f50a99486e2a4921b0aa149e620c8434a4ef036c0d98f3ea3a3165c8e85275a3a612e2939c20d219629fa938c325071a045c0da818aa4df167c2df526d812a4712931c2e124c549ae8659269840e1532933c2e10b7d49864dd8ac124c22ca2932c52b0a99460e3019182a4c706fc1c6526185c215ec2e0525f851e0ca292ec4c511e5496e1069108a4b30f8c92bc5970a9149569068a8ca4a706fc285525187521f1a921c20d2485493e29985eca49b0d841ae82d104fd492e25e860ca49312cc25c84bd022e454a921c32724861502923c1171aa1491629782170a95454e8a9860c843314bc10c854aa4870eec08b84b8a483123c02c923f80aa12e28dec5912379)) (q (ReplayFast.packedGroup 6 0x211e25e91d3096921164228b1f0e061484050830b0bd6490c58a8b12908b1c0c0508315253e4af2381c98313961c0c58f852101420c2c2f592428e07028418a8fda81431c0c4e080a10e0629323f0c5312301049629981248a7f3cd419c40a181421f8458f92a5097a04d425d83bb22f604d419c82070e0628ec528908522122112050c7031476294429f8a2b108e2144050453f963e1f84381853f13064ada29fc5210e0604d419c82070a7e15e42be884a938f0f4c25c484b826a0ce451d8a51210a2116422884a90a304d484283388fc31c0c4c18a2f0e06260c58f81350672214451d8a5121091c0e38189c70fc12c5626288968e071c0c58a84c50fc22c7c44b84bd041a0ca48839143822e450a4d0cef713412c563f08b150e051f86381915d0fc24a7a8aec7030fc24af24ddc20d06520c8c08b85d3137612e28a1c3bb09751c0e4c187e10e063f6a891d0cb15051f8658f813506721f8451d8a51044608548918ef70f324212891c4bd098a12d43838ef4a13317ec53b47e1826a0cd41a281350672088c10a8983147629448428a51004a1c7c3f09199038642641ad5085844608548138ef5079e12e2813c215044600ca807c2d905aa15ba7edc983143d363e8658a74963f028408d8b1f16792d662fd8a7a963f2c7c08d80a1161212fc08d8b2f9dee29ea58fc0a102362c764c18b4c94bb16a473190410b951a5e503920d14c916f68a785bd0512263a1d8c2b30d2d02863f883b1014229344e040a181420ec450a484f9dee277a1d8c3b114ba12fc4278b159de60834589cef71331213e05083b1109e2972586c4a106512bfe10689ca94bb260c0508a1f0e072a0c90689ca8763028450483b1041a26d21d8d0cb14cd028605083b10e064ad44fac4c311d91c0e050898316890ec658380a1814217d44c1870320860ec457f912f14ee22cc4fa8a5c95ff2cec47b89f515e12b9626288da8e070ec44c18703225e12fc8e58a808e072b4447b81c316ae45b44e543b19306299c46d8f0b1621028618a924d0046006c8c8837d14a217d4050861b0b260ec438140a18bea046c0508ac18b3a186a050c3151e6a493401183611e6e46441bf898921e202840c680f901fa097a55fd28501c12ade08d8b3c949b08348658a78947700b49264a2389aa3a224c5d1a51316140a4e3d273138d288610690dc93fb0c7492649f780aa409a4fac4c10efd23e626088f893770eec2a049b7a24649324d7c4232165260e3f88982931f14842c5498b9e8a11b48d2498989fe108427449838eb2477c74484d513060c749588fa30405260e90d924c920711bc7ed48d580da403a466c0310931228e10683229013142c27790992349200e0908d508f630834894477f878245da3acc34906a918c69268361005a00c424c82008407062c0c6804f027d07e62048e2a8237046c0fc877f040628221d8d0cf20f6063208dc11b040607e450a420384060ec48c8837f062a4b3c1b08f37249a008c79a870309fe440c03e911f04bd046e57f863102360ec491087b08c6318c496385f1062a464479a83630672045c9678759100612f42608e8911ed200e40189cb070e0b845ab48038bfe200690385ec8eb31fc43ac84c111951d661d882030f611c0e3f684e88c63181408d83151e6a2c321d8cf3925121dfc0fc83b102361c0c5158a211406282c516848d2582262c31889f68e074b04381898f147627f4933859f1d12485c25e84f08e0728242ff8703131228944fa92670b3e1684511852b0eb11c0e50e870313de260c170838d0386228a381c48d13e6261c318d2671e12167c277921687630c547ab83b116820ec418a81fb14a21dfc318880316262b9458f92cb083208946f88339163a04ac2a686031bce0f44961463187622cd431883b10e060c541128339022e20048428fb7113520067db88cc8e070c5479a8339022e3edc48143b1862a3d5c318831503f629443bf85f10e0620045ac89bb10122b04965926724c2167c301856d0ad617b412083b090031dfc59784bf23ad1c0e318831503f629443bf91430e062d6440089b7157e4b2c933859f0b422c5430182250ada0ce42a682410256379a381d1430c621dfc6c78703135e2adc17088d48e070c540fd8a510efe10641128a4d0e06265c7858894949b293478588c88e071dfc170843507760e342a687032595450e3bf8b0f1b1f18c45acc315044a2c366c783388c631fc43188315161a2db44e8908515b118c618a8f570c621dfc5ac8b1915a6450c47d43b18762457290ac11302a918c618a86311eae1dfc5ac8b3115be24448a1c4c1215518c618a8f570c61237630186228c630c543bf91430c622c344df4631a2861dfc3188b5911d118c68a188dd062a1dfc5868ac305c218c28a1d14316b2236420c831503f6294421a83bb25564b2c93f5143862a089419c81172285237618a877f11ba2c3459948dd862a07ec5288b5910ee244c96584c111ba45da842c2e1070e3bfe1b1919096b30c545864b1788ca10aa586c349213923761dd8899844a1532101c3150b2e080a316cf690d69143e79a833283f704c4117833883f30c840fc850f258e184c1a590db0bca3cd492683610a9a07ec20682608a1f046c3bf85ff0c5a42142738eff09de143a316c11b242a1dfc74484bd161a18b456288dd113223e609091a09133) (ReplayFast.packedGroup 6 0x7340cc8afd071e385257ecfc11c251b1657e8c96828b12ac258840b0706141424d8197028a015c0bd80e726464c6c36281cca2af455c362c67b0d8a1322991c17b02ee04e4085931d2635385657e8e14a6430e9422783f2a63f00dc039531d82d6058464b531b81ce32fc70b8037032e057c7fa81cc895712ac950c4d1096912ae0da80e7081605fc0bd808f0706141425584931906372401b816b00e618f433e9157039a3b440c981529b4f06c47c94c879b4e4a8464353199b3e057c641469183de0a24348468f9a7a34dc3478d3a825304140cb815902fe00fc09481cca62f3ab419e8ed6a62b4a8c0d4818aa627013409f508981f2079a5b2cb65164612fc5b84f5588c60ebc1fd46d58aae3d5434686d50b01002e84483f3001600447b149499292070c0df88849293232c0de8948a6230edc27584e70a9a48e61d4886aa2e348e42d2434380c2018c1a15121a2ce4482332c66522e14c3e27c84e699e703b46798074a61b0b5c8bf530b8b5215aa984c0591e0e08c2983c05904614c161a48225260749a419943b78bce139c27583b710d51b2e44b89ca89e713cc0b9866f0d95464e77a84b2a277102c12f50d18ace1042105c20b1f553b6e17f839a9b0710fc86848099d1212f440446c184ce0a346c1441d8ab6155c76d40bb856a464a04ec3a5089e0194043819d0cae3eec3608f970c8a10744ad816f013902e606080bb017244ea980c6bd00254a7e01c810702f203ac0b9929f00e54bfe22a903a9fdf03ec03381b31fdd4bf622783a507d5196e01c865a9b4f05940af8da6a5f74be44178799102e3c2c38352f98eea1c1c74484d50ffa04846a887989c4f057c71352dd86c64b7297bcf392555388e1ee85991c4542362f285e3211a139a97ac4d919513f4e22b81ed1fa54bce06c80d70b2a16d2978c81725e242442628706a5e317fc41752ef80d6019c1828262a5db0f7471552eb824612a2974c15b02b2334a874d0e900e94b9e2ca82ff0b954b9605582aea5c717cc2f684ad067145ce0ac9172a5c3029c83352df8b3246ba78dc1b31e35026e074809aa0ef039c83b42198b320862818c15d20613dfe1358f7e9fa3020c7e8525fa0fa0faa7e9c55b1fa63b3a17ed25f07190bbe17e82ef01c14b5e1109150a5a7134428d52cf8c0616cc31152cb8b22297441352c78a9249146f352c581fe3eba851c1dd1c0116b62d690a2a5871234960c11f09494ade16691109c030dec1bc80e08f1b14ac3c64d179c02345c0ad8e3888970224046844aa56b023427550a98112031406790a8a563178c2f2811481e303c405652a182ca0564650529f8cde18e22b2c5650bd94a6e0ed8190a3330f9c8cc4f6b80ae04fa74dc2ad055e0bc4142429184d20a42094cf6b02513a5604583609b07360c74d828b1d294a462c8854a999f02346674e1f83660d72526cb3b149a2d52667c3a9006532a66548ddd1926057c6d94ca9999e32a40b28e1e999f05640ad8cce947b28f44c952878b0e09c21dac3b5084d29462f585e914a14a160c581a9022949fe24b927389ce21ac275526190962cea92ac03900e5490e1879124947b27b41348a3ca437152c2f4852d0a5e0ce4903c12b0065475e18b8319006546661ea91989fbb014c7ee4f7580c63dd28e9c2d70489466609a91819bf20ce418b8032a2bb04d419d4fdb9fb62b42858cef5006604b425a410d821a043c2f64a43861e0c3452150a983ce0622842c1d901c2027c0c64fdb957a130c4654f3b892a10a259cc015004a019c03683e908212c7e01389a0912f26d42618896935f17ac85489ae946f15e42be8a368b1f099c2c74b1d8bc612ca589c1170651163e209858e935f17ac6d289af09d5046e318811a956f0f5c25d4a51877242ca08dc11b014217cc30d84770b39293620c8af0823718c408d4a3b891a2ce2515c3452161046e08d89cf2396046a4f2d0270665273e748860c93130f04578411b8236262418a830b143e2c441918325041a048444f49a1802e04fc3c849898142179490849838c02484227bc34b0c2d108652880a1249a3cec01180e1084213dc274485186fe0d723bfc37d0b5e188a08dc8470236176434bc61b0b3a18c624080a08237211c4288983023626fc3bf89b282372144423898302360c84588877f0d2d046e42888471306046c4c4877f0c62281a4c4ca130c6317d43184983a4220282439c52122f1214608d8b3b24260282427c3450731212e2468b10908f11dc05047ed8aee16842de447f86fa4a441ad447188fe11c4070411b8142294427c835d249a4894274837d00461fb479d898901c10286050811b156d1df61dd84108eab13144774703861a211c77b411b8e06046c0508a7b1e1623ba38bd29f165d1c0e08d8b1d01431c5c05083150e0628ac92a89ce8e071c5c050831d063617ac58f8703097a12d4259813307761df442587550eae26823becb1f014217ac38184bd096a04cc2598717062a0c6c1e7877c908b15f454747038e062c7c290871701420c2c2f5924313811c0e05083150e2e213c381471781420c7418d85eb1306211458f8851097a12d4259813310e613141e787170e3242ca439c87510e626861e7803290a30284422885113ca0c2c191820d1341279642888451306275c58f80a10bd626ea428c84501420c544c18a3d1dee2792425c20d220d)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc35a86bb0c8a3d9c3008f8508321b0426e8c7d19ea09241268ce301363432360c089196231ac124824d195e026c65a4601811a022c6598d0309ba332a137c089011615bc124824d054e1d9c13786010b0e1a1e6398cd5051e33e2300cc7f1a1e0a3c672426f811a02240458c7b0d823402094cc8f04de04a4300861f0d0d33761a88d1e825332ec0468128999713a442046879976022c67f801f0056005c68f929506a21f12300c08b19fe02346928d2b0b0e21d2137c6011e9a18048cd83491996154c65d808b19fe03440678017005233bc2b881f11f0a17a43428f970d0e3374118828706c209bc8ac4687811633fc0f88cbb011231e406880cf051a1a1c137834f22b1332e0458cff011209341248d07054e33741448750991f034406780c5004e00a4411883306aa348c833834b0692054c1228ca719de155c6958d29191e332c24081e6991f009c00b815902c2323c7ac8d269a53022c67f81f10576033c0138153194e32ec0468d25018a2d6c37e84811a3e079c387861f199634a40e284511fa1419e40e85771055348e0448c79011a349400b80291a4610cc3f2881d0a7633741a49067046104a6274812910814cfe018802f063d493e301924ea67b1254275533b897a2ada99cc2ad01ea02aa99bc21d05510c46188811906494cd645088b1024621fa998c3771abe024295bca37146215ec51947938be617d43c986f702421da255fc6b30d850bbe1778abe91db4adc47684a12662048499a85f111de3946728853ca66b17bc47b53339fce4bf2998c5ef0bea287c2fa932f8986229295bd2b70bde17cc99784c516214cbe2f988daa56f17cc58385f311b64adc47685ef0bea059c61d8bf303b60d3298dc1db0a354ade2f985f5256e4c6c2618955023a2822996c1ed056a08da995cfe700ed4ca62828488a64f11041f453258822420e07b844521054c8e1fe8c4aa63717bc2fa8a1f0bde17cc588812312d524364ba8123164124262f885ef0be64c6a483c5f12646130c9928481121a241c2bd8908a64b130c25f88ff0af223f2991c5f10be62c2c2bc8b0891ff12fc26188fea63b257c0908934921b2b942be857912194c6e5938b330aee2cb2595c57712152436261890c964716bc2e54ae58be217cc572857b0afa2c8a572c5f10be62c942bc8b2a91db17bc2f985f511da287c98d8b1091db2b9426185f111da23bc2be88f491db2b9426184bf090223b2572c5f10be62c242be8b0f09022b94583531b824223da96bc4c311dd4ade2f985f5114a221409188daa3ff17740699165a56a140a76cceb51c760cf476c51578af6182a80ec34524393f560d6926a9f9b0d94777838704ce47fa7e0c365070d3ef608680329017167c4054eeb841a394a774c27906c13b9e0768fc69daf013c0584ebd844216641574ebb844216642a54eb987c612ca753c46d256d39861a6825c9c8b017c7224e4f857e0aec1598ea69c8b01840328ca69c730e1415b8fd6895712ac7e34e33a42e41047a240f1809603c270ac051219d1b162cc92d68543385415086c48a470a3c00880070d0a191431a809b0422148c1df853c9c4f165c2a84e19821e139a70bc08b05a64b1270ac17f0d89356e0bf81791ab5384e76b85591d513846160823a9c1f108c1dc4dd98ab20b047ea4dcb810a020c73047d588ae1f521e3c03d074610cc1e38dc981ca01d26e2c5b508da18926ddc2d3050936d670086249b3f03fc28d4d6189a63d0268ccd191d763b9c2ad8eea9a33346475c85551d7934662ac85571dd133866708d449937326c69c4d0b9a9237240bd8ddc99c337640bd8dc4993736ec0bd8dce8d8b35cc0bc8d60854305f4722414582fe05f472740bd90ca1d9c106878a807f06d4047818d007d01c6240859c807f039c205803f096201c43628cc9036a146c02b80bd070614142f98ce1050e186c6858c9b05420cc465f839b027206cc01380211df60514158819505ca1a860e5867d0d41342e0738041012e192433e81cb032a0512664ccc902d6057c71c4ce1807e12c425785f303fe0f742408ac0997f32fc0b5815f1c6532fe65f8ca09937326c0b58e26997f05846854c9b99c2058464d4c93805a04e257ec037012d1b1605e81b5011e063444244cf821205ca038c1b5007e12c47e0851a807f102c0da8071007e059c268851b099e32a20e7c4dd1a3104a669484dd1a4900fe073840b017a01c424d8505070604a401f81b5039e19ec32e916509a2146c2678c96807f14141c180e700e200fc05e81651fea073a038c40b011e4a6c05e86c5006e01c457e81950336372a57ec0e7081602f4047929b0d8a00dc1c185050396407433d40718706213c28984cf1b66367c0b5819500e1213e0cb815f00e11b160da92d30a26133c362478182be36d2362cc931902058444244cf8a2606c425a849302a512ae7e682e4828b4c7465f815f1c2d02f60da80bd109e12ac25880bd025e102c24d81b50a3606cc0bd850502a60e0c98d8145068a384a0a2c0e702c2455a05ec1b5095612c428d845f00ae05fc0bd80e708160e0c282849b028a4c8c362839b03663ef464b8e111c2e4c7c31e863f0cfa1ab435181cd099e02f41ee84831c320b9414582eb051e383c2be83290f0243c2362c5050706039c20584ab00ae12c49918145036a146c0bd81770d8a4c7c31e83830cfa) (ReplayFast.packedGroup 6 0x24204ec52b01a2033c1c08ebb01a203144138308812702e42f880c501a2024c03f809d06d60c2204ec07f0d4e046a049c0b90b3201fc06980d1019e022404591ad1d760bec2f485e10b6a0d841c0862280ff02e4049809d04d601fc1bb826b036e022c16f8e8906aa095c20683610a8b17a42a642df81a200a412287ad0f1649dc73041f99aca338203fc0b90126027413581b701a200a4122825f040e01fc3d690cb0f1501fe05c86c101260274135837703f20d3c0688029048a033c046807f004e022c74481530c9619cc3ae868705be341c6848cf9196a33a4650844f057607c40ce8f6285bf391405c8537011a01fc04582df05160b842a28cb31a02327c2bf819d089e1b4a343c08d011201fc0458c7318f631e46358c7518e231a40f8844f033a3dda339c0890d0e19cc63c855918e11a1e683855919d119ce72280d301a2023403f808b0a8a15542ac8ce719e232c464e8cf705160acc227819d0b6a16dc7af45459c8a02340458d2519fe32ec6778ca7057607c4145819d02121d844ad83b10d2a106c339817484d7022475e869a83f30344014809d048a024c0db83770f1e1dbc18691f504bd027604980b9013a09b4360869b04d61a6c1bb87e30e920d5412481f884db180c82c426b811609441b0926906ee1f8a04ec0b90a56024c1b186030ad615c42d486c1013a09441aa887922021d9a04ec0b90126034406783830a56180c2b585a90ae21b041c081b7013a0d54124875103f30224045868703f231bc1448c7483f30a2c1468cd6813b022404587ad0f1621e43b382e119f231d414690ca812702e4046808900fe022c36686e303f21ba43d688750fc64a0c89887c50a8a0d9465c8cfd18ee34846828ca504d609a413680e9089e0e940ce8109013a030c7bc84190ce6024c0b947458b22172a0fcc0b90dc607e22a2c08b19fe337465d41f99e8a46941aa8e890bfe1b3406980d1019e03140468089004e005c9828745049241642da859120a607e42a2844b09aa04fc0c4872f0fca3244633843319191d16068802904be091420492648dc7034c06888331d120d547a282570dc610342c892650b691cde12885708dc7095c866840d0aa11b36044808b2506358c04846c18112022c6b1411b84de046a05cc0b90b1220ca353c37705ee024234dc0d1019e02441c046758bca465a2c4c40f1d110db669b853b1a8504a62f184ea817302e409480d100520914046808b06da19d4678858919ee1554433436d86da19d62ac882286db009c06780d1005209141b6815319390db60688029048a19d467a861f0116339c6588ced06a20af40ce8109011a33c4227808918e2019406780c500fe4bf435a86b91f3619bc3538f9d02e20db407381770706077c6604675996206740468cf1074a113c26e84f50d9a3e6c1f5458999ce161c67b41cf82f6072208dd283211e024205cc5530252022c05c81cf023621d433a8589211e0d7c04845898b12219233ac87510ca154c13785898fc64a0c3e28065011a022403f808b0f5a44c41b28c771a4232e46528cfd089e0e94084826d07e61ad431580430082441a137c08b04dd046e0458355023609be1af869a82370d54744808b02360d6c2f592b51d12469406785131315046e067802702a60c842a9808d00fe022c137824d04a61edc2c48cb31a0233f408d8ce719aa067c22781ed05823d8a2c4c08d0112162463b8d21197232946768cdb074a042415d81f1008244822c4c08d06a232c465e8c97089e0e941f6c33d1bb109be2a98065011a01fc325826f0b1234146848cb5057a067c22783a507d916262a9864b04de033c0138153018a022400b89832016079c09f81890e5e32046418c8518ce322c0ce817b0ce909be032808d00fe022c6598d0119fa33e422783a5033e0adc1f641cf839e0d541a48778839f21d43c59191102a154c3f191910f8a0194046808900fe022c3d6913106ca31dc6908cb9194a33f422783a5021209a413683f30ece1ad410e862b0082336a05cc0b906aa21d4046808b19f634540e785871a39073e05c808d1a2a32dc1aa861f0e6e073c42041b78116431205cc12904de02e41bb869a817316242f786030aa60344067808901161b0405c8381036e0d3c124824d054e1b8c30f91c10bce17a44db46e3801a1b8c0f78caf0d7e338a371c08b1966340c35fc6e30d7e3b12360ce89036e0934325c0cf0112192c63a8fa32231192e07480e71f4633120dbc603036d046e06780c50112022c63980e71f42330a05cc08b0b12046c659808918e60e9422786030aa601940678027036e092466a804102a602e464f411b8b120e942278e89097a180c2a9811b036f15c42f481b68c031d8c43882690f8506de06880cf01160d841c0411b80ca03440678089004e022c1248381049a054c153811b196a31d466b8ca1008202e608480b922f9046e044811b05160a24637411b819e009c0a9834f018a1bc43a487450eb60ec408d81b70292077c64c45899d1212f406880cf018a0234044808b18f634042c486010492337c8cd824d008207bc1468381054e34241a786f10e921d6c32581bb0236077c6664601811602346808cbd0aa601fc678856f057607c430f90391a5916260468089019e41bc1c88fa284df04a443288750a4209bc2cf858910ea09bc30f87371082154c044844f074a)) (q (ReplayFast.packedGroup 6 0x25404680892282106437d81bb1af51cb639a87290e721cb439e91410e451e3e044808b0b2a391a389c08d10721ef4389885d0ef305bc0dd84191c951dc613486fc8eb702240458e468ea311e405e807f004e005c3a8474f88f202f403f8027002e1d3c3a8c1390e111d3e2c891368e1f1ecc13487f28dfb0234044808b012a36546ae841902de1f0204ec1b7013a1bf2384c77b0e4a1dc43c384190dc51ba626c86cd9ad2342a2eac22525b502f605e832100fe009c00b85d51b4a1b340bb81390dc61c2423c86e88e131b3408e801f017a175400b8027064205dc09c807f0dc6454c6d2801f26761ba42628481106a212420c87e88dd31c2c38084190e311b8e04680891bb61ba4725817f1acd1b3603f913f0e6517561908017004e04fc2ea807f01120624397801f0dc61b34192830d24321e522eac07f017a0c8400b8027027e02240c4872f0b220c942ea830d0652081c2a883bb094e1e52371c01f00fe1b8a374c08d0112376c6e346e38642005c013813f011206243979152817b007c05e824722a61ccc08e87088da704748a9444b87ba435c6c340bd803e112c05e87088d9b1c4c26188068897007c415857d0642009c00b82470272207425e90bc87230f8c2254247a27e01fe369882b00fe007c2be82471039034e00f87890afa15ec3c191d10f0901fe369839100fe06d400f808d0112009c00b86e301a61e243bd87710afa15ec3c187850a561e1c75d84190e861b340ed81390e4a1b0404a872f1a8d1b363b782e10d99034e06780c501a6077c6d586d30dd2022c192830b061e0d8413746e9803e1b4c069807f036a1ba4387874f0f921fdc2bd87ef0a563aec8b689b08e9f007c20c87dd10e215ec433838d0a560b8475d87608e1f007c3e9883f0af620ec2958ebb22da1d4a374c0d30dd20c9418687a48dd31b4c415801f0da60e4406281b50c0a0344046857b0dd20e343ed852b1d760c241a68ed28dd316e48da40d38dc6076c37480d3002e009c1c881390e5e1b0626890bc81a7005c01383910dc6076c09c807f011a022c0698dc11bde37fc360839306be37f41a887b90f6610643e046c1811234fc0468dff011637bc6fb86c105161d843a986fd883226c2374c017004e0e4437181db02721b4c03f86e90e3a20fc39f811d01a637040b7811b04dd1ba637181db00fe06d400f857d0e261ce441c811d064a3d3c1858e950f791b8e0da801f0dd21bf42be87130dc6210a37ec6d3003e1c7442684c51dee1ea2374c0cf018a079c37480890ddb16648d646e9819e03140f080a1019e031404881e68dc7131428846d3819e031424081e703c2357c0488d5f01411b361c6876e8d0f005c01486868d4f1bf43e987cd098645da1c8c0cf018a15fc0f3848100fe15fc06780c503be1e4408b8135003e0e44353857d0e3a20fc7db880e8d4f1c4c41c8fb7100d19ce00f87d70afa1f7a1c8c07f019e03142bf81df0f2204d408b801f07221bf43e98fb70f990e4603f857f019e03140f381df0f22045c09a83911b22034418481b5003e1a9c23b86728d4f203c8b6874e8ce7023404586730d4e1c7438c870b0e020b8413484191d8d1a9e261916d139d19ce3788d931f690e460db801f0f6a1bec7db87b884df007c3de857d0f8501fe06780c500fe452c0f040d3872209ba05ec4c30ffd01fe8a580cf004e369406286a703cd007e06780c5004e19cc03f8855003e21046d280bd064e034c0f086a78afe2682069c7211b4a204c26080890d2a062406981bd0e811a566d28089004e005c14843278e4221546d288130982033c0628089004e005c3f181e70386034c148c18d0275034e04481891bba047c3a040bd9b4a136200fc07f0d2a1d04339801f017a20548ef40bd80fe1a543a0913f00fe19cc34a801f0f8a034c06780c503ce1a9c19382dd05ee1d9c14880bd060a091c244432780fe1a543a08673003e1f143c5830f0112022c36682a70f22081c08b83268d9b01fc34a80cf018a19cc0f3801f01211a9e03f8874803f1d0400f802b002e4a541bb91de8d2b01fc43a807f0e4219cc42a81bd019e03140bb81e10d2a022404584190ff61a9c72186cd036e1f1413487670b36391a366c1770e42009c00b878b027204746db46a78e4221540de80cf018a05dc0f0869509b6034c013801709ba05bc3e281b70f1604e408e85031bbd1a560bb808d0112009c00b8e4b02de376c3e281b702711a1e17d823080ff01fc069802b07f601fc20190088ce701fc069802b1066260c1fd438b837e0e2a325c0371fce37222bfc1b7102901fe03f875910650dae1a4847c80ff01fc4198f5306d619cc2bf80cf004e054c06280170272077c2ff8e890c961bb490884d50e1e1cbc0df8db68c9701bc325815b02ca3832339cf530fa1192e98c8db686d70dac2bfd13f1ea6033c06281e7004e17fc6b089a086d73d4c06780c503be0dac511872e86d7005c0138139011a02242bf81f91bb61c241b587d101a2022401481bb1a6a039401b90810aa615641228dce8aff1c946a8872686d7033c013834b02a61e7a16fcdbf1b7109b66b68e3f02fa3732135c0d3019e36942698502848f165c1ec844a81731ee4134883c813b09a43dc84190f65024e0be8d6e80ff02e403f80930a563aec04e811b01a2031418492db048e09b208dc37725050276295809d1d76) (ReplayFast.packedGroup 6 0x352c69b8d3d056e020c3c4c03b0806351422a8fce8e4f1c9c3b5478781de03b469a800918cd1c9e06d8d3f04a209246338d370f0e18fc351878f1a821c9c69881a91a6a462c34e8d3b050e3afa393cd3f04a21c9c6a587891f0643b48b7478f8f123e0c3c6c193035e34c4876814c8f1318dc3b687878ed61e160768fc88f0706a46988f7d1a651c9e0d981ad0e4e34d23bdcd4921fe05ac0d48d348ef3115c3b7c4031a891db61b88c668ed71aa469e47278d52036c69e84ab98ce35041c282b701d61c8c69b84ab050e0a2475f8d3a8d53093469f466780da007c07090f105620b541658d3b1a7234f40f88667046e03b434686a9206a161c3938d4688d711ac1fd46d5818202d415883a50daa154c8bf8d370076497a36ac0b5210200ec3af45a585ae11ac2da43ed9a860e842d2400980120dc61288d3e80131b5469c8d4d003e03e4033840b1a8611842028d450742002469d8e3105a6350483d8ff71a9634c422a83ec801334e46a684051a8a156436a840b1a86007c07c806706e2036c16c8d4100120cf47f1868d0d7a463a1b8cd3908c24b147fb81ab1a623504699833d06e11d8e7948fe28dab102c6a68d391a9e1d8c1b486d48ec735342dc87428dab34dc1b686d48ccf007c2ac85571a8a40446a7423d810a07c47bb414f85620b241658d391a8207c419e823d0cce053a108c21101f6319a108c1ef040e159c6a28d4d0aa6038c066803b00ea420431c8d47020218d469e828904220db41d4843b08511d861598289095640344ad475f9a7e092469b475d86d234da3abcf6d04751d4e15a82bb1a7a3f8469d4751832a34ca3a7c5591a991d260d08d328e5311543948d4a8e8f0e5469f47439a7a1cfe12c8d3e8e7b156411b473b85a6119c8c484290062456c13f469985120ba22d2c55506da4394915858084e30afc13886990b491ce6042915e8e6b350c399c43b24a11cb681f872b803e3532394c44f1a8e02347f746018aae0004300472788c601b42ab90f11a7607c47c28f2b1ef60a2431b8d3723ca10ec6a1907518ce0da612b8d3e80133e4c6984001800200241b4468b9a6243fc345472582a634c2391c2491a7d1c760c98f928d431a741c281990d411c662c98e2c8e27117c7cc470f8986131458d470b8b2a0bec99b42a185421daa384ce7b198e058c70e470182c605a40b58da08dfb1bf4380891b02422452380c11d023e261237ec89510f6048c44746fb8ace11ac16b875f07f51be68198d108deb0e8487246f1a30e2dc2374cc6518a6156c60a46e380b20fa236dc0e50db51a9e02985f10be61a9a0a0c05702811a9e1d493268ce717c42f9801b1e0d1806161864c85231a1c156426f98a223b45de4247848e155c2ac8c54848f305c2aa8c10830710fc8f2411b801e0faa069c88912b2048449840bd8a4a451205cc20d1f55027609a879080ff1ffc25f8818807f179c2f1930a803f007c044807f017a1ba4123803f013a02e43bd87890f0e1a542bd81890f0a1c942958dbd1d7609a43a140b9807e091c374807f003e0224013801701721a54300883f0af620ec932818d07ba04ea05cc2471b2202741a7803f0dd201fc00f8089031215fc37d857b04de08943c68597067217ac95a87350ea61f4c3f380950171027601f807f013a06dc3dc913f0afe1ca437c87ae813b00fc05e807f003e1dec3b68da50d2a062c39787250dea046c3b7403f80fe009c00b84db007e034c89f8138807f00fc12386e900fe007c0448027002e06dc3e187c10af61efc11291d124ca1ecc0c683dd08321ca409d86e2807f136c12386e900fe007c1a7803f01a6364404e86fb0af6060c13740d380fe02240c486e9017a034c384409d80fe022401f8189048e36442bf809d0e7a1c8c39591610e4d0276068803f0afe033c1a7824700fe364400f86e90df615ec137878d070214ac44c83bb0b2e136c6de86e31b861a9c04e83650f4909be04481890e76219c8a6875c807f1ba403f8089007e09bc0c6873e84df00fc12380bd00fe007c0448027002e15ec13782908c030894123426f811209bc0c6872484df04d439d8183844a0f74932403f822e0d3c12386e9003e009c00b817702de04e409d8d91072218042bd8f4f030600fc38080950de100fe1c884db04de06f401f857f0e2500fe6c8875d0eae1d24295803f113118063b186010dfa1fda1c8c597072109be0dd8180848f1ba438581b704de007c40e857d048e1cfc38e857f0ce606ec1c483650f511c2e37480bd003e1e242be87828df702240c4873f0c0236f2374c07f227e01fc05e801f0e16369434a86e90e4a1cbc6de86f50ede357c3a1811b0eda09a43c346f58d2a1bd4302838303760d346ea46e980fe1c2c34a801f036e15fc38786e90e651be600f807f036e15fc374c6951b4a181404486f90f6a1ba437d46f98d2a034406783811b863694302808906ca1e5437c86e9a296130c374470f8afe1cac6de81b70f5e1e3c38782690fb91c4e3ee87d30f921dc43d7470b80fe11e43a787510e161e3c0db870f14561f743e987c90fae45043d7470f94561d22385c07f08f21d3c3a881b7011a1e3c396870b13621d843a986f10ef21d1a385c70f0e161c4a387c08b0fce1ecc380870f02de06ec721470b8112025405c87390e321f040dd816f1aad02e6044808b0e1602e40dd8d708e73))) (q (q (ReplayFast.packedGroup 6 0x34e48b18d4080030004699414f8aa60912005c55b00150006000814f1a9e00840138239059a05d47f242118c3e35020bac14f08c2353a000c14f1a9e11843b58d31029e353c69e8175047634e419e8d410c3e352c3c3819d0422020c03080010cae1b4401784f509b6137411e40018ed634c411d8d3902ea0cf46a0814f1a9e00046a284550ed905d669e8175047634e40008d450ed634c4010802704720c1c6a0842f089a1ca407080ff18ce1b7469a442f9a7a1e1c326430782ea1e1c11d8d390ed634c4372876b1a6200840138239089a038407d80ff18ce458c69a41758f0e053c6a7823b1a721dac698819d000235141088103005e037c16c82d31a8234ec19e83510f0619340ba844f09b608f62178d46829f08ec69c876b1a6206740008d450422156c22b823d029e34f43c3862f067a0c1c6a0414f847a00046a2823b1a72156c3b58d31058e053c69d423d8002351411d8d390ab61dac69881030042009c11c865501c61e1c11e80e11a7a0cf422f845b1a8234fc6a58d47071e408c35f46558002351422b823b1a72156c3b58d31033a020c03082110caa195c7b386bd1d9e00441f9462f8002351422b876b1a6206741088083047634e42ad8f86847b00046a2876b1a62040c01080270472038c070845f08b6352c83c8d46847700b411d823d0f0e34f42afc2c9048908f611d823d0ed634c40ce808300023514108855f1a9e34fc1288d4d18ce1554317455f847600b48e9423d80023514016845723a6353a11dc76b000208ec11e82d50cd21dac698819d02060084013823908c24b140708d350abe03ec31b866118cd19a6000876b0ef608ea326c76b1a62020c0ce810304223e2211ec0010ed634c40108027047208ec16b823d089a038407f810101f634d469e8c670957057c255423d8ed6000411d82d70ef6154c3b58d31033a020c0008d45042234fc128862f18cd08ee958922f0ad6179c08a40018ed634c403082110cd2154c3bc80011a72159c6a78d4d1a66020c0ce823b0caa1b3c3548d3d0b72169a11dc669000234e41218021004e08e40718ff280031dac698878d004e1dac698823b067a350410886690aa61de4183823900021b8469e4001847a319c3bc86690aa608443c380010c990c1e16582d11a7a34ec3c38738847b08ec3b58d310f1e08e433487790ed634c40048d35032e0c1c2a982cb04860b4469e8d391a761e1c11e478f9a820cf41b8c3711a711de63bc840518cd1de6226823b0ed634c40108027005a08e43c790ff02be1de469a8d4f21ee34e419e8d4105b203fc070478f8f1e02dc7e4478f820602fc3b58fd91a6119a6017901684771dac11d8f1f0c7a101463386691a7a1e3c87f83ff0f3f41d46a1478f8f0e3f2211dc76b1a6208ec3c6c19d1a6508ee3b58d310206052c11d8c67080643fa11dc009080e08ec69a46698ed634c4081878d059a0b2416582c71a9e34e46a08d3b080635342ab8ec11ece10143348c6721fe418a3c6c02704721b823c4c6a91a711e0e3388fa703e208d619e823487970f2c6a6477b8042009c11c80e31f5d1dae11c8f928ad315842b485ec8ea7057c2b2c0ff1a69157e07f80fb1a6a319c0af8fc8860f008401380fb1fe508463a982111a9e0ae43b5421188c21d4c1588021004e00b411c80e10abe0a1469d82b31a7a0c1c108875e860f0c1c2da455f804e0ac40108753005e00640168b9721661dec122855f0ac91dee017802700420064859834f0ea60ac4081802d092e10bc6998d47048a154c2b38d4506ba1afc3b6c61f1a951d4e0108d390e7f0b0c6a7823908c21d4a393c2cd1f5d0db6075816b00e5001e3468f7b0d7a18dc1f9800700ed0aee15f9286847705846a44239847634f411c873f18cd08ee6a6823918ce002469a87271a72064c15a80ef080a102c6a28d430ab20e84005902b047508e66a687271a720aec0758d35035206ac6988d331a820cf411c878316b63c7c002863d00ed08e63938d390eda0aec0758d35035234c40d58d4104721e3c6a24239867a15646ec801104710aee3b687271a72064c15d8d450ab2002c1608d4106da1e347b78fc886db06ac0d78d3502be34c215dc2bb1a8e021c3938d390f12352c3b684030ef63f2431b863b1f06446c3c68d4085771c9c69c87890eda064c20183fd0ef6350c7e4803d0c6e18e431f866d0cfe1b1c1e58d4f0f3e0aec15a8d3b1a7a0db4835479f8ef61c9c69c806303263e04300c0831a650f2e161860086db154c1fe8d43080635248f28f2f086211dc8e8879f03ea0db42c191d907951e7e26d819301b60a141a78d3309ce05d42f5810906ba06bc698479584020a123b6c0b70f12352c22a8d450eda18dc7e4878f88061dea3c4c7271a72064c0d881b3035a34c43c78d40847703043938d390ab2115411d8d4b036206cc698833d1a811db67bd866d1f0603043938d390eda154c7c28237047634ec0f5800d0f1234c419e8d4103561b7c69a47898326037406d81b11a66352c2288d47075e0a14217834f208d1db605b87271a72064c3c48d410eda352c0d881ad1a621e3e8ca8d348f1306cc6a5876d88a23d546a3472783261c9c3b68d35001206a40d681ab18ce43fc6998d4b1a82020c69f824d049234f469b80ed056e1e223b6c76d0e4e064c0af877b01d634c469f81af036209241268d411a66) (ReplayFast.packedGroup 6 0x12fc46d423b85fe0e5a11cccc90e1108a618c812b218108461ee84b70bce38aa0f8c4b5081212e20d1c1372482054a0bac229026e0ce2071c2d9222503060778294817705fc71c40b381663b241468e9c81670a3c1458e9680130b3482640038882449a000c1751a721aa40ba8d390ed634c40048c67017634d40af80010182000c0718d3d056602cc69d8d451dda1b542a98d471b461cd20bac0010006031c39f40bb81fe000a059c001056634ec15c8d4f056a3bf469c4001800603fc00080091a6a05d46a281f10ebe1dac698800918ce057c0598d3d0006038c06582391f8e18dc31f8fa90d46068c69d918b017635020d1c63f0d4602cc69e800102ea351400180e31dfa353c6a685b905d20a1c79b41758ed634c4001800908ae115407f8d4f02ea352a000c76b1a62000c0048c670ea600020a9c315067100060d18000817707bc3b04001817634e430080b31a7a000c071800918ce017c7c08035007a00ec0008d4281771dac69880030012319c3a9876b1a62000c30081530175068e001876b1a62054e0cb8564817702cc69e876b1a6200247ba8c668167040400140019a6e07cc00180cb018e03140048c67000209142a98033199e0e9c6a38fc51a89002e25f8abc8007002c0018d4500da02cc11d8d39056a0024633878700be08e422e80bb1a9a007c07082d31a7602140a98f9d0c7641d41fe8d4282a702ec0018d4500da117411c8d4d003e038416c82731a8102ee6a780031a8a002c059823b1a720ad40048c67080608f46a686d90b72155c2d3400b8006351403680b3047634e415a800918ce1e1c11c844d0ed6002c0d190ff1a8243c469d80bb1a9e0ff46a1803d00e618dc6a68f7b0aae3e1205dc0bb1a9602cc11d8d39056a1e1c0048c670ed6002c0d18d4100063514036872c817702cc11d8d39056a1e1c0048c670ed6002c0d18d4100063514036823908b211446a78d4705b23e2a005c76f0007000411c800b017e054c001400b8012319c0598787047634e415a874f0c51000e059823b1a720ad40048c670f0e34c405d85530016353c31484551a96084419e8e110d123dec78f86371d3e000c839400b816608ec69c82b50f0e002a05dc0b3047634e415a87870176353c005c457001502ee69880b3047634e415a800918ce1e1c11c8d4d0ab2208405d8fc51f22351c6a58175059234ec7c28f7b0c6e3f2483a90ff0812350a164ce172312009423c886a84e3017c328423b84760b3c69d82d71a9e02cc3c3800918ce35342dc87231a6e3e7c11b85870d3e351c31d87330f3d08ee03582391f16351c138823b1a8909c6035823908ba09c211dc06b047208ec6a5845f04e31cac070423b80d63534059800918ce08e400f80e108c2353c2aa82b90e923f1211bc2b30d31052e2c38270816734f46a687890166007c11c85570ab2353c6a282cd11a902ce0048c67016601a4035806d029634e46a28d3f04a634dc0f6803b00ea18dc3598f7b046e03041f840b38f1208ec6a7801f0012319c11c82c305923f7c0708d3b01663e147bd8637060e351422b8628860f00246338fc900ea00f43b58d4307fe43fa164c2c3003e0024633823901be113416486290dc23512164c00918ce1dac0a5423b803e08e411d429585723e72004c74306d235341648d4f003e019c07d8239052a11740708d3706e235342dc82b10f0e002469a855703da08dc7958fa705121a7c69d8f7105a23502164cd4d003e019c07d8239052a1174070878705ba002469a800105ae0b4c16c8d391a7635041c283691a6e1a3c3488f7f067a1c9214ac0fb1a9a007c0048d3500ce08e46a282950592353c23080e105ae0b4c16c8d391a7635047c28fa70d3e462c3ae42c99a8a35342dc836908160fb214ac0fb1a9a007c03382390ab2155469c8d4f05ae3eba11ec787000208e431d842f1f91068e69881a30d15052e0a5801f047201bc05980eb1a6a038c11e81e70e0e3bea11ec7871a7a03ac3a38d34829703ac69a87871a7a08e487f87471f4502ce633876b01d634d43c38d3d047234c469f839501663e8c87f40b38f0e34f41648d390596350419e82cd1a9e155c1638d3b1f0a3dec31b86891e3e02cc0a5800300ed07c66a6801f07fa350c2018c6700be01b400082391a721cfc11e8d4703e2353c11d8d3d20ea18dc7bd82951a820c1c69a8e171a763f8c19e81511a610c1e3c38001047206640a9868a852b08e46a6801f00da08ec69e878705b24b1469a876d033644720f8c23d1a8e01b469c873f18ce353400f845d0472114c0f880e101c603fc1e587511a6907c66a68d390aae114c63382390196199c6a081f11a760b1c69e8787079609ce0d1871d1a6107c60f88f850b0e1a147cb827306a234ca11ec06d1a721cfc63383fd1a8600f42018d4d000208e411e8d4f0aae0c1c14a8d3d058e34ec7c28f7b0c6e01dc217c15321fd0a566a68d390aae319c16e878720ea16e412f86370c7e081c7bd86a31f0a0a5417443079a9a007c0368239060d08f61d7806d1a9a007c11c823d060f240c8f2423d98ce35341fe8d430472007c036823b1a7a41d431b8f7b05a634ec7c2855308d508ee080872682eb34d4633815f02ea084405b80bf00d615cc69c41758e5608e40ba82cd1fe105d669a8c671a7a08ec69c861f18ce05d4255423ba2c608420bac2d705b2)) (q (ReplayFast.packedGroup 6 0x219c42e92fb00da019c208806b04be009400a84770fd60fa42f885470c351fae240806d00ce10441dd806b04be081c0108015004617cc1ee93070c360a94431886d0272431c25a888f10ae4bcc8bd8d190fd620dc20c885890db452406a486781aa01ac033834504c5135e09a84d690c70364012859b0851209638f8d810ded205e0af815916f51e7603680670f391c1e4338706902304d425c47fd8b6a18823e7c4db084d135e85081e78bd612e20efc59920b903560ef80d525f60d240f3882e81ab079c06a84d7105d1d9610e90a083cf217406ac06d00ce209420883bb01aa079c3018765105242fc40d87fd1cad1d96744882e81ab035440f41e781aa44d440f40d59d12035446887cf01ae031c03480670e3e218c40881e70386205c24083090eca32fa408c06703be154c035881104be08741a6481185ba0bec43b886d0b81079e431851f00ce1f3c03581e704be0b741c641e790c6019c03684110776081c2a040d591a220bc06a806700da10441ec80c701b2122490885e103be035c03583491d760c2412f82070eea432c3cc40d580da019c20883dd11a2120446f80d5018e079c40b87cf00da01ac38f88110386130446a48dfa5e23d02468c5f911a2455c41448d18e0e1f3c06a80c700da120440b81e7098a070c4688cd091ab39bc468ce830ab23a1a456c06d00ce104242bc8692212215a44ac57b10ad21b62be857710d9223e2f385e300da01ac2b8488b814e166c15747fd8afa42fc40d4769844a09820efc70706aa077c3fe882f00d2019c00a8021093604fc13984bd111642bc3b4488b80d2019c00a8021093604fc1398889897a3bda3fec7fd03be01a4033887104e6045c3cc8d510ee921c626892fa83bf0d5441781df0f323bdc433c4c30ff9077e06a80c700d2019c43381e703be134409a827290cf0d54417806900ce08e442ec4bd10b73bdc3cc484d826a12e42f583348df301a403386f89093135c97d48438b2a44da41fc05724f520f62fd879890773804345483985a21dea41ac413077120ae103868e904716842dd481d8bc6135484d42df8366397a136c2df04da05fc0bc8d589033165c8a844b7896e3a1240ac4d10975203e77a84b8847b0a5411e480987ee48ba403c4a10cad1ffe250804707911fde2f68497892e125401947f395422b841b28ab48fdf12bc78c47e98c4a148c28d47e79df22d5a03cc16300f11f7e03a875d007200023bbc4670851045624b81148e7b022c3bb41ed83da1cf23eec37706b51f6e033804d1f791f5e0008df3051637ea3e9ca671166130c54147d18c463a9c31247cd9e42404a3e4d03b007a4caa3e1c39721460e72116c599045a08646f347c18bd61244249902721411efe8528429060e216a3dec0cd01ba077a3dcc4d11b0e12ec3dbc49302711ed6246816f221612942838f4e8a17070c7a492dd0a151ece11082fb25b2420c15747af835619422a4d06d054d08b62a490a7045a154210fc213043e00ca3d4cd9f03be146a3d2c7a5263a047c08e8a128f4b23a4446812311590b2616489128f3f0d94817478f861e36623c6cde125d238823c4ca27125e06fc4fc42bd85820af4750404183da010411a47278e4e2b5c4b881bb12011e1e5b691a313011e0e52183248ef717942ef85eb0f291de69418f3e839f06540e7452381fe148a1f8c22507e11a660ca8698846b0b0411a442388464cf23b7c1ad20a51d1e3a388268edb166c8e345a58ace1692004c10100111dae57289088ec3039498f475f819e47fa3aec0371b911d4e22d8d8281e7061c079475186fa4a4a3a7c10520611d262ca8e9a8a1f0c542874747a26a29723a1c0ed21011cfe28092248e7316648f1473580aa3d2a0e7c0e7039d1cb61458afc8e5704cc09687e08e53398c33488268e4f1c9c0de81c3129d1c9e44588d08e4b3c0405047239cb6178c308471d823e377238cc30303ae0e72384c4ff1f311b960e188088dc307f412f46858216044c25a4635a1be42da315c5f11b5d148e23080e2841f134c86d40638daa3bb41ad404183da018c147804101021a1429186450c6a18ac7fd8311041d0a5e04a82968dbb120426c46d99cda38a40af8cea86a33a841a88ea88dab0b5412246d183763d3a345c68b0c491b3e181839c8d7f065c0e445c58b8a186a354c16720491a660b2929e8d23180c27d85b10c411a3e1ec8e268d170e641cb8ea70c451a2600d802d027519a616a90448ccf032c8274661826204ac3f0465b866243e2069c0d30cb6047c09188aa8cb7238c08e8a0e8caf115428383eb157e132232ac6030c49194680c86248c9b14ec03b8dd7079118be083865a8c53114487d4601831a013c0c545a780aa01440c74573a0fa4bf22b2c05f056a3e022a2c269257113d62ca905c896f35fc2198e808957013c8fb40f381e611ae02780aa88b3165438c444d8366209a220d0a70a9910be17a8b2287ff4b1c92290a71bce4b321f8c5451ead0fb62a685e906710f961f284b8879714ac8ea43a783760e221b8c2f904bd0da625e860e860f00bc00e813885ff0bfc08f812112650bfe4ae811d14210a5614a84c3098a2c1a174c8ff16150b3e0468465221d02ce0598d9d1b0a0a246cb42c99302047451f4295968a1304588423d847a23da139cd1704e636a40b48ca284e7058c0ae8c88847b08f44fa88de847b) (ReplayFast.packedGroup 6 0x17cc9209020919b081c779437180fa0dc2456c7e10fed1b3e0ee86ce8f8302743e04635826a027431a40a7814e063231ac7c109690a0e0ed87730c6a4c6a100c2010505218e7318863104d22562818650911f13d405048778776045c94048719b8a188a3d4c73f09f21ea23f4c7e90c4121b627783630ca921a6247930e90cf180c3f085ec90c706cc946838085f30bb417c80e090bf09d4153485da0ae189a39ec73d0c45075e0eb81d10e7a0d7a42dc2f721b10e4e1c987d090b31a6c3ce4849a19e063241ec4fb09fa0de438848378f2220da41dc2411ec120de0ec8fe901c120be344833881eb03d4057480f812a35f2001c003101d1cf6001873c9053000c41d47f780061fda24bc003092d1fa600187e88e6b000c39a47c180061f023e8c0030fa1087e001821e845b000c116472b80061caa291c0030a4518d600186348d17000c345481f80063fb2220c00308810b3e00182ce8fc3000c3f046618006198240dc0031f15038e00180e285df000c17748178006429a3f5c0031b691f6600192ca8f87000c71947ab8006464a3d3c0031c2d1e8e00192a68f3b000c700479980064b122d6c0030b590ffe00183fe8f27000c52847758006486a3b4c003199d1cc600190b08e4b000c8eb471f80064662238c00308e11c6e00191808e23000c8424707800626ba37fc00312051be600190268def000c85946f380064a52377c00323051bae0018de68d7b000c71846bb80063f7a35bc00322211a3600190f08ba7000c88145c1800644522a3c0030d6d076600181d8890f000c83d447d800640fa224c003208110f60018f0c81c3000c07043f180063bea019c00300650f4e0018ef4871f16543a343538006180c731877f09fa121a1a5cf01108d0d1e27c930f1e7613a2168c0030c061a446da41f5911637b40fa827d850a36ec168862282e3164c89b41498bea3c020a3c59b014e0ab206cce910c15035e20c920a81ab00b446640c7878248848bb40b7800620ec18187c280db0f048e1406b800613e48a587e900d313e431040678006279202ec4f90a35009630186550c420d8c2cf83530ba6162a011c3d3096500860798187027204f408781fe802b000c098920680070354001801525f2000a00ac34726060354001834b0006081c00a884901aa000c23e881f25de4c1441490dd1035005600190db01a9000e03480150dfe009401083e90006455482d402181aa005437f8021000604fc1a2806b00ce1da2001c0d50dd6151c17b80c7002a008c94b8023000601a437581910892186a011c0030dfe035437581db0046424c26c88368047035401186ea80071bac06a85f50006008e0ed92fa800700542fa854701aa0bdc01185f1046201ac0338003071e0982001c0c70a8e035417b80690dd6064400185f10bea0eec182806700ba01b405b88170e3e1c6c377871124b61bca05bcbad17d20cf43c9406d802a17d42a380d505ee008c2f882310dd605dc1c1806b00ce01b2034c6ff01aa1bac0bb8547060a0e0c06c806b00ce008400a80b7068a0e541c78253027e035c9558e2703221704875843f0c360174034833d00db2f8c5c18bf50076213a034c0d50a8e02dc1ca838f002a1bfc0108345027e019c18280d725561bac0c8843f01b243ac30d805d02ee0e0c5f48bb922d22e2202ec06d00d601a4033805d17ae2f1c5d58bd516fa2f44043844f01d600e40b281991f020b045e540d78a8e02dc00a86ff004203541a2813f0dd60bdc0638477015a4a6a05bc54701aa0bdc06b806d00d601a40338023028e38dc7148ca31c7638d41d08559007a09fc7178f850d1a3dec35e863707e602dc03a414780da019c37b870701aa0fc4035843d1a3634446898ceb0ab20e842e0806700d633ac0368d130dd605dc2a380d505ee035c011814702920fbc35a86bb0cde3d9c7c28cfb04fa0d3c0b88cb6887b01b403385470dee1c1c06a85f50dd60c14035806902b61be436c8ead1d5637a40ed905f007a186c9558d89087a03942b98eae8df31c1c06a86f707e201b42a3815f0b82051c2fa86eb05ee0c1406b806b00d2008c19e86f9216e3b6498b8ed52556384c1d0803d0e4a0fbc13e86b522ce3b3237cc5470e0e035417b80d700460e4c37c8e791cfa00f41d0855907de1ad48b3827f1ce517062a380d5060a0b743d587a30f4e15f42e0470781aa1bdc2a3830505ba1c7c38d88590b811bde45684bd002a1bfc010813f0dd6151c06a82f7060a01ac033802304c208c437b87d903b64bda37bc71f1dee1bda37fc0d50dd6151c17b80c70dfe1c1c42692fb03b611dc71647078dfe03540368067068a21c420846ff87ba20bc2a382dd0dfe17042be881a8dff03542a3830510511bae417801500421e7409c854701aa0bdc03680670e621bbc37586f71dee12f43838411156e0eec87186fe8e631e743cc87311aaa1dd23cec82f0a8e03541a2879d067601ac03683350cea20f43f5860a90b3151c06a83050e360d1403580670afa098411287108f3b1e74417482587420f123cec021002a04ec06a83450a8e0c1442d84bd10b21c6c3ce87110afa209242cc4bd0a8e0354182806b00d2019c11c879910520e4c3ce881b0afa3b6242bc3a11fa520de03680670822416c59c47eb844a035418288370fd6225441bc5790afa21a23f5c0d5060a089442f4547905e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc42d992cf05aa114c2b785e707fa361a45ac47709f21efa3b6c22103be1db4448857b11692246005886d969e15e45a5476d8eda15f44a087558eaa2cf23b6c00b16862b3c4b481bf1e8e21b42864221844211dc3b6800b0f0624a2110c00b0c0a007c43e86c525be3aec11090830bc22244176906b124e0fc443881b30c41249e83585e10016447c22f862090fb249c426860d001621f2493c927133215f453d8b09142e46e44b249998c06002c748860d097a01ac0058b4b161e28ec50e8a8110e62d4a4caca8914da27848df893c92af28b425f8a10925324a44a0c57d0c1a17ec5448a53233a24f2494c00b0c1a17ec3d989e7151e46fc4a1492780161e0c48ec91b0afa2cba48dc00b139d22de2688e5d0922361a45ac57d168d22461538eed1cc1049600f85e3024a0f4a381cf270e0629223dcc07b08161ee23dfd0a508b61efa43ec9e50afa287447a8529161d1ece539857d14d91e0e77c857d0c611ce622486208e530ad467945478b2a172a229c56f234e15b41fe8b1c8297114c0a542e987be015425d4211827200cc1e780028017002c27a82111086002a0d7c1b1035e1892108c00b05d2121410842e985f616543628221235e1ce4776913a8423002c17484750a8e007c108879d17ad151e24085470f061ca43878579144e12fc5064729801612043c185470c0a165417d8729040e18c42bc90cb0df91e0e2a3887c8e53398477682a88a8f2fa400542e98016165400f87b30e8e11e418e848105d2151a18ec2fb0b2a0c74385454fa0da097a2a3c00b0b2a1ecc00f874709021ca218eceed043a2b32109c01b04264b92108c595003e151c2d685ca80172244005801f090222d42c883dd07fe121423a842f1e22153c070831d109a22dc9258211022e18343c192a4916f002c4488481116a164442683dd1e22183425e92a5098a084492388b2916b002c45a8b3d0af22cfa45ac84d0c1a13144c5857911dd22be28090a491231204448431d863a0dfc1ad41f983f21564049cc9b1ab6024c720489180162134302823d0c1921f6426860c8e5318342fd85f925921ca449f91bf13c521362fc8c72905f22dc2618a6a8feb479439984108e570f7457e4729951615e454442e985d215e4318470fa43e283a37eca8b097e29ba318c70f134100fe182826504c645fc16a8396801700fc00586310dfa16a4301801f0e521cac2b647d9826a213419a87b187be0f3c39245ab8f62088c10a85928017120401f801f014211e437e86030e8e16a441387290c320d8c16f85ab0ade15b440f83f7080a179c431825f24fe385439a8191036a2a8c1c4800a8f630ccc19d81310e49164e00a8725066900fe01f85931cc6209c0d9801f0c061dfc4a74593803e12042d487470b26180c394856d0ade179c8f284eb10c51e2644888ae86eb42d41c4403f807e28ac80e81ab090212140f04373862e20ba01fc03f003e1f6201fc03f13ba17ec3068481254900fe01f8965007e0dcc906891c86e724ec01fc37506e6120401f870286e70dd41b9882709020d8c01f8c67137626543c48388807f209c73181b3007e123c1fc85028f1306fc240899a8dfb209c1bd8c7a86e70dd423c8a7b1332083437e8a61240a099c7d58323148e0c2c1b9835a8dfb08341948ef3022e047425e90c7115e025490286fd1eca106445a46fd8b0e10da1bac7890dfa24a44138e6306c606cc63d8481240227c21b9c01f06ea0dcc4a746fd8f121bf449c8957241a246a37ec7890fea1e2437e90cb0652047445846fd841a1bf44cb47898f621e2423c892f124e26c4261887c8f131ec423c88271cc60d8c0d98c7b090225043c483c113de3d1c50147898f120e244fc4941a5aa245e25f8a148f6331dc23c87b1219611e463b86fd0f6324dc49e89410f62245a63bd1b918ed31ee00f8379129d31e60919229236d31de091921914f51bf618686fd064931d63068c738bf629f262ac09518a931c6245870298df1b4c45d47b38b2a1eca528ca5105512a6e77b8a9a98d7167c2c54c699dee2a4a10dc21b07a5009613484ef0049319e529893d1e8e2a2262ac11f00012066112881897eb3bcc1038bf4982f3f7494d4bf597ea4992608c4a9024627725fac3bb25a92fa600f838e97af074476d4bd58fc215b25e8c0db251923fe4db857b11fd2a8e1c48aa2972f03c40c84acda3e2097a551c60d0ba22b34551912513512dc61ee84d115f92dbe1128aec95fb007c57b8afd09652d6e1038af69673165c9258522964713446c38af715fb12442498afc963704848a34a25940a286c20c8a2495fb089c10b803295ef15342f384b295db007c2a683ed0a5a14bc46f4ae58196037c2444ad7a23e3d0c2444aab897e2bb2005c00b158d2a861dd84a894bb21ac8dd4a51a4060aaa291c3e321ae3ae211dd2e70a4608ea4facf3d0219279696b8b08936f2c2c26188f0936342b491b49af95ee2dba4d0c8fd097e23824c5c4c511e11cc61e78730930b0834734498381a615e47474971a30a119489e495b87a617b237ece8f041a1bf24acc5f3091e17b2395c5e70e5607c24a7c475090a038248ac2790551237e09b88de92134cbc50445ab8b560fe42b748d1891e2342481c3f901c1240608f8e5491ff2c3c50e88f50f1e2aaa471cb43098a23d246fc12f0065235628d84fd07e10bbe23682ee91a3) (ReplayFast.packedGroup 6 0xc0358221008a0096295889907764b545334003801615ec14b8c7504420f749328311004a388c050852b052e17c400f8227042e0f4c001812d063e4aa214bc29704410c461e88221801615f453d806b8bf61834005806b1342002c110806b0af615f44938b4685a314c41fb83cd092a383a110c06b1dee0884005406b85a201ac302823d1ded0b461ee888915f908ce30182d080d701ac11985fb16e2183425e8311121108ce5b88232845f1a441a3406b845e08940358233801615ec4db8ef6845f007c1ee86c11b0e2bb409784910879002e00582330685086e09a84d7097208bc10d423380162a04119800b082e0cfc1ec8e9116a62d2c50e852118e245e220bcb7104650f66268863486df17a418b83190dd6226214fc29f21c10cfe1b7802500160f4474883d900160cfc30643d980160dbc01283d103aa3bda1e8c3dd16dd0f2e3f0895886df002c4368233124e0dba1e4c68502a902de1a280b686df002c1a1c8e3123502de3018691016d0cfe53984c3117d0b9e13c820485a316cc2b642338016075448d4227844e0f2a110c57d13c9075658784c311e904661bb8654808b20bc25f8a66804b00940228b7111220112012c025023207542bd8a2913c63c2c45541d58016287208cc025008a075408c84bd0c0e08842bd82d107ba2ce486986ed127e297c4cf8a9904662a12168c57b0afa002c3028a9312ee274c1738d5115f2045c90490c7135d088608c84bd008a0754005822107ba434c16885970a450b4637689a31286298c54e8233150d0886005802510d904660128045023215ec11083dd0dda31bc49f42218afa15ec6344119804a002c91a8a9a804b002c01291d1023228742be8a168233002c01291d1008a04642be82e714f504661738a80804b01140058119004a28742be8221052f12f439542218e2e289a012c603008a17cc00f802507ba14ac9328227042e000c0868210804b002c0ea8045023208842be8a1b0c06007c4a08a27131a2654284802513d50886502899112660b4404a84ef0f7e289421b4119808a046425e872b03aa011408c82210afa259425e829707ba49941038b1309750a5e53d84bd1aa2045c86389c316922bbc1198b368443002c022822107ba1bb4540422183aa002c1108b4b241a2722110c00b150104660228221023215f40ea800b0c06007c4a089951dee267454a8a89148a009428441198016046414b422187ba2334932411980161b4c77b88be80d74994204833e808b002c0228477023201ac110870f0af6255a035c119008a11ec23b846f0016007c0358a37068615ec5188a29126214241ec9257233a13bc2f087eb13f50d0e005852685a3142451642979dee250a08cc04508ee181408c8221052e15ec2be8b650d1e081c37e429780161c0c41588b6844311dc00591d10f050466022847700d604642bd857d1dee1bf44158a928233002c54d87031dee15e4103868f152d01ae022846f08f611dc00591d11252007c30187eb09de112c77b850910890116035892b00d60114110857b0232286425e801f03aa0b4443e833f040e28044f9898705c20a5a08cd2bd00d708842bd806b12ce011408c806b127612f443e8311a4ee0cfa035c119044215ec4db8119097a01140ea860310fa01ac19f82072362432c188433f8a56180c00f926507fa1fa42b584fd0b660fc2188ca7f132e296c5348233812a1f2a08cc1191dee24ea08cc2210afa15ec5978ef706de299a022c0450232082610489171415082625f8a088233011408c8ef7124904660228ef713be14440de88a0808b08840ea8311079225542bd8a67061a181c2be8d51219604740228119040e0d0c119882113722ca457382092412438c20b80128467299c303800b003e180c45b852b24ca0f2c1e883fd20b215ac1198f3708c20cfc88f848906c603fc3d1839b11860d9446443c986220f2477b893887931b4c77b88b086230c4425f8963097e048c94e43118442479c188857b1dee2fd449f4311916a08860ea800b044214dc50e8e9115020c348658d51068601144b491b906222ba44de880d012a438c10484370746004e00986b1079108860ea800b04411bf6865893f14de1bf463c47038e0625744b9912f12851c0e8658a8f14e612fc63c46ed9dee0c3425e8b5b06450dbe6088c790776081c9328a7c85cf3bdc25e836e84431bb41738991140a28cc1108a1085cf0c3486582e7041a14ec49091fb13791bb654b89a30f66250c7268a6286df491c55b42219c9a24ca0eac1d50dda0882173cb25236625e20eac91d08e60884241801f05ce1e7416887b905ee0e6c0ea851707e2189431382d705a6178c12f874b040e0dbc2bd857d155e3eac518436fa542045c0058703146e28ca173c91d08e608842418383050e002c00f879d05a20bdc1cd813d1306075428b851907e23e4c31382b105ae0b4c3a588ff1c0636cc6f58df305ce15ec1b742e79bf6380c6d98deb1be60b9c19e876285a311cc241879d05a213f496783f0923b088448e86eda5be420c376491d923a26644d0c57d0ea9266648e800b11c5265657283772516121c22f911f073522de0058782916b15f4225476d88be1184310444b9dee2652110c2210eda22442cc844a9123249c45a84770016181457c87b9116e0eec448857b0afa26bc21a492789a2007c30187e909fa)) (q (ReplayFast.packedGroup 6 0x5b456845938b86186a2bfd3390551157e8838b54894f48ec253447b84ca157c13043f58ece09a43e243b9805e05b21cec21d1e690e660de81bb15b10e5e1e9822085f70bec2ca91f2868b24140df88d2864315f4471430980fa254a05bc16d11ed01f65538af30da22aea01fc0db01920c22017c3450afe00bc367803f016e11cc03e4303a29e43745bb42f3a476129203ec79d072e0bcc1cc402f868a0ee410e82250afe17d40178719007e22d4190837906f61bfa01fd21d08ea1e72017c345005e180c1dc821d042a08942bf85f500fa00fc30d859d0fa60bcc181839901ba1bfa1ccc79d01c21c5c1cc81ad0c4d00be1a283b9042a088c112857f0eb21a2c1bc837b005e00cc3cd859309b201f437f8de30822253c22e8ad6805f0d142bf802f0e321db4414432187720874093c22500cf17d4560402f868a15fc345837b06f21bfc1a283b9044600bc033813b066a17a4387875909b215fc10e821500fa09cc11e868b064202c4093839d0f3a12141fa87d2824f0e4c09386cd000622321fac3f70ad6118456b4067868a15fc1dc807d0d160dec1bc8067079e11ec19a87b9218617a495783f5073a140c310803f0b690fd6181882907ea4ab223dc02f068a15fc345837b06f2088c112821d042a17d4197844b007e11ea03ec07d04aa0e743ce8396916b0e641cb82f3116920d68838f65077620d203fc07f1065230e3c188b2917f2db45908af516ce01b45b448bb881a098a45bc3c1166522d60e8847a91672d7c8968b2c9157346c73e815f1c7511ee30d86ff0b390ee62fa834506760ccc2f285e9062e15fc23d87db00fa17ac41483b9083f109427f84ec87730fd420f840b0771107e20f922c88f70d1423d82648f1b118488f447b86060bcc1a283330bca15fc3c6882908f60fe491747958f2a0a9a3c6c33304c20c5c122443d9c1210f4697478181260cf46ba452f8f1a05943c040158a9a0fb4297852d0029229e9748caa847708ec6d8439d9e460e723cdc7250f35228626e8b3491333ac40b18e288aaf22642ab85591db9226675685551d6d22467438d2f02be38f211dcd5f047522267458d89051a3a8243ec02f003a04ea42cd03d0675211618a924c907317d408b832d100120be06580db03c120ae238859c904302ac06587948fa7098c36a83968f37237c19a479791ee2d140de896a8e9303fc2444717859a16d2321cedd1d6e1564772422ba19208ac38b833a8c6b0f7459142c79116051c16387948bef39543044301860202ac3a445cf85ae188a2dec3bb0871089e11384ba89c309dc1f842ad8116022415642918b2a022c044829105550d662f28dbb06b2188a26fd0b924a5087e18d8ee8842f00c417d821f0b2a24520b6c16d062229fa0b6c31111660c4408686050fa618d40868311000605b452784c5097a24ec53c81bb0d820f7408b90d314ee3d3c8e4838914823bfc4ee416d8c6a04341888003149e131449d8a79037629ec3cb879b097a085c30583890776173c2fb884d06c6434c40a87e911ba0e344138a77022e13bc2cf82b71502138426f841b030a16f40b686428c6b043418886050fa6043425e83110c6a208400189dd217a045c8e44821821a12f431a8311097a000c4ee82172286472240bc1bd135520461ea8724901b04cc09688168603165406583010ef60aa21ffc591248a0ffa3bacd910b32152c2f4877487ff06dc4fe83fe813f027c070477583f61dd2116cf931ffe03240d4929684533644114822c8fdf08943ecc36f06651f563e088108e3f229c38f421b844a086a088c1551f260444942472b8e5647844678ad48e5b0ddc42c470381ca1cb210dc703013a086a3e5c09d0fb10eae1d587ee8edf03fc3b747bf805e49fa1acc35910711ee624889c68f67017c874464d807619322b2c0ed0ac913ce0d084f28f5f00f42b9462f82d218ba350c0ef0d411e0e4db8b5085870b0c3ea47639ffe4c522c7c1470b1e4b82395c94b110e070c4b6471fa35624b238dc8b9023a24f238bc05720791c3e7ff815506320cd2381c09d0e3d1bf612182ed04b5029600e80a500ae4772377c24104091bb61a1847f07e11a160528607855e0ab417682848b9b44f44b884288af30b7c311453d8bd64c3a294c3ad0a4f015c1f4452383b2062a225c6030895135e1ef83cf1bf217d43d8871b095e1bba23dc5b110510f6e2f5849309221be419b42218442361a051c6051b021f4a02dc07b07b6028c02d444b8fc2256a21ec15b1c79105e08a86f887a317ac4e383d087cb237c37c833a87a30c5c46f83e50e49049e7338e091d0e049c69743cd86fe174a1a1c37f1c3e195219fc7af0c490c460018d8080cf0d142f584930922019a173c60f052f182c2fd928f098a22ca113c3bb042d08861ef83cf11be0f4c95042178c1617342fd853d14f50436001860e80d70434968402584820b9a005c3f70ce9000e005857b044201ac0018b71004a085c53789e30a5222ea10bc2170442000c012806b16e2089a10bc00300d608845b88216804b01ac001800b044215ec5b8802514de22ec2618c74804b01ac110800316e2009410bc6050fa5000e005857b00d6000c10b829714de2a2c4f18b1b11750a5e0358003042e088402282278c1a4acc5fa8a66842f01ac0018045001615ec110801f042e2a2c45d822506de3cb48558a54842f) (ReplayFast.packedGroup 6 0x3e41148129015e0c742e780f90082087489e85cd006210940c08ae505090606255911f054d04a611e8441117e46744b540f98082173c19680af043a00bc27c914b1c3203e439f812906e604ec031804d04be0bb41f841298f521cfc8a584f9214a103c3e3845b00620be4031825e81f30c7410e802f10d20dcc43e83810f8e04a2020c5cf065a02bc18e821d06920ee401780f911ee07040c0804083830ee4017822903030dd456840419ffe045c48e8b4d12f21a2c18180410a66372c0c0890f104624420c0c04903c60c2456881c112d60efc46781811c4239d4669810903de1eca020c2671dda0dc423580411182234c77788c68083078c568896b119e0e9c1c68e211afe010473840f98b9e0cb408b80af063a0d241dc802f0ffa03e41cb81b709c20d821cbc91d169a230c10fc5770de103e62e780af01f206dc10f839681f3173c08b80af063a08741a483b9005e249c07c839725a612ac27e84fb07e20be442f40f98cce1ef407985b510ba13f435b80e1054e03e488247fd815e0c742e7832d043a00bc6c882191d7617841c0847f06ba0dfc1f845cf815e0c741a480af043a054c1dc8339063205542f48ebb062e1794017838103c62d5c4bc854f0a5e23da2a7c3590a650e0613e853307da097c17688710702037427e87fc87db091436a85ce8227153c3ca40af8226045c1dc834912560fb4057802f09021ec401783b906922b4419881e312d62bc44678b4d139602548718d6d0a7635fa3d8c6d111a51c060f18ad112d6233c4e580951afe35dc29d8d6c816f02dc568891f061225ac0dd8e8c8d9b0c244b5853f919e3a32089c113062a14fa136d1291221044e1dc834907da02bc017811300fa09b411e84d903c62524272c89f15e225ac4678d7d1bba0254414407d80fa02da136c26d0dba0172136c7bd068d01f603e826d12bd01f603e8b5516322bac554884b083205bc272426d92d601f608f8001123e025403e4113869200bc05b826d02aa044c0f8426d805e0ee41a4892b12e22d34057826d04ae078c56888cf15e225f44b543d3a1861024863426d87720d240178ad112d62bc446781e307a6272c13680951afe14ec6bb43d387720d240178ad112d62bc446781e312e6263400f84b50f62178c14083df131a12d42f383d3040a1b34128870119592636206897d939602540008c6d02b6354a4b9c40b0a5d25c624083ec92574a241f6444192562b821f6c3ed08820d241dc88f712270ee41a4832d005e1a24568924d121726345ab4441805e0ee41a480af07da1104485889f16ae244c0dd89711251244e491897f12fa1fb44bd490b9226236448788e900da242a4b8ceff114d24b61b289a68883110400f8634913f26b44a88abb18aa2b0a31ac22506de0ce2220c22502a60fb41a483b9005e110411e84d903c63a1c4088940888302bc1a483b916ae08940a983b9005e0ce42f2853d12e225ca1f6c5f515820fb409b812f066218d40db83dd088118d61dc834907da00bc5ab81170c6a24b4490463590d2045c49386348da3227c46c888d24da241207ac117123a264407a86d10aee263456e46d192f62b6c5ae86d1156126464b9898d122e229a4c6c929130f06ec4b543ed87da019a4c1cb5712f32d342bb8b5081eb2cac48740afa41e03d431980af0162097c065801b048925de78b833e92e726b44a88abb15a62a940b780951ad525c6453892906c60e146c543ed844a0fb40a992bb0bca0f9c4b4c0d10d3621c24b3c6f11699259604584e190a213824aec5e3261d235625e88d486eb233c1ba468ba3861a2a4adc1b506e923265708adb11922b72329c9d71cae2752140c6530502188a4acc945128623da4abd30f0c56062c0da833f09de2b444a58b5507120d8c311859f149a3d924a5cb2715f62d745b9923b1e1125264698947920a223448b8f468de32d5472b88230de125167658f15067d250e0aa823d25e92506463889f1182234c8b08910927f1ed456c493b92661ee60c288cf0f7124ce4a38fcd12890f864a88aa515a60f847a7473d87021cf43284921924226b2496c92d114f4404453838892634404496c92d125124764c08ab512262474570492d919e245a495cadb15ba2aec0368ac292530e248b689a706ca2692493c7410e421f143f186d1108124864a88abb07c23a3248fc9ad134e227c49186d1139924763688b6292370f7c8614917918e0d9446048a7914e227a48ac50109cd23fe6438dd3198a056c70d48f5875a45d2471c1c311c521b62be886c813b02743ea8135079e1ec437c833891c706ec48f48cf838606ec4ba48cd87722ab2410c3d70fa91a3e89684a907822bca1f0c8d307322542114c2250d1e17d42cc822925be3aec10c83e10bce178430388210afd232656f87ed135915ee2bd886c8a9312ac88f88048a6709642a440258a66009245dcb31137e2aa453a9161158522d63c38388914f06ec4914829823e26fa408c399129225d2149c0950525002e005872483ab07545ab47d3870e2b421a2c34511191ee60df89048a5f14bc4538c948f371cac1c48ada87b7103423d403f805e44c47c987b107b6036c01f8337096a45fc45d4397826e0e5a1f3c3e71021079e0f383368d9f1b3c55347199dc239f40b08e3a8a1f0c540a1850e8e1f185411e46cf957629944d9916116011a2e72b8b768b87))) (q (q (ReplayFast.packedGroup 6 0x15145aa40af83c602bc01fc11701f200fa12dc25b025102be1f080af04b724ec16e91ea84573c0400a422992fe2d8459892c3122107061dc8159805e02da09dc2dd025103e611e84d9128e2c44467871d12d502de5ab8ad10082229c4c3891680e32d5c4e5893115a101b64a888d315864b0c569403f92a2234c08f8ac2802b0054036831502863c74112803f0bea1a5a036c759007e005403887a1028608748ae81c1077200bc1148285022e17942f5930f02b201b425e8b570fd213bc07c896680e304ec0388225040e0ee4017803f002a2d343e580b680e301c41dc8015007e457419d8117047a0a9c01f80150fb2088601791de80e317d430d8071002a00fc2fa833b066604c42f2831707da0884115825d0b8a4434311422b802a0ccc2f285f50c3616744b4836e8443186c110818c838307040a1422181e20a8c12d421f86fa253a01fc03f002a143a0f3c3dd15ed04ee00a8354816f157c36783c1117501b6409886f0ff62194036887881631734761913c807f1d640588015077200bc05b803f047a13640f3813b043a0bea0f3c4d9047a0ee400a802f16ae04ec1158b4d12f21bc209dc1e3022e3b5c3d88921139625ac57888cf101d00fe058802f016e0ee408b803f108609b201fc3b9002a02c401f802f016e078c34a85cd006244f43f78425027608740a185e507da097417c87170a02188209dc1171192242c36840b7816200fc00a84f922963864434887d0df204ea058c759005e00543d0803f077202dc0f183d3047a136447b84e50c6602c400c8942816f005401f853d22960cdc10a8223092e4c3a03ec8750e821f143b387fb0ee2210201fc03f00fa02dc3ac8117077208f417982a6816f01f401f801506aa04dc7ff802f03c600541dc80b703ce08740a18317060223dc5ab8ad112f2233c38c84bd0a222da44118b6a83cf045c568891f0d9a23da05bc02f0772045c176407d807e01f43ac83b9047a23dc4b58b1124764b0203ec015007e0d5400a87a1005e078c1dc8ad1139623dc4b588cf15e2025403e920f1ae501f619b85eb062e12d41ed81e6807f00541aa83b9007e0054017807d022e1a2405b821d04f2216203ec02f077200fc00a87a1231a01f201fc481002a087c1dc802f007e050c07ac7a10bd60c5c08b8927044100fe1818015043e0ee4017803f043e3b5c07a403f877223dc00a881509a200fc20582728607005485d82f3822e00bc1dc930505db089400a89270fb1033606480cd112904ee34484f91c3204ec13cc04d08f509b649089cb0da225ac29f8af0843f134c30a4129928e233c1c640af9266251c1cc838c80830e2449487f2802b0d241dc85f5008202bc08b8331065a04d40988129036e005410f826d05da42341b083b704f21fda176c23d169a1a3c588426d802a01040508128843f1dd40504015825202bc196801512ca0d8200ac48100ce04a41ff801509f242343dd84e9231201a200ac041015e0cc409481b7002a04d41ff812b065a045c1a483b9005e087c5ab86cb1fb61bac880895b06c6235413d8f04843f2d5c1798b1916622bac91e8b2c82530104057813506620d241dc802f02521dd410f88430509087e10f8473068d087e1dc83490252010405783310eea2d341a48041015e04d41dc8117066204a43ba85f522b605643c1821f16ad05665ab8b4d0de215dc4594129808202bc09a8331022e0d241dc802f025208f426c826d064e0564153cb4d15e247a45884285847a23dc22090ab117d056611e83b9005e005494483bb16ae250425481591586070c590426d869201040578135025208b611e83b9022e060202ed14b09f200bc00a822d08120172116c33f0bc64c42094c481025106061798b10825301040578131025221220acc92915a104a60da802f07720d24568892916ad02be0208349077200bc057821d0eea054c19c85eb06320554094809d047a13640e088f716ae06044bc89151c7a382421e908902b23a1a0e0c5950e1610bc3bd418187720d240948041015e087419c8319013a08f401781530eea23dc26c81550bca2d5c4bc8e3d1c1205644a28e8682530104057821d067217942f5815306920ee401783d912ad03e65ab87830aee252a057c041015e00bc07c93150f220d241dc8129040e0854112822304ae0cac5a68497022a245404e86a51286236413688e882530104057802f01f20ce42f58127922a4a8a07cc0af01f214f419c40f98bea186c038c22500e102be02080f9044608b41dc8349044a095c10380af0252049c24280ad031d049e26c823d169a23dc093843d15f225e445b412987720d245a680410faa0eec2a091070a3e2dda093cb4d1306150a07cc02f07720d2402080af02a60ce42f28319013a25644a28b96815f1204057812702a502be02080af04464b42057c041005e0ce42f28977031501061a483b9005e02bc10e831d0b9e010407c81e3025206040e0887d047a136447b84410a4e233c73f8e6b1d0e086629d8b4c838300bc0f18695065a08742fa873f043214cc1ad828511be018c1b8825f0ba610940e0428580621f1c24790a5038218743704219891e0874776827704f20dc4070841f11bd070685288af09fe0be20c0c32d043a166410c8ebb1e22018c2f385e10a5a015c1b886f30afe0dfc34684ff09da3a4c3104129877202bc18e8349005e) (ReplayFast.packedGroup 6 0x45c197806d169a12a41e0806680db0054550926480d700bc1dc800b002a017402d8b55007e477c2d58041162242ec19d8b4d040e44a4033c2d115e1017602080150c06016c00583b9005e17d402e821d02861e842f584d903c640f47ff804f009a1bf411c8795111a234c482891705ba0e2a02ec041002a180c01f805b077200bc26c8327038201f438487470bce14c483f84ea8083002c3e583b9001600fc6d28041169a005402e821d028637e418b913d07ca104c5aa8f650b3e202202ec03f07a617d401f848f002a180c100802f0772002c6d2804100b62d3408b812f026e44f402e8317065e1c943b4842315e23b5c38087b0807f00bc1dc805b002a002c033803f23be16ac5aa85310302045c19d8335040e08942f58b4d07ee20242cf8834807f00bc1dc805b00ce078c01f818080cf016c0058015005e218c3e5802f077202dc568800b0f42045c0a18317043a0ee402d80670b36181c04787b912d5019e1dc805b0276002c0a185eb0f42087400a860300b600bc2fa806704861e54066846a80cf087412e405b877200bc568805b077205245aa88cd150645844e5405d802a1f8430185f5089617b410a883a80b7005400583b900b608743d086c5022e0174117915d169a2c444c484a680bb005402d805d0772002c0a1853d005e1e8408b85eb043a1a4430185f510b2249c027804d0dfa1e5416e82f909fa19541b187d280bb0ee4005805b028614f401780f480b700bc00a848100160ee42fa822f00b6186c2ce822524ca086c19d83bb022e09ca02dc3b9005e120405b4041802a089484e83e724c9002e00a83b90bea180c033805d10322d34005821d1116051c163824d04ce2d542f3856d0a4231aa005c02f077201ac033805d10422c4411e801523be1d8c0058041065a0cac168805b0e49010600a860305a201c420b8338801700bc1dc806700ba05c400a894100d6208411e84d923be1d8c116804104ae094403d800b0671010665481b50082144456c406b88ee01760338015077200bc02e806b0bd60c64196832b013a049c5888af1047a48ec2519237077649945a6406b80ba019c00a8603077217d4035821d0eca0ce411e8b11022e04c409582210fc22002035c05d00ce0054301802f0bea01ac3b191df00da0ce408a8215044622b2036c3b900ce0174035806d005e08f458891df002a180c038c661107101b60178763026a045404e406b8772017403380150c0601b4588806b169a08b419c82071312157a035c0150bea0894295926503f601ac47a406d8772019c00a86030bea1f0410d87d5214217b45a683bb040e14742a0405d80ce0054301802f0d2201742f4832d0f22062c291833f0b66096a02ec02f0772005403385f500ba08743b28339022e04ac03688330cc101b63488603068e17b4245849900560ecc0368e5f11ba19a42ba406d8c562d34348859f0b66076446a8b55094a3d9457584191631017600a848100ce17d430d859d044a499402e832d24f901760338015090217d430d859d04360894932852b0c0607ec035805d11e9019e00a83b9005e02c42f48317065a0cac036807d00ce01c42cd875b07a202bc21186850e49019e01783b900da005405885e900fa019c19581e3065a17ac568894712d604a41d382dd06c603e400a86030c46005430185f50b661e5404484d7097101f63018e63104e16a4115406780ce00bc1dc806d002a1754038406d877200bc240806d029202da036c02f002a1204058853d06320554195832d062e17a418585eb077217d403e80b70a9e05645a68175040a104403684fd04b61dbc2d9826d07e101b630186551cbe0d8c2d9856702260b741c38fdb00d9081625e8205045109b600f852f0e41096e30188dd045719a42b642058a422c4491d92370bae254c48088d882eb0ee40588015005e120405b831706b2420c1fe8805049a19d20acc0b1065a17ac950407d802a02c429e832d07721b1403e863481630054301802f02b202c473188270b520b7c334856d0ade179c29883f908f249cc28140b182b20ee401780b1043a01c2058c02f0772056405880710b360ce408b825b15a102c60ba802f0772056411580150c0617d40388339016213641b9852904fa0054299841107f215220bac159077200bc1158b4d002a180c2fa80b70672045c49380cd16aa09e429081751bf2112c3f08241040a099c13a873d0b16167c2bc4159877200bc2408159043a02da0acc3b904da05240ac426d802a1a441a3802f0772005411580b70bea180c19c826d0d1209f4299887d0a52045c78c8927050a10442ae85691cbe188c224825e850b0054301826d005e0ee405b83390d1209f41dc8b57002a12ac28988051cbe0b74937426d8bea005401783b9016e0ce408b86910c0621a46fc8175124e1f8422592e304821bbc3f4827509fa0dc4070422b802a180c1dc802f0bea1b142ea88190a5649944a085ed075a0ce448985cd075500563ac80150bea410c00a814904da08ac423801484570a142fa822a850b00bc1dc8285054e2324176836305e7229c45a42eda32209b2153c26d002a0c540db8361249a09ec8c8837f08e1060611e8180850b3ce400a426d802a17d478083b9002a05c45ab826d139509e6556896b162209e449f8b3a84f32c4459d87b502de1e7c5484273894e22ea136cb51155a)) (q (ReplayFast.packedGroup 6 0x1bc73680f91cb2020c0c38de9020e03ec025840b01e2103c2028eab09763ac475a8ead0942057403283a11c52004c98a8ea50476122414f84610b723ada036c06f1cda03e40c38de9181614647fe861b1d6201b40b48ceb00960a8c12e40f980de39b407d80f919d60b1c0f085191d6205a46f4847701e50b1e07c8ceb00be420c755806f1cda064c0d681ab035239647598ea91c52020c0ad8de91eb603cc7528431087e03b415b8eaf07461144327862881f301bc736804b20da103c00584771d6203e409e81e91bd2057471442a78342369c75942a589ba3aba14fcef90c2a2d5a14bceb1113205a48018de8850b0544714406f80de33ac14b8e2902c20a12009c255222e3a2c75080490a7607bc009429780de33ac7ff8de902ce0a162078eb084fb002c09e4279801604fa080c3a10c960faa037c06f036a05946f48fff0db103ee07d810104c509de0cd81991d66187c75442758bfe485c822862284e72f0c30d426d891613ac930425b82da2b7c54f83651565090e0dd824185fa061211cc0cd071108be1b186250c4613bc2cf850d070a16fa066c1b5019908b674780d90f4908ae97f86b90d5a1332114c04b02b3405430d401182b20042113c01b192501c60058a1e8023002c50b40078c0a01c41a6400588ae156c0038ecf0022001499583f2810b021482542259e3606320bac1751325088e778860a844313042854201823a06f47a740458402011453a84c115210876715852d0f8d086e0328087089e3e7210bc00b069908560b0816319a5081672b914f0776081c2c74201808a23020ffc2a51c29014602890eb0c3507de01c908082373e0c3598455023645ba06ac0d503ed01b6152806c83fb06ac0d691a483f7171c3e141f59d861f1a0f3c2cb1e89006601680190461070675684551d6506de1fa887483471e9409e87d6830308c4983923e82eb26fc0918922826704cc1ef84b882e304cc48d4159947e15dc51c40a980a202a20aaca2f233e284a0a9caab15c5052602a82308257022c04482aa822b1cc43d540f983fe1edc55b40d980e205b2053cfb90eb901c6005800301b2029c2f98f01014e036402b905d00e2111c8a440718c1e1814095807124664a92053c05701b203e42cd8f01225641842ef80a706ee214423f928b05de188a053c59b20c244ac0fa8393014d03e629b81490c1d03d6085820281b3183c02b84bd052e036417b8773263620f47d840d9822a4522066cfc31e4d015e001800b02b2015c0ac80cd1b0203e453340cd9b0224e443f84c30c1d028e31c807680af183c7288877239100be0b680af005e028c00587550c1a17442fd80d90e360c92017c0f5005e055408680a30642028c173402f8146043407a8175064204340518171231a0334262802f00ae054c46b417580b6209c1bb837b0d36253a07ac0030146043407a917b131503d607a860a819b3bac066417180164a920aacd5f071d036649780d923b622a206cc8fd12da1b4c51340a3800602bc09880a3090203640b880af2392045c8e584bd044d028e00580af02aa05d405191ca82eb3a3c8e48a0d1152130c2fb417180160566959860a82ab120406c4153841a02546c24149912e27947758908828f00a410b40238922008a0a1c81d0c2104ee0058e60826f002c8104021809e008208ac0f7022904c65ac860a825f023c21b412ba4ba2d02094d33f1d85049e2f3880d097104560ed8e2c822714042d640f98246472207ac5f90bf62a2a066cd81133502de18385cc815f043405780b18006028a057c10d097a079a04ec3c1138501f606a81fc80e300bc4e5406d8b4e4b42035c26900cf4494405858a80bb014414f405b86f24b3a020c04112a9015e44284c512c501062468960807f2a0c2fe8b50805f2c544e0402596ce25ec0df8ada80171d64005401596420f0457a400b802a180c0058315036e17d401f802f0cc204c4428804106ba1fdc1be8215004a0284210822e808317d400580150c060c5401f81b7005e19842f6812b026a23d424c83b30082050c02b84d90e6e104202bc8510c061a4423f87108083002c05085f500160c5400a860310a206dc1a9861b08fe0104112882a8083002c18a80150c0611fc2fa861b036e0d4c4289265105500be01f802f002a180c020806b09b201b402b800b00fa0c540a1821d036e016c033837100e23c1413b805d01c101c61b8837d0ba601762d8805c80b700541dc800b007e00bc035860300820c5408b85f500e217b202bc0150d8a180c020887d0016015c02d837d0de501f61bf919080e3122c11e84a5162101b600a8603007e00bc0208689108a002a035c0150c06002c18a81b70dd901060058315036e00540d1812f079500be01f8117077200bc020818080cf09442b0841080bb0dc4481856e80b7002c18a80150c0606dc2fa852906ba0dfc37f404180160c5401f8361005e1a2400a924d04ee06dc1a183f0805f00fc00a860300160c540db85f5025e04dc2258241005e16a45ea402f877217d400a800b036e0c5401f8137025e112c10a802506c209ec92784af24ca0104017824104ce180c5ea859f00b60d8c179879b131e2b7a02dd191001501061a9861b068620aa01fc00b062a0e740a9400b802a0dac1dc802f002a002c02e805b007e477c2d58531003a17d430180310fee010411e8b1100d6) (ReplayFast.packedGroup 6 0x3ac7fa8ead081e33ac075800f1bd200e472c8179002610240398eab0c6e18ec3598f830106404c81d8e2903620702060c00f1bd205e408380131d62065c812809919d5020e07d881b08b6003c6f486712002020c75286bb05960d42041c00f1bd2041c0ca867102e6136c07d881b039e3adc0418f2f1d59020e0ca808300ca115c06041cf80260b3416c8ea501023aa20cbc00f1bd203ac3178eab1e1e136c34c4115832a003c6f481071c52045467580eb0e9e18bc3388eab02e6056626d8f0e822b003c7148de9020e004c2058eab204a19647c19172821f1014756408181de3faa027c00f1bd2041c22a801309e6136c7878eab00474bfc3169024801f013c75680811d56003c2028ceb007a07a2007c0fb0046003c23b846b1b1218f433e810f1c52141400990031cda073c72c410f9cb204547588023001e141400990130cd61b24264849b04f901be01e836c809f0454758800f0a0a004c027849b00de38a426486c31f06065a037c04f01020454259810f09363aac1d08eb10026400c736865700dd0206011801307fa3ab48418d890e663abc205808119d5045600784d1009f09f4011c0231b12302c7fe81151d56008c6c481871cda39640ca804f02ee003c07d8c0b015a056414385050026302c75280ef039219ec34081ff0c363a2c14e80491d423ad40f79028822b008c6c481871cda39640ca804f02ee003c08a81eb881633aa08ac5050026302c07581c90cf618ec08a8e8b1dce05647524115888a302c0ff40bf9d421c0c75240238046023c0c6402380463aac0bb800f1cb20454009819d0a2e3acc80986630cde133c26d84dd1e1e3aba04cc40b1d55008e047800f0a0a004c07d802301ca03a40738ceb1d4a39b420781d30a2e3ac412a8eb308e6101475a8e8b0d763ab400f853b111208ac17c80af1139008e00780991d6202fc714840f02ee14140098ceb0a3239b401186be817f0264758800f02ee1414009810b1f7e3acc05f8ceb0a3239b40cd81c90047008c33d40bf89a2040204cc4bd013238a405f8ceb0792040205fce59001e141400987610c7a19f40e790031cd9026600784bd0506010c0bb81eb0d72192405f80991d5a10c421991e51d5d07ae00981e19e3e065e8098e58817f0e8402185050026302c97f83ef07d64bf47598553017e115c75785171d6e39b435f90370cf20a1c322800901323a94218828b0e763a82007cc0b032e1c34007418f8ec20394828400f832e116c07d8489001e302c0c7840f1c9105561048154832f3abc0cb81eb1d61065e0f08eab0026103c2018ceb1d5a113c3e44061807a3ab4030801301d6065c4278f8f1b4618dc2ab866d0dae187c754836721ea39620f5c4bd001e1c3a0f4cceb002601da0f0c00f0812063e3878eb0829b11b40704115a00638a2080c10b009a09e2028c4592059008e31d8f8e801f008c0808eaf00a2434c007801311e623aa028c0231d56040475783a3001e126c009840f09aa33ac75a864d1d163abc0098c0b0006236448884330832362447d90a509fe0142080c00f0f8e0404758840f19d6004c24d80231d56003c07d845b1d6a100c75683a10c9a3a2c244821d095a00c400584f503010406007845b004612f486983b5096501be7df8eb280471ccc00780fb07fa3ab475783a51d6a102c2588eb10936004c00180230912118475b90e500db2afc26540238e2a3ad430a856f0aae000c5a8400f80da01bc75683fd08ba008c07d8eab0966434c2f185e7080a0fec6758eb508a6007c0078f25200e1892007c5e31c5204040078e6c820303ec78b80e30c4901be0368eb10862126c009806f1cda0f5c75590d30742195c759846f0a06064c0d88e591c5204240a686630cd619fc36483c301b2132a037c06d00de110c82e4081a6661d82037c0131d56434c78b90031d66396471487cd25fd01b6218849b0026103c2588ceb1d5600f403684031d5a209435886410ec201cc6c480ed1eb63a92036ceab081e33ac0368e6c801f3ac4218849b007a0db431b86391f0619fc1e2800f0dbd01b6075803d0026100c0398ead0c7219fc412401380de39b40368ceb052e004c6c4806d19d601bc73680fb0102145420184091d5a07040808eaa810305dc0378e6d0a32004c6c4806d19d600dc0728c0b08123aac72484030eba3ad41318ead0c6e18e41d086b30c8a439404c8eb708621e32036c40f0816020403684bb009a002c09c406d810201bc736806d0a2e3acc758840b1d56101424086171d6a3ab41d092ff0d6a19fc005813d1bd20bfc3ff857d0f490206758840b1d5602046f484a100da01bc73685171d6614142028eb51d5a4bfc35c86ad0006131a040c17700de39b403685171d66102c755804d080a11dc0058e591d6a3ab40d0801f25fe020435a9313239a19bc0818e19085a0a940b9406d881601b46f4804d080a002c75a8ead003e04e40408eb10c2a0a52040c06f1cda396475583a100ca004c6c480430102045486981eb1e2e400c7598e2925fe04249804139827a04e408784b280db045c0378e6d1d62057471481e9031e004e00984471816186a009c01300da03e602e826080db01bc73680f9030e37a40098ceb02d23ac42018ead08123aac1d08eb502b638a46d381c11cb20a9c0d480390106041c0448ea501da1ecc7e7907105621e642ab401380da)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2051c4d50016287c0da809909a2135405a81c301461e5c56885f31e02216c556830f064a045c0c88a4d025e2bc2051c1b509aa13443cb84d52246135410380a307ba153489f8126816b13542688b4481472bfc5a6409989aa23dc0018368810f432c4524085a19e452202ac3dd0d82134402a813881070e5410b4073805a27f2037cfff242a0442036d25907c60e440934061823e04744ed4031806200741184011a56e004202fc0ed21ce00ec349405d9b4e073a027c4f900d20b64312404b89b208f462f40479c4a33640af8e688047407c3ae401380961074321400f808e01740078de9009633ac01c80130146003c6f4804f1d621284009804b19d6008c75783a300723ad43268e8b01f619fc7b483c5086210cc6c4920302ee020c812404f8806011a025c405008f011c73681571c52008c7578ead25fa004c0f086b8808f012c0cd80231d5e003c6f48013009e3aac023805f00c2103c2018ceb1d5a03ac039863b0435018675880231d5e021c0278eab009611440cd805f00da33ac0078de909420e8c00984050cae3ab202fc0b500be33ac0078de9009e3aac02380231d5e012c228801300e618dc31e86b30d5a40ec75684031d62141c877405f80463abc0278eab0746012c0078de9002610142078ead100e3ac2027ce590096008c757800f1bd2137434c81ea8097008c757804b089e3ab4027805d87fa3aaa027c04f00463abc0258eb1001e37a402e8ceb00720db431c867f09420e8c1e284150d32396202ec0231d5e012c227810e8097012c75b80611d5206640278eb100463abc043800f1bd20174675803901d60db402f86390c7a0adc15e86450cfa3a940428d891cb20a640bc862f1fba3aaa02ec0611d52013c75880231d5e003c6f4809900de017415b8ea504aa3a2c72c810702f2102c75a8eab0a760e8c35487ff0d62197a04ccc0b01ce03bc6c482291d4901760258eb700c23aa40278eb1001e37a402e81791cb101760cc80231d5e021c7dd86450dae19dc0428d891f3a1abc00980811d4a102c75a805d1d5502160cc800f1bd2004c0bf90770102071c1438ea50706002202fc05f0109012e0308ea9058a06640278eb100463abc043800f1bd2012c675805f007203ac042cf5d06d9012e04c80611d520b140cc804f1d62008c757808700da33ac025806f80ca043a025c0231d5e021c0278eb100c23aa40cc82c500da33ac02580e701de36247528eb500ba1aac35986f5021d01760118eaf0746003c6f484a1008e1ffc1e2853b08620174745404b80463abc0438199058a01b467583a3001e37a4250804700263e747dd90870cba1abc7cb8677078a10c42198d89009641b40788177050e02048128ea5001a445c15d8ea080db017c0758f5d00dd01860278eb11d66008c757800f1bd203ec0d9845f0d1a3a840308eab008e12841d1806d19d6017c075806f0c7218ec33f83c508663624044847d1d6e02140ca8e5880db003c6f4804f1d62018475584a11d66008c757801300da3adc78d8d89086635e4041c1071cb101b60078de900c23aac0238eb3036603ec22f868d1d4206d40118eaf057e01b422480891cb206241508d890dce10cc341406d9d4a3a8415f80231d5e161c7558eb50b72043c37a855522e1018675981b301f6117c3468ea100463abc1fe8ead074a3ad400f847d08923adc6cd8e4f0aae3a9487285b922e1013e759840900463abc2018ead089e0194043800f1bd2004c07d8eab08be103c6758eb501d6368c7c7801f0aae18dc13b86d7056203840d88e591c5205e40304023809e39b40118403032d013e0078de9009e3aac023802301f6302c0368d8908b610fc28c840309123ab42078eb50b263adc37a8ceb00264caa036c00f0046013c6f48e5902fa103c6758eab008e0234009818f08620702027c4090047013c011806d08023aaa036c06d02ee008c1d784631cb2020c75981a1001e37a408380bf1b123ac400990250cb219b40b984db087e109a036c0bf1b12013c02580fb00d9008e05f8d89009e012c07d802300db10fc055402381063acc7588ead009e003c6f48e59020e004c0bb80230131013e0418eb31cb202fc6c48eb1082603ec6058ceb03d203b4752845b087e03e402e8ead00da05dc0279049265101b60078de90026420c0178eab094201b497f4083810602fc21f8d888107020c00e886a810748e47558465001e37a472c8107017e3624758801301f602ac0bb90250cb219b40418e6d08561efc26d8173033a0a12041c00f1bd23ac472c81070026409432e80830362045205fce59017e39b40e48eb3001e37a40bf8eb1022a06c4041865d0181020e33d8082817f3ac4046800f1bd2004c0ff8ceb01ca1d8472c817d0c5e02fc0ac8eaa83ff3ac40078de90026102c7558eb50942185425d800311d1072620981ff001e37a4758801301ce066c0bf85070392102c33d8eab1f364bfc08741ff99d603940f440f9887e101467580ed01f23a920f4ceaf001e37a46758039002607a403986370d661ccc75592ff23ca3ab20f4cc0b0e19073e90a84e6817f003c6f4817d020e18dc31c866d0c8a02fc0b941c1801e37a472c817d19d6041c00987610c6e18e43368645017e05cc0cfc4db245902fe0078de902fa03ec0d0819f1d663aa423286bd0b8202fa0cbc00f1bd2004c2078ceb0072) (ReplayFast.packedGroup 6 0x308c5c38c3d057200f41318c3b03e616e483a8cf30c6e0a1c35981490dea05cc61a8403187212840b488e6802b008c13180fd08c20b5c00a8069024e16d2034c3bb0ea6104428c81eb01bd005616b81f301fa008c2f885ef0be618642fa8195002a08c484b8149006a308c5c38b9f183605cc145806902ee071c0ba40158776008c2ef861902560aac8c48dbb038e10442a98343097a30ec01185ef0be61bfc1f88777073e308c5c38c3520ea18dc31f86b30d8e0fcc2c184550a1200520cac245024f154c0118c23170e30d461b803d0e8503f601185a504c503d66198445173d020e01e803b17f9008e0118083003e30ea011c083011618642ef8e95003e02242f7824d04b2094c60a8b93183e2e9c15681b70622008a057c6311699020e2f885ef0be617d404180af049a094c12c80df01fa03d409e822d175e2ec45d68b7b007603ac0af816b00ea0a0c5e086371f2a3dec5dc82c103da100c5de40f5815e0964126819501062dfc06f80fd0bde17cc0c580f516fa05845c884d9170617c42ed85d90bde100c24081271719065604180af04b2037c07e824d0be2176c2ec85ef0be606545f1818b01ea2f1c0b18bf109b2100c2408bed024f15c42ac812716a10656041818b010602bc06f816b02be03ac12985ef0be603d45ec8bc909b2158c282863d0cfa03ac0bb85ef178a06540e5821b8706085a07ac5f30bea03d207ec5f30c3217d45f98b93050a05945ed80fd04e502be04185ef0be202bc0f588f701b223ba0f5cb8717ce17cc30c85f5043605940b980fd821607aa06fc5ef010902be61d85db0bb2093c0078405186a15642b880ae810b071c47b408381fa021413e808307f21184918408381fa020c0428c3b04fa037c4a782998be217bc097427d84fa0382042c5d901ba0212041c5ef0105012e2f785f300950a5e5c986db174d086e10d8bce850b057c12c8b92850717c42f785f30bea08b45d5427d8bb20b2c166862284372e1c0af8be6840b0c3c1928fab022e081c2a28b5122a249942cb927c83bb149403540e981d20a3c172416d8016286c0e3816d12fe23dc6aa8a9e82db05b40eb861282db002c50d88e50016286c0eb8d5102d9075e2ff81c70016287c2ff81c7150617fc0e38071009e4984301827d16a107260e38b1080e301c40e4909080e3077403885ff0bc236345a6407183ae086c14181dd00e217fc5aa85ff0c062d442bb851f061a1fb44e591b3040a25aa10dc1dd0bfe176410d90431665086e03882830bfe086a0eec1dd050717fc541414d829a49220eec071061a17fc3018b51039217845888af105060eec1e08b4d03ba127c2a68207239d0a0e2ff8dad11ed09f618681dd97662d520ebc5ff162101c62ff8070826300c409841c98bfe08f20a9c15315e101f603e83ec829b0ddc94181c903ba47b494586230ea205320e4cfd506ee072431387a70e9507261bb81c903ae47b431141c986ee4a0c0e4427996ae272c5108b4c8147028c26c410d8eaa043213bc50124d502fe05f832884e3102474440c38e26459406142558b961ce4311421394a2084c6dd40af84aa2d1c31580ae84ab09545658271167e03645a886e511e109c69098220815f23c44e2800b143202bc53e42559ea608861108b50815f0c34191920d1006081c5a38b0b015e050c5a84221862229f20b6c8bd14ae2a341108a7081cf05b45a88a830b22039c13883bb0aa2081c005816d2196287a073c25d001605b412a8a1316624a441868bb30bce498407384ea84e305b4240827904ee4bac4b580a1139609c45aa4279801605b450f42778b22178493b854a84e314940358aac81871c4c07085ad0b960b2c311408183320adc040867d018509762c8905c84ab081c0058d8f142507060e0856484770704138422b83823f3a061c1c1018508562268e628413082410a42299faa4362035c30f00d5088e2d782f10b9508260018208843b047447b4215842a2cea10dc80311ed085651185ff0c262b142ff9211160a23ac2ff82211669082684c860a83ff07fc146828f183107fe5fb828b17f107d61cd901a83d7080c09e41a983521e9a0f4c65b066227da0f3c5b703c3154c001858483232854521819083a3165481641cf93ca2d3205bc0b702790726417848681cf46f407341c18382071e00180550c1d0706418800b06ae40b20d0c4750e5906768fe8a148337254c55d81bf15e9015e10b81e31cfa063c02b872a814b166c052419780661bdc7744191864628520c7c811068905f64488147842a051a0bcc1d1073505ce5db861a829b06b40a641599e4e2ab20a3ccab02d63882030d33500c224e4090892482631b8c72e40b1803a214a042c5c10fa1015600580d9000601543aa80af040e088c952405580aa0364001813080ab02c423b800b097a02bc17480550c5602140b641398a1a14240da84bd032212ec04785bc825f260c093c86d0af62d1a08fc57d16a1045616681e6822307f47d1410f821e21ec44981bf1135043e47188171231041e09091f881f708bc1c340f9856607bc87e40f1a57e10a2077c1390975039e23c8a5c81030664040403f909a00fa060c02d028d02fe14791c4809f37440278603261e17742f5847703e902d64d2892d135901a607290f30fbd013e27c84e9009e2574034404f8902119c2da895d009d028e05184bd0a22)) (q (ReplayFast.packedGroup 6 0x15ac02a402580b200540118b8500860ff4012801f013a03dc9928fdd091203840bb82870a0a07645bf851b0d4206cc5c4409d800a2e040118b850bde17cc30c82af16f20a3c36540979702008c5c28b79051e186415785f10be6378c2f785f5028200bc0ba8b7a80b30ff45c683a5008600940028b8100462e140168015086211145bc809b0c8e3e6c8729321172a154c16b85b4808700140118619005a010c02c8461012e0abc15480f70139029e5c0853b171502762ec85df0c4a0f348d44097805a3cdc00a801f00b2010c2ec85ef08c200140118265012e03dc3f58216812f01942f78069838e272a032c02303fe2e745cc82891735017e16b906880b31764021862080ab08fc03440438a2617bc2f984d8805b00140324015802a2e4c00284090092008c61890730c6e1acc2f785f3005a144c26c402d8806314c2048c4b0742318c22a83ea802b17643b68c5f172600140168015004630c4602841118a603b401d80750c6e1acc990873318b100560168b93002a001401183fd1862301402480ed00ea18dc31c8f831ef619149968c1500aa307c02f85a5008631942c38c5880ab0b5460280231862015407f80f717e62e9c7fd817b17c1015604590550d7a2f6c0be901317c1010e0118c310fea060c218809b174d00b65c98015000a008c30c8553005a0ff49918c31009203b403a86390cfe3d541fd8c59003a0e7c021827309420f142188433174e03dc05590cf25321a3415440438be617d48e6402d800a154c00a8411180a008c618861904be3bb436a82d50552307c014802d0ce61bfc7ee82891f5a10c40d58147052d00965c885ef0bba116c22f846f171e13b402a8a4c802b2e4c00a80430aa6008c2ed85d9004a100c204857118a648c46258c3105ae0e8407685630c6e18fc35986a307e64c8422a8c5918c60234243805917e500960028c04802b00146028b93004a314c01d8043004a154c01185db0bb202746188c450ae248c407682b7002a0b5c03a809701fe18dc63186b3059e4c8462c409d804a104204bc1a7012d012e01185f500ea0db403b808117ca05a40108bb4804b00145c98c5f07fa4c8c0258c050076008c61880ed00ea18fc351863d0cfa18e43228477180a00ec0118c31188a18644768273013a03cc1cd802517e502766028023186217c42f98619055e2e9c147809b013a26d204bc4550455021e01180ed010203cc4768bb48087176402186248107029c04d4081804603b40728b9c80cb008c12f40438bb2010c06888708087117c0028023008601246258b9318623014076806501fe145c244843100ea18e4322867f01362e9c3a98c5907460f1404084030f5e314a040c6190bea317c250802104e501960118c311726001460280ed008601245f980750c7e1a8c12f8059804630c462285df23161a7460f828706ba2182012c16b01da17c42f785f3056e06641c29065039a2af407481770a0a12fc02c8025033614e43824059987e2e84832869d02ee0a1c8c6404981062e2c0248b8080870ff40028023172630c46028c4518a603b401d8015090e145c57280750862111431c8ba70c8a026a00acb930076008c61882b70be217cc30c8bf3033200542278c590d4e0ea421d8ba70a4e02ec13940159726008c61880ed04550016002801507fa010c00a8005049217642ed83fd0ae217bc0e38b51000e11842da82d90c4a177c23f82d301960eec01185f10c322e4c6188c45183e01642448445174e0aac145865280b3102462f8023186203b402c83fd18a603d462c844f00ca17c42f986190bea11dc28b930904262fcc0bb816b0101001e12386e8800b00540028007008501be2ac8b50808703f414c40078086005401185f10bde17cc2018b91185a311c07690750c7e1a8c0038bc1049207a46098287056a021a003c5f10bde17cc2fa822d00de2f640ad88f7000e3bdc45c4043802a040c04b8b8b00862dec0ae816716fa055c5bf404380462e142f885ef0be617d4124865b03d204f45c1810b050e05dc15a8b7d02c22dfc0c38b790086086c7c640978206008c2f885f302c60414124865b03d2042c1438bcd17960ad404b4105820605ac0b481631756055c5d641038be217bc2f985f511ee001c4f24097812e1a7c31d878520ea058c5e9409781da17bc043c21b05c9001600a8207004617cc30c85f5000a100c9918b931862317c01e809704e641cc31b8f830cb6042c5ed8be102c6021c7be4097800a100c62f8b9302d24c8c25082070be217bc2f988e11ca623da002c015004618645c98c311896314c01e83a1012e09cc0028bdb0492040c31c90728207008c61880ed18a617c42f785f30bea30541618c65020a307c8b3810302a2080c11641058bde06a40e38bf302ca23da04bc023186203b42f885f30bea09240f4813d182a196c143817720e6040c31c91670c8a307c04b829b174d0016629800504923052002c15b004630c407692550c6e046c6318f83020a00148318c650c3e311207ec5db0bb249c207ac5f10be60ea421d83e8802b00545c38c3301fa30ec1fe8c3501ea154c2aa930d187903d661983fd186a008c61180ed0be217cc30c85f501ea1b8c1d48c3703ee47340b940f58046308c0768c33087603d489c8c3681fb008c13140df856a1d5c83940698bb20fb200ac015004617c42f986190bea) (ReplayFast.packedGroup 6 0x5400680050bb6176439b85f10bde00440974015880a0012007c1c7001a00140078251002a101400ecc1318be176c2ec85ef18a215c40374015881e0012007c0230bde17cc30c85f5001e0abc00a813d031a08f436581d30f4e019200ac6190046003c15785ef0be60054365400f8bde071c47b85f1004a0074016800f04322eba007c4bd0bde17cc2fa813d0042003c28d823c805b001425e85f30c3217d4139802102022fcc0b08bda804b102c002401d800a12f42f985f5177600840808beb02c22f4a00ac023175e2ed41478000801f00340028023044a07d2006c0050bb617642f7840f080a30ec61c8c35001a003c2b88559120e2d42006c0051876102c619840f187217c42f785f304962fec29d81ce800b001400685db0bb200742b8801509de008c2f885df0bde17cc2fa85dd090211e43af802506ba071c311802d04da16bc275848704120e6c01f802f04b63c245038afb10e62992017c0250bb217bc00685db003a15c40e38b51188230342ac8c44805b009400a800509021d7c23c84850bb2188c0898b16804b005400280230c32187c2e5401d800a120423c8015004617642f78619038e1d7c3a383ed1dda006c0f982a9219e01944e5400d8046003400a80050bde17cc30c85cb0902100c00e861f17222df45c4802f17060cf4022400d802a00142db80230c32007420183fd0b96009430f800d187e309c5e9932301da058c00f916b1f92303c31f82d70d46121c7b88bea801b007420183fd004a008c0168bcd02c6005400286190b96187c612803d00ee18dc7c18f7b005e3024831800d046900b601e8015000a008c30c85cb0c3e03b403a863f003a100c1fe8025005a00be00280230c321bec2e5402d8d46001401186190b96121400a85b7005a3054606801f1ee200bc5f1402d8d4603b401e80050b6e0ad439482eb070600b40b1901b179d00b6076802d17b645ac622402d800a1b1c0f3802c805f06b42d6402d850e001423c80230be217cc2fa813104bd009600280230c32172c24280150b6e311c6168c5f20ea03b400f863f08fa1a8c62182b71ee20bac5f883830edd007600a81b1000a176430c85dd090a12040614015800a17bc2f986dd000a004400a802d003a008c62e8c2d1886314407682b7034e115411d4015805a1df401685f3000a120423a8485003a008c2f786190bea005462f8155052a01fc2e58c5318c630c401780e301da2f6c5f9811b0a0e19dc0128b06802b00b40028475090a00740118619003e172c80380e3002a2f6462e8bf118a2057c7e5811b0c6d00b600e800500460ff401c802d00762f4c6248c27188e0694076807902122f7a01dc479090217c42f785f3008600ec62f4043804618642e582d90bba11d423c8481090a007c071894f0326139c7898043185e30b45f28bdd1856141c450404388f217742738f13007a008c30c85cb00222f6462e8bf118ae057c22881c10df6304a01dc0af02a60f0406c8b108073001401186190b961214016802fa262401a016c5d90c4900968fd86be803b00142f785f3002a1b745c84015800a00462f785f3090208f2002c0230be2001400a8043004a00445c280a704be00748688b950b722d2a00ec005004600540128011170a029c12f85f10bde000c5ba85b900be2e52008c043002a009420880050092008c0088c2d17f2309c29d804b0c7e1b1c12f802d00462fe429d845d0be217bc2f986191eaa0fec0578c2b003a11dc24183c7173a3bb415480ac805b17c42f98553005d0046002802304be00b40028025009203b400a80750c7e1b1c02185f10be600442a990d103c216e46038c4d0a7600be4f28582802300b40028025009200542f885ef0bea00443b58003005e16e415c8b7519e6083401c402f802a00142f785f10ed617d4008802d004a00bc01ccb0d17f900de2bb811e805f00542f785f10ed617d4008802d00860094208802f006e1694626403789423c9a017c005004a012407680750c6e3ea407c8eed00be3082016c005004a0124076801500ea18fc36386a3008610446018c470a7600b401780370b7216946304037846e3bb460e402f8aa643442c085b918c1009602180250e66315c02180251722008c6168005180600ec83986370d660ff4628802d002a0e943a190e50aa6017c630402587fa008c012802f006e19cc01c805301d6021c5f24039800a0ff402185f10be600dc6f1802f004a03b401c803b0ae609bc2f985f51ed500e607683fd0be617d45ff857300723dac5d74053800a00b402a802318522fe401d814f210100de0178025000a00541fe802d00aa008c2f885ef0be610c423b846f088a020401b8c2917f200ec84087e70aee02ba01bc08100a62ffc5cc80370ae5014e01d90730c72191404d8ba30e86154c2aa85b5175100be0128005004600bc218843b088a30046158083174900be0128005002a0ff401680550086007c01185f10be600bc07b93250d4e014c0bb8c4f180230ac1f4803b20e60e7c31b863d0d6619f48728c5b08c21224070850503b2064c7d28bee805f17c42f98de3004a00142fa8059028200bc399861900460abc2f785f30bea30046158ba5177e0a3c0ba40598102008c0bb8059180230ac5d285631f723fea02cc83f01e9009600283fd005a01540128b8f0d4e10ec07a883f012d01562ed85d905ae))) (q (q (ReplayFast.packedGroup 6 0x1601381d10056009c2ff800b003a4a2400d802500320014011825f022a002413a4019804200c400c831f0a6a00e2015c589004d0096511802680473d4c013401b804e17fc309801d004e4a242ff804708f2184401280590ca21efc005848100561c2440f801b0ede062a00dc00b21f2008c09f801b04bd00ae00b8091027e42a2012c0270bfe184423c80252512002c05b8051002e00ac044801f0e5e0fa470387e5000210cc7024051804e17fc005804700b23d0425e86110e1212040fd840f090a253c2d68f4506c61e7416a816d04be081c0288033233a064202cc02708f2009428084e880a3258c01985112156043c38f9243118900962ff800b004a03c2023c1d1004d006e00d83ec804f015c00580eb002a01a4013825d00a1009e00a80270122075c140804700b2014609380b900a101661828481001616442178485129e068411e86dd02f20434054908325b1011e00a8068804f005402d8047024e009c18780591146019202cc05b004e002c0238015003a088424085b700b202d403e807f0bfa0c3c0988fab1f8244cc0e281c303720d0477782370cca1a7a013c00b002a009a023c05b002a00741108525001609740eb8067012e017c089804680cf097400e82210a4a002c187806b0bfa01b403380e680db007411081d703b901ae0eb806b00c9019e0418131093a175a02dc01500160074110809b00da01bc186805b024e097407383bd00cd016e906806c80a301640364027812e026c02f916101390076413801d2662085402d894e803b16a401387450a8e002c00e8029002e08c400f80c5011a0224045802708f21204059874d00f2402408880510812043c25b401d804e11e44138e630c060854240845f129e0b548078233080a179c5e8825f01620072098c05f1aa20192013c1350b5204c47fc86030c224a242a98481001616dc0458017004e0224046801f0d0e04fc854872f1bca381c7058df500020a340f7814a82630b744138363026a4cc40984135904e11247314131870e03da095cf27023a0212071c0e301aa23e40574129838e2432093c1c7169900460e38010823f071c102411b838e067205ac1c70169044e0e38a3c821b071c0d1410b838e1e1a084c1c70f49041e0e382c8820b071c4254103838e1e2a080c1c70f5903fe0e3874081fb071c42a40fb838e20ca07cc1c7105903de0e387e281eb071c5ab40f3838e2a0a077c1c7155903b60e38b4481d7071c50f40e9838e2b62072c1c715c1038e0e38aea81c3071c53240d9838e26ca06ac1c7140d032e0e38af08187071c55d40bb838e2c0a057c1c715e902b60e387f88157071c4a940a7838e25d2052c1c71301028e0e38922813b071c4ff409b838e27b204bc1c713d1021e0e38a588107071c4df4081838e276203fc1c713a101f60e389ac80f3071c3b34077838e2db203ac1c7152101be0e389a680db071c5254067838e2aa2032c1c71349017e0e3899280bb071c4b54007838e001a02cc1c7061a228c5a64057838e2d5202ad1ef0411014e2478208809f430c104404b89da0822024d1850411011e1898066808b0bdc7d88773090611cc3ce402380464c4a021c1bb023a090201fc37706bd00f617080fa8077221c44180c7110100e624c800e806700bc55c8477158e00bc55c8003157a002c4f988f9119500be0178ac9001627cc2e18e8909aa2af41e08107119500be0198abd0b86077c0174033949e232c005880313e500be00589a913e6050c564920d149d00b60278208800b001403e4025800a04a2011c00513e9008600280d4803b001409b4015800a456a007c0050bd9000e391800f001600748e88003002a00fc25e8608803b11dc011800f8016003a00ac59700420f5c2598ab701de179c74c400f801e082400a802108ee23dc00e8b44804311dc0e383d7004212ec00780a2804301b4010802381b20432010c135022e00545568f27143d0056002834b038e11dc005800f07ae028c2598ab701de17ac11380a52499003e00283d71b4a4354861848f00ba12f404c84d100424744168800b038e180c00a8025044e008c2f48f310fb600345a6802d001e287a016cda504ee016c37f4023800a002c1eb90c300420054012822721aa026430181c705a24744268805d091e369401680330e6a01340068b4d038e00bc10b818f03c639dc0118046805f1f7402d827e801f085c0f18047041a003a016c021002a00948e881c721aa0264005860309a212f41eb90c31c323ccc2778217031e078c0068b451ea22344491897b130a24d2012c005091e0f5c8618da502e204b43838866802b071c01091d100160f5c8618117227a104c00681590029008e29d80568043001480280051e02002c0e38b5108f209e450f401d943e25ac1008aac802b286c51a8a3d2115004650f811d12d5003e4e889ad09be248a006c0051e01001e10e8d50800b001400684052462008c30c85cb001e17bc2f981d50f06001c1288c3d184616e461d400f801a008c30c85cb001a00142f885db0bb217bc0078c5f187209442b6812e801f00140088257001d00460068005080e48c42f885ef025e30ea007c005080e10340068011001e3192008c00d000a101c9188298801f00146298c4b180a094442b8c14801b00140068257000a103c00788ed18be071c0068005002a0044128801c8023) (ReplayFast.packedGroup 6 0x45c79380ea8023003c00480cb0016001402984350776013c2598117097a02648558f270139003e00780090a0a002c014400f839200140158fab040e003c01e805724f210641dd83c11be2008c093400f805e0014015830f0016003c0848324801f0024282800f09de08f4284400f801200f4002802b061e075c19281170042104c21b808f031206d411783888013000407a8009001e015c00280ed0c56049c00a8033005a10640058f650b3e1684008822106c6397c27784e301d605bc11c805c802b030c002800b01aa005407080cd2265005600580d5000a04ac055400f80ae00140058009002a285405780e900fe003c1708269024e0a4c08f80a6802b01a400a802d00ae00141348fb324860d8c0088f030b1a02b4061841b06ce427c8b6820b0d050056005809d000a0d3c0898eef012d00462cf85a10069003e50a80b900fd002600b80ec800b03bc007814d0012001401680ef001e053400580110072000401580150102029401d80e5020e02fa00ac05701de003c0a680148013006c002802d001600440778039000201dc03f811b001203a400c916c802b0044034803301de001401680390022498c00a401b800a00b407780390022000405d80d9015e00dc055400f802203bc3f88216800b002c075800500ba015c007803f0441003e00d84ef01de015c01286030a56032c784848b020a03ec00781330dee0f5493a401b81de006c01e80410442180c08c8e5f0b3e007c00e404180ae00fe01e85a1017a032a00fc01f244603da01ec00101e900ee00080e502160e3201bd2630185001601580370022001c0328005010d00de0058017010a00dc50a8d5500e900de0428011001603ac0de811d1aa200dc0c2403591ba0882008c0ef0022002c01a4019822e014c01384b9097a0eec21c843502fe104c05384f10095004600c80108013002c004403980320282011d2650441007600c80a1003a008c312402981c60212012c0f3024e006c906802a803b03240e98e2c803701a400cc00d00720dfc1be83770032007400d91df20ba00a40c6860103160a74012812d06c211942348197079e1e4a014c01d003200e41bb91df06fa121a00dc039003a00641bf837d0c56015c000803b003600943a4818c804b022404f401d807200641bf837d001603ac00e84fb03b220dc9238100803b00e41be837f227e0fc200cc029003200e41bb801d004a146496940258966178c2f58e950fd1007610b801d004900a601c801900162c7c1bf802386fa0fc200cc03906ee015c31580290076008c0108055003202340cb84291d96180201dc1270196035c0e4402980720ddc1b1862b024e015c00580eb00020a1c1a78049005200cc07a80f901e6032c076838705c6432c20c83891eca07bc0dc85a3076100e601c835d0bca188a014c029211500e6315812700ae14841af826718d500de032809501c1005e27b800b002e00d60798d5101d500ae00580ea802f002c015801709ee0422015c11703b6062a00bc117102a005c10780118016004404240298832032a00ec029003a1024804401d87fa0f7c014812500060eec065802b003a00c693c805680570eec913402984e200041ee812e804f014c25a40258006009c0298491004a3b7c01580270926014c0428e6509ba3b8c7df80288057009c24880530006399401584730a2e1f3c77184dd1dbd009e00181f1010a009c8018e3b005613446c38ee10816058c68d402b8062117c01540319cca012477184dd033e3b7a015c0010e91009e04281f1025a000c0148fbf1ee6012406e8ee31cca13740138ede805322ac2078718804f136c215402589b610b2011c4e7041100862748208803b13ac104401b89fe082200cc4950411005e0228c16802b029c05192670b420884301803d0145004e2cc8e5f024e088401b88228013046c0948a14800b010c0424001800a000400e80090efe0fb418d8851003a0fb4014894e801312040048001003a3bb400585e500e217fc12e80190042087c1ad40098002007400485e50182018a004c5950446005c000801d04aa171c776917f0551000600a802314461204050800b027a00241bf8023234a1404104801b0bfe00747a08403097a06bc0fe92890452002c24080a10026036c0678479231a097c1039095006205b41ad87a3061600d4012806100021e2447f852f004e32b404981f901bd009e49b893d018e24e2012c00b041217fc012804100762ecc4a6850b12dd00963c08ed11d1e034c0fc914e8047002400d80130452085c131401b8b92002406785c704aa0dfc2f2801301b63ccc1ad909504c207ec10b40138012033c00e801b0b8e07ec12c8221080a004a00dc58908f2006a010c37f01b61de200dc009080a102c1bf80cf0e7e48b400d835b00f61e4a00dc22901b6425409d40098902002c00480d10b5e1dfc1be85e300e2223c00a81f105ea0b6c00d807304f60134108401b8efe1784240807125da00542f185af06fa002c16d827b0302097a004c94f0902002c0458089018a007c01f8017014200240f28589020603f407b810101fe0c3419281bf028a35fa00bc00b0c560a42004c08b007e007c062808d0902002c05081e5002e002494480190bfe3d0490b826b0e5e3a8c6f08df51c16381c2c387268033049c03c8103241a040200bc0170052002c12f92890461)) (q (ReplayFast.packedGroup 3 0xca002ca6711b6002c6aa8a0880073d4c000c00500060002002c02b000a005c005800702120214000800d00ba00cc1218068800f02140e48001001a211c3c780ee800b02140e48121047a4682000c00b0002072407580f310060212000c00100ba002c075800701e5000600480cb001603ac00080f5001e0e0c0bb905d000a18ac09380570a4203cc6a890cb022e04e427780130b3e16ec2df858b0a760acc7eb8438800b001400580eb000203d403480f3241a049c08f8056801f004400480cb001e001401580851e4e045c01990ab097a12ec1dd80308023002400780050016014c0088413009613bc28484bd004e) (ReplayFast.packedGroup 2 0x784bd000e003c25e800b114a000400291a102462212000c00f097a000408b80090016003445240018002062c0088002800b002400240078002002c00390ab00122c1c50a880314f100069098000802307f4000400380064a8a007ce89000100366a891a11161001600288828013288c00040078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28677 : (runProg 6 (evenMask 217) (s28677,get4 s28677 0) p28677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h127 h128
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have good : Claims4 f s28677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4558,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5364 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z6378,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z3046 121),(R Z7133 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4740 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u117 117),(R (R (R Z5478 u43 43) u91 91) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6731,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3491,(R Z7466 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4885 u76 76) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1224,(R Z5748 u117 117),Z1224,Z1224⟩,⟨(R u127 Z2443 127),Z6823,(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R Z4008 u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5054,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),Z5974,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6947,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4603 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z5390,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1899,Z6490,Z1899,Z1899⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7200 u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z288,(R (R Z4784 u76 76) u91 91),Z288,Z288⟩,⟨Z1115,(R Z5506 u91 91),Z1115,Z1115⟩,⟨Z2151,Z6753,Z2151,Z2151⟩,⟨Z3548,(R Z7568 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z456,Z4934,Z456,Z456⟩,⟨Z1288,Z5772,Z1288,Z1288⟩,⟨(R u57 Z2512 57),Z6850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4044 u76 76)⟩,⟨⟨(R u7 Z720 7),(R (R Z5218 u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z6070,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,Z7038,Z2826,Z2826⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z6574,Z1957,Z1957⟩,⟨Z3359,(R Z7294 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4811 u76 76) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5613 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2255,Z6780,Z2255,Z2255⟩,⟨Z3670,Z7634,Z3670,Z3670⟩⟩,⟨⟨Z491,(R (R Z4962 u91 91) u117 117),Z491,Z491⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5798 u43 43) u107 107) u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6892,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4116⟩,⟨⟨Z775,(R (R Z5278 u43 43) u107 107),Z775,Z775⟩,⟨Z1729,Z6154,Z1729,Z1729⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z7058 u28 28) u77 77),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4683,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5460 u91 91) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6698,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3422,(R (R Z7341 u77 77) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z333 71),(R Z4862 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z5650,Z1197,Z1197⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6802,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3854,(R (R Z7764 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨Z553,(R (R Z5021 u43 43) u107 107),Z553,Z553⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z5833 u117 117),(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨Z2655,(R (R Z6922 u28 28) u77 77),Z2655,Z2655⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z806 u76 76),(R Z5321 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1754 100),(R (R Z6286 u77 77) u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2955 121),(R Z7080 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4574 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R (R Z5373 u43 43) u107 107),Z869,Z869⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6406,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7168 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5488 u91 91),Z1077,Z1077⟩,⟨(R u104 Z2080 104),(R Z6738 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3503,Z7489,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z398 1),(R Z4891 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R (R Z5755 u43 43) u107 107),Z1232,Z1232⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6833,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R (R Z4016 u43 43) u76 76) u107 107)⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5200,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5994,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6961 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4610 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,Z5398,Z907,Z907⟩,⟨(R Z1920 u117 117),Z6506,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3318,(R Z7217 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z294,(R Z4793 u76 76),Z294,Z294⟩,⟨(R Z1124 u94 94),Z5549,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6760,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z462,Z4942,Z462,Z462⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5779 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2525 57),Z6866,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4068⟩,⟨⟨(R u71 Z736 71),(R (R Z5238 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z6098,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2856 127),(R Z7043 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4660 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z5428 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1969,Z6618,Z1969,Z1969⟩,⟨Z3376,(R Z7300 u77 77),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z320 71),(R Z4828 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5619 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6784,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3732,(R Z7641 u116 116),Z3732,Z3732⟩⟩,⟨⟨Z499,(R (R Z4982 u43 43) u107 107),Z499,Z499⟩,⟨(R u84 Z1435 84),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2607 u116 116),Z6897,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4204⟩,⟨⟨Z780,(R (R Z5282 u43 43) u107 107),Z780,Z780⟩,⟨(R Z1736 u36 36),Z6178,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u104 Z2920 104),(R Z7064 u77 77),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4428⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4698,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5465 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6714,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3428,(R Z7401 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z337 7),(R Z4866 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z5714,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z6807,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,⟨Z3966,Z7822,Z3966,Z3966⟩⟩,⟨⟨Z561,(R (R Z5026 u43 43) u107 107),Z561,Z561⟩,⟨Z1564,Z5845,Z1564,Z1564⟩,⟨Z2659,(R Z6928 u77 77),Z2659,Z2659⟩,(R Z4254 u91 91)⟩,⟨⟨(R Z810 u76 76),(R Z5325 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1763,Z6314,Z1763,Z1763⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z5379,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6422,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7177 u77 77),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z261,(R (R Z4769 u76 76) u91 91),Z261,Z261⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5492 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6742,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,Z7503,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4899 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5759 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6840 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5205,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1638,Z6014,Z1638,Z1638⟩,⟨(R u126 Z2809 126),Z6974,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4615 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5403,Z915,Z915⟩,⟨Z1924,(R Z6526 u116 116),Z1924,Z1924⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩,⟨⟨Z298,(R (R Z4803 u76 76) u91 91),Z298,Z298⟩,⟨Z1129,Z5575,Z1129,Z1129⟩,⟨Z2177,(R Z6766 u77 77),Z2177,Z2177⟩,⟨Z3641,(R Z7593 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z483,Z4947,Z483,Z483⟩,⟨Z1328,(R Z5784 u117 117),Z1328,Z1328⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R Z5259 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2868 127),Z7047,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5436 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),Z6638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3385,(R Z7308 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4834 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5623 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2279 100),Z6790,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3757,Z7654,Z3757,Z3757⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4989,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1461,(R (R Z5809 u43 43) u107 107),Z1461,Z1461⟩,⟨(R Z2612 u116 116),(R Z6901 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z787,Z5296,Z787,Z787⟩,⟨(R u100 Z1741 100),Z6198,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2941 57),Z7070,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4436 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4712 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R (R Z5469 u91 91) u117 117),Z1046,Z1046⟩,⟨(R u104 Z2058 104),Z6718,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3445,(R Z7421 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4871 u43 43) u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R (R Z5723 u43 43) u107 107),Z1212,Z1212⟩,⟨Z2405,Z6812,Z2405,Z2405⟩,(R Z3984 u76 76)⟩,⟨⟨Z620,(R Z5038 u117 117),Z620,Z620⟩,⟨(R Z1579 u63 63),Z5855,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2663 u116 116),Z6934,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4272⟩,⟨⟨(R u1 Z823 1),Z5342,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6334,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7109,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4596 u43 43) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5385 u43 43) u107 107),Z897,Z897⟩,⟨Z1879,Z6450,Z1879,Z1879⟩,⟨(R u126 Z3204 126),(R (R Z7186 u77 77) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z269,(R Z4776 u76 76),Z269,Z269⟩,⟨Z1105,(R (R Z5499 u91 91) u117 117),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z6749,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3525,Z7511,Z3525,Z3525⟩⟩,⟨⟨Z446,Z4924,Z446,Z446⟩,⟨(R u121 Z1271 121),Z5766,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2498 104),(R Z6845 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6046,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2816 126),Z6981,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),Z5410,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6554 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3352,(R Z7253 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4807 u76 76) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R Z5599 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),(R Z6770 u77 77),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3647,Z7612,Z3647,Z3647⟩⟩,⟨⟨(R Z487 u76 76),(R Z4956 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),(R (R Z5793 u43 43) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2570,Z6888,Z2570,Z2570⟩,Z4100⟩,⟨⟨Z768,Z5272,Z768,Z768⟩,⟨Z1706,Z6134,Z1706,Z1706⟩,⟨Z2885,(R Z7054 u77 77),Z2885,Z2885⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4678 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),(R Z5441 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1997 7),(R Z6666 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3412,(R (R Z7322 u28 28) u77 77),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z329 71),(R Z4857 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5636,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6796 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3821,(R (R Z7739 u28 28) u116 116),Z3821,Z3821⟩⟩,⟨⟨Z547,Z5016,Z547,Z547⟩,⟨Z1484,Z5821,Z1484,Z1484⟩,⟨Z2623,(R Z6918 u77 77),Z2623,Z2623⟩,Z4231⟩,⟨⟨Z799,Z5310,Z799,Z799⟩,⟨(R u100 Z1750 100),Z6218,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2949 121),Z7075,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4450⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4724,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1054,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1054,Z1054⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6724,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3470,(R Z7446 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z365 71),(R Z4880 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),Z5740,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u127 Z2430 127),Z6818,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨Z653,Z5044,Z653,Z653⟩,⟨(R u127 Z1588 127),Z5954,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2668,Z6939,Z2668,Z2668⟩,(R (R Z4280 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),Z5346,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1797 100),Z6358,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z3020 57),Z7119,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4562,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5366,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6386,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7141,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4741 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5479 u43 43) u91 91) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6732 u77 77),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3498,Z7470,Z3498,Z3498⟩⟩,⟨⟨Z387,(R Z4886 u76 76),Z387,Z387⟩,⟨(R u84 Z1225 84),Z5750,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2449 u107 107),Z6826,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5197,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R (R Z2690 u20 20) u36 36),Z6953,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4604 u43 43) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z5392,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,(R Z6494 u28 28),Z1902,Z1902⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7203,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z291,(R Z4788 u76 76),Z291,Z291⟩,⟨Z1118,(R (R Z5512 u43 43) u107 107),Z1118,Z1118⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6754 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3550,Z7572,Z3550,Z3550⟩⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5774,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2515 57),Z6856,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4056⟩,⟨⟨(R u7 Z722 7),(R Z5219 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,Z7040,Z2828,Z2828⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),(R Z5424 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1962 104),Z6586,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3372,(R Z7295 u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),(R Z4816 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5615,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2258,Z6781,Z2258,Z2258⟩,⟨Z3725,Z7635,Z3725,Z3725⟩⟩,⟨⟨(R Z492 u76 76),(R Z4963 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5799 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6893,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4192⟩,⟨⟨Z777,(R (R Z5279 u43 43) u107 107),Z777,Z777⟩,⟨(R Z1733 u36 36),(R Z6162 u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u104 Z2907 104),(R Z7059 u77 77),(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4412⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4686,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5461 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z6702 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3424,(R (R Z7343 u28 28) u77 77),Z3424,Z3424⟩⟩,⟨⟨Z334,(R Z4863 u76 76),Z334,Z334⟩,⟨Z1202,(R (R Z5708 u43 43) u107 107),Z1202,Z1202⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6803,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3866,(R (R Z7766 u28 28) u116 116),Z3866,Z3866⟩⟩,⟨⟨Z555,(R (R Z5022 u43 43) u107 107),Z555,Z555⟩,⟨Z1553,Z5835,Z1553,Z1553⟩,⟨Z2656,(R Z6923 u77 77),Z2656,Z2656⟩,Z4244⟩,⟨⟨(R Z807 u76 76),(R Z5322 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1755,Z6298,Z1755,Z1755⟩,⟨(R u121 Z2956 121),Z7083,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4576 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z881,Z5375,Z881,Z881⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6410 u28 28),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7172 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4747 u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5489 u91 91),Z1079,Z1079⟩,⟨Z2083,Z6739,Z2083,Z2083⟩,⟨Z3505,(R Z7491 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z415 65),(R Z4892 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5756 u43 43) u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6835,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5201,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5998,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6971,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4612 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z5399 u117 117),Z908,Z908⟩,⟨(R Z1921 u117 117),Z6510,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨Z295,(R Z4794 u76 76),Z295,Z295⟩,⟨(R Z1126 u94 94),(R (R Z5556 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z6762 u116 116),Z2164,Z2164⟩,⟨Z3632,(R Z7589 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z472,(R (R Z4943 u43 43) u107 107),Z472,Z472⟩,⟨Z1316,Z5780,Z1316,Z1316⟩,⟨(R u121 Z2535 121),Z6868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4072⟩,⟨⟨(R u71 Z739 71),Z5240,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z6102,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2857,Z7044,Z2857,Z2857⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4662,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z5429 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1975 u110 110),(R Z6622 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3378,(R Z7301 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4829 u43 43) u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5620 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6786,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3752,Z7642,Z3752,Z3752⟩⟩,⟨⟨Z514,Z4985,Z514,Z514⟩,⟨(R u84 Z1438 84),(R (R Z5804 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2608 u116 116),Z6898,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4211⟩,⟨⟨Z782,(R (R Z5283 u43 43) u107 107),Z782,Z782⟩,⟨(R Z1738 u36 36),Z6182,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7065 u77 77),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4701,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z5466 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2022 71),(R Z6715 u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3430,Z7407,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4868 u43 43) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),Z5715,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),(R Z6808 u28 28),(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,⟨(R Z3974 u76 76),(R Z7842 u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z564,(R (R Z5027 u43 43) u107 107),Z564,Z564⟩,⟨Z1565,(R Z5848 u117 117),Z1565,Z1565⟩,⟨(R Z2660 u116 116),(R (R Z6930 u77 77) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4256 u91 91)⟩,⟨⟨Z811,Z5334,Z811,Z811⟩,⟨(R (R Z1787 u36 36) u43 43),Z6318,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u121 Z2963 121),Z7103,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4584,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5380,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7178 u28 28) u77 77),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z265,(R Z4771 u76 76),Z265,Z265⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5494 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6744,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,Z7505,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),(R Z4901 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5761,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2485 104),(R Z6841 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4028 u76 76)⟩,⟨⟨Z705,Z5206,Z705,Z705⟩,⟨Z1640,(R Z6022 u116 116),Z1640,Z1640⟩,⟨(R u126 Z2812 126),Z6975,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4616 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5405,Z917,Z917⟩,⟨Z1931,(R Z6538 u28 28),Z1931,Z1931⟩,⟨Z3326,Z7244,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5582 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),(R Z6767 u77 77),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z484,Z4949,Z484,Z484⟩,⟨(R Z1336 u94 94),Z5786,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6885 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),Z5266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6122,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2869 127),Z7049,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4667,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5437 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),(R Z6646 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3386,(R Z7309 u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z326 71),(R Z4836 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5630,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,(R Z6791 u116 116),Z2280,Z2280⟩,⟨Z3795,(R Z7691 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5010,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5811 u43 43) u107 107) u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2613,Z6902,Z2613,Z2613⟩,Z4224⟩,⟨⟨Z788,Z5298,Z788,Z788⟩,⟨Z1743,Z6202,Z1743,Z1743⟩,⟨(R u57 Z2946 57),Z7071,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4440⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4714 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1049,(R Z5470 u91 91),Z1049,Z1049⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6719,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3446,(R Z7424 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),Z5730,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2423 u43 43),Z6814,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z3986 u76 76)⟩,⟨⟨Z621,Z5039,Z621,Z621⟩,⟨Z1581,(R Z5858 u117 117),Z1581,Z1581⟩,⟨(R Z2664 u116 116),(R Z6936 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4276⟩,⟨⟨(R u65 Z840 65),(R (R Z5343 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z6342 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4598 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R (R (R Z5386 u43 43) u107 107) u117 117),Z899,Z899⟩,⟨Z1885,(R Z6454 u28 28),Z1885,Z1885⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7191,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z270,(R Z4777 u76 76),Z270,Z270⟩,⟨Z1108,(R Z5500 u91 91),Z1108,Z1108⟩,⟨Z2136,Z6750,Z2136,Z2136⟩,⟨Z3545,Z7516,Z3545,Z3545⟩⟩,⟨⟨Z450,Z4927,Z450,Z450⟩,⟨(R u121 Z1279 121),Z5768,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6846 u28 28) u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5215 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6054,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2818 126),Z6983,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5412 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1951 104),(R (R Z6562 u28 28) u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3353,(R (R Z7255 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4808 u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z5606,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),(R Z6772 u77 77),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3649,(R Z7621 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1340 u94 94),(R (R Z5794 u43 43) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z4104⟩,⟨⟨Z770,(R Z5273 u117 117),Z770,Z770⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7055 u77 77),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4399⟩⟩,⟨⟨⟨Z87,(R Z4679 u117 117),Z87,Z87⟩,⟨(R u84 Z1017 84),(R Z5454 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6670,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3413,(R Z7332 u77 77),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z5641,Z1177,Z1177⟩,⟨Z2295,Z6797,Z2295,Z2295⟩,⟨Z3823,(R (R Z7752 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z548,(R Z5017 u117 117),Z548,Z548⟩,⟨(R (R Z1495 u94 94) u125 125),Z5823,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2632,(R Z6919 u77 77),Z2632,Z2632⟩,Z4232⟩,⟨⟨Z800,(R Z5317 u91 91),Z800,Z800⟩,⟨(R u100 Z1751 100),(R Z6226 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2951 121),Z7076,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4452⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4734 u76 76),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1060,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1060,Z1060⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6725,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3471,(R Z7449 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4881 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1221 84),Z5741,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u127 Z2435 127),(R Z6819 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R Z3996 u76 76)⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R u127 Z1589 127),Z5958,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,Z4284⟩,⟨⟨(R u65 Z849 65),Z5347,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z6362 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3022 57),Z7124,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5370,Z859,Z859⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6394 u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3071,(R Z7150 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4742 u43 43) u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5483 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6733,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3500,(R Z7477 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z389 1),(R Z4887 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R (R Z5753 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2454,Z6830,Z2454,Z2454⟩,(R Z4012 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5198,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z5986,Z1614,Z1614⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6957 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4606 u43 43) u107 107) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),Z5394,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1908,Z6498,Z1908,Z1908⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7205 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z292,(R (R (R Z4790 u43 43) u76 76) u107 107),Z292,Z292⟩,⟨Z1121,Z5519,Z1121,Z1121⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6755,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z460,(R Z4937 u91 91),Z460,Z460⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5776,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2518 57),Z6863,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4060⟩,⟨⟨(R u7 Z723 7),(R Z5220 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6078,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2848,Z7041,Z2848,Z2848⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z969 u91 91),(R Z5425 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1963 104),(R Z6594 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3373,(R (R Z7297 u28 28) u77 77),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4817 u43 43) u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z5617 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,Z6782,Z2261,Z2261⟩,⟨Z3727,Z7636,Z3727,Z3727⟩⟩,⟨⟨Z493,(R Z4964 u91 91),Z493,Z493⟩,⟨(R u84 Z1431 84),(R (R Z5800 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2596,Z6894,Z2596,Z2596⟩,(R Z4196 u91 91)⟩,⟨⟨Z778,(R (R Z5280 u43 43) u107 107),Z778,Z778⟩,⟨(R Z1734 u36 36),(R Z6170 u77 77),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2908,(R Z7061 u77 77),Z2908,Z2908⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4688,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5462 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z6710 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3425,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4864 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5710,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6805,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3868,(R (R Z7768 u28 28) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z557,(R (R Z5023 u43 43) u107 107),Z557,Z557⟩,⟨Z1554,Z5838,Z1554,Z1554⟩,⟨Z2657,(R Z6925 u77 77),Z2657,Z2657⟩,Z4246⟩,⟨⟨Z808,(R (R Z5323 u91 91) u117 117),Z808,Z808⟩,⟨Z1756,Z6306,Z1756,Z1756⟩,⟨(R u121 Z2957 121),(R Z7093 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4520 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5376,Z882,Z882⟩,⟨(R u100 Z1859 100),Z6414,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7173 u77 77),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5490 u91 91) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3506,Z7501,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z421 65),(R Z4895 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6836,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4022 u76 76)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5202,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6002,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6972 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4613 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5400,Z909,Z909⟩,⟨(R Z1922 u117 117),Z6518,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩,⟨⟨Z296,(R Z4797 u76 76),Z296,Z296⟩,⟨(R Z1127 u94 94),(R (R Z5557 u43 43) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R Z6764 u77 77),Z2166,Z2166⟩,⟨Z3633,(R Z7590 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z473,Z4945,Z473,Z473⟩,⟨Z1317,Z5781,Z1317,Z1317⟩,⟨(R u121 Z2541 121),Z6871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4080⟩,⟨⟨(R u71 Z740 71),Z5245,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z6110,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2859 127),Z7045,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4664,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R Z5433 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z6626,Z1977,Z1977⟩,⟨Z3382,(R Z7303 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z322 71),(R Z4831 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6787,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3753,(R Z7643 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R Z515 u43 43),Z4986,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5805 u43 43) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2610 u116 116),(R Z6899 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4212⟩,⟨⟨Z783,Z5290,Z783,Z783⟩,⟨(R u100 Z1739 100),Z6190,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2939 57),Z7068,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4702,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5467 u91 91),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z6716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3441,(R Z7413 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R (R Z5718 u43 43) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2347 u77 77) u125 125),Z6809,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,(R Z3976 u76 76)⟩,⟨⟨Z603,Z5036,Z603,Z603⟩,⟨(R Z1577 u63 63),Z5850,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2661 u116 116),Z6932,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4260⟩,⟨⟨(R u1 Z814 1),Z5338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),Z6322,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7107,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4592 u43 43) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R (R Z5383 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1873,(R Z6442 u116 116),Z1873,Z1873⟩,⟨(R Z3120 u128 128),(R Z7179 u77 77),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z267,(R Z4774 u76 76),Z267,Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5495 u91 91) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R Z6746 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3522,Z7506,Z3522,Z3522⟩⟩,⟨⟨(R Z436 u77 77),Z4921,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1268 121),Z5763,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2487,(R Z6842 u28 28),Z2487,Z2487⟩,(R Z4030 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5209 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z6026,Z1649,Z1649⟩,⟨(R u126 Z2813 126),Z6976,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨(R Z938 u20 20),Z5406,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3327,(R Z7249 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4805 u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5584,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u110 110),(R Z6768 u77 77),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3644,(R (R Z7595 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R Z1337 u94 94),(R (R Z5789 u43 43) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2556 u117 117),Z6886,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4092⟩,⟨⟨Z758,(R (R Z5268 u43 43) u107 107),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6126,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2874 u117 117),(R Z7051 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R Z5438 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),Z6650,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3388,(R (R Z7310 u28 28) u77 77),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),(R Z4849 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2282 100),Z6794,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3799,(R Z7733 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5012 u43 43) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5812 u43 43) u107 107) u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2619,Z6905,Z2619,Z2619⟩,Z4226⟩,⟨⟨Z794,Z5301,Z794,Z794⟩,⟨Z1746,Z6206,Z1746,Z1746⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4447⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4716 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1050,(R Z5471 u91 91),Z1050,Z1050⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6720,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3447,(R Z7432 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),Z5736,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6815,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,(R Z3988 u76 76)⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨Z1582,Z5860,Z1582,Z1582⟩,⟨Z2665,Z6937,Z2665,Z2665⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5344,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1792 100),Z6350,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7116 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4600 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R (R Z5387 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,Z6478,Z1893,Z1893⟩,⟨(R u127 Z3256 127),(R Z7192 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z271,(R Z4778 u76 76),Z271,Z271⟩,⟨Z1112,(R (R Z5503 u91 91) u117 117),Z1112,Z1112⟩,⟨Z2140,Z6751,Z2140,Z2140⟩,⟨Z3546,(R Z7520 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z452,(R (R Z4928 u43 43) u107 107),Z452,Z452⟩,⟨(R u121 Z1280 121),Z5769,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,(R Z6847 u28 28),Z2507,Z2507⟩,(R Z4040 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5216 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6058,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2821 u117 117),(R Z6990 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4636 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5413 u117 117),Z943,Z943⟩,⟨(R u104 Z1953 104),(R Z6566 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3355,(R Z7288 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5608 u43 43) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,(R Z6773 u77 77),Z2242,Z2242⟩,⟨Z3651,Z7622,Z3651,Z3651⟩⟩,⟨⟨(R Z489 u76 76),(R Z4960 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1358,(R (R Z5796 u43 43) u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6890,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4108 u117 117)⟩,⟨⟨Z771,Z5274,Z771,Z771⟩,⟨Z1717,Z6142,Z1717,Z1717⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7056 u77 77),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4400⟩⟩,⟨⟨⟨Z88,(R Z4680 u117 117),Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5455 u43 43) u91 91) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6690,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3415,(R (R Z7333 u28 28) u77 77),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z331 71),(R Z4860 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5645,Z1182,Z1182⟩,⟨Z2310,Z6799,Z2310,Z2310⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z550,Z5018,Z550,Z550⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),Z5826,(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨Z2651,(R Z6920 u77 77),Z2651,Z2651⟩,Z4236⟩,⟨⟨Z804,(R (R (R Z5318 u43 43) u91 91) u107 107),Z804,Z804⟩,⟨(R u100 Z1752 100),(R Z6250 u77 77),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2952 121),Z7078,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4735 u76 76),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1070,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1070,Z1070⟩,⟨(R u104 Z2070 104),Z6728,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3472,(R (R Z7451 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z368 71),(R Z4883 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5744,Z1222,Z1222⟩,⟨(R u127 Z2437 127),Z6820,(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R Z4000 u76 76)⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R u127 Z1594 127),Z5962,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2677,Z6942,Z2677,Z2677⟩,Z4286⟩,⟨⟨(R u65 Z851 65),(R Z5348 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6370,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u57 Z3033 57),(R Z7128 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5371,Z864,Z864⟩,⟨(R u100 Z1853 100),Z6398,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3079,(R Z7161 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5485 u91 91),Z1076,Z1076⟩,⟨(R u104 Z2076 104),Z6737,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3501,(R Z7484 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z392 1),(R Z4889 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R (R Z5754 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2461,Z6832,Z2461,Z2461⟩,(R (R (R Z4014 u43 43) u76 76) u107 107)⟩,⟨⟨Z689,(R (R Z5199 u43 43) u107 107),Z689,Z689⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2735,Z6959,Z2735,Z2735⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),Z5397,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1919,Z6502,Z1919,Z1919⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7211,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z293,(R Z4792 u76 76),Z293,Z293⟩,⟨(R Z1123 u94 94),Z5540,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6757,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3610,Z7587,Z3610,Z3610⟩⟩,⟨⟨Z461,Z4941,Z461,Z461⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5777,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2524 57),Z6865,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u7 Z725 7),Z5233,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z6094 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2850 u63 63),Z7042,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4658 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R (R Z5427 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1966 104),Z6614,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3375,(R Z7298 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),(R Z4824 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5618 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6783 u28 28),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3729,Z7637,Z3729,Z3729⟩⟩,⟨⟨Z496,Z4977,Z496,Z496⟩,⟨Z1433,(R (R Z5802 u43 43) u107 107),Z1433,Z1433⟩,⟨Z2605,Z6895,Z2605,Z2605⟩,Z4200⟩,⟨⟨Z779,(R (R (R Z5281 u43 43) u107 107) u117 117),Z779,Z779⟩,⟨(R Z1735 u36 36),Z6174,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u104 Z2914 104),(R Z7062 u77 77),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6713,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3427,(R (R Z7393 u77 77) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),(R Z4865 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1204 u20 20),Z5712,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z6806,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3898,(R Z7821 u116 116),Z3898,Z3898⟩⟩,⟨⟨Z559,(R (R Z5024 u43 43) u107 107),Z559,Z559⟩,⟨Z1555,Z5841,Z1555,Z1555⟩,⟨Z2658,(R Z6926 u77 77),Z2658,Z2658⟩,Z4248⟩,⟨⟨(R Z809 u76 76),(R Z5324 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1758,(R Z6310 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2961 121),Z7095,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4580,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),Z5377,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6418,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7176 u77 77),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z247,(R Z4768 u76 76),Z247,Z247⟩,⟨Z1088,(R Z5491 u91 91),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3517,(R Z7502 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z422 65),(R Z4896 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5758 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6838,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5204 u117 117),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1637,Z6006,Z1637,Z1637⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6973,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4614 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z5401,Z910,Z910⟩,⟨(R Z1923 u117 117),Z6522,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3322,(R Z7228 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z297,(R (R Z4802 u76 76) u91 91),Z297,Z297⟩,⟨(R Z1128 u94 94),Z5572,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,(R Z6765 u77 77),Z2171,Z2171⟩,⟨Z3635,(R Z7591 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨Z1322,(R Z5783 u117 117),Z1322,Z1322⟩,⟨(R u121 Z2542 121),(R Z6879 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4084⟩,⟨⟨(R u71 Z748 71),Z5258,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2860 127),Z7046,(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1990 7),Z6630,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3384,(R (R Z7305 u77 77) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z324 71),(R Z4832 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5622 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2268 u36 36),Z6789,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3756,(R Z7646 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z519 u43 43),(R Z4987 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1447,(R (R Z5808 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2611,Z6900,Z2611,Z2611⟩,Z4216⟩,⟨⟨Z784,(R Z5294 u117 117),Z784,Z784⟩,⟨(R u100 Z1740 100),(R Z6194 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2940 57),Z7069,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨Z1044,(R Z5468 u91 91),Z1044,Z1044⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6717,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3443,Z7419,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R (R Z5719 u43 43) u107 107),Z1210,Z1210⟩,⟨Z2401,Z6811,Z2401,Z2401⟩,(R Z3982 u76 76)⟩,⟨⟨Z609,Z5037,Z609,Z609⟩,⟨(R Z1578 u63 63),(R Z5853 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2662 u116 116),Z6933,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4264⟩,⟨⟨(R u1 Z817 1),Z5341,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6326,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4594 u43 43) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R (R Z5384 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1877,Z6446,Z1877,Z1877⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7184 u77 77),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z268,(R (R (R Z4775 u43 43) u76 76) u107 107),Z268,Z268⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5496 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),(R Z6748 u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3524,(R Z7510 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z440,(R Z4922 u91 91),Z440,Z440⟩,⟨(R u121 Z1270 121),Z5765,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2489 104),(R Z6844 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5212 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6030,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2815 126),(R Z6980 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4333 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4626,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5409,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3351,(R Z7250 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4806 u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5598,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R (R Z6769 u28 28) u77 77),Z2186,Z2186⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z486,(R Z4955 u91 91),Z486,Z486⟩,⟨Z1338,(R (R Z5790 u43 43) u107 107),Z1338,Z1338⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,Z4096⟩,⟨⟨Z764,Z5269,Z764,Z764⟩,⟨(R u65 Z1704 65),(R Z6130 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,(R Z7053 u77 77),Z2878,Z2878⟩,(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1996 7),Z6658,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3390,(R Z7320 u77 77),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5634 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2285 100),Z6795,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3800,(R Z7734 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5015,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5814 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2620,(R Z6917 u77 77),Z2620,Z2620⟩,Z4228⟩,⟨⟨Z798,(R Z5308 u117 117),Z798,Z798⟩,⟨(R u100 Z1749 100),Z6210,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7073,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4448⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4722,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1051,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1051,Z1051⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6722,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3469,(R Z7445 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1219 84),Z5738,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2429,Z6817,Z2429,Z2429⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z652,Z5042,Z652,Z652⟩,⟨(R u127 Z1583 127),(R Z5864 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2667,Z6938,Z2667,Z2667⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z5345,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1794 100),Z6354,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z3018,(R Z7118 u28 28),Z3018,Z3018⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4602 u43 43) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z902 84),(R (R Z5388 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,(R Z6486 u116 116),Z1898,Z1898⟩,⟨(R u127 Z3257 127),Z7198,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z287,(R Z4782 u76 76),Z287,Z287⟩,⟨Z1114,(R (R Z5504 u91 91) u117 117),Z1114,Z1114⟩,⟨Z2145,Z6752,Z2145,Z2145⟩,⟨Z3547,Z7567,Z3547,Z3547⟩⟩,⟨⟨Z453,Z4930,Z453,Z453⟩,⟨(R Z1282 u91 91),Z5771,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2509 57),Z6849,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5217 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z6062 u28 28),Z1659,Z1659⟩,⟨Z2825,(R Z7037 u77 77),Z2825,Z2825⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4640,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z944 84),Z5415,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z1954 104),Z6570,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3357,(R Z7293 u77 77),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4810 u76 76) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5609,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,(R Z6775 u77 77),Z2254,Z2254⟩,⟨Z3663,(R Z7633 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z490 u76 76),(R Z4961 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5797 u43 43) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6891 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4112⟩,⟨⟨Z774,Z5275,Z774,Z774⟩,⟨Z1718,Z6146,Z1718,Z1718⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7057 u77 77),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4682,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5459 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6694 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3420,(R Z7334 u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z332 71),(R Z4861 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5648 u117 117),Z1184,Z1184⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6800,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3825,(R (R Z7757 u28 28) u116 116),Z3825,Z3825⟩⟩,⟨⟨Z551,Z5019,Z551,Z551⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),Z5830,(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨Z2652,(R Z6921 u77 77),Z2652,Z2652⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z805 u76 76),(R Z5320 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1753 100),(R Z6262 u77 77),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2953 121),Z7079,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4460⟩⟩,⟨⟨⟨Z194,(R (R Z4736 u76 76) u91 91),Z194,Z194⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2071 104),Z6730,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3489,Z7464,Z3489,Z3489⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4884 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1223,Z5745,Z1223,Z1223⟩,⟨(R u127 Z2441 127),Z6822,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4006 u76 76)⟩,⟨⟨Z663,(R Z5052 u117 117),Z663,Z663⟩,⟨(R u127 Z1595 127),Z5970,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2688 u20 20),(R Z6944 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4288⟩,⟨⟨(R u65 Z853 65),Z5350,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1846 100),Z6374,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7131 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R (R Z4556 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28677 ok28677)
