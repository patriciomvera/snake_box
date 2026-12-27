import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769020981276) (lf 90117) (lf 90117)) (node (lf 53328528744465) (lf 1130507969470382092) (lf 53328528744465) (lf 53328528744465)) (lf 14161600707) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 12080332852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912192639614982) (lf 1130525562998865952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 5436465223) (lf 3187075)) (node (node (lf 29139004497941) (lf 13690830906) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 1130525565414785092) (lf 11879702695) (lf 11879702695)) (lf 16711950553) (lf 3162439)) (node (node (lf 6789122479188201341064) (lf 131955623329876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 531454995955236886) (lf 972878685319921696) (lf 531454995955236886) (lf 531454995955236886)) (lf 4353927054535982596134) (lf 15436144742))) (node (node (node (lf 1335431) (lf 85769021243420) (lf 1335431) (lf 1335431)) (node (lf 7084274890716363292816) (lf 1130507970007253012) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377182341) (lf 1859795)) (node (node (lf 647215) (lf 126450682773558) (lf 647215) (lf 647215)) (node (lf 828759099600830600) (lf 138001058676774) (lf 828759099600830600) (lf 828759099600830600)) (lf 62128917192781) (lf 3244301)) (node (node (lf 99516339626117) (lf 7114276922) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 1130534362850115672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510338139) (lf 3342687)) (node (node (lf 10604478619) (lf 15435907174) (lf 10604478619) (lf 10604478619)) (node (lf 34088820228122) (lf 101166881767472) (lf 34088820228122) (lf 34088820228122)) (lf 61030076801099) (lf 702645108646051864))) (node (node (node (lf 4630814725) (lf 1116987273641410604) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 1130512368188047382) (lf 15235063971) (lf 15235063971)) (lf 58829174317131) (lf 2040055)) (node (node (lf 3288473613) (lf 15033172022) (lf 3288473613) (lf 3288473613)) (node (lf 11678351531) (lf 138000118448170) (lf 11678351531) (lf 11678351531)) (lf 48933972369429) (lf 3293463)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (node (lf 16174686353) (lf 855785093397463048) (lf 16174686353) (lf 16174686353)) (lf 140752589619360) (lf 94564040146951)) (node (node (lf 86321998758028) (lf 1117018059967381604) (lf 86321998758028) (lf 86321998758028)) (node (lf 12886466734) (lf 1071975470918910040) (lf 12886466734) (lf 12886466734)) (lf 62129856929871) (lf 1116976278525100056))) (node (node (node (lf 1237127) (lf 1026915280154820652) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 1130514567479771162) (lf 125906229436579) (lf 125906229436579)) (lf 13826089154) (lf 140754267570412)) (node (node (lf 1812111379) (lf 1117015860944044086) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907620) (lf 138001998348358) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16577716375) (lf 3162411)) (node (node (lf 101715094462613) (lf 1035933474525855808) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140413874196) (lf 7010483405318030360596) (lf 29140413874196) (lf 29140413874196)) (lf 57181383442468) (lf 6040272907)) (node (node (lf 14966595743) (lf 1130512367248523272) (lf 14966595743) (lf 14966595743)) (lf 869299194036617376) (lf 131407076245678) (lf 8855355973274968883224)))) (node (node (node (node (lf 286727) (lf 8412580074508629049372) (lf 286727) (lf 286727)) (node (lf 87046201075363972919820304) (lf 137998105182220) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1613893) (lf 811059)) (node (node (lf 112711552966797) (lf 12080463924) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503581351) (lf 1130496975964553252) (lf 15503581351) (lf 15503581351)) (lf 6375989323) (lf 3252619)) (node (node (lf 46732801187861) (lf 15301640250) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 1130525565549002822) (lf 12819226795) (lf 12819226795)) (lf 123709622493337) (lf 3293511)) (node (node (lf 7969822190145161560200) (lf 15435874394) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 8191210140623480274976) (lf 16711622837) (lf 16711622837)) (lf 131407143297191) (lf 16644104312))) (node (node (node (lf 1597603) (lf 8855473069064303984668) (lf 1597603) (lf 1597603)) (node (lf 8265006124671490523280) (lf 137998642053140) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1026937276495052932) (lf 2040053)) (node (node (lf 1433745) (lf 12885426230) (lf 1433745) (lf 1433745)) (node (lf 101166882275464) (lf 1130514568285077542) (lf 101166882275464) (lf 101166882275464)) (lf 101553901350691461298487312) (lf 3162383)) (node (node (lf 6641530511650192507012) (lf 1117015860944044090) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 5534689829625983565832) (lf 11879702701) (lf 11879702701)) (lf 123160269275294) (lf 3252619)) (node (node (lf 18143888236565) (lf 16643981418) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 891817192172601406) (lf 35738356244527) (lf 35738356244527)) (lf 60480320978986) (lf 774702702415675416))) (node (node (node (lf 13221568645) (lf 9150449846254446313516) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 1130525562327777302) (lf 12013887651) (lf 12013887651)) (lf 58829174300739) (lf 66528373178456)) (node (node (lf 5435957257) (lf 16107044918) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 1130534359763107882) (lf 26941055131685) (lf 26941055131685)) (lf 48384216432660) (lf 3277083)) (node (node (lf 18143619768341) (lf 131954281152576) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 7010456379322219577356) (lf 3959857203) (lf 3959857203)) (lf 7181492323) (lf 1116991671687872523)) (node (node (lf 2214846487) (lf 1117024657037197418) (lf 2214846487) (lf 2214846487)) (node (lf 12819218590) (lf 118754235842640) (lf 12819218590) (lf 12819218590)) (lf 7584211023) (lf 83569997725720))) (node (node (node (lf 9739988966106397196292) (lf 8855473077860397006892) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 137999044902938) (lf 12148056197) (lf 12148056197)) (lf 44535388872717) (lf 7449862207)) (node (node (lf 5570256915) (lf 126450951569462) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 138003608961118) (lf 1433647) (lf 1433647)) (lf 1108007568621060246) (lf 3309867)) (node (node (lf 101715094462601) (lf 1116998268758081600) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098979476296319140) (lf 972878684514615316) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1099008066820260004) (lf 136347495383047)) (node (node (lf 12819095703) (lf 1130525561388253192) (lf 12819095703) (lf 12819095703)) (lf 1153027619828400288) (lf 62129856716849) (lf 94568469331996)))) (node (node (node (node (lf 548883) (lf 123155772080156) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 1130485979774369812) (lf 123705863954589) (lf 123705863954589)) (lf 11953868503918561476612) (lf 2007251)) (node (node (lf 918828892453732493) (lf 1116991671688183860) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11208532105) (lf 1130512369127571492) (lf 11208532105) (lf 11208532105)) (lf 7449862223) (lf 3318163)) (node (node (lf 117108257235091) (lf 16643981370) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 1130522267282505802) (lf 16040583343) (lf 16040583343)) (lf 52232909905947) (lf 3293515)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622809) (lf 855785095410728998) (lf 16711622809) (lf 16711622809)) (lf 1071983720075411622) (lf 7114276871))) (node (node (node (lf 1409359877) (lf 11543167020) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 1130491477466808342) (lf 2886000675) (lf 2886000675)) (lf 12027736546106338197510) (lf 2023543)) (node (node (lf 1695879) (lf 1026926274868150326) (lf 1695879) (lf 1695879)) (node (lf 58827026571307) (lf 137999850209318) (lf 58827026571307) (lf 58827026571307)) (lf 6107603027) (lf 3293455)) (node (node (lf 7822230220957885309060) (lf 126450951569466) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 7969660047360073564168) (lf 132504104607919) (lf 132504104607919)) (lf 53332689952801) (lf 810731504870522904)) (node (node (lf 17594132365324) (lf 123152416637018) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592311) (lf 972885284000301124) (lf 4362592311) (lf 4362592311)) (lf 16175177933) (lf 8264916047727113371672))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 1130493676758532122) (lf 29140078338083) (lf 29140078338083)) (lf 99740291179273090748661770) (lf 1153058410315284696)) (node (node (lf 9731940489) (lf 112157300195382) (lf 9731940489) (lf 9731940489)) (node (lf 24741830492172) (lf 1130514568956166192) (lf 24741830492172) (lf 24741830492172)) (lf 1098997070630109332) (lf 3244321)) (node (node (lf 48930482233367) (lf 1008911876090445888) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959840803) (lf 101164465848332) (lf 3959840803) (lf 3959840803)) (lf 15504007363) (lf 1105974)) (node (node (lf 4228112411) (lf 1130488177992351752) (lf 4228112411) (lf 4228112411)) (node (lf 4362584112) (lf 1071978764487688286) (lf 4362584112) (lf 4362584112)) (lf 7449927759) (lf 116558433779736))) (node (node (node (lf 684626317392527492) (lf 12080037940) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229502117) (lf 1130496975696117792) (lf 125906229502117) (lf 125906229502117)) (lf 112713566560397) (lf 17249018097)) (node (node (lf 14161191059) (lf 1117024657037197366) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 1130514569895690302) (lf 7449485359) (lf 7449485359)) (lf 1777753) (lf 3260721)) (node (node (lf 119307817394325) (lf 13691076684) (lf 119307817394325) (lf 119307817394325)) (node (lf 1098979476296204436) (lf 855785094336987158) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1892455) (lf 1008911876090232843)) (node (node (lf 1318945) (lf 1130485979237498892) (lf 1318945) (lf 1318945)) (lf 5033746499) (lf 62129789599792) (lf 10469425180)))) (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 1130494775867523092) (lf 123705863938193) (lf 123705863938193)) (lf 125908377182403) (lf 2023603)) (node (node (lf 253963) (lf 475190) (lf 253963) (lf 253963)) (node (lf 12416589989) (lf 137999715991588) (lf 12416589989) (lf 12416589989)) (lf 14966972615) (lf 3227913)) (node (node (lf 99516339658901) (lf 1117004865827602490) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605713) (lf 138003205521488) (lf 35737416605713) (lf 35737416605713)) (lf 51683154083866) (lf 3342673)) (node (node (lf 85232590831888008332066826) (lf 126459138850916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1071957877524906022) (lf 34638576050203) (lf 34638576050203)) (lf 62129454243941) (lf 131948912394247))) (node (node (node (lf 2483134469) (lf 11543199788) (lf 2483134469) (lf 2483134469)) (node (lf 6644129827) (lf 1130500273559961622) (lf 6644129827) (lf 6644129827)) (lf 15503777987) (lf 974951)) (node (node (lf 927837191354318982) (lf 1116998268757737526) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90067113590792198824411146) (lf 1130507971483648042) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14295916691) (lf 3162391)) (node (node (lf 10256632915856673923090) (lf 136347495776314) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 132504104607917) (lf 7969669054559328321544) (lf 132504104607917) (lf 132504104607917)) (lf 140752589668568) (lf 864776894657298439)) (node (node (lf 88521223348365) (lf 131948912394330) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 972888582535184458) (lf 4228341807) (lf 4228341807)) (lf 15906480301) (lf 83566776467480))) (node (node (node (lf 188423) (lf 136350985551916) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 138001058578458) (lf 11611185315) (lf 11611185315)) (lf 113263389532354) (lf 1153058410180837560)) (node (node (lf 11879456905) (lf 126450683035702) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 138000521297968) (lf 95119232770189) (lf 95119232770189)) (lf 14967054535) (lf 3211559)) (node (node (lf 48929945329673) (lf 1116998268757950528) (lf 48929945329673) (lf 48929945329673)) (node (lf 98968060313746) (lf 675621313334919188) (lf 98968060313746) (lf 98968060313746)) (lf 57731139264581) (lf 136347495350283)) (node (node (lf 6375858207) (lf 1130496974085505032) (lf 6375858207) (lf 6375858207)) (lf 106115691389089) (lf 132507192058031) (lf 126454038577176))) (node (node (node (lf 614411) (lf 98963160514612) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 1130511269347491872) (lf 1368103) (lf 1368103)) (lf 129756131049612) (lf 17248952513)) (node (node (lf 14161240211) (lf 1026926274868150330) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 138001460822078) (lf 4228243495) (lf 4228243495)) (lf 66526963769369) (lf 3350935)) (node (node (lf 101715631349897) (lf 123159530176596) (lf 101715631349897) (lf 101715631349897)) (node (lf 65425170161703) (lf 7010483408616565243930) (lf 65425170161703) (lf 65425170161703)) (lf 61029808365607) (lf 14227767307)) (node (node (lf 53328528777241) (lf 1130494775330652172) (lf 53328528777241) (lf 53328528777241)) (lf 13624713411) (lf 132507124990128) (lf 864776894657544220))))) (node (node (node (node (node (lf 155653) (lf 1116978477548388380) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 1130511268005314572) (lf 53330676293657) (lf 53330676293657)) (lf 14161633475) (lf 974931)) (node (node (lf 81000833945388945089052676) (lf 123157382692916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 137999447556128) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 6376005711) (lf 3195139)) (node (node (lf 46731190542357) (lf 14227767354) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 1130534361507938372) (lf 12819243183) (lf 12819243183)) (lf 15101272217) (lf 3211591)) (node (node (lf 7969714099905612644488) (lf 136353669906516) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953526453) (lf 101165808025632) (lf 12953526453) (lf 12953526453)) (lf 131407143526567) (lf 1106026))) (node (node (node (lf 1597575) (lf 8412724189696705167388) (lf 1597575) (lf 1597575)) (node (lf 8264866511433774596240) (lf 1130511268542185492) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1026937276964839618) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 7114014774) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882275492) (lf 1130507971215212582) (lf 101166882275492) (lf 101166882275492)) (lf 62127843418129) (lf 3260685)) (node (node (lf 117108525670533) (lf 131948912263226) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795126800) (lf 138003608305758) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12913153249393756454942) (lf 3244399)) (node (node (lf 10470252690) (lf 131956831289446) (lf 10470252690) (lf 10470252690)) (node (lf 32438948806682) (lf 972874282441506864) (lf 32438948806682) (lf 32438948806682)) (lf 61030076604459) (lf 85772107743256))) (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1130514567211335702) (lf 11476983971) (lf 11476983971)) (lf 50032947060803) (lf 2023655)) (node (node (lf 5435957261) (lf 15301640246) (lf 5435957261) (lf 5435957261)) (node (lf 11544125602) (lf 1130522265135022122) (lf 11544125602) (lf 11544125602)) (lf 48384216547396) (lf 3162395)) (node (node (lf 10671562903) (lf 125357211287616) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 972878683709308936) (lf 132504104607889) (lf 132504104607889)) (lf 1859683) (lf 12080701492)) (node (node (lf 87971467526284) (lf 1080990361923174502) (lf 87971467526284) (lf 87971467526284)) (node (lf 12886466718) (lf 130854232637544) (lf 12886466718) (lf 12886466718)) (lf 62129856929839) (lf 864774695634288664))) (node (node (node (lf 1368199) (lf 8855464070661142249516) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 137999044706330) (lf 12148121765) (lf 12148121765)) (lf 1679437) (lf 7986864223)) (node (node (lf 5570207763) (lf 125351439925302) (lf 5570207763) (lf 5570207763)) (node (lf 1062946280693907596) (lf 138002266783818) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16577519767) (lf 3195179)) (node (node (lf 119307280507029) (lf 8855473088855513284672) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557064724) (lf 720657309608706068) (lf 3557064724) (lf 3557064724)) (lf 55531914428452) (lf 7114014727)) (node (node (lf 10671579287) (lf 1130514566271811592) (lf 10671579287) (lf 10671579287)) (lf 1153027620231119024) (lf 1974385) (lf 8412724187497681911832)))) (node (node (node (node (lf 548871) (lf 864776897476165660) (lf 548871) (lf 548871)) (node (lf 87046201075363972919787536) (lf 1130525561656688652) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 46734412128323) (lf 679987)) (node (node (lf 774704907479523460) (lf 131953475846196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1035923583015338118) (lf 1130500274499485732) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7449731147) (lf 3260675)) (node (node (lf 83417800140907063963435012) (lf 15435874362) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 138001997692998) (lf 16040452267) (lf 16040452267)) (lf 136904298930329) (lf 3342663)) (node (node (lf 1269787) (lf 16107044954) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 855771897110446112) (lf 12953526425) (lf 12953526425)) (lf 135805189808295) (lf 16643981323))) (node (node (node (lf 873787397950718084) (lf 9150620974244193681436) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1335331) (lf 1130525562193559572) (lf 1335331) (lf 1335331)) (lf 1026937276964839556) (lf 2007269)) (node (node (lf 1695889) (lf 918839882200645686) (lf 1695889) (lf 1695889)) (node (lf 101166882259080) (lf 137999850012710) (lf 101166882259080) (lf 101166882259080)) (lf 12396716473473078771728) (lf 3211535)) (node (node (lf 7822122132367603810436) (lf 125351439925306) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 5903624711100845686792) (lf 132503030849709) (lf 132503030849709)) (lf 1843297) (lf 3187075)) (node (node (lf 18143888236557) (lf 136355548954736) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592315) (lf 972881985465417790) (lf 4362592315) (lf 4362592315)) (lf 60480320782378) (lf 774702702684110872))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 137998776467478) (lf 15235113123) (lf 15235113123)) (lf 58829979639883) (lf 8121139304)) (node (node (lf 3288604689) (lf 16643981366) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 138001058758704) (lf 26941055131661) (lf 26941055131661)) (lf 119311307530437) (lf 3326235)) (node (node (lf 13745439023113) (lf 136352327729216) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 7010483400919983849484) (lf 3557187619) (lf 3557187619)) (lf 15504023779) (lf 3892756487)) (node (node (lf 4228128799) (lf 1130480481410842632) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1071975465952673872) (lf 1581121) (lf 1581121)) (lf 7449960551) (lf 1116976278525132824))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085968940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 1130534358689366042) (lf 15369412773) (lf 15369412773)) (lf 43985633099788) (lf 7919747166)) (node (node (lf 10134659219) (lf 1080990361923141686) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 138004682702958) (lf 3288719403) (lf 3288719403)) (lf 1108004269683425430) (lf 3178801)) (node (node (lf 119307280507017) (lf 116561923440716) (lf 119307280507017) (lf 119307280507017)) (node (lf 1098979476296319124) (lf 828750302432985110) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1099004218327990436) (lf 136347495383051)) (node (node (lf 14966579351) (lf 137997836943368) (lf 14966579351) (lf 14966579351)) (lf 1597507) (lf 62129454063665) (lf 9150359765465805717532)))) (node (node (node (node (lf 548899) (lf 125354795368476) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 1130488178797658132) (lf 123708011454623) (lf 123708011454623)) (lf 11953940561512599404548) (lf 2056439)) (node (node (lf 918828892453707908) (lf 9150593965840568942644) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589991) (lf 1130514568150859812) (lf 12416589991) (lf 12416589991)) (lf 13893198023) (lf 3350935)) (node (node (lf 99516339626131) (lf 112156226453562) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 1130525565817438282) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 52232909840411) (lf 3342667)) (node (node (lf 50031738740763) (lf 15033253984) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116998273120764056) (lf 891813892429758502) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1108012517094375590) (lf 1117015860944044043))) (node (node (node (lf 2483101701) (lf 94565113970732) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 1130493676490096662) (lf 3422871587) (lf 3422871587)) (lf 1468229558381068294) (lf 991351)) (node (node (lf 1433759) (lf 1035933474257109046) (lf 1433759) (lf 1433759)) (node (lf 58826892337187) (lf 1130534359494672422) (lf 58826892337187) (lf 58826892337187)) (lf 6107586579) (lf 3326223)) (node (node (lf 1237015) (lf 1080990361923141690) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 5903633718300100444168) (lf 12953460909) (lf 12953460909)) (lf 53332287299617) (lf 10201653272)) (node (node (lf 88521223397525) (lf 1117018059967332442) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592287) (lf 107764488405060) (lf 4362592287) (lf 4362592287)) (lf 16175177901) (lf 9150359763266782461976))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 1130494776270176282) (lf 29140078338053) (lf 29140078338053)) (lf 99740291233317385855918090) (lf 1153058410315284664)) (node (node (lf 10805715085) (lf 1117004865827602486) (lf 10805715085) (lf 10805715085)) (node (lf 26391299260428) (lf 138000521101360) (lf 26391299260428) (lf 26391299260428)) (lf 9002984002601856041108) (lf 3277089)) (node (node (lf 48929945346057) (lf 1035933474257322048) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959840787) (lf 1071933684510949388) (lf 3959840787) (lf 3959840787)) (lf 15504007331) (lf 442379)) (node (node (lf 6375596059) (lf 1130491476527284232) (lf 6375596059) (lf 6375596059)) (lf 4362584096) (lf 7449927727) (lf 10201284632))) (node (node (node (lf 106507) (lf 98963160481844) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 1130500274231050272) (lf 125905692565637) (lf 125905692565637)) (lf 130305886871693) (lf 17249018081)) (node (node (lf 10403111059) (lf 12885426234) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 138001460625470) (lf 3154468903) (lf 3154468903)) (lf 66526963769429) (lf 3309873)) (node (node (lf 101715094446217) (lf 131955086458956) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307680295) (lf 972878684648833046) (lf 34638307680295) (lf 34638307680295)) (lf 61029942616135) (lf 105560230330375)) (node (node (lf 35736342749213) (lf 1130488178260787212) (lf 35736342749213) (lf 35736342749213)) (lf 5570650179) (lf 141303419363505) (lf 918820090991263772)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 1130496974890811412) (lf 123708011454621) (lf 123708011454621)) (lf 125908377247941) (lf 2056419)) (node (node (lf 385035) (lf 112155286782006) (lf 385035) (lf 385035)) (node (lf 11879620745) (lf 1130534359360454692) (lf 11879620745) (lf 11879620745)) (lf 16040714439) (lf 3293449)) (node (node (lf 117108525703317) (lf 1117009263874179130) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 138003608223824) (lf 62126769446957) (lf 62126769446957)) (lf 51683154018330) (lf 3211615)) (node (node (lf 85232590957989897477251082) (lf 15301689444) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 972878685991010346) (lf 32439015923739) (lf 32439015923739)) (lf 66527500755045) (lf 136347495776267))) (node (node (node (lf 4630618117) (lf 918828887084318764) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 138001058545686) (lf 11208532131) (lf 11208532131)) (lf 15503843527) (lf 974903)) (node (node (lf 1187857) (lf 13690830902) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 1130511270018580522) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728707) (lf 3211543)) (node (node (lf 10256632912558071889926) (lf 1117024657037197370) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132503030833297) (lf 828750301493461000) (lf 132503030833297) (lf 132503030833297)) (lf 123709958062240) (lf 10470088732)) (node (node (lf 720662262378037388) (lf 1117015860944126048) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341791) (lf 12348883024) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 864774695634255896))) (node (node (node (lf 319495) (lf 1035922479141044268) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 1130507970409906202) (lf 12148056227) (lf 12148056227)) (lf 113263389532354) (lf 2105595)) (node (node (lf 11879587985) (lf 7114276918) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1130534360165761072) (lf 97318390243469) (lf 97318390243469)) (lf 14967054487) (lf 3227943)) (node (node (lf 48930482233353) (lf 8412724209487914467392) (lf 48930482233353) (lf 48930482233353)) (node (lf 29140480991253) (lf 7969669061156398088212) (lf 29140480991253) (lf 29140480991253)) (lf 57731139264549) (lf 105557411708939)) (node (node (lf 10805829787) (lf 1130500272620437512) (lf 10805829787) (lf 10805829787)) (lf 106115691323553) (lf 131957436235982) (lf 10201415704))) (node (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 1130512368859136032) (lf 56628540203047) (lf 56628540203047)) (lf 129756131000460) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 105560230330426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 1130534361105285182) (lf 7449468967) (lf 7449468967)) (lf 15101272277) (lf 3178821)) (node (node (lf 119307817394313) (lf 125358553464916) (lf 119307817394313) (lf 119307817394313)) (node (lf 65425170161687) (lf 972878684917268506) (lf 65425170161687) (lf 65425170161687)) (lf 65428391780423) (lf 1106010)) (node (node (lf 35736342732817) (lf 1130496974353940492) (lf 35736342732817) (lf 35736342732817)) (lf 14161584323) (lf 1153054011731837104) (lf 10469457948))))) (node (node (node (node (node (lf 286725) (lf 105563585773596) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 1130512367516958732) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 15235375299) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 125356405981236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 1130534359092019232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449747535) (lf 3219847)) (node (node (lf 46732801155093) (lf 737338) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 1130514570432561222) (lf 16040468655) (lf 16040468655)) (lf 16711884953) (lf 3227975)) (node (node (lf 7969822190145161576596) (lf 15033172058) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288703129) (lf 1071957877122252832) (lf 106115288703129) (lf 106115288703129)) (lf 127008828350631) (lf 16107233392))) (node (node (node (lf 1335443) (lf 8486511165991677591580) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 1130512368053829652) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 954875284410613892) (lf 1728691)) (node (node (lf 1187975) (lf 131948912001078) (lf 1187975) (lf 1187975)) (node (lf 96768164659336) (lf 1130511269750145062) (lf 96768164659336) (lf 96768164659336)) (lf 12396644407632502292496) (lf 3293453)) (node (node (lf 117110136348821) (lf 136347495645242) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491191824) (lf 1130534363252768862) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15101321423) (lf 3285391)) (node (node (lf 10604470418) (lf 136354877866086) (lf 10604470418) (lf 10604470418)) (node (lf 1564735) (lf 972874283515314224) (lf 1564735) (lf 1564735)) (lf 58830516477995) (lf 8412417942723020161048))) (node (node (node (lf 10000343173) (lf 864785692495446060) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 137998776270870) (lf 12013854883) (lf 12013854883)) (lf 58829040083011) (lf 2039929)) (node (node (lf 2214731785) (lf 15435874358) (lf 2214731785) (lf 2214731785)) (node (lf 11678343330) (lf 1130525563669954602) (lf 11678343330) (lf 11678343330)) (lf 48384216547348) (lf 3195163)) (node (node (lf 711652314142883974) (lf 126456722931776) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8855301943827497320592) (lf 1071957875511640072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6913040483) (lf 954862086109429812)) (node (node (lf 1302559) (lf 1117019159479009382) (lf 1302559) (lf 1302559)) (node (lf 105565935485086) (lf 1071964470836527172) (lf 105565935485086) (lf 105565935485086)) (lf 7584211047) (lf 10201022488))) (node (node (node (lf 1630343) (lf 9150611975841031946284) (lf 1630343) (lf 1630343)) (node (lf 11611185285) (lf 1130522264061280282) (lf 11611185285) (lf 11611185285)) (lf 44535388921925) (lf 7986864191)) (node (node (lf 1812127763) (lf 1080989262411497526) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 16845832272) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108007568621060294) (lf 3244331)) (node (node (lf 88520954929289) (lf 9150620994035402981440) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517816152213) (lf 7969714097152671875092) (lf 99517816152213) (lf 99517816152213)) (lf 125909316706469) (lf 9060565050)) (node (node (lf 12819095707) (lf 137997836746760) (lf 12819095707) (lf 12819095707)) (lf 1153027620231119008) (lf 62129856913489) (lf 8855473066865280729112)))) (node (node (node (node (lf 286731) (lf 116558702215196) (lf 286731) (lf 286731)) (node (lf 88521357631641) (lf 137998105378828) (lf 88521357631641) (lf 88521357631641)) (lf 55531042086981) (lf 64877763379250)) (node (node (lf 918820095555379332) (lf 136351522422836) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637157) (lf 138001058660388) (lf 11879637157) (lf 11879637157)) (lf 6375989319) (lf 3285391)) (node (node (lf 86321931657363) (lf 868410) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 1130534361642156102) (lf 12819226791) (lf 12819226791)) (lf 1117015867454554264) (lf 3195211)) (node (node (lf 32437539397651) (lf 16643981402) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711688377) (lf 8781505950983259668512) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846534) (lf 123151745499147))) (node (node (node (lf 1089541) (lf 1116978477548781596) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 1130534358286712852) (lf 2617548835) (lf 2617548835)) (lf 1630279) (lf 2007253)) (node (node (lf 1302663) (lf 105559156588598) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 1130522264866586662) (lf 1400875) (lf 1400875)) (lf 12396716473473078755344) (lf 3244303)) (node (node (lf 7822230218758660702340) (lf 1080989262411497530) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 828743704423596040) (lf 12953460911) (lf 12953460911)) (lf 53332690018385) (lf 3219847)) (node (node (lf 15944730714125) (lf 9150611993433217990732) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 104465953521726) (lf 35738356211759) (lf 35738356211759)) (lf 58830449360938) (lf 94568200896536))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1130534358420930582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 58829979607107) (lf 8121139288)) (node (node (lf 5436088337) (lf 112156226453558) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 1130507971886301232) (lf 24741897609229) (lf 24741897609229)) (lf 119311307415701) (lf 3178785)) (node (node (lf 48929945346069) (lf 8265060184905422045248) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187603) (lf 855785093665898508) (lf 3557187603) (lf 3557187603)) (lf 15369789635) (lf 105557411676171)) (node (node (lf 6375612447) (lf 1130484879457419272) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 130849266532432) (lf 35738356162593) (lf 35738356162593)) (lf 61030076833871) (lf 105563317338136))) (node (node (node (lf 1188959098322862084) (lf 1116987273641803820) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 1130493677161185312) (lf 15369281669) (lf 15369281669)) (lf 42336164282380) (lf 7919747134)) (node (node (lf 10403094675) (lf 131948912394294) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 1130511271360757822) (lf 3288719399) (lf 3288719399)) (lf 1108007568620961942) (lf 3211569)) (node (node (lf 88520954912905) (lf 123158993305676) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002839869819446395028) (lf 720658409120333846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9003074083391570215076) (lf 12886007872)) (node (node (lf 14966841503) (lf 1130534357481406472) (lf 14966841503) (lf 14966841503)) (lf 4765294659) (lf 62129789796432) (lf 98966515908636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126454307012636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893785) (lf 1130491477332590612) (lf 106113677893785) (lf 106113677893785)) (lf 117111747289283) (lf 2023651)) (node (node (lf 253969) (lf 8855473082258443518004) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 137999715794980) (lf 11879637129) (lf 11879637129)) (lf 14966972619) (lf 3178761)) (node (node (lf 117108525670547) (lf 1035940071326974010) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 138002266128458) (lf 1450033) (lf 1450033)) (lf 50033349713947) (lf 3178833)) (node (node (lf 50031738707987) (lf 131956428636256) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115755) (lf 972878685722574886) (lf 34638576115755) (lf 34638576115755)) (lf 1108016365720617126) (lf 1117018059967332363))) (node (node (node (lf 4630585349) (lf 1116987273641377836) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 1130494776001740822) (lf 6644097059) (lf 6644097059)) (lf 1468229558850871302) (lf 8121147495)) (node (node (lf 1695903) (lf 105560230330422) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 1130500274902138922) (lf 58827831877675) (lf 58827831877675)) (lf 1745107) (lf 3178773)) (node (node (lf 84022336846697872777953286) (lf 1117019159478976570) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 828744803935240200) (lf 11879686289) (lf 11879686289)) (lf 53332220182560) (lf 954846692946640920)) (node (node (lf 88521223397517) (lf 126450951569498) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 972886383511928902) (lf 34638576148527) (lf 34638576148527)) (lf 15906676941) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 11543593004) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 1130496975293464602) (lf 55528894341157) (lf 55528894341157)) (lf 99740291233317385788735498) (lf 9445854497302812229816)) (node (node (lf 11879456909) (lf 1117009263874179126) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 1130522265537675312) (lf 97318390292645) (lf 97318390292645)) (lf 1098995421161226388) (lf 3178789)) (node (node (lf 18143619751945) (lf 105560230543424) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170915) (lf 5903633724897170210836) (lf 12148170915) (lf 12148170915)) (lf 1035953273856082082) (lf 7113981963)) (node (node (lf 4228112407) (lf 1130493675550572552) (lf 4228112407) (lf 4228112407)) (lf 4362469408) (lf 110620845065368920025317422) (lf 123155503644696))) (node (node (node (lf 221195) (lf 864790088797077556) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 138001058627616) (lf 125906229436549) (lf 125906229436549)) (lf 130305886822541) (lf 17249018049)) (node (node (lf 12013723795) (lf 105559156588602) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1130522266477199422) (lf 4228243499) (lf 4228243499)) (lf 53332287332377) (lf 3244351)) (node (node (lf 119307280490633) (lf 136353133035596) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 101165136936982) (lf 34638307680279) (lf 34638307680279)) (lf 61029942616103) (lf 14227767303)) (node (node (lf 35736342749209) (lf 1130491476795719692) (lf 35736342749209) (lf 35736342749209)) (lf 6644392003) (lf 140753663541484) (lf 1035913683047727132)))) (node (node (node (node (lf 1597573) (lf 8265060165114212745244) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 1130500273425743892) (lf 123708011454617) (lf 123708011454617)) (lf 117111747289221) (lf 2056403)) (node (node (lf 647175) (lf 6040272950) (lf 647175) (lf 647175)) (node (lf 12416491657) (lf 1130496976098770982) (lf 12416491657) (lf 12416491657)) (lf 16040845519) (lf 3178765)) (node (node (lf 117108257235077) (lf 123151745499194) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695672337) (lf 16845176912) (lf 62125695672337) (lf 62125695672337)) (lf 50033282596890) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 131956697071716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293674) (lf 1071957877793341482) (lf 34088820293674) (lf 34088820293674)) (lf 66528037642343) (lf 1117024657037197323))) (node (node (node (lf 2483200005) (lf 94564040261676) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 1130507970141470742) (lf 11476967587) (lf 11476967587)) (lf 1035941177349128326) (lf 7986798647)) (node (node (lf 1140957193) (lf 14227767350) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267570048622602) (lf 1130512369530224682) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1728659) (lf 3227927)) (node (node (lf 10256632915856673923078) (lf 112163071557696) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953460881) (lf 720650712538939400) (lf 12953460881) (lf 12953460881)) (lf 1153045214564909216) (lf 954848891969896476)) (node (node (lf 87971467575444) (lf 8855473108646722584676) (lf 87971467575444) (lf 87971467575444)) (node (lf 4228309039) (lf 999917876880851032) (lf 4228309039) (lf 4228309039)) (lf 62129856929895) (lf 10200989720))) (node (node (node (lf 581639) (lf 94565114265644) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 1130511268944838682) (lf 15369281699) (lf 15369281699)) (lf 13826097355) (lf 2056429)) (node (node (lf 1204243) (lf 136347495645238) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 134702926594110) (lf 130304007577741) (lf 130304007577741)) (lf 14564253847) (lf 3260711)) (node (node (lf 88520954929301) (lf 9150593972437638709312) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557179428) (lf 7010456383720266088468) (lf 3557179428) (lf 3557179428)) (lf 57731139018789) (lf 1105978)) (node (node (lf 10805829783) (lf 138001058430984) (lf 10805829783) (lf 10805829783)) (lf 106115288670369) (lf 131957436235950) (lf 131951596797976))) (node (node (node (lf 24740152582149) (lf 112162266251316) (lf 24740152582149) (lf 24740152582149)) (node (lf 10846928735012479320070) (lf 1130514567882424352) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1695823) (lf 1157561459784024256)) (node (node (lf 1220629) (lf 1080969471201902650) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1130512371275055172) (lf 7449600047) (lf 7449600047)) (lf 16711885013) (lf 3195205)) (node (node (lf 119309428072601) (lf 126458065109076) (lf 119309428072601) (lf 119309428072601)) (node (lf 531458844581576742) (lf 7010555469509138186272) (lf 531458844581576742) (lf 531458844581576742)) (lf 65428391780391) (lf 15033491552)) (node (node (lf 53330676293661) (lf 1130500272888872972) (lf 53330676293661) (lf 53330676293661)) (lf 15235326147) (lf 140753663541424) (lf 918820090991296540))))) (node (node (node (node (node (lf 548869) (lf 864776896402423836) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 1130514566540247052) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8338874188302428700867) (lf 811091)) (node (node (lf 95118293049477) (lf 126455917625396) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 1130494776941264932) (lf 15503515811) (lf 15503515811)) (lf 5302214727) (lf 3227907)) (node (node (lf 29139004465157) (lf 15033172026) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 138001997496390) (lf 11745452199) (lf 11745452199)) (lf 136904298930389) (lf 3260743)) (node (node (lf 7969822190145161576584) (lf 15301640282) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 855771895499833376) (lf 12416622745) (lf 12416622745)) (lf 135805726941351) (lf 16643981319))) (node (node (node (lf 1597587) (lf 1035913683316555804) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 1130514567077117972) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1026932878448541828) (lf 9224480056518695862450)) (node (node (lf 1302673) (lf 136347495383094) (lf 1302673) (lf 1302673)) (node (lf 101166211170440) (lf 1130512369261789222) (lf 101166211170440) (lf 101166211170440)) (lf 12396716465226540220432) (lf 3326221)) (node (node (lf 117110136283269) (lf 123152416636986) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678096) (lf 138004682096744) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15101321375) (lf 3309935)) (node (node (lf 1286173) (lf 16107044970) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 8781623053369664536624) (lf 35738356244535) (lf 35738356244535)) (lf 60480320979018) (lf 702645111867277336))) (node (node (node (lf 11074084997) (lf 864785693569187884) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 1130522263792844822) (lf 15235080355) (lf 15235080355)) (lf 58829979623499) (lf 66528440295513)) (node (node (lf 3288473609) (lf 868406) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 138000118644778) (lf 1417261) (lf 1417261)) (lf 46734747664404) (lf 3244315)) (node (node (lf 1253401) (lf 12885770304) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 7010429357724455305228) (lf 3691421747) (lf 3691421747)) (lf 7181475939) (lf 98962086723595)) (node (node (lf 2214846491) (lf 9150666050922397696102) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 1071965570348154950) (lf 105565935485086) (lf 105565935485086)) (lf 62129856897103) (lf 83568923983896))) (node (node (node (lf 1122313) (lf 1035922479409578028) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 1130525562596212762) (lf 15369347237) (lf 15369347237)) (lf 44535388921869) (lf 7986733119)) (node (node (lf 3422773267) (lf 1117018059967332406) (lf 3422773267) (lf 3422773267)) (node (lf 1062946280693858444) (lf 138003206307928) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 999917878626533526) (lf 3260715)) (node (node (lf 101715631349911) (lf 1080969471202246720) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973625493) (lf 855785094202769428) (lf 101716973625493) (lf 101716973625493)) (lf 1099008066820260036) (lf 7114014731)) (node (node (lf 14966579355) (lf 1130522262853320712) (lf 14966579355) (lf 14966579355)) (lf 1153027620231053472) (lf 62129856913457) (lf 1116976278525526040)))) (node (node (node (node (lf 286739) (lf 10469720092) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 1130534357749841932) (lf 106113677910173) (lf 106113677910173)) (lf 46734412128261) (lf 2056437)) (node (node (lf 918828891648401540) (lf 9150539922645040398388) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508069) (lf 1130507971080994852) (lf 12416508069) (lf 12416508069)) (lf 7449731143) (lf 3293443)) (node (node (lf 99516071190675) (lf 16107044922) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 138002265931850) (lf 16040452263) (lf 16040452263)) (lf 52232909905995) (lf 3260747)) (node (node (lf 50029725442067) (lf 125359358771296) (lf 50029725442067) (lf 50029725442067)) (node (lf 136902151184537) (lf 1071944679627227168) (lf 136902151184537) (lf 136902151184537)) (lf 1108016365720846502) (lf 126452897726554))) (node (node (node (lf 872488965) (lf 98967589650476) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1130488178931875862) (lf 2885984291) (lf 2885984291)) (lf 1468216364241534982) (lf 2007221)) (node (node (lf 1433735) (lf 1008911876090232886) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 1130525563401519142) (lf 32438747504683) (lf 32438747504683)) (lf 1728595) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 1117018059967332410) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 666607517010395144) (lf 16174686383) (lf 16174686383)) (lf 53332690018337) (lf 702645113813434392)) (node (node (lf 18143888187405) (lf 8855473095452583051340) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 1071961177267748926) (lf 35738356211743) (lf 35738356211743)) (lf 16175177957) (lf 774702704831594520))) (node (node (node (lf 13221601413) (lf 11543461932) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1130491477735243802) (lf 1351717) (lf 1351717)) (lf 99739700883462732043010058) (lf 8121024600)) (node (node (lf 5436219409) (lf 1035940071326974006) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 1130512369932877872) (lf 26941055082509) (lf 26941055082509)) (lf 1098997070630109380) (lf 3211553)) (node (node (lf 18143619768329) (lf 9150539929242110165056) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 972878683977744396) (lf 3959873587) (lf 3959873587)) (lf 15369789603) (lf 442375)) (node (node (lf 2080595991) (lf 1130485978969063432) (lf 2080595991) (lf 2080595991)) (node (lf 35738289045536) (lf 1071975465952804952) (lf 35738289045536) (lf 35738289045536)) (lf 7449960527) (lf 8412580072309605793816))) (node (node (node (lf 1188963496839159814) (lf 9150666019036560490540) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 99517413499013) (lf 1130494776672829472) (lf 99517413499013) (lf 99517413499013)) (lf 43985633050636) (lf 7919616062)) (node (node (lf 12013707411) (lf 136347495776310) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 1130512370872401982) (lf 4228259887) (lf 4228259887)) (lf 1108007568218308758) (lf 3244337)) (node (node (lf 101715631349909) (lf 126457528238156) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098977826827436180) (lf 7969714098252183502870) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1099008066820014244) (lf 105559156588555)) (node (node (lf 8191210140627843104918) (lf 1130484879725854732) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5570601027) (lf 62129789796400) (lf 864776894657511452)))) (node (node (node (node (lf 1106053) (lf 10469851164) (lf 1106053) (lf 1106053)) (node (lf 123705863938201) (lf 1130493676355878932) (lf 123705863938201) (lf 123705863938201)) (lf 125907840311491) (lf 2023635)) (node (node (lf 647185) (lf 105557411708982) (lf 647185) (lf 647185)) (node (lf 12416508041) (lf 1130525563267301412) (lf 12416508041) (lf 12416508041)) (lf 16040714443) (lf 3211529)) (node (node (lf 117110136283283) (lf 112157300195386) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622125) (lf 1130534361910591562) (lf 35737416622125) (lf 35737416622125)) (lf 51683154083914) (lf 3244369)) (node (node (lf 85231410240267290920763402) (lf 136354475212896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 101166210678822) (lf 34638576115739) (lf 34638576115739)) (lf 9076870067985174806694) (lf 1080990361923141643))) (node (node (node (lf 1409392645) (lf 864785690750566444) (lf 1409392645) (lf 1409392645)) (node (lf 3422904355) (lf 1130496975025029142) (lf 3422904355) (lf 3422904355)) (lf 12027736546106338197510) (lf 8121147447)) (node (node (lf 1695919) (lf 1080969471201902646) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 138001058709546) (lf 58827831894059) (lf 58827831894059)) (lf 14295916739) (lf 3195157)) (node (node (lf 10256524826167014998022) (lf 131948912394298) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686381) (lf 675614716265152520) (lf 16174686381) (lf 16174686381)) (lf 123710025179297) (lf 810733703893778460)) (node (node (lf 86322065875085) (lf 1080990361923141722) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 1071965575314260038) (lf 4228341815) (lf 4228341815)) (lf 15906676909) (lf 9150395792063801491480))) (node (node (node (lf 73735) (lf 131952938975276) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 1130500273828397082) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 113813212455107) (lf 1121531563521802424)) (node (node (lf 10805715081) (lf 123151745499190) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1130525564072607792) (lf 97318390292621) (lf 97318390292621)) (lf 1098997070629994644) (lf 3162407)) (node (node (lf 48930482233365) (lf 1080969471202115648) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170899) (lf 828744804740546580) (lf 12148170899) (lf 12148170899)) (lf 1876069) (lf 136347495350279)) (node (node (lf 6375596055) (lf 1130494775062216712) (lf 6375596055) (lf 6375596055)) (lf 106115691389105) (lf 132507192058063) (lf 125354526933016))) (node (node (node (lf 352267) (lf 12080070708) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 1130507970812559392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129756131049668) (lf 17248952545)) (node (node (lf 12013756563) (lf 1008911876090232890) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 1130525565012131902) (lf 7449468971) (lf 7449468971)) (lf 66526426865689) (lf 3277119)) (node (node (lf 119309428007061) (lf 14227816532) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307581975) (lf 1071957876451164182) (lf 34638307581975) (lf 34638307581975)) (lf 57731273252903) (lf 14228185172)) (node (node (lf 35736342732825) (lf 1130493675819008012) (lf 35736342732825) (lf 35736342732825)) (lf 13356277955) (lf 1153054011731837104) (lf 1116978477548355612)))) (node (node (node (node (lf 1204359) (lf 8486421093999130017820) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 138001058529300) (lf 123708011454609) (lf 123708011454609)) (lf 125907840311429) (lf 2056371)) (node (node (lf 647199) (lf 125351036928054) (lf 647199) (lf 647199)) (node (lf 12416589961) (lf 1130500274633703462) (lf 12416589961) (lf 12416589961)) (lf 1071978770998051014) (lf 3195149)) (node (node (lf 117110136316053) (lf 126450683035706) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446929) (lf 138004682096720) (lf 62126769446929) (lf 62126769446929)) (lf 1826911) (lf 3318163)) (node (node (lf 87421711769747) (lf 136354743648356) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293658) (lf 972878686393663536) (lf 34088820293658) (lf 34088820293658)) (lf 66528037642341) (lf 702645108377616408))) (node (node (node (lf 4630683653) (lf 94565114003500) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 1130511268676403222) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 16712130791)) (node (node (lf 2214731789) (lf 737334) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 1130514568553513002) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1744981) (lf 3277079)) (node (node (lf 10256632915856606773254) (lf 116561118134336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174817457) (lf 7969714090555602108424) (lf 16174817457) (lf 16174817457)) (lf 140752589668512) (lf 11543830572)) (node (node (lf 87971467575436) (lf 1080989262411546724) (lf 87971467575436) (lf 87971467575436)) (node (lf 96111964126363120197550110) (lf 118759604682840) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7584211051) (lf 83569997692952))) (node (node (node (lf 1122439) (lf 9150593961442522431532) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 1130512368456482842) (lf 125905692565667) (lf 125905692565667)) (lf 13691871426) (lf 2105581)) (node (node (lf 1543675923) (lf 123152416636982) (lf 1543675923) (lf 1543675923)) (node (lf 792728653582860428) (lf 138001461477438) (lf 792728653582860428) (lf 792728653582860428)) (lf 14966907031) (lf 3309863)) (node (node (lf 84122774184073) (lf 1026926275271098432) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 828750302298767380) (lf 3557179412) (lf 3557179412)) (lf 57181383442500) (lf 9060433978)) (node (node (lf 12819112095) (lf 1130507969201946632) (lf 12819112095) (lf 12819112095)) (lf 141300197695649) (lf 131957436039342) (lf 136349643374616))) (node (node (node (lf 42334217805837) (lf 116560312827956) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 137999447359520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5436465227) (lf 3162371)) (node (node (lf 29139004465171) (lf 1116998268757737530) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 138001863278660) (lf 11879702699) (lf 11879702699)) (lf 14564368537) (lf 3342661)) (node (node (lf 119309428007049) (lf 14227947604) (lf 119309428007049) (lf 119309428007049)) (node (lf 531458844581576726) (lf 855785095008075808) (lf 531458844581576726) (lf 531458844581576726)) (lf 61029808136231) (lf 15301927012)) (node (node (lf 35736342700049) (lf 138001058463756) (lf 35736342700049) (lf 35736342700049)) (lf 13624729795) (lf 140753663525040) (lf 85767947239452))))))
set_option maxRecDepth 524288 in
private def p34224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c0f481ed038a018c30d8613059221741e0828b07960c842c686eb181a1a0437082bb0b46290c02c86c290bb032c0678a7e840f077c0f281e903da071455a8a55146e2b1453882f100ea016424880cb01461aa434086eb05e20f041e583270bce2b1a005c02518c600a400d865d061a322c17082b10cb60a1c1e08c2b07920f2c047808b016a07140f681e903be118c0d3846107d20a5c2fb800b040e28e45198a2f1486292416485a30a262172103c0590d86168c103886b0b8a219a103c5a30916081c1648a51152e2a6428985e71371081e5398a5713b62b5c0a780c5040d002e0058a368d870bdc03b8ad1152629f458982c901961244621400b94e22ad452a8ac5157e032c178807501ca1244289800a8563197415886c3188e0c3462f82e11917090c1624c878ae210da623c6c30562197464381c5188e2a143a082e119130c241e44c87990e2b6c62fcc5f0781321e3618ab305620b1c32e831505c20c24162802518c629ac03a8c87190a032c5428c6f15d5321e18482c5004230ac23e8c31017207b45924c8585da016c63ecc8118851b0e63e81c50d860ac416c8ac900ee0b6c56d82eb03da2c9461881e9149a01640ef8a850196028c35486810dd60b1c641c32119030f2c1e04c7d98fa31fe18683c898fb2bac63e8c4b150931f636182b105b62b6c16c8ac91566016c1758077058e311c1e083cb18b931ee0da81a08d87283c1588c790e822a1405f80730cba1b0c56482e518f607b40f481e5164a29345358c7f029e31f263fc0591862311c63380a305e60a345594c7b856231e41818c7a98fb0a6c4f64c7b98be0f12361ca0f056231e43a08a85017e311c1818073058e0b541628a9b004a00a401c8c6314d606ac040869d0d021b0c63d83c5016a07b40f48461164a293458b80e50a26066263dc2b118be31e632e82e305ce0c2463a4c7785ce31d611e82c497d3118c6068471161a2c0c58f805d09020fb46368b25092a14a42958be898e71cac3804c6d890201740e9870f81461ab43448705085d1b260cc80a30d8a1a3639686aa8017066436286c90d0a1a34355870f0146002c227474183be0c0c1ed83c485631d04575420781ca016403b8c6701460abc158819712421b0c29086810d9a081a633c0e500b2319a62bc0a3187a1b323a0cc4f15921d0402f80ad015e27b41e28c6f07ae2a146368ada8e83315c637874115b631c61eb83c098df077c1ec83c48e83313c564874105922a6c62b8a85053a27b4636c0570196311c1758077079207b40f481e5164a29345358c31029e31ae0728c698146319e3568c658d121af409b4c6383ca069262bc741189e2b2405480b3061a0c0c5598adb05920b2c54d8a0f009a022c0d383c107960f645428c57053a27b262bcc57028e05540a78a2d149a3186075814498af032c623805b040a1b4462ac6890d3201ba626c27d18731afc39286dc986f04d403486b90e561a523a0cc570e8230e41e047418e8231346278ac90c3a184c05381ed03d207940ef8b25149a29ac0728c3718a930e61e483cb189e2b2462b883d10ba0adc3a08c4d00ee02a405b830315b630e454283d915d5315e6278c571591317e1eb8aea98af01dc1e083cb18ae31341e482e9061a0c0c5598adb00b6317661d8b1e98b71b04118827d0d221b7a62cc5470b4d315e30e861303da07a40f28b2514d6144c62acb1718a730342774c518dbe028c34886b0989f0c241604c4d988e2a145758c4b87b20f02623c1c5038e07246234c49846209f2623ca4d14d6311607981a498870c84620c0a3187f1bac61ec72b0d5130ee06783210dd61a0435480a308fe12046174c3981960c8437586f10d021a3435486d3014630c459285290a5608240d38c35034229aa61bca6b150a30d461880750a26217441e82b703321b1434286ab0146033458f4c35834e06a40d58a2d141e30ce025808a986312342448c2f961a303458b4c2d815a02bc1e44c2b814e02a41e44c298c7219b2613c26b18153096319864a98471874309843d093213a21e1c61b0c26163a1e0c3c301660f02610c3110bc202d41e242478c5a13f432a4245848a091c3134c1f867a0fa260ec6330cdd306e31486710ca53066120802a982718a425a84fd1825305e31d866e982b080c1e94c13824a13422c0c62d096a13fc08d84d08aab07f41e944b38c5219421a1c21b0a810cc61a1833101710fbe01280270aa9010628b855f0ac2180c1f780410b0208b425884b30822005437d872b0cfd304631d83b106f9303e00c80270849303624983ff08c1302e317838306d11966339865898130c8c603c6d7180b1cac375416d80be035c0b68070980704dc600c70717ff1c9435f4bfd816200aa120c23f0482189a273c64309ce0194249843c97f712542304bf981ae07740b2822097ef17d42ff8305093a02e25fac6150c4213a25f9c6750cb12fc631f865697df11fc2544bed81ae07740b2822282f7035c02f817b00e108a6075812a844b08a4053822497d718a432c4be9885e12945f3c70117cb1cac38a44ed89da185c2734be393c6144c4f44be18c5e09ac2b74611897612f4312861106d209d4130802a97bf18dc27c864c97bb111c28b4bdb86160b025ecc6370c992f5e25b84b90055170e326860506b917062e085c301452f561a783a707392f4e12183070515) (ReplayFast.packedGroup 6 0x27ea342c1e909be2b1428981d300f2016c62282c70d0a028c05d80c7018227644fd8c2b99fa3402342c2c700f2016c35586ad0d0a1a24362870d0db609fc00780131856066422781a708c601fc04889fa8e4707a466e84df188a0ac443482f100161c8c67c85a30db2294c6848aae8db301dc02d823119960aec36c872d0dc53426158800b10d233740f4872319f2168c30d86130a26163c4da4cf980ee07a426f8c0d188a01845308aa91626074c2488c850176032c06380c114fa278c5038ca582ca1e4602180708e4701dc26f8c0d188a0bc439185e90bce0c743c88a6115522c4c0e9805b199612446284799994a1b6a3c8c5a316361e6402d8cf90f211e662458b1b00ee1e6434486db19962ac2679c21b07d11e6635680a303a6298a391c4df188a0bc4679848b0b46175439186890db61e645578d0780b6332a3ccc65d0cb617dc3cc89b9199633e62898a5299e701dc26f8c0d188a0bc45308aa91626016c665849103a61b6c34486ad0146033c5874cdd83d2311415888690016197432d861b0c26165c67c8cdd19be17dc6644cdf85e217a467f831d056a26d403b8cdb15562c1c5318ccb091e33cc36d4cc99992270a66eccf90016336c309861b0b2e07a462282b110d20bc432e865b19be294c66586d70d021bac2fd8a63019e17a466e4cdf8cba33e46838cdf0016184c30d8597056221a432d85fb1a12342c10388290112117405b8ce09a1701dc5878cf51552033c2f48c85136e064c4994d098b462682604caa913c6332c0638c089a0f002c309861b0b2e0ac432e865b0bf6219a66fc86919be033c0608a0899bf33e400581e9188a21a466f82b090cf219c2df809c9a0b1aa4395869c9a07013c0474cf983d2322467c4d018086022a67fc5bf126120a64db8933032220a267ec06119f601c40b2815f037933ee0218045038133e6158800b0c26186c2cb88690cba196c2fd8ac10bd2268a67bc02f19e201b413f869500261a04380843099eb122c2478b0499e71a240c98cec8d271c2c05186930d6533c636b86df0d021a4434a8709193d33be3448ced8d5a028a675c1e9191133a664c82f11936295455e8ac113b2123c2f489b71266064c673c0a30d521ab434086890d2a1c1464fcc9f00d9339605184310d5a1ca43824ce386122ada670c1e90791337e66d86130c36165c32e865b0bf6336266ec9c312660ad41914cdb80b601745534cd980ee0bc466c84850bd2270c4db8933056a0c8c37586810d521b5c0518ccb0326294a66ccaab160e332c24786df0d221c2421a4cd784fe335611582c499a32a046258ae8999708c413f4cc789be2b3c64bc57f197521a664b886913b603146638a72997b06e4110486980160ac465e8c8915962a7c55a823119860bec02d865d0cb6186c309829d0bee163c56c82e10aea09fc36d86890e462b4c2f288690baa332615a8932997b325c0ef8a73019a2b4a657c65b195d32ee1f88436992f0ac4661800b153e0bec02d8c97016607140f28a5700ea028c35686890db62b642ba827f045608c41628ab4992f32f40058a9f056233446448ab51976325c6644cbb84620bec02d8ccb188a295c66182fb00b61b6c36f86890d221ab438480a303a62b5c65d8ad299a715fc2184cd180ea01dc52b8ab5034a0c24666c0250589332666182fb00b6028c35686890db60f241848ab50462332a663ccc70781325e6688c97198b31ec5394cbd8562330c0058a9f05f6016c63c89fd189e01cc55a83c11992333466280a3079202dc6688a73197a28e464b81d703422b5c667c21b0a5132f611882fb00b631146678a57159e074c2bf8ad704fe32f45694cd1838e072452b8c451471333e6228a5703a6137c56b4ccd84620bec02d86ad0d121b6c665c27f0aea2b62664c3c113fa02fc5398cc787b22b2a662c073038a077c05180bf14e5330e245848f19832b446068ace997f168c1f8851308a932f636f86910e1232ee242805b09be2b3c2bf843480170c3400581c50791081e2f485e71639027643485cb10d5002e158820700160c3404e8cb983be0f2204ec65b195e0bdc03b8c79189e0c34147829707820f241e581ed03d2027465c86c313ea27c44fb8c8d139532e65398a8b13b6323451c46c380ee0b2c0608008813b02742458491091e1b0c65bcc0d1611081e0058c79189e0c341588207079132d635e8134996701a400181349943033c2428ca0864b0c940514cb18e5a1bb2005c00b051e196c63f81df195f0fa41e04cad994e028a651cca3014532ae39486bc92c7259c2e589629953197432d85f6994f1af4652c7290d59328e3578bff97fe04d2650c0a30bd20c9635883250de71a443794c9f800e10c2004c2f10642310c375800900b201743408a3714821b8460682bb193b168c5214c9b80ea01dc52a4c99819e031c4f2400b861a002c1e44c9794ae073c51c4c9594aa073c51b4c9199222a32649c1b9186532461648ab680170c3464582b1038a07b40f481e503be081c03b82f700162a2c5198a5114da2a5c065849118d6053c546829713a9323e0d381a90116012c50b400b85620c34645820705ee01dc0ef81e903da07140058a7314722b5c2488c8d191e276a635c05918d5323e14b8aca991b016401980c5029e317e0348c3d8146217661e869480170ac41868c8b0016081c11782f700ee)) (q (ReplayFast.packedGroup 6 0x311451b4bff97fe016c35786dd01461744142486790ce345c4fd4c7d829e01a263ccabf181a2af2604c3cb064d2c2e51b8a1b13b226be0a58134912b031c06089ca90cf0b3c1658a888f2f1ca434c479180b6344a348c5a315511a26245848f0d0b2aa46068aa68d03016468f400987821a2400589af15520ac443486850d02321454e8077181a2a9c24786130c36165c6878a351616197432d83cb07b229bc0e480090bee2ac415a85e70ae624ca340cc0d154e123c51a80591a1e0bc465783c103be32e41e580b7061233e454e807701461aa455586810bd21bac19346898d0a0ac443482f100b61e446578cb9016e0c243cb8c0d08c2009c1f58c630d12290451b848f0afe332c36f86910e1210c2344cc9b181a016c1788ab715c22964118848f0afe073c13f86db0d121ab457287e5819e028a3cbc791135e2b8a3c8c05b161626bc34282b110d20bc4005865d0cb6186c3098d210f220a742fb858f0f2e290c4f18b150bce15d43f2814f14fa31bc1848abf199230223cbc29d049e3034688879710ce098c1038933112a2aee1a4835c8f2f30346888c8519320bc43cb85e719fe0ad456347979a42016c3cb87e51992173c4ec8abd146e348c0a58a71143633dc0ef8c6f07b227ec0548cbc8f232c2c4d7886900160ac432e865b0c36184c2fb858f0f222a4c54c8c850bce15d41708a891992219a3c8c61b0c1e19742b482a51a421e4463c8c8505c22aec2f385bd158e0b244334abb813a0b241678abd13f62b1c2bf80d1008626f4047855d08e22aea63cc22d00b60bc432e8ca5162a31f413f88670bce1b5c170868106121bac65c8323019629f23c8c05f181a2c5463e85e7013a31e4068879098fb0b1c1648c4f157d2c2e1e089af0d0a2c2c63e8a43190a28da63ecb0b135e1a14434800b056231f46418a9d190b0c24162802908c202d41e44c83990a338c6414c85981a016417883d9190602dc1848461157a29c401383eb091e15fc06581c918c610dc3828c9b19dd320e606861d0c260f240f684ee98fb2afc554830905820b1465c82c7004a29f463180cb039229841e4807503da32142488b12961726bc5858ae300162c2c6578cb9016e0ac44348461004e318c55086130c3630342cb865d0cb617ec1788ae10afe270c66f86d8961701dc4d7868510d2002c158865d0cb6186c30983d90bee163c6418d1b1a1a32540e48b15019631f4606848f1615333e6068b0699072aa45588c0d0bce2a9c2b989c2941b032c06389d2935f21a400582b119d6333c4d785a3141a032c1e083d91929283615889af0b4634746678ceb091601e443482f1001631f40e281c9039e320c1658c9507b2197432d861b0c2617dc2c78d250636270c2ba8a0d18f629a2692c9610b8a258a641c23105761b8434086eb190534861c583c0992b197432d861b0c2617dc2c78d0d150531f602d82f101461aa435686810d121bac36d8c7d199526be68e8ccf19d6016c158848b00f221a417889af189e32546908a710392028c35686890db6348c4ec829d158e2a242ba822d04fd348e02d81c901461ab434486db0d521a0434a814f00d20014563857504fd34866258cce9a3f028c35686890d7a04fa64acc4f0176032c06380c114e227644fd805f02f21e424d7cd1d199e33ac02d82b1091601e4342886905e219741638c79135e0b8414e8ac713b2179c0638c41038a072464a8c7b14e126be63c82c71a3a33ac158848b00f221a4005865d0cb6186c3098309058a32e40128c631a3e32140658a4f0bee163c54185e70aea26dc41489c3088e02244d74d1f8392073c5274d1d99d60ac424580790d0a21a40058d1d146e0c2416082c519720b1c0128a3118c6032c51781c7190934762d18d1a996332c41914d1b8cba196c30d86130bee163c5258d0d8bce15d44e14ccf8d0a28ec6578cb9016e077c1e08d0d039e075c52c8ccf15d134363428caf19720c241e083cb03be0ac42458869156e1b0c4ff8c7b1a1a296268cc1a7033134361588caf19720c2455b85a319d6122c03c886905e2197432d85fb15ca033c2f48d0c9a2f0b244fb416d808a05b2476c8ed0b8a23a2675c00b19d62a82689c03100d133e60e781d714a62abc667cccf034133ae0058ceb189629ba675c2b1001621a43428a3500b2122c03c82f10196072405186a90d021bac55885e719f11a166758684994b2aa42bf8b048d0b1a140058ca51a26345c5544c4198820c8a68bc00b0562303468acaa70ae62ac2689c2b10d0a32942ba8d13181a2c52689c2b11a2315fc2ba8b0a9a1b08c402d89b91a1a1a043758cf999020c9a66eca5314c215fc6068a5e994b07a4622868500160ac46528a530aea29a2652c2b1194a1a1400583a519f23372687c0cf155533762d18cdd155e137c553857b8af619ba5f6ccfd17d933e61588685074a15f467c866e9a1b1aa437080a303260afa685cb0709be2c6a684ca0509be282a67cc685056232942d18cdd8cba196c28985c50bee26e2652c1e9188a326c34282b110d20bc40058a9d14aa016c2bf8abd181a137c6528abf158a122c0e980a30d521a043758c7d87820f2c2e283268e470134045468583d23114158886905e2002c66e8c0d09be1c8c6758a9d158a295455f849100f2329402d84df158a074c3428c7c994b018405d80cb018e030453889d9194a) (ReplayFast.packedGroup 6 0x24c4290859b16451d564348a5b0eaa21ae1e5886b1a691d56085886914b620cc35a8a5705de196c32e886d07c61d5452a8c9b15320b84529829d0462274415d80c70dc2301419047558d6a21a452d88b514ae042c183830b14a629ac02d875512c10e8e1a483a28eab0bbc1db83bb0eaa3284531496194d6295c32d865d14c617ec4afc5e9126d211e41f83ab108d22d64348a5b0d6a042c32d8c6f14a622d44af896107cd31be6458a9994b6197441982e1051e2962419c833107d257e35a88690cb622d41e583e3071a0e2c4af496183ba07841098a2f14ce0ddc46d852111bd257e35a8a5710d2296c177810b12be21e436b872b0dd60c840678a6292bf257c43483b714b5257e35a8a5710d2296c177810b0cba20fc3b288a312720ddc5178145004a0b1452a82e10db2099c534859b125522d64348a5b1a7e21a44358a5a90f3016c624827d19aa2952436c86b11f521a635a886919be295a35ac10b0d6a21a408586b510c30f041eb8a588d6b1ad4430886b066620ce1db883290d70edc1d588b490c321e418a8af907a2186c30782990cba15a443082930c26211c4af83370652259c2cc887312c12186199838d067e21ac430859f10d921e635a887906662a6441948798d6a21e445a8a99876e2b7a43cc6b507562b7a35ac83f066e0ccc19488fb0d6a34f449b860f0c36184c32e8293053215a4451892b07622be42cc893110e7163c2c9849b0bbd1ad61e281e510f1042e439886910e61ad4085887994b21d045278d291a420a7c6708d390f9121ce35a810b0c1e187c30d865d10e6296c52c829914a215a4495825510f2302c69f48739532228c637887311f531be3b289210cb619741f2832d067e0cf40ed8937034231ec05c821b124e1484574849508f22b94250891695330c54307861b0cba0a642b488a312561d9c47d838d07060cfc49c8879153224da3b3c3b107a11ad60858c6f0d6a1d9c5668d2b1a7f34d447d4d2b858e0d4455a8c4514722b3469f865b07ce228c0ed8d2b06ee0a3c54f47679a7e196c3b388fb071a0e2c1f388a312721f240ed81a104362f7c49347679a7e1d9c69ac3b111451d9e18c8317058e0d4462287670ec628f455c8d3505920b2c5518a8f140208c414e8d2f057e277c51086e51a62052c394869900d134fe32d83e311f634f6451887387622b7a35aca5914ae042c6378a5b058e196c35a80a9016602dc4398a5105920b3c52a89f305860c2c00d8a6b011619a45338529195224dc18d88fb04360f9a439c10b18de296c52b86b5058e0a3c14e89d1018e21cc52980b714b6295c17787670ec629541898231057e1b9437187290e5a1b6c3768c4919960ec42b88d3b864e178c2ed46b585de042c3b38763058e0b0452a82c90d6a29444e8828f018e294c5348231057e1b9437187290e5a1b6c3768c4919960ec42b88575064e29ac2f185dc98df0b1c6278d2910d2295452c8d2118de338435a87c9149e34e6517814f13a134de56f8d35851e0a4c54782c9159934ce6678af09a472bc42458afa90e708f416147bf83ca0f221a8c2c30582009405981a4855f08ac161410b82160e9415783a306a20d3c1a487bf075621cc69188b490e7183c30f865b116a21cc1f2836b03b603b40d247bf858e295416182c10052090c05b82e905fe0c2c2308a5314ae29ac530805b04fa01e424586df0e3e1ac453180cf0776028a157c2af0f7e0edc1d58d3314b21ad4147829913a2294c5348a5700ae031c62486d70e561bac19385eb14c534ce5288a590c1e186c32e8569116a238c12a8d228f7f0edc3df4a9984aa167c54c4d2b855a0f7463d886713fa0b3454547bf872a0e941d58d2b049e1efc45a835d1a451efe127860f0c3e184c32d88b507ca076c32981a5034223bc076821504360dac3df88df10e613e42e14d2b8c3e34ac60588b49a57183c30d865d10e60d7412a856911c51ade0ed8c7a82170e7c1d08353069e0d2415786b7021621a44e88a590d6b0a7c14e8a5705922942085c2c714b6277c6228a3d1a5628040688d011a5e06d45108a770292311451e80d11a0206d453b81c91a5e288402c81350d721afc39587250d6a1b740858c49007a2a8c1488a8e9a570b341658a8f05362b3235bcd2b14b6311451e8d3314ee076c0d28c7b01da280451080bd02961ada699cc45147a03140a786b6988b078c62246b79a62015c16380690d2a1a5c395872d0dae1adc6248aa30216280416682cb151e0a34566410b9a5e288408581a70342068c0538019011534c6017803114022884697c0ed036e068a695c05700ee34a44348d2b078a07140f481ed03be28bc5338a4f018a053c09a86bf0e4a1abc0518d2d891a12242418ccf14c134ae52c8d23870621ca434cd2903ca348c43483c49a530c44693c303001121a60f28869065a0f22434c1e51a3e21a2691c1e5062a002468fc311079134761a783b7073d324e0698c929a37053c0a58a1518f627ba68bca550b4629825f1cbe313a1344e32d865d093a32f2687c61b0c2633e62c985e099df0bac1768a9c99d712742944ce387e2005266fc3150cb6197400483110792332605a8cbd8bfe177a342c48d09121a12657c0ed18c530ce0538c32992b325465789ef035227ca657c1af0356284a64aca15149e06b44fa4c85942e05245194c83838a29c40e381c914aa))) (q (q (ReplayFast.packedGroup 6 0x35ee1f584309af302d402b8a93181a11846b48a909aef090c55b828f151135ce02b81e5193e321c12180b51ae62afc63c8d759ad21182643c0b5016602b45788c0d08c2321c5774d7380ee327c64581db038a02d402b82f5191a29f4606846114f635a61f5842e993f090c645818b0216076c0f281c500f2327c2d18ab914e20bf455b828f1ac332345444c9f80ae327c6b085711976359c2c48a91051e2b826b3ca9b051e2baa6b0c0b5016602b414585e104762a6a64fc0790486322c0ed81e5038a02d40598d610bc201e412180570ae232ec2c48aef14f6327c55e4d6195f62a145648c9f85ea3232645c09b0316042c0ed81e703ca31140e28057146a28c451e8a49048603146ac8a3700ee0bd405186a90d5a1cac39486950e0a327c52185a31916293264fc0b5016602b402b8c0d08c22904643c02907d6321c1454c8b816a02cc02b85e10b1215c464f8a408e9b14c4255409b83b6079c0f28c45038a02cc02b809b191628c451e8a49018a0be46ac874d1ac2028c35687290db633560598c4904fa335451b474d988a07946458a3d05f2076c51880c50136015c32d83e714720f343a688689917076c0338d69191603145068a729917026c0ed81e7188a071402b8d6705f230dc471814f142a2a0469789f500e635c436f871f191535c60598c4904fa35b666a8a70986f015c659871f0dbe09f40078005186d35a604d81db03ce071405980571ace0be46b68d691502053c659871f0dbe312413e8d6f99aa2b12659c0570d361b046594d6d9ace0be404d81db038a02cc02b80c5017a27d469782d7142a29c40a580df189230e409a4d699ace0be404d81c5016a02cc02b8d690e4a1abc36e827d050600342b880a30bc235ae2488c309ad335ac6b447998f320a0a6b5c09b03b6079c32d85210a7e23026b4c6d30d7e359c04d81db016a02cc6b28669115a1d6c19f85df1509359e04d81e503b6071402b8d3114ee03140a780690d2a1cac35c813c9acb0eac44e4d6394fa303453d4d5d8d7e071402b814f02791d6e0e28057029e04d410280dd1ab9026e04d81db03ca311402b865b146228f406282f91ac60f9c6aa83cd10d20edc3ad4869988a076c51881e5147a0f340f38a491ab2071405980a30d521cac37583270bc621a26b1cc4503ce29246ac81e5147a0be40ed8a31018a071405a80b300ae358405186a90e561a746b189f1005e35944718a1101da068c0d3808308c611745218467148935966228d6313e200bc0f38a491ab2079451e82f903b628c406281c500ae02cc6b08c5e9ac731140f38a491ab2079451e82f903b628c406281c500ae02cc6b080a30d521cac34a8d2f142200c40aa80689ac301dc0398a371abf0b5c4f84d59891212345218c0d1481026e0ed81e50166015c1bb8d3114ee03140a780690d2a1a5c395872d0d521ae434f8d5901360bb41798acd15720d4416b82c5058e280401280811abb069c0d14d5983ca076c53b814f038a015c6ac8a2101be04da6adc489014535660f281db14ee03140f38af7038a015c6978a0100e6028c6abc489090612346994d55959a0ddc51c4d5386061efa346c01501461a343414d51951631d455a4d4f9a9e29aa16ac23d05a9353e1cc8ac89a9b11845684d4b847a0b8a16bc2d70581352668280a29a8f1cb435580a29a8b028c2558be50d51350e18285f48d6f031405e8a6f0d6e27e26a0c0e101be294c6228a349a7b2ad41cc8acc85ab0b5416148e38296238a69cc3b711d521ce30d861310e534d61cc8196942f015c05e8d3493df00bc0188a1713de0b6c50e4d35810201ac695c7970d41348607281348ddb1bb40514d1b82b2054c5084cb183b6070a650c2ff0589322e35880a318af120c244848d199e29f2602c057018a0724102813519561b42495c1a1034a03b40e1807b188a346c50888e382aa28c2353c6f90d4d0c1e38f86a485b7035416d87228487090c18382c491bf1c7c3474869988a02d40f385df149219a4526485d90ba01aa419c0190086070c0d1475598ae0822376c7250d5d1b6625884f709891ad652d8c451479042e08586b510d21d546228833159a28f402c86ed14ee032c0e488e3016602d40f38af70db22ae41628c8b00522a8c23082ed15e201e42448c410bc6177c49346d9819601dc17588df15f6177c2f085e30ae2310436c848d1546162457748df8922237a471cc45106628f43768a770392016456681a50342009401380ed038624ac55c88e3180a2bec46f847d091631be2308af091bf0bac03b80cb11bd3016309861d12c2127454cc49b09dd258632d865d1979238e5668ab905d601dc06580b708c22bc4471830f15461b6411885710576176c37185e31961238e5668ab905d601dc06588e315f524ae6228a3d0392032c02c8351058a022405b82e90616117457d8af100f2238e24588df91c63102376c833159a076c0d281a118f6009407681a71402288403980c1006e020434f869d0e5a1cac37686e111be0b14174830b0646249e57d88e38bd22bca46fca0100e62b3455c82eb057608c41178aa3151e0a3c56f48b5858a2ae2419c61b0c26196c32e886b106621b41f183e7071a076c0d281a118f6009410d82e305ce0b141478267016e0c2c2c785290bee22d41db88db11de237c47188e911da14842cd8bd0916b248449c89271256) (ReplayFast.packedGroup 6 0x26c52c8075029e03140e2805705aa2adc63382f30146120c244848d199e2b8a351c05719150ed6140814f018a026c0e28057076a1a8c65a879714b62b340728d21180a1ae40d381ab0e56280434a806b05b600cc5474797838a0ed4351814f018a0be461b46a3876a026c140814f018a0714059805714a62a8c0728d210d46301435e89f9034e06a43948a190dea30cc3cb8a9d05ea21d61cc83be876b07c404d8281029e03140e280b300ae238c5298aa300ea03941ba86a313f20ed40d381a9143230cc1638797153a0bd41cc887505b62a1c11782b918ca1b9243ac09b14a62a8c54e839914322a8432d865d07ce0b841b3835f10e91e5e163805705ae0b6454f8a8705de00cc19080690f2e1bba1dac6a313f2026c5298281029e03140e280b300ae081421986d3076a0e643928a9d0de20b0416b82c706422a7a351c09b14a601d4140814f018a071405980570356081421986d307321c9454e86a305820b1c01780808867039403a843291c7026c0a780c5038a015c1bb8a5b01ca238c61ec1a719de0812471c09b06ee296c03a80c502660714053805715e63574016802f006600d45008a8f15da022c04682db058e11c46aa8af105da11fc621428187960a0465988e280df30f40374d5d8136296c072814f018a071402b806b1a831a5439586b9026d22d6059822b046222d2677cc650da132ce04d83c106ee296c072814f038a015c09b86b90e561a540a780c500ae01ba471c3cb05020f041d88aa28867065c1d4cc650d8d0a060a780c50136071402b83a90502294c03a8d210d721afc39587250d2a1abc21980a311c62a1c645c03300d1238e06280a700ae01a4016802f13f20b6c0458a9f05b233ba367c02f191510ce05a80b30c36184c344868515662abc2f081ed15463594435844b155230342c94281829e031404d81c5196a10cc52b828114a20b543678a548503053c062809b038a02d40598057045a30dc65982fb0e3e29ac36f82808867071465a8433029e031402b8d210d721cac34a88e313fa00bc0344cb5829e03141768c3691c7015c0a781c51a421afc39286dd0d721cac34a80c5016a02cc4718c3700d20bec0028033154a0a061408cad8ae21782645c1ab01012a9656482d51535238e0a781c5018a1b3e1798c368d6f178456d43a9875207c404d81bf0867015c0a781c50866348435c872b0d2a1afc39286dd029e03140e280b50166015c61b806905da0bcc17d80050066354414082d70ae217845644433829e031404d81c5016630dc17682f314ae0b5c52a43a983e2026c0df81a7029e03140e280b500ae294c03a80e51a421ae435f86bd0e561c9439486950d5e1b1c0cb819907522aa422e84711afe2a921d4c075038a144c55781ed154621ac1d4844b0145026e0e280b5016607940f381db0136322c21986cf0d6e2a8c5578a6f1b06361454e8351058a0b1c0128029034611840d38aa900f2238c1e68a9f1aba0b5c39289f90d460202471c14f1b061adc1028c050da635043928a190d4634bc04089f88d9f079c62280b50166090c3678cad1ae6238a656c6130c3a01dc03c8c53157d238e12184331916076c0f381e5188a071402b88e3157229c4062814f1aee028c3568cad0e52000c65a4d77848602d405986130c3a0bf46c88ac8995b322c0ed824314e2053c062885c91c7322c0ed81e5188a071402b8d8d195a238c0a78a7514ee363c50a82f5005e03b405181a30d52069c395869d01020b2c6bb4cad9b1a10cc64581e5038a015c6c980031a6204d417a8cac9b2f015c62f4d9585ea0bac5664d9383ce079462281c5016a02cc02b86130c3a363442e80a305ea0bdc57d8d918bc21624277485d80ae21726c7c9f51a5e28526c6c1db1b1703143adc0c914fd1b3e12184331916076c0f381e5038a015c57b8a81158a031403b82f50d9e028c35486ad0e561ca436686bd0eb60f34574829315ad1b3e0f38d89162630345848481163510ce645809b03b6079c0f281c5016a02cc05680570d9e2abc57b8a81048603140a78ac515d201dc17a828f152e00cc64680690d2a1cac3808d89162630342308b0900520fac14585710865362605a80b3090e122c5848b251b0f16242f04c7d8b462c4a367cc8b0136076c0f281c5016a02cc02b8c7d0d6e2a8c537814f0d0a360c6c28a9d06a20b1416380250052068c23081a7155201e4367872d0d3e02044fc82d7153e0f341778c428d9f1aac36780a3075a08126c2c09b1b061a1464581db14de053c0f28aa30d6e071402b807705ea317a6c1c02f006227e46978a189aff00d40354c7d816a02cc63e8d738922120c2468c31193f17842c48b0698fb322c0ed81e500ae327c380872b0d2a35cc0198d7f18fa29da6bfcd730066327c380872b0d2a090c64581db00ae35fc5388c7d818a31f26c0c2fd159135fe64f87050e521ab40ed81c500ae019c03b82f51b02028c0628a0d1aef0a4c5394d73993e1c1439486ad03b607940e280571ae60a3c6bb8a8f14da01dc17a8d7e9ae7327c38287290d5a090c0ed81e5038a2adc6b980771b022a3a6b9c243156e062c08580b50166196c32e828d1ae62b8c2d18cbd1acd360602b82f514ea35fe06280a29afb0f341934d7383ce3114309861d18a5327e05a80b3015a015c64f8d731af208ec147828b15c615c4606846115c2)) (q (ReplayFast.packedGroup 6 0x1bec34186ad0822005405184bf01c2031405e8a11146227c451d816f037204aa1dfca4d0c36184c15f89310dc6165c3968c0d0d56290c24580a2850300040f58a35076a026c517807503da28f417c81e11462031430981c5016a02cc02b861b050221ac50983bf149a17842b8827f0b26291436f8c0d0e3e290c358847f01450efe1da809b145e01d417c80c5038a015c1df86df0e3e1ac4051844b090a123c6678a42877f0be413f83078aea292a140c00103d628d41da809b145e01d40f68a3d05f2078451880c5038a02d40598057050209fc2b883bf0bc228e4526857f14823034521848b01461aa4355872b0e5a1a743718307146e0e642d182be877f0ed404d8a2f00ea28c40628a3d038a015c32d831507ce21b46278a4d0b9a1c8a1dac0b3045608c41628a368503015c00081eb03da28f404d8a2f146a078451880c5050201d417c81c5016a02cc32d86df0dae1c7c39586b10dd60ed46aa83e7064e21b42f185c10bbe29321dac1eb0002078451880c5013628bc03a8a3503da28f417c81c500ae1b7c38f86b101461b6c39486e50d4a02d4059861b0c260c1c51b823107320afc2e78a4d0bc2164c5228c0d08fe290a183c09b03d628bc03a81e11462031405982c105ae0b1c36789f0850301d417c81c5016a02cc66a86df0db61c7c39486b10dea028c1df8399146e0b140148461148611fc522400185020ed41e786c30fde0ddc00080e505f20e94099809b038a015c64581ef060e1bbc1168d84915f122c2478d62860f0e9404d81ef15d22b5c1ee88ad060e225a3f7c281076a0f3c361837700020be402b80c70fde22bc6458c071649322e1bb8cb30001301e03a82f9180e2b141cc889d1a82228a603c1c5016a02cc16282c100520b1c2308c4309162c4a457c05705f20ddc06387ef000201d404d81c5016622643348c5d1a9e21e616382c08fdf02d405985e10bbe15c42f18c070505000617c809b0166322c43c86df0e3e1ac434d809b038a015c53180c90906028c000806c8ddf02cc44c83991aa21bbc1ee88ad032214843f78211115d1bbe55b82d515191b0e04d86ef14b60a0453b83b5116a04cc0598d771aca0f3c02b8d7f15be1b0c6928afb1ada35540638c4e9adb02d405985df0bc2186c3098593181a2bc428988f512aa0cdc1608845056a2ae2692c09b14b601d445a8133038a02cc02b82fb09221c8c6aa8d8d04fe1b7c38f86b10e12028c6c980bd15e2280428982d712aa168c55c472385f6015c06380a30d521ab439587290dd61b6c193827f0bc616f42b88d248d87026c52d8075116a071405380b300ae083c1ee8d55018e0bb46278afb0922310c16382c115721b0c1648a010e462a3a627c2ed016a02cc2f085df0ae2178c13f8c07980e0c9a377c0b305020f3c1da80b519720f0437782ed05e60bec5398a71150a313c19c85de8ddf02d4059805714ea0f5c53980c718ce2a142f085df0ae2178c19386ef0e521b6c13f8ccb1ad936461628a7098cf16ec00443cf8502026c0598c671aee0f3c52d8cb9149d35de0f081ed14ed0f3e05981330502319c6b283cb076a02d41e08d7f079e0bb417982fb1aee35521e7c8b500ae364413f86df0e3e1c246c98af109120f3a6c9c0b5181a118457783eb091a10da6c8c0b5016615c42f08afb1b1b15d457c43cf80ea071402b86b10146031c1e74d7f916a03940e280571afe36166b9827c9aff02d405982ed05e60bec5668d7795722bec16083370bbd35ce36f871f0d8204fa6b2caf719722a02633cc67076935060e280b50166350414186df0e3e1ac4051844b0b9e2c4c5928c0d1a1d350605a80b30ae2172c2f08b24860f01d417c80b300ae0e640c88ac5058a0b0416b822b058e282c13e80bd005e020418386de99670ddc17c8cb299df08c41cc8cb5858e0ae2659c1e101ca071402b813f0d7e1c9436e8d709917299c0f08a4e98cf0ddc3cbc3ab11310ed61408133013602cc309861d14a629bc65c81e115462abc3cb83b514270ec46b24797850229bc0f08aaf0d0a02cc65c8aa30136294c03a81c5016a015c3cb8ab30bbe178c5098a9d058a0b0401482c708c22aa428988ad06722a7c06382ef064922b645683b711e9284e1408a6f03c22abc059813319722a8c04d8a530c2618741cc8a13076a23d2509c0b3050229bc65c8aa305ea02d43cb8ab30bbe178c0f08aaf0d0a083c5098a9f18a70f745504a138136294c03a81c5014e015c0638325058e0b2c16489f90e462a1a3cbc28114de078455780b31972171e3348aa2876b144c6298aa885030a041da85c70f2e31c45504797876a02d4059865b0cba32f400445c7829e031402b85c70da21ca434c86bd00d2053c0e28057000604da2e3c79703da053c06281c500ae082c10281a714261ae435f872b0e4a1a5437586af0dba01a40168001000a00bc2e38ad70a622b4a2e3c1c5016a029c05982ed06420c9c051827f058e178c2e3808b0bbe283a509c1c5018a053c10281a70416322c32d83c103e21e5c1f481ed0136015c6338a5114ce14bc532813701ba037c509805106ce05dc0944c8b8f2e053c062809b0166015c35186950d321cac39486b90dde319c52b82ed06420b1c16482c114a9319e0e28c6581ca04da471c2c718651e5e0f6814f018a026c0e2805718e2296457480e50f2e2a346a086a28f2f) (ReplayFast.packedGroup 6 0x1bac6b38d3385920c82602c0010486002c0b789270136326c0e280b500ae30146998a6b150a353c0ee81e1149a2c940728c3101461aac356872d0e521b14382819d0a262c5c60684611ad22c32699c05701360004493800b048605bc6028c9b038a21ac69985a306f6028c35687290e0a321e1bd80b500ae19a42e58c8703c229f460684611af629ea643c0b500ae2c4c60684611af62c221bdc8af0922321a1bac37b06ea1832699ca711a4b078467ac6691589321e24781e10e4531766068b12980b090c64d81c512cf35dc53b8a5b15f62ae457b81dd1aae28f405180e50d561cb4362870d12ce168c289845507e606741fa86638cc60e6c3064967838a355c05186ad0e521c1464342bb8002090c55c809b193602d402b8033045e005415d83eb0b4631ba493c001016a02cc1da85df0016259c60283cd124d30161da8001016a02cc2ef800b0cb607c41f38967180a090c0b7809b1936071402b8c5d013600041218c9b038a015c2e48c42980b02d405985df124e0c6c43680b50166177c00082430b7e2b241648d6692cf196c0f88001016a02cc1da85df00160f9c121809b19ea34944ab88fd12ce0ad45648a55157219a40ca8191076e2b140f58a37029e3012692c243079a34dc55c4cf58002090c05a80b3076a177c005816f0cb607c41f3809b038a015c67a8c9b064a23f44b385cf1a9e2bea67ac3cd15f633d4242848b091e34ca67ac09b0002090c64d81c500ae310266accf5161a121c58b4cb995ee07ac51e4cb385922ae2627c00500d91a161e68399106d0ed632d82818cba17fa0b7cd9505de2ae2000c16f03ba000453780c50136294c03a8c4f038a015c1408aaf0d0a028c354872b0e2a02d405983b50bbe178c3a68aaa8003313c05a80b3076a17842b8816f03ba0a0404d80570002299c5408075018a32cc65bc0b50166178430d86130b262c6c606847f162532ce0e280a30d5a1ca436d80b30b9a332c6b74001989e02d405983b50bc215c40b781dd0136071402b8001149e03146968c57058a00a411584610b9a01e45304c57993629543adc2310b99000662780b501660ed42f0857102de07740e2805700ea0004645875b18ae1732645c0b3045608c46c8400180ea000462780b501660ed42f08571038a015c30d8613018a164c2168c0d191608ac0078231058a31e4244851301461aac356872d0e521b1436d819d076e0a0a645c5cd090631462448b0e987f028c1e68c3f064d22d61cc891c8003313c05a80b3076a17842b8816f03ba07a41408001038a015c35a8a77116a2bdc03a80c51aae1732627c0b501660ed42ef816f03d2313c17c82ed05e62ae43678acc989f02d405983b50bbe05bc0f48aa305ea0bbc54e8a9f0d9f0cdc16043b582de07a41da85c78b8e0bec17e8aa28b8f2acc17c8afa876b0ed40b781dd03d20a0404d81c50166015c2e38ab314d62a1457d8b25186201d405186a90e561a543678ac9058a08f437aca9b006601b2367c09b14d601d40e280571862028c355872d0dc61b14053839904620ae41638c35032e066c0088513162e30345868c6d163d171e1da816f03d20a0404d85c7155e2bdc53386cf158a0e6437a848b091e1c8e65b8b128deb1b3c56282310136299c03a81c5016a015c05186ab0d5a1cb439486e30e0a0afc2d18b13181a118458483eb19a51b3e04d8a6700ea071405a80b3015a015c162802904561184589848b0b9a15c42bf843d1611171e1da816f03d21b3c37a87230b8e313c0f486691169313e24881c500ae01d405186a90e561bac0f485cd0cd202cc55c8acd05820b1c2e283228e4705bc0f4809b0cd2296a37ac65b02de07a40ee86cf07ce124404d81c500ee1bd45298a5b149e295c11883cd0e451b3e24883b50136071405a80570d9e042c5298c4f1936295468b80a30b46303423086ad19ba297c1f587290e0a10c2627c09b038a02d405980ad00ae0b1416b8029045627cc03985cd0ae215fc21e8a5e8d9f05bc0ee81e90d9e19a453b46cf89220ed40e2805700ea028c37a86a90e561a740b781e90cd201d40598ab905820b5c16386cf14011bd61da86f48fdf15fc66546f5816a05bc0f481dd0922071402b807501461aac396870d0dea11841f58c0d0d5a1ca438287ef14de334c53d47ef82de02d40f48491038a015c03a80a30d561cb438686f508ba118c354872b0e2a19a43f74c078afe2aaa3f7caf30a62129237ac075092219a457885130b46248422a86ef87360f3e33183ce8d870de41b9c3730c190c1e1838a768b83168c49043b582de07746c5430794fa0e642d18513124105be1408001013607140598057145e28d45248075076a35640b78a370b82293417d83070b9a031c05e8d5f14711706000809b145e0a0452480b5016605bc51b8a35058235641da8075038a015c2f085df0ae217042e682ed066e28e22e6cc5104fd05be00082811492356451a83b5013628bc03a81c5016a02cc02b82f302de29342f0857104fe1b7c38f86b1014617060648a4482df000451a82f3050229246ac809b145e01d40e280b300ae05bc52185130b4624843318669073628f465c8a31018a028c355872d0e1a11541e7c3f307ea18320b7c3b5013628bc03a81c5016a015c606845d08c229042318027003a0fac1fc857f147e00d421887010e061c14395872d0e52)))) (q (q (q (ReplayFast.packedGroup 6 0x13ba6b6c2bb03da0aec0f48d409ad30aec0f48239000231c4632809b0486326c0e2805701461ab439486bd14ea35961838a3a8577069c0978c65077a08e404d80010486326c0e2805715722bec53b82f7035206ac0518a2114021aac16d8c330e5a2a3c16386830dc60aea647c2c7191d358e05a80a70cba022c048801d009e118423b4d5f83ba33d60f08d40991f026c000824319360ae415e822f1536168c6bc412f800210b41de809b0486326c63281c500ae353405188e3025e07740f08d369447028c4f7c6a90e561a5403648e3877a026c05a8d5d08c234cc1fc8a5c825f026c0008243193631940e28057077a353405186ad0e521af4354872b0d9a04bc4718ac914e210cc67a48e3825e026c0008243193631940e28057077a353405186ab0e5a1b8c362839911c6065a0b1c46308b904be04d80010486326c63281c500ae0ef46a680a30d561cb437186c5014e069c0978163192a27bc1cc8d5f033a003c07082b914460b1c53cc04f011527be53881a91435058e097809b0002090c64d8c65038a015c1de8d4d01461aac39686e30d8a058c1cc819d11c7003c15c82c7191d058e0d3809b0002090c64d8c65038a015c1de8d4d01461aa439587150d2a08e40538ac114e206ac4fd82db009602345448463006612940fc806a825f069c04d80010486326c63281c500ae0ef46a680a30d561cb43718239062a06446b18163025e001401989ef151227dc47182b8825f0004121809b19360ef46a68c65038a015c05186ab0e5a1b8c0c882390d5a1ca46b18163031e069c35e812f03d629e46b28a31142a359e0a581369acb06a41838a1094f3026c00082431936071465a830713ea29c453c8a6c996b28dc4f88a3314f330cc501c22f19690c1e02b814f026d058e0d58a7114da08bc16682b8825f08e41de8c65013600041218c9b038a015c6a680a30322358c0c781a70d561cb43718683074a02d4056860f0cba18740f78307035206ac6b280eb1406058c53c812f099e1054230802b08f208ac6198015058e0fc415c8abe825f03ac307861f025604bc0b083689acb28b43348a2a82c708e4000860f0c3e03ac0b18a0302520a4c1b44a79816a029c22e808d140e144c5054a038002090c1de8d4d18ca026c64d81c500a6012c6af8a02860f000412183bd1a9a0e94632809b1936071405a8a8514e22a046af830714f20fe42304d63851a0002647c09b0002090c64d8c65038a015c1de8d4d01461aac39686c50d521cac34a8239014e0a340368003005e00cc0cb8a6d191e27da6afc0571a8935760008243013635660858d1714d511562d184548867026c000824314aa071402b84329a4300041218a71013629540e2805713f606ac3348ac5086707ac51b814f1a4210cc1d382049a9b0bd46c04d459a66028a6a0c42d1a6f184c30e84ee9a671aa4395869500ae339e01a806c98cb0ef435bc48f09022c7a2aec14f08650ef611c80010486026c0e280b500ae183c30d865d077a1234243848116362b045318b1d161e07840f681eb08ba118453f8af3148a0fe41cc814f0ace2bfc23d84331212069c2ae82db15290ef635b80b5016617842b8809b0002090c02b8c65086a326c0e287050e0e1ca439286ad0d7e028c17a8a7114aa077451b80e5077a04fa632c057016a071400082430136326c05985e10ae21adc6738d190e0a1c1c39487250d5a1afc05182f514aa2b140f58a37029e319268cc0570869339e02b80b5038a0004121809b193602cc2f085710d6e321c2ef85e30e9a2b0417a8c04990f1c5c38c87290df21c14359843101460fac1f882f51807118455f48618a62351235bc23901361adc4308a5a8d6f08e405a80b30bbe178c2f08571013600041218c9b038a015c35b8c03190e29dc57981dd147a039421a87010e061c1c395872d0e4a1c5436286bf094e12ac09b84630a56051c22e8adf15e20f742898d190449321e11c8c7103be29d2601cd7715ee077c54046b7816a02cc2f08571038a015c35b851f03da32e40a780e5190e300c2184c87800e357235bc2390d6e2bdc600cc7115d11ade05a80b30bbe178c2f08571038a015c64381e91802039435b4c87816a2bcc29884ab0e2e1ca4382843118df0fac1f88c6e980307c411c809b03de249e6388a3a8d6f015c0a786b68473000404d81c5016a02cc02b892714ae08e456681df03d207b40058a7314722b5c2f08d87029e03942b88acf091a1ade09b8c01086908e649380b50166196c32e8239198632f456d42398002090c4938ab505ea026c52b83991936071405a80b300ae028c355872d0dc61adc5678c0d15a2361c56d85a3124208de15f86650a2a08e411b860c98630bd41cc80110026067422682be8d6f026c00082431936249c55a82f5038a015c05186ad0e521c1405a8ad90d6e10c41f583f11a991ade05a80b30ae215cc35b4927816a02cc32d865d197a249a602c05719cd259e3498434924f249c04d80010486326c0e28057001605bc4b38c050002090c005816f124e026c64d81c500ae196c618837b014634cc3568a4f14e20f9c394839911f61c142d18c8686f7122c1bd4d3383c2249c000800b048605bc6028c310136326c0e2805701461aa439586eb0cd22b14574828f1a662a5a618c09b0002090c64d81c500ae2a1456481e1164a30c405186a90e56) (ReplayFast.packedGroup 6 0x26c1218c9b038a015c0518c7d18e207a4158809b0002090c64d81c500ae028c355872d0e1a02846908d33181a34d400880e508aa290a69aca75013600041218c9b038a015c05186ad0e521af46b24d33825e2b82690c00104862ada63ec6ab0e5a1c3437186c51936071463e819b03320044493839915de2bec606845515e131f60e280a7034e249c67a8c7d15de29dc60681a903562bc45108a010b46012c2298463011931f61cc8a03124230343348c7c99eb2a1457d8c3507320b1c0ce800f0571249e55c8433958a19a456443bd800204bc632809b0486326c0e280b50166015c1de89270e3207a437c8a3f060f1acc05140a1825e08e404d80010486326c0e280b50166015c05081df03c20aec51f818d18ca028c355872d0dc60c1c2198c0d11c6327465cc669162532761cc82378b4608da619ca490a26290a471cb250a2630ba219c29315c10c1e04d80010486326c05980b5025e02840ef8a3f038a015c0f08c6501461aa439587150bbe361c2f18b09160e144c2538163160902860978001038a02d405988e303da07ac0508a3f086630cc1178c0d1b0e348c1cc855d07520c1a2aeca4d0916290a1d4c0570ab908be0f581ed025e026c00082431936071402b8a7b148208bc072814f075130ce1218abd1b0e320251fca3f05ea0bdc5778d8715f528fe1218ab9157a361c6a644338142238c0f581ed025e026c00082431936071405a80b300ae028c355872d0d8a1b8c1178c0d1b0e0dec2198197001e039415f8c9d149910ce47180a106f61ab439486bd03da147c0e28195073232e453b437b8d5a1ca435e86a90e561b340f6800104862ae42198a70845f290455e8aef01ca34d2050c8e303d6064451f80a118aa08bc183c37b150908be0008243025e3204050818f0322069c11c809b193607140d481ab197e12142458ccf1486289c50382db18662a4c163822f05721b9439486bd060d32fe6178cb588fe2c7a647c7290d0d320663c848b159131560978239013600041218c9b016a02cc02b8d8714f6290455e814f140631543724a3f91c607ac0f68001048628fc6408c8d9a9a35ea640c8e303da07ac51f8191034e04bc11c809b0002090c64d81c5014e015c05186ab0d5a1cb439486c50dc61c3435e8c6b140630346408a851aee29f461885a308a20af4231807f058e02444fa4c81831e06440d381eb0472026c0008243193607140d481ab060e28444f882db1969280e0d38a7b035206ac5128a0505b630cc5018a9098d7026c00082431936071402b80a30d5a1ca435e86a90e561b3411c8ab914e228dc5648d2105b6358251fc1a7025e08e404d80010486326c0e280b50166361c53d8a41157a2bbc0d582f5140a0b6c6468a9091c704bc04d80010486326c0e28057031a319447181ef124e0ac417b80a30d521cac3668a3f18d629246408a8098d70004121812f031a026c47181ef124e0ac417b8c65193607142898c8f181a29f46358a42991f04bc04d80010486326c0e28a7b148231ae0a78c6a947f026c0008243193604bc63281c500ae063447181ef124e0ac417b80a30d561cb437181a70322323c51f8b08991f06440d3809b0002090c64d8239025e31940e28057031a238c0f7892705620bdc05186ad0e521af438286ab0e5a1b8c2898cbf181a29f40d481ab144e281c16d8c8f186532fe0c781c514f60c1c52049278472000404d81ef18e204bc05a80b31b0e2b82471c001025e3194121818d0136326c0e2805703d20aec1cc82f50146249c35486ab0e561cb438a86c50dc60ef40cb800f057e238c5848b25181a31f2471c12f11c5319605a80b318ca35ac5848d8918b931966c38b0909062c1a493c1a70002090c097818d03d20aec17a83990136326c0e2805701461aa4355872b0e5a1c5437183bd124e2c245928a3f950230340d481ab162628ac50585a318660b1c15e49278576238e2898669185d0ef60978001016a02cc2ef8d870bc62c2453d874d160d0aee5778af7181a144c578418d98f2144c562412f813600041218c9b038a015c1de8c65025e29ac52a88e305ee028a097c12f077a00041218927031a0aec4908a3f03da2ae457d8d6f0b462bc251fccbf1a810aee493818d197e04bc0e28057057628fc0f68d770aba28f251fc927197e31941de809b0002090c64d81c500ae07bc1588a3f01460bdc6bc80e5146d28fe15d8927147d0aee4938cbf18ca0ef40c782bb03da35e46b44927997e33d20c6c18d197e04bc63283bd013600041218c9b038a015c6998927014635fc6a04927997e04bc11c809b0002090c64d81c50d561cb4362819901ca249c51e4d33831a32fc0978c65077a026c00082431936071402b81951a66028c6bc8d7f83da35ee55c82f715f535e600082430136071405a805703de0ac417b8a71146e2b142898307157e1afc230872507d61c1c2174d33825e071435687290d7a28fc28f81ed1aee32e61838cb8947f1aa439586cd197e08e404d81c503de31c453a8a3f1903053c6408204947f32fc05a8a490a26290c2308d3307f228fa65fc12f18ca0ef404d80010486326c0e28057026607a465c8ab915f60bdc05186ab0e5a1c346b78cbf15e135be04d80010486326c63281c500ae04bc1de8afb15720bdc05180b51adb118469983f915d9063621686130c3a06346b681dd03c2)) (q (ReplayFast.packedGroup 6 0x283a1bcc575162908d605186ad0e521b6c2e68283046a0de43064b0187ba2b8a361c57316290af604885130d860af46948af0944715f42bc860c8d87144c0488b17000219a41bd42bd8a2606563348b16812302440ca8c0d092e11742308b0908c60fac1fc8b01006a2c6c03a80570192120415e82e906222bdc0e88a22857b120406485df0bc2178c2b884a717ce31920cac091162614540ca807500ae2c6c064847f057a0ba4187831106162abc57b8ac50462074405186ab0d5a1cb439486e30db60afc62485a50d850af60488b1b00020af462a8ac5190207446014c8181222c4c0008c811805338e23f8057197532062f0857108fe032403a805705ea028c35586ad0e5a1ca436286e30e0a1b6c6188c651612361c6658aae98cb015c2184c558bbe000432d865d05820b1401080b9067617fa15ec09116262c6c15e8c2d15ed313e1eb8ae8985b00041e442bd8122126c58483f1015611fc064819500ea015c0e883b5158a0bd405186a90d561ab4395872d0e521c543718705086215c42ee85e3094e118c223846508ce0af45808a0b0a230b1c68143b580ae090c1628aaf047a0be404d8a9683d3031c05e89fc825f031c246857718090246048831105d202dc289812f05762bc4579846107d60e6a097c091061e0c1417480b70a22144c0e9819500ea015c09781e9181a1174230846307d60fe41da85710bb6178c6168ad3160e2bfc063848d1a8930b60e9807500ae032424180a3124f1aa4395875b8e2a129a1dac1d300ea0ed45698b07018e123460243b583a601d402b80c909060e6c3ad8aa683d3015c5878aa90192120c11880a30b9a1aac356872d0e521b8c36d82bf04fa1524361412f81220c2c057851303a604ba048c0010cba249c0f489270bbe0244289800115e20f141da8c2d0661249e04885130c26187424d8497124e13ba048c0010cba024424b81e988ba11840118c64812307a417a8c810a26074c0ca807500ae30cc58780e50192120c05186a90d561ab4395872d0e521a5438a86c50dc61c1436d8197012217842b88cbf160a361c554837704620a12048cb0f019202ac6278091057107a628981d300ea07a462a849700461182670ca0705c61a161658684990301840ca80010cba315417a8c81092e11742308c6581720fe4632847a9903144c0e9807500ae2c3c064848301461ab439487050db632042f08571197e2c146c38ccb155132fe2418d18990301d42898b0f0192074c02b848301461ab439487050d561cb437186c50d521cac38a86950156126c5828c4f057202440cb8c6d802210ba627c057189d02460d3865d058e31b40458091009e11da636cb0f0906281c03f85210949315628981d300ea07a44f7812f825e31e20f4cb0f090602820cac193032a07a4636831118aa2bda636c00118aa300e1e48af686f70f2457841e983d201d4601849708c20fac63682e906222bcc1bd82ba98db1974601849708ba11841fc847b0046000405c8c6581aa2582601c1e90a26000468f8af083d3144c1cc81e90042008c05780b1058a300a62ac07507322b14121830b13de0b145578b13045608f417c8a9700662c6c02b80c908fe173405185710d561784396849b0d06338c584492795e20c4467041e98a26064c03a839903d20634121830b058a08ac49389ef86160b14014849708c1249e02b8b05161e2aa424d80c909060be41e7c5e1077b15c42e641e98732064c097c12f091a144c03a80010cba028424b845d08c200a41f583f908f607a4069839b01720c2c56040a180ae2afc587824306160324050412f891a144c03a80010cba04bc24b845d08c200a41f583f908f607a41cd8ac107530c2c162439b80ea0dee0648c6c83d30ba417780b9058a035455a412f80ae29f455f80c504860c2c050c2c5155208f417c8a930137028c01989ee8003026c05080c914c600041bd8904800304bc0ef80a1019200041cc8af2800302cc05a8001014203240f48c9f04862b2409781df1a4a2ae21bdc1e9014203246678b0f025e144c05080c903c22c6a0f4cd5f025f362c050c001013602d4059812f0142297c6068d871ab90286097809b0002090c64d81c5016a02cc02b80a103d207740ef81e1147e319405186ab0e5a1b14371870d06f6361c1bd8c0d124e08e463580e5033a0e641cd8af715e20f3c22a4239949a08e457d437b94822af4577823981ca08be1cc819c83d30284097809b0002090c64d81c5016a02cc02b81e903da07ac51f83bd047208bc606837b18aa1b1439686ab01461574691839912420ea42e78a8498ab06640cd80e5073228f21bdc0b3016a000409781ed147e026c1218c9b038a015c640837b014508e61de81e903da028409781a718aa08e46908c0d1a460e6449085cf197d34865868cd5140712146674239834e31541de80b3016a000409781e903da28fc0f580a10472026c1218c9b038a029c02b80a30d521aac395872d0d2a1b14371870d19ea280c6068c6b01ca06741cc8a7715e2053c22a800700d531ae51e8a4318621152501caef0732280a62ac3bd016602d4000812f03d207b451f81eb0486320463543bd816602d4000812f03d207b451f81eb0486361c55e822f15de0e6462a41e98002090c0f483bd016602d40978a3f05620bdc11c8c7d98e22ada0f4c3bd000208e40978c650142) (ReplayFast.packedGroup 6 0x1d40e8805701461ab439486db0e0a10b46d28aa9194a09fc00984369b4b01d402b8da381461ab44fbc72907371c146af418f80ea015c051809100020bfc16a82d705820b1416380210456063c3f7839b16091fbe32d84990fde14a21cdc6ab0e5a1a0c354872b0d3a01d402b8a91140a00cc1cd418f80ea015c05186ab0e5a1a0c354872b0d3a27dc0198da1155227e41f8818e9b43015c69249f78d561cb434186a90e561a7403a8057152627dc1f8802f031f063c0404d7f85fa01d40e8805701461ab43948705157e2a746cf8abd09be35fa6cfc057192d36760488cd1162e32d4564824315660e942e381d100ea015c05186ad0e521c146cd8b0d09be110c5264d9b87e2361602b842e9af31ab439486db0d521cac34a8ac904862acc1d285c70002015c55282ff045a1a8c162827d028e00840128377028a2932668c1d100ea000424e85290a563344121830f1b0e177c55e8d910bc635e4380872b0e2a12ac5604cd1800212740e88cd11b1236146c884df09b235ec54e8ac3146e36660a98d9386ee30da6c8cd8b160a11fc5834d8b890e12045874d8985de0be454f4d858002334424e81d100ea015c05186ad0e521c1436d8d791b022af466b830b1959360624e81d100ea137c6bd8a9d1aff110c51b4d7b8cb619741858cbc99af015c5538abd0616335a6bcc0570142357e1f8842e99a31274644c5290c36184c32d83050bc2164c03287ef89b215042bec0db0171110e07282bd86ee1a02048c091057a110c6068b090afa32246028af70fde071c66847ef964a1fbc17b848f00ea015c69ac2311a4b15fc2e64c05991201d40e883991809348632d865d0bd217ec64ec5cb126d30166068b251612123c17b805701461aa439586ad0e521c14355872d0dc61c5458d8c0518ca15cc5914c0585ee0fac009845f057e118c2df84a68afb024415e8b2508863034584848f00ea2b141218aaf05f615fc64e857d15ee07446024c9d857a2b140638d2105fe2b5a602cc0d180a2c22221c2bd088632260648b1a989f15cc4984c018b2e1bd62bf893085af0bfc16b4443857a2c4c22186f515ed1fbe5578c0100151bd604882bd001200041818c4f078915f60008c888887024415e8b25091601d402b81d105fa028c355872d0dc6110c1218c9d1589110e04882bd164a122c03a81d100ae0bf405186ab0e5a1b8c5578443158a168c1cc8231057d110e15e8aaf01222c94245807503a2015c17e80a30a2a110c56b837386e6179c59145798b421832254c7290e0a325a1b9c2fd01461ab439486db18820b1c161822b0b9a09f42be857906e5110e355872d0d061aa4395869d057a01d402b82ff05ae0b041628a0b058e08ac017839b99020204221818f831e005215ec091057a0e6c3f786f5095203140648af31ad2002a254c39b01220af43f786f515f60bdc6b581d300ea015c05186a90d5a1cac39487150e0a349400582bb09522bca692c0911ad601d40e9839b057a1fbc37a8afb05ee015c05186ad0e521c14354872b0e2a0c046af4d1980ae34642de8d249a672bcc6388ae49a4b129c231842f07d6117a37ac1d300ea1bd41808d350cd2349237acd790de9349e2b98b1c8deb0bd437a4cd38bd62c9a37ac6691ad6015c05186a90e561a540318c0d161a30142b8828b04761bd23f7c2bd01221fbc6998cd3018e0324579830315a5334e04882bd0fde34cc05b846107d60ba46b581d300ea015c05186ad0e521c14693809115f6015c15d8cd3154534ce05b846107d60ba46068d6b03a601d402b8d33014635e60648d778cd22c7a699c6690d5a1ca43828d6b00ae10bc58647ef9a661fbc6b7c0c5018e03245798ad31ad31d0453f47ef8736024469982bd181a35a46b78d6b00ea074c57d82f700ae028c35687290db61fbc0048aa29adf00245774d69812235ac03a81d3073634cc57d82f700ae028c35687290e0a1aa43958715057a357e6af8c0d000212a46b2caef078a35861eb8ae09053000455188290789357e00083c915e534ce04882bd0736074c03a86691a6535761fc8d4581aa11ea699cd2501922c7a692c2f51ad6015c05186a90d5a1cac39487150e0a30345868d6b163e12a602b84a897d315dc59344a98a4210bc25283eb08c6117a1cdc00117d20e6c1218c7f15710e6e0488be915f635ac0e98075073612a4174830905fe0aec5518acd0afe31560638c0489530e6c0488be915f60af40008d210952171c17882fb078a2a7c414c3d7154112a6162802908be118c16082c70c26303430d85971ad6074c03a80570cb6197405186a90e561a7438a8c8118aa0b5c04485fb0a42349441484a9155615fc5834d258b7e171467f8191104d2bee1588afa87372fa455c8c2d01222b2454e82fb031a0af405b846107d60e6a5f4cbe9016e0ba469282ff1a6634d606380c915a534ce04882bd08c20fe46b581d300ea015c05186a90e561a543348ce780ae339c5814d25857a2fa405b846107d60ba40c6839b87362b025f4c0911a422fa4121818d048635ac03a81d300ae353405186ad0e521c145648d190ae62b1a690c0c7017a03245608ad305ae28225f4c091074a171c15e8d6b03a601d402b80a30d521cac34e866917d13206017808498ab27e45028c038afe30125f4c07500022b2416082c5058e00a411e845f1536118c5f48033010a))) (q (q (ReplayFast.packedGroup 6 0x308e61180410122127457d80970932196c32e85a318fa24c42e285f5126d31f630d86130b19308e0488495016e0104000837b08fa01d40208091093a2bec04b82f700ae064c6d140978122127402080971846090c0058ab89847024424e865b0cba025c2fd804115f6125424c847d016e062c30d86130b2e063c16082c71622064c4998c018afe348454f493399fe24ca588c91500ea015c6d28ad1122f17a4620491585e20bec54f418f80ae019c55a8a9d0afe33a204bc041012e090c63e8ab8812f0104048849d15f6125424c847d016e01d400080570c36184c2cb8097122a1f240c782d715722a743a082fb1b3e320c349418f808228040c78741038e27d23e4c65d00f6119c23c87c8922b2afc6528af1058233fc1e2833912651f2648b85cb1229025e020847d016e01d4000819303221f2404b818f05ae2ae41e283d7156d063e0208091093a2bec24a847d13f6063c4fc47c98082024424e8afb092a11f455f8aa9031f0bec0c74097805e0fc423380830d421ca43828d848083024400080410176031c05e80c915a61b0c1cc80970dfa1b8466787c895ff0ddc501c5a311451f2637e851f160e2c3c6858aab00ca0ddc5f788a30b462c7a37ec499160d025e02080bd0192031c56986c3073202ec000861b0c2610b404b86e108622c7c2cb8aab0afe242a370c063060202e204bc091092a025a11acb0f163e168c11a46c394120b5c560469995920b5c50744318c36184c61140978082032405e80c7012e024402b86b7161e2b4c50483f105ae2b0411b872d0e06349c21842378dc608da11ac42d0c36184c6008aaa80830244000823505ea0e64361843f092a1f2457f80410eca333c256c65b0cba12146d38c2e8083024424a846107f2303457e80010a5214ac1f5845d08c610fc28f8075154e280c2dd8ccf046200d402b806d0d2a1a5c34c872b0e5a1ca436b86e10dfa1c5c13f82bf082612b42a485990081280e21f8a0295ff1f2404880010d86125411a865b0cba123c2408b1f0cfe0c3c3b28cbc8cff125423083f907d6009c01180750002015c5558aff046200d403686950e5619fc00a80e101ca28a4522814502c22b923e4c09100021b0c24a85290a5611841f5845d08c608d417a81d100ea015c05186a90d5a1cac39487150e0a36142528cce8ecb11841fc802308ba19741808d4501711b0e11a81d101221b0c23e8d8b0eca2c1426f84d914862c440a987c916322c5c2428b0e96330c3c6c347c994860bd46c98aa88ecb024411a86c31b1611f41cc848b08fe112c3b28b1f061e327a3b2c765000211f429487c917de36ac559837711451f261d2851f0cb62c1c26c886b11f60f9c10e87c91a16054c58c4db3879a23ea5f7c61b0c260c142f087ef0b251b0e11a82f503a2024403a805701461aac356872d0e521b8c35e86c317de08dc58284df1486039426c813702a62c425f7c6c3046a0bd403a81d100ae028c35687290d7a1aa4395871501221b545908db104ae2fbc2218b0509be290a6d8c0010a5214ac1878daf1a252c8602b8b0d1b561364072813702a62c826d7c301193e177c2f184aa97df024400086d50a5214ac11a82f500ea074402b80a30d5a1ca435e86ab0e5a1b8c354872b0e2a0e6428f825704620afc22384431b5636b42ed85e317de342e6858a449b5b015c1de4dab961a137c526444383a201d422143cf80ae0f3a36ac499093a2c32361c23505ea01d40e8805701461aac39686e30daa08dc03a81d100ae028c35687290e0a1aa439586951b521b0c6324da980ae33e6003806c846f0e6417a8075046d2c56332860c8dab024432d865d19f22c5436a8b17093a369e1878cbc962b08d417a807503a2015c05186ad0e521b6c36a8aa9199615dc58a4cf9846a0bd403a81d100ae028c354872b0e2a02440008cf906021b5458b849d0bbe14a42f18b0f1b3b14ac2554cf9885a024430d86130daa2c5c24e8c23860a33e236ac23505ea01d40e8805701461ab439487050d561cb437186c51862361235bc49d163d08d60e8809100ea08d421f86d5184627bc35b8a03940630ba611c43f18f22b562408ac08dab125423083f907d6008c0148c0d074a015c56a824313de0b142e382ff01461aa4356872b0e521a543828ce71b0a1b545534ad580021254294852b08c20fac22e8463087e31e46c287010e561c542528ac0846b367411a848509162c3a11acd9d05fa0744048807500ae028c35687290e0a1af411a8243157e366c561cabd09be28dc07284d9026e054c56142359b3a0bf403a81d100ae028c35687290d7a02446bf818f1b4e095c11a8b0509be110c52142358122074417e807500ae028c35687290d7a095c28a823484af015c55384df146a039426c813702a62ab211ac2fd00ae028c35687290d7a1aa439586eb074a095c05786d509be13645488ad505860b1c190832310d616f42e6823304692b5635687290db6015c014822b04fe15c46114a9180ae355456a8a3902a604f236ac6ad0e521b6c354872b0dd61a5417e800100ae2b3c36a82c705860094115823d04fa2a441bb86a31482288e0a381448dab0bf419185e9160d095e000865b0cba0b0416282c7004208ac11e82e704ae126429480b909b2034c2a042578d5a1ca436d86a90e561b5417e8057152200cc12b827f04fa0d1c5114da785fa) (ReplayFast.packedGroup 6 0x31fe17f857c985b01d40e88057185a028a1dec3eb00260ef421e4c2d981a1aac396870d0d8a1aa4395869503a2010403a8057190230b41cc819b033a069c001806b028e31fc22a8cb898ff000445a8c7f15d530b660686ab0e5a1c340208075185a35e263fc0db18fd0fd6020800108620c142ef85e100ca15c419d83f5153a198e1cc890487eb074403a82f907e7015c05186a90e561a5403680050b990cee160833b01710ed6050804100ea015c05b847d076a2bdc57781d3181a126c57885c715f6028c35486ab0e561cb434e86c50e1a30c4003801107e60fd40ce8ce90cc62ae2674c2d7058228041638467010930c622a844f1572119c16b8a00985b19a45898ac5089e0b5c2338a0a876b028402b8041185a11f403a81d10b8e028c1da8c6696071aac39686e30d8a074403a8c2f1af230c45814c838cd22aca1dacc0d0d561cb43868c81160619a40e8847d016e010403a83b496071aac396870d0d8a074423e80ab008201d46178d79089e0e64231846508ce066c5818a0f034e0236027808c876b0ed4589845515893206354872b0d2a36a263fc3dd0441319e5848669161930b60e8847d016e01d424b849b160a2a9c17c80a30d521aac395872d0d3a1b14371870d15fa113c0038c31157a0b5c1608a05058e021257ec2f9015601d4231846508ce2bf450282d7009e2af4677808e814301d402b842d0902028421885c718ce2bdc0e98c2c98cf10b405084310b8e120403a805703a230b605186ad0e521c143594967953a0b5c4fc48b58cb614fc0208b25150a35e429888b48d6710b4217843507d60fc42308ca5162d0286240807500ae028457b8aa303a61acc57d85c70afe259a359c481008201d402b849715e20fc43598ce30e1715dc57c46b38e061c1439687290e1a1ab422780a308ce0bcc353ca0105ae2ae2050c481085a01d402b81d10142171c24f80a30d5a1ca438286ab0e5a1b14354872b0e2a1a540e880ab0902010403a800100ae10bc21a83eb000e004422f806b033a066423181470732069c2528d790a5607e42bf822314dd028624b81d1016e120403a805705f6028c17a82f901422a741f882d7058210bc4fc82c70e16119c3538c8085f7015c35586ad0e5a1ca43628705085e02460e8804100ea00441f8819d07320282020c0411ade000417d8c7f01210bee35982fb18ce0bec00082e885f71acc2dd82fb00822bbc6418c0d1a451ace020809115f6025e1888c2c8123010457982fb012e01040488ce915f6121467c800b159a0bc43594cf98002024418083c90082025c17d809119d22bec2428a3f0d6533a6000865b0cba0c3c58c85df15de0f146b085fe81230004020809115f6121464182e90011320e2e386b285d30c0c1e44091812e024432d865d08b2320c1748cbc99070244020809708b20bec6378aef0d66303423f8af098df196c32e8af5862232f2359c2fb0122010403a805700df2bbc26f84d9147a2bd40e7815300dd11660008c8885f7025c02082fb08b21acc600800b15e5300632d865d1b4d1ace22c82fb00821acc0048af297cf10b4687471987d60fc42308b0e8d67116421680970d651c5e05186a90d5a1cac39486950e0a33e421746b38082343c1888af288b30bec0488001012e14a4295804100ea015c2408459048624dc57d800b15722b3417b85e909561c5c38c87290df21c1435984350146064c6904937861e24da22cc48105f6024400080970a5214ac020807500ae308c57d891517ce064c0518c7d08b12f9e309842d0c36165c6008be69847120402b893705d20c441858ab9154608c44868c6f085d243638087090e561c7c38a86df095609fc2f185710bb50bee02082fb1a650dee0e383c914ed0bee17d83010002025c3b2804106f6010402b809701220004294852b05f60c0449b8afb090201d41f8842f0e021c1439587290e2a1ab42528467088e308c05181931219308e12182f713f6035437049378902177c2f085e30af715c449b42fb885a025c020807500ae10c457d848f0af60bec41487050e521ab405181c7180e35a453b4c078e822bca414c48f085a015c41483eb07e21184652843485f70bec5554829891e015c60384368af70104216809708622bec2478091000214a4295807500ae15ec22c88290afe308c55182f70e82028c0e38a6e9053015c04b8091000214a42958041085a10c457d857b08b2123c309861b0b2e01d44148be6984710b4652857f08c22a740148ca097cf123c67f8937886a2f9c2554459891e10b435486ad0e561ca438a8705094a10bc21a846307d61164652457b808210b404b843115f6123c309861b0b2e024400085290a5601d402b83f1085e1c04382872b0e521c5435684ab0af620a60c980a305d20bec414457b8bc6171449940978082024424c849d012e2bbc0048001016e010404884991aca025e0208091093a025c5798009000202dc020809715e60f141eb8ae4812f0104048849d15f6125423e851f00ea015c32d865d012e0bdc61185fb1906002c5788acd0b4617a449b819301461ab439487050af6338a641c091093a196c32e8c230bf6010457d809705ee125424c847d00ea062c02b861b0c26165c64185a318fa028c0c98cd99266171449b4c8380ae2b446528cd898fb1ab439487051b35308e0208091092a308c5788c7115c5)) (q (ReplayFast.packedGroup 6 0xdea2e0cd6b0082000425287ef160d15f6117847d090e0dee3b28b0e845f11f4240848508fe30bc58c8765160900460378301000208bc00881d1180e0dea008c06f060200041e48011045e01bc1808243008201d402b8459193e28fc05186ad0e521af45798d770b81116637e82b707722bcc33484a487732c7c15bc49b160d0046037830100020f24117806f0602090c03a8057056e0ee464680a300222bca1dcc0570bc22b042b88af30e320bd467242b7845e01bc121807500ae0adc1748c8d01462bcc355872d0e1a08bc174806f0486010403a86b30e9a125435b8455161d0ba624e8b1a856f08bc03782430082015c15b8af3045e35da15bc075092e2c3c57983b91581039e1cc80e6845f01bc180806300020ba411781d10afa0dea117c22f00de000418083c8845f0ba4037830100c601d40008057045e28fc05186a90d5a1cac39487150d7a0adc22c85c115ee1fbc57745c18602090c03180410002129459087650aba0e6449085a30fde2c122aec057158512965848ac5164a30341cc85c11625116658c8db116110ade03a805705d201bc180822f147e028c355872d0e1a1aa439587150486010415b845915722bec5778c0d0dde2bc215bc2e900de0c040318001163236bc298857d14f508be174806f0486010403a800100ae0adc2528c8d01461aac396870d00222ae457d84550eca2bc2008c6ad0e521c14355872d0d8a01bc02080750002015c3b2842f0aba0044117474d808201d45928ac5180a115458944a580de090c33184a515ed198e00080570a5214ac49b44a58082198c56242b785d201bc121804100ea015c15b8c8d01461aac396870d08b22ae457d84551ada2bc222cc2e900de0c0403180010afa147c33488b4856f0ba403783010486018c02080750002015c2ef85e308b20adc2be8a76856f147c15b886088b301bc18082e90bc215c42ef85e30486018c000857d008201d402b84590cc629c222ccc870e990ba6037830100020f24174445587e21152174c45905d207440e9849915dd0ba622c806f04860ba4646804100ea015c05186ab0e5a1c342528ab915de2bec606849915e22bdc377c5a318621bbc49044a580de090c1748c8d00ea015c05184590082196c32e8b030cd212941cc89210b7e17d449144a5958a126455e445980de11640e884a488b301bc12182e9191a010403a805701461164355872d0e1a1e3c57b8afb092a2bc41f88c308f1f01bc12182e9191a01d402b80a30d561cb436286a90e561a5422c80410d660e643a0c19d000601b2359c243158a12542aec6ad0e521c141218d9b157d1166174806f08b212961498ade88b301d402b80a30082198c3348d7885d301bc121804100ea015c24e84970936074c1748aef157a2c2458283b987320bd4073c9210146169433386ab0e5a1b14073819c83a707440e98af685d301d402b83b901460ba422c82f515bd1166037824305d22ada15bc65b03e214c429f82b687730ba424b82fb15bd0ba6149806e856f24744d882b707722ae2048c6ad0e521c14355872d0d8a338c632809115e101be00082e900dd0f5e0008303078a0f5c3a08a74876b1e64051406f80de0ed4579432b95f62a8c30d8613085a15fc2cb878f136a247c05c85bf05fe26dc55c832b056a216a1dac06f008200041da847d08b232242528b07181a137c2ae8b1f0d120ddc2e788da894b123c58f445988b235ac592848f09163174633445988fa10c46068c5116350ed60e8806f00ea000402b83b508b232242e380a30d5a1ca438286bd163e20a412b83b500de11640e8807500ae000464485c701461ab43948705163e20a428f84431a151166020861b0c2602dc24c849d092a1adc37e8aab161e165c2bf89b5123e168c1d585bf1afe254c4db83cf86720b021dac1d100ea01bc1da8459000210c418285df00ca0cec5558ac105f208c41e743b580de0ed422ccd7716350fd61cc892101d306742d2866701cf03a4073860c876b0744037807500ae125c24d8b0f15562c1c1f882f901461ab43948705086e02862bb8b1c80df0284037847d0902121423f8459185d01be1da8aa30142010403a800100ae0fd429484590a56171c57d806f0c36184c21683bd0afe165c38089b50e5616fc38a84aa87eb010403a8499093a12545778afb15e215fc1f88ce318621c0c396870c876b028400083b508fa1204242847f191230ba1dac1d10142010403a800100ae196c1da85291912171c05186ab0d5a1cb439486c50dc61c3438286bd077a0fd4590825700ca303426f84d9088631ac2a08c7f1afd0fd60008c8900ea074402b80a30d5a1ca438283bd0d561cb438686a90e561c5434a85290a562c34252846307ea117458243f5808201d46d4846708aa281416b8abc877b015c35943b583a2028403a80570932127424a85c701461ab43948705076a2a9c6cd8aa8876b01d40e8805701461aac396870d0dc61aa43958695093a126424a8041076a2c1457e8da9089d0ed603a81d100ae028c35687290e0a1aac39686c500820ed41cc8c6d03390ed603a81d100ae028c6018d788143010403a805701420ed461683f515ee2a8c57781d300ca30345788c810b8e2bec05186ab0e5a1c341de8c309903000418285df0bc20cec2b88ab905e60fca616c48308fe1c8a1fac3b501420fd42e38c2d18cd) (q (ReplayFast.packedGroup 6 0x1041de445585860b1c62044538cd22aba1dec6130c3610b42cb865b0cba2aac2fd8b1f0afe0ef44db42af80ae028c35687290db61aa439586eb189236b41d88d3a831f001c21a807500ae00440c78d9501461aa439586eb055e0adc005804115562bcc1188dad08aa176a21ac1d115e50abe0c780111b2a001c03a805715562bcc11881d1014217320c7c00b000e2aac5608af305f20c2c16081d1058e15ea005c01115a6001e008865b0cba001c23e8481090a11fc61784ad18de17fc242848108fe30bc616847d0082177c1858c790016303426f8af11552290c04dc39900df0ddc44e400b88fe12042428c2f08fa176c30d86130b25001e008806f0012004432d865d00de17ec005804100ea015c04d80070486323421a81d101461ab439486bd031e17a43348923094a0e642ae418f80de001c1218c8d00ea015c020800b0022196c32e85fb013610d40e880a30d561cb436286a90e561a540c584aa800f026c008865b0cba01bc2fd800b0082114c00381d1039e063c0e9400780de171c04d80110cb619742fd800b008201d402b800715f62a8c21a85e9012215c462085cd058e0aba003c06f0b8e01d402b80a30d521cac375809b0022196c32e85fb0082001c2f4892303330eac193400780de171c03a805701461aa439586950016026c617806d00ea015c05186ab0e5a1c343628041005a001c001802f089e06642bd8a0f08c6069c1638092886b2bec5778ab90bd2303421a457b80ea015c0208a13188512ae6a786ee88a7186c3098b0d0b2e024204dc0110cb6197403785fb0016010403a8057159a2b3c56d857d03a20bf412180a3153e1ab439486bd0136039e3348ad68137137c26c8a9080df000468f800b0022010403a805700de026c1218c0102de127424b849b03a62c145848aef01ce2af204dc00b013607440e781d315de063e26f8a3c8137002c037809b0022010403a8057031e2bbc5518c0d1af60bb45788ab9014608c43558dad0e5a17842ed86c50e1a02a42f18c41058e0b2c1648a01151e0134047808b08c6069c22982b50335063e008865b0cba17fc03a8057001601bc17780a30d561cb436286a90e561a5438b800b00de026c2ef830b031d026e020807500ae02dc24e849b03a62a9c57782f901461aa4356872b0e521bac36d809b0ae2177422ac5e314260c9a04dcaa700ae332c66b406f802201d432d865d159a2b3c0e8849b1af62c6455a8a9f1b1208c46d685ff0bb5002e00880410c36184c32d865d085a01bc2fd809b0016311c2cb80910dfa2a7c2bf83bd8b7e26d204dc0110cb6197403785fb013601040008057077a090c2be845503a2074c57d85290bd20244295857a88ab01bc1de8243191a0104008865b0cba17ec2be809b00ea015c05186a90d561cac39687150e1a12ac57d8ab90bd21154253816315e112ae03783bd0486323403a805701461aac39686c50d521cac38a86950082004432d865d0bf615f404d800109561c5e1cc86ee89572b242f484ab0cd214ac2948ac4877b004432d865d00de17ec04d842d008201d402b861b0c26171c2cb82fb0146074457d809115990bee35687290e0a0ef2048c5e90df901be04d80110cb6197457a801101363004000806f03a2074c294852b184501be008807500ae01bc6ca871680df004403780911b120bb4551409180de026c03a80570146063c4f7830b195a02420c7c07500ae028c35687290db61aac39686c50d521cac375869500822a7455c83f300da15c400180050bb6067413e85e3074e0c9a037c011159a2ad44f7806e81370044020865b0cba026c121818f001617ec2be82fb03a2074c57d8ab9092a17a421acaf10b4626e217dc0410022026c121818f0016196c32e85fb0afa323403a805701461aa435586ad0e561cb439486950d8a1c1417d86ef07322bec2f489b90b9610d2377c04100ea015c3a0457d9a7a2b6c49085118b7e248a17dc65b0cba17ec55c8ab5159217a44dc86690b962b146718495157d063e05b8001093a1bbc05b80010792125c008807500ae063c6ca80a30d5a1ca4382805705f6357c578418f892e026c121857c813710b400880410c36184c32d865d013617ec2cb818f03a22bec37e85e90a222b3237ec9b90b9626da0c7c01101360024008809b0dfa063c156807500ae028c21686130c36165c32d865d0bf61d3438c8aaf15462acc24a839918fa3294499474d855a004437e871919062a8a38cc07500ae028c355872d0d8a1aa439586950082062c1f9806d0afe000c57d8d4f03391bf62e38915188d063e32e8011016e062c04d818f05820b1411e82e7058e00a403a805701461aa4356872b0e521a5438a87050dfa1c645888d9b162d1c6622f846308e2129c2f48ce6831f10b4309861b0b2e196c32e85fb031e2b2237eca9f1aa22b6c1168da0813702dc000849d01361bbe1e481d28137144404d46b380da170634a872b0e0210ba288c001016e0f2204dc497016e004403a80570a221704162823d00de2a8c5668a8f05da026a037c01100ea015c6c4806e8a23125c05580b7002201d402b8d9501461aa4048872b0ae21c542ee85e3094e0bec2318af1159a119c2328c411402144457645c1892e15f6008807500ae2ad455c82ef00df0bec0514011800201bc03182430602004423e822f0afa327c2e08afb0916) (ReplayFast.packedGroup 6 0x28dc03c83770146329c5854033819211f405b80030216015c52f8a6b181a345c53082d505ae0b0403c8a5113e60b1c051803308ce341404242fd8c2601bc17e8199016200040d280250c3610b405b858d0515066605b8001034a009416280ed01ba3114001810b0a2212540cc869183aa2934521848d8b4628da0cccd4d019211f4001810b00ae1234198807701461ab439486bd0332015c2bf8a4d145a15f61bb89ae891b032423e80b700ae002458b8aa9056e290c513823100ee1232288cc451a8112361bb814b17fd0cc6564857f15390bf6064847d0006042c02b8a6b05fa0cc41218c9b1a2e125404b80a30d521ab439587290e2a1c1468c4331800629ac17e80c908fa042c529857f0662345c05dc49501750cc6001805705ae33dc4f940bb80060286535866914cd01be0018001060a19fc0378a5b0342069400f80ed0176000c35a8a5b000206940768a21029634c402b847d092e126c5788aef07e21232037c06f01420c1428885de81430c1403785df014200042188065066212aa288c00106821b82037c0030c26187424e849b0a2201bc2bdc22f14c51446001849d012e126c23e867f060a015c1de807705ea028c354872b0d2a15f2037c003093a126c24b86130c3a01bc530822f988a13ba037c22f0486000c24e809708fa02c433f83050002015c0378c45034a009406e80ed051615c467180090e0e0bd43928a3714361afc6b3406f845e090c001849d012e11f4055867f060a295417a806f0012118c23284670ae229744f985dd009e0cdc047422f8006127404b849708fa19fc18280010a222aa415b8a6105f201dc11745118006127404b847d060a000428881a5004a0b142bd82f50cc70be454e457b87e201e433f80570e1d1446001849d012e11f433f8a5305f2002415ec57714d1028633f8305000600040508a5b0342069400f80ed0176000c35a8a5b000206940768a21029634c4085805708fa125c24d8af10a222bba050c67f060a000c00082bd0142298c0b1c1a1034a007c07680bb8af602e2050c67f057a000c00080bb01422c6452f81a1034a1b84076857a814319fc15e8431181a019405d83050bbe17842b880a105ea01dc001800100ae2fbc04b8c2d01461aa4395871502c60fcc55441638bc619fc001810b088e129a05dc3050cfe0af42ef85e30bc215c405082f500ee000c02b842d090210c43318097014602ec35486ad0e561ca438a8705197e129c0b18b128cff000c00080c5017a032453f8a0918f6298a15ec003093a025c24d849708fa028417a8077060a000402b80a30d521ab439587290d2a1af42be82bd14c631140d28a4501ba03b42e0cd67145115f6001800100ae297c62281a5148203b4512855d80620f5e0a58068857b000c00080570176298462281a5148603740768d67144d08be62281a51486037415e40a1860a000c00083d70142090c5608a55045e06840d280ed0aba1b842bdc0d501b6070a2aec00314aa311451b8001034a03b450d814b0062042c02b849709360adc1de8511889a12362e0806a86f731cc34a418f8006000452d818f157102861eb83050006000405084310bc2177c032842d0ae20cec63c8ac1153a01e423f82f90fde025c1f940a187ae0c140018497093a126c1bd83bd056e025c17c80a087af02f406486c2814301e423e830500ae028c35687290e0a02ec0508cba877b000c0008a5f031e2af21bdc0030002294c0c78a9c856f000c0008a61157e063e66681a48177000c085844700dd025e0ea81d914923114533406f80f2015c00480a30ae21aa42ee872b0bc61d6a004c05700f21a4c67140038006031c0648ad30012000c06283d680832a8c57d861b0c26165c577857f136900465598be91619002600080410006031c05e80c90012186c3098ad315e62c7c36183990cd2248458d85a30b962c3c48f8c0d092a0dec2cb40098006032405e80c7017601040008ad315e61b0c18283990ebe02e4004829315c9002624d82b70c36184c55580a10b26247a001c0110006002404b800380060ef2003c3cd11e9000e0c7800308fa001c008804115e630041cc8aab091a2c1c6068b0f091201bc685448d8022000c23e8c01000e121c2468b0f0cfe2c6a255ca131159063e0c783bc886b0f3445643bd8006001c58f848f0916095e5838c0d161d08e66618ada831f000c008800b15722b5463c843f09123344562400b88fa35ea001c0110006002404b8003800e2bcc001800b000e004402083991242196c32e85fb0a222c7a001c0030486001c560400b800e10d403a805700160044001824302de028c355872d0dc61b140c78af3000e00440208075073206740cd800f01c2069c15c82c705960b245148a09152a300402880ab0115063e1218ac08007001c21a800b00ea015c0c785c701461aa435586ad0e561cb439486950dd61b1436d83bd04ae2bcc02080070b8e0e644908ccf000606663488ab28007001c21a807500820e640ce800301ba1d7c0008057199601a40cc8147028a08e212bc00715e60ef4003843500ea015c0c785c701461ab439486bd09562acc12b84528957001c21a807500ae063c2e3800b0022010425541998b9617140cc89208957196c32e8ac10bf62c7c25585710b8a1bf2255c0a30d521cac37585cd0456284c16182c706410ef6003818f0022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc03385c700d200040d280ed018a311417b80330b8e0024033806901420664117c48b196906661a880790002069407680dd018a311402b80a30d521ab439587290d2a1af415b8199045e360c51a83d7143108be03c805701461ab439486db0d521cac375869d058e000c0858323188616f450985cd0506111c002822d06ee021451982d913e1066602b8a39143a15f454f40a18002069407680dd188a08bc17d4069800629ac12b8a5714c2297c5298079091601a40ea809709be28ba034c0c70006042c02b80a30d521ab439587290d2a1bac36d8069145e0ddc1da827d0b7a08ac22a4069818e000c034802505860b1c19185e914c501a6032800300ae0284351806914a200b401a823d00560fdc52e40a180020194511406780660024001810b00ce090c12b8c45018a1a446a682570002069407680dd188a10b466a80030216015c050807901461ab439486bd019206642d18d671459066602b8d67143503262468a4c8143015c55f8a43144e01dc0a58c6880df2b4455a85a315b5019e21680330012000c2e3806f188a019c04b816f03320ef2033c0090066171c0378001034a03b406e80250c263114062842d0c3a019c05080c90a51028601980090b8e14440374067816e0b14033406f885a184c30d859719aa000c32d865d14d62984529857f00de17ec04cc3bb126501be2bf80790006315452b4033801200cc600806f006600240018001055e31140d081a5034e03b44b0830b014202640ea81cb012e05bc51c8a11146e28c426c803118f6291c4f88d1b0596285a050c009006601bc1578c45000203140d280ed12c20c2c06e8d8900ae0bf454e8a3514322aa403b814b026e1ae435f872b0e4a1a5435780a101450bf60198001001201bc1578c45018a069400f80ed004e362417e843d03d10bf60198001001201bc1578c45018a06940768961061603746c480570ae20bf4665807704621b7c6d6871f0d361b040508a43066b0ddc09f40a188fe02820f4ca4103d2289217eca1b03d228da157cd890006295c5308a5f14a6031c15784df09b228bc53281d51b310abe0018d7b14aa08c403c8a57018e025c5338d2d055d04be287860c80df00cc0048c01006610b40978c4502de00240628001034a03b46c48be7061601bc17bcaa91486289c0f4c377029630da0b7c0030002184c30e81d50396025c518852902c714dc27540c5800203140638cc503d101be1f8848700f2362400081a501da0374622805701461aa435586ad0e561cb439486950d061af436d806f02c628d46b38a1882c700040d280ed01ba311402b8231002a00c45088377189101be00081a501da311450d8a3700de2a72097c0330012000c5308c0107e2121c004800314ae0bbc0638a5317ce0c2c52a8231025e0004294852b0006015c217890d14c504be0018a5300f20bbc04b8a67025e29a209dcd9502de2ad2050c67f15562914514806f82961e42019c009093a00cc62286130c3a2a62019c003093a025c33f849b08fa015c52b8a6114be0bbc03c8da28013000c085800100ae01bc0048a5b0d6a2bec0d28d31004e03b4510814b006601dc17b85a315e2118423e84950cfe2bdc0eb8c5e806700240c782ff1571002603780010cba00cc00482430602058c12b845d08c2357437040098066000c0008009014230342308a5f004e0692050c00900de171c01980030216000402b80a1188a06940b180dd01da0bfc17d82fd0b462aa45218a2704620ddc0a5813b0d7e1c9436e837905090bf66228abf146e075411742fb80ae29345648ab303aa0ddc62d82b6845f00040d280ed01ba3114001810b00ae01e424585a3153a286c51b814b06ee04d435f87250d5e028c06280bd14e231ec4fd40a18006000452f825700ca0bfc16083350171002603785c70066000c0008057001210fc2308029004e0fac0d28a6b14a6337424784370e121c7c36f8ca10006015c6658a54801300cc00080090a5210b403785c70c2618740508c45019313ac281853712561ef41db87c4814310b466a800300ae29ac5298a6104ae15fc1f882d5086e2944384822d0e3e1b7c13f400980de00cc00180010012118401381a501410026309842d0c3a0024117857a801301bc2168cd50006025c2e380330002015c064800902c60bfc219807705f6028a004c0c9085a33540018a6b14a629842bf800884af000c6ac40338006042c01982fd04861a4c1dc8ac10b46095a349c0b7016201bc2bd8001034a0094145861b0c2610b42c6457b8006298a17ec00300660ef404b80b700de00042e382fd14c631140d2802501ba03b41628ccf0cfe019a1dec0b70006042c00086b7092a298c58781a50b4600941628ac085fb184c2168033000618742bd403380de000c00082fd077a025c34982431a9a00cc62281a501da090c6a68003012e032423e810b00ae10cc03b80a30d521cac34a86d50b461bbe33487228dab032402b8a4d0d871574516469380060bf41de809700de171c34943bd816e02c4001810b00021b543f78495077a168c5824693819211f405b800100ae00cc62281a5004a037407682c500ce10fc6068c79154e2904512807706ee052c651406788fa000c085805700ce01dc05186ad0e521af415b85a31552290c2be8a26856f015c5268a2d0afa2aca033c47d016e015c03382b7153a) (ReplayFast.packedGroup 6 0x137c2168d5919360b64377839909be0364030848b0b461d8c4908513046e02e4540872d0d56028c05f80bb14150b661cc84df085a03640308a8511c602e467e80bb0ffe0af60d58a0e84032c9432d820081d303a406c8061065a02e215bc6130c36165c03480d9057a2bc45518aef15f60cac2bf85a3056d0af6309861b0b2e03640308399057a2aa45828b170afe24cc19780b8857b0e64309861b0b2e0af42d189311a22345215ec6130c36165c5598b0d164e15dc48542018a7e080458f422f81560034063865b00d208bc15e849909ba14e45f642bd80d20594055849f0a4a089c1ee833f15c6184c30d8597057a2a8c5798afb15f234442d185e513850af61cc8aeb055f168c66c422f818e003423e8035193608bc26f8cdb055e2aa458281991a6a2c5a157c613001a186c64d80c700d208bc26f85970a3e02ac01a82af15462bbc57d857f0b46010415bc931032233f441342af99b611f4055813307320adc15789210b462a1406680a30d561cb436286e319ea066a15bc2351a150abe1cc86130c36165c66d847d055e168c11b89310e5a1aac05180cd14de15fc53d42af88fa02ac0308ab3150a08c406680a30d561cb436286e305720b1c61a819701ba0384516815f028908be24f842d045e2bc4141c195162508be32d853f08fa00d41178af7155e2c945408b1b094a016c12bc0cd1a8e08da117c51308b2080453b8afb0a62168c4d84201873219a448e8531150901a6000861b0c26275c4ef89e313da0e642d1892117c6137c2cb86f513c100360308305001a036c05c800d01b60c14000861b0c26126c03489d1040203a2034c49d001a036c000822f00d227a407483dd15d108be06d800113c62c04074ccfd17f101a624d847d001a036c18280c7006a326c30d86130a2601a439687030e3603a40b285230a56089c100c33f031f164c2ee40e98936336c23e80011abe2782034c5130936127423e80db0cb61c34034816501d22bcc57783f1089e118c2338a010086023c0bd83330a72089a074c6c50a260fd2034c6e30d8a144c00089d713be08c41cc80e8801b0c140308035000201a44e88a63149e0364066800d017101a618280c7006a326c03484310bc2137c2b8818f155e2c4c5408b1b00b608c423f81e9819a17320c7c4df060a0184000818f03ae2f8a0c7c65b09be14fc18280610002063c1cc89df03af036405c418f860a0184000891d0172137406c89e70a5a2792034c0c7006a326c23e849d093600340c7819900d22a0406682e883332c3c0668a7c80d30e640b78cdb0cb614fc309861d0a2601a448e872d09ca1c0c0b587c70402357c53d418f95e6033453b40698dc61b14289839900d203a607482be82df00044e980cd13c9031e00089d9053e2ada05dc0d919fa0ca46804035806a0bd41798aa2806b198c55c400d8936336c24e847d19360004051800d006a02ec062c9d1053e296205dc47d0936336c05186ad0e521b6c24e80a115462bbc3858cca814300042558be3053e2b8c04fc51315d1025655780838a2612aa034c00f046206745548513155d00d6182833f006321cc2ee400d8d5e1c9438e847d157e29545608ac514e2144c004c5310a45000e24e84308003000c69480010792000e001800100ae00240068a5b159a1ad462281a5018a009401380dd01da00c4578846108be02dc23e8497092a118c0c782c5191a2bec57b807703ae066405140318006003435a8a5b000206940768a21029600240628d31021601e40188aa304862ae409d85a315f600d46cb81d715ee019e24e8c00806b11f42438b1915dd00c603c8003001a1ad452d8001034a03b4510814b0342069c00480c51a621e4434b872d0d3e00c40e48a7715e631ec5008467010500c6004800d00061ad452d8001034a03b4510814b018a1e4434a872b0d72037402b8136801b00240018057006230340068243027600d40338095013e025c24a846108ba05bc1f58463188a295c52f8a6b085e298c3808be5018d019e60680030002184c30e806700d2297a033cc0d0002184c30e80bb00ce02820ccc0570d521ab439587290e2a1af406385c11489031e2f484a68143000c02b80a08177000c02b8c450143295c64d8a6b018e123c05186ad0e521c1405d8d74806b125c600400d806230340018057001a025404f8097092a11840b783eb07f2311452e8a5f006a1aca006c0091b1200c4606843f000600040068cc114be2a9c0638c45034a03b40f4400d801200c460680010c2618740068069988a019e0d280270067118424a84ee801b3624019843f0006015c5358a5714a6337424780c707e633c4006827e80673034001800100ae125c4f78461004e0fe40d28a5d14ae297c5298a55006a031c03686950e561b5c15e8cca8063000c085803300d2090c12b8c450d2200cc034824304ae00040d280ed001203146228d4d00ce015c0508a43144e2afc018814b00ee2174051847d095a2c3a050c03300d2090c12b8001034a03b400480c5188a353402b8079014208bc05140a18006042c12180c900ae1aa439586950142168c2ae8a1a81431aa4395869500ae1b0a034c0670066002400180010cb619742e38069188a06840d280ed014207540e58097147229345208a43146212642948c7b09b2085c2fd8a4508f227c452385e908ce346c3f040a18012)) (q (ReplayFast.packedGroup 6 0x358a006c65d05ee11e40c68399018e01f41bb800c831b2b0454e89fb031a119c1bb88cc83d3000c05a80b30bbe1b3c00181eb03ba01a42168075006a0cc41cc82b706762abc11881e88677077432d851309560a7c1f241e980b607ac0ee80b3016a17842b881c5196e2a040f48b1a8663196c29f8ac114e20634562853111ae0edc48e42fb94162a0458d82bb8356119c3fe42b78cb614fc0008be313d227944e985311239031e451889d088e226a034c069018b000407440698c26000c05a84310c36165c059806915522c5c65280c5016a10c458b81eb197101a600180b50862171c309861b0b2e335466d8075038a02cc06382b703c20aec03482ad05aa0b5c16082c5037e0b1c115833106762a9c51a8a6f12ce2a1c1f880e5035600e405f801505f6020219dc377148228c44f8857f017e1732198c0851a2a3444042c8a111b206443fa40698c26186c2cb8069010a2a9c54e8ab10732168c62742bb8c26186c2cb8ab3149a2c341bb8b270aee228446c8d4f03220b5c0df87f4856f34dc063c003016a10c432d81dd03d60bf414f83e5013e12aa062ca4306ee22844748399075616fc55f88b3079e23aa042c377056e0e6451b4069818e01061cc8a02801b314c25540038006000406240038006003417f82c50042196c32e804115f601a421687ef07860aec57985f515f2179437e4069801a0ab402086a705aa2a3c01c8aa300b6000c6918afb15e201d417f82c504562bbc1f8857f00d228f407280150d061cb43818cba80d32a8c0018afb15de15fc309861b0b2e00044ef800d055a1a9c57882ff058a009401082d70cba051423c8af302be059423381c1192a207a020c0750006003417f82c500420b0416382d705aa0ab40e88069085a1fbc0208085078602843778b168143196c32e85f508f20bdc050833100fa0ddc37e8aab0bca2ac2198c33102d7172c47640a195660ddc58f869911c6119c4664041800201044f14085801a0bfc162802100d21fbc012865b053e05140b283e50141010600089ed0916275c02d804080d3074403a80030b8e003416b8cd500d202145548a43161e281c0618442810b197416b847905aa0bfc16082c7058a01d40e8816b0c26186c2cb8cdb04560ab4042833b06f20a7c550437986ee29144f883b70f910cee16b82ad06620de44b3833b15550cc619888d886f315fc5838a050677119c2e588d0866323a422388ce810b01d45268b1f0d322a9458680e50109075e1cb8b1482d7335466d81d680d3184c001861b0b2e335466d800d05fe0b14012802105820b1c16b82d5055a1974034847903ae036414f80b9028a057c0b581650a4a070464a8aeb0662259c5568aab14de14cc40e846715c50cc65708a7515ca2b9c2bf8533104901a6001800d05fe0b1403482fd800227b4008c66913d1000e00682ff058a0004309861d0022127424d800305fa2742001c00d0022126c24e82ff058a0004309861d0006277c17ec06909dd004617f82c500420cec2ef400380ea004400682ff05820b1c16282d705aa336c0018d9103ae01a417e8aa914862c3c50382f906ee0394195c0c30d010bf60018cdb00ea0b5c17f82c504560b0416382d505ee039417e8513066612aa17ecb1b16122a5c505808587e200e423380c3010a005417dcc8f0d410bde32e8479186629144f882e988ce244c1db88cc83af000402089e280d3009401086130c3a05140b584e4808300044eb89e513aa272c17c803908ce030c016cd490109003630d8613001a00446ac81d1039e074c5788aa315722bec51e84df0b46165c57780410afe064c4984011805a296c0ea8097002228ba016c1d1039e074c51e801189be000a006cc9b000200340348d5903ae00440748035073200b45548a43162e016c11880e506ee228c2e5822f9ae60a12016c399006a08bc06c802d05d2248406485a306ee2aca174c399045e0364016807d09b20ba45598a35155a168c11b805901ca21ac3968aa111f61aec1ee813702a229ba174c37705b30a7c51d425780fa1294255866907ba2baa03ec51318660ddc557402d87321d2c44e88a3089603242d1844d01ca2acc1188443027e1afc35e87250e521a2c37386c7002a0ae40cb802d00fa0b1c0d3808b141d0046000801101d303a44ef40118c2601a430d859703ae3564006839900222aa45218b17194a0ddc450401183ae01a46ac800d006a326c1cc82570022184c30d8597056e2acc2d1886b15420f7447d42b786ee290452680c90de9095e1cc8257124222742d182b71565095e1cc8cd519b6004415b8ab31556095c53742b799b608c41bb8a411462291452680c90afe03341df40118c26186c2cb88a31142168c008422f8002275c4e78aff13d9075e0348d59001a00d400089d915722a7451b805b01ca0ddc09f86bf0e4a1b7414d812f951208b413e40c79592186c3098abd0b2e0cc445088d911d202ee1cb85150cca15e2034c00d00020c1403480bb13a1026e3338395025d01a6182800d018e01a4032849b0fde0c140eb809a81d30a7c56f409b8002275c4e789df17c6026a063c3050002276405dc05f01b201a424d80b880d3184c30e800309dd0036063800d1ab201a411780d901d2031c0068d59045e0adc26f842d00d20364030803505b22bc453b82bb15f6168c05c8cfd017620840d58a0085b3) (ReplayFast.packedGroup 6 0x8f4173822b00420b1c6c481d100ea0004005807d093a02e4068828113b501f632d83e71b12074403a82090502034405c849b0a7e336c0c68aab14de01f4557418d80ea07446c4818d0d5a1ca436d865b0cba09fc2b882d98bfe1772140c00113ae274c506805b079a310a104c65b14e62b5c289853f15a614c44a883ab1239003600680b5016608242ef422f94de1a144fc42098cb6000c14040a18cb6000c1f380a0801b000c0068abf07320824117800113c6010c15d82d582f22b8a15dc0d7056f017c0384257819e120c051422f957e2b4432e82e3140e0b2c41c4209957e0e64554805b0002278c02f8ad10b7636240e8865b07ce29f41e680cb04120344021822f0a3e1274294852b00e2051c10586d10e521b6c66586390cd5066e02f819a845f23d400089e300be196c589852111ee066c29e4209957e2b4432e8ce0840305a403841ef8412202c40386d308961bb2070c08315ad013632e82e3037e01341cc80e102ca144c54086851415059647a883d079a0b2c4fa40e194e627f456b81ab0a261ffa026cab513f629c456281ab079a144c4034007800227644ed89d317c60e64003400d8006197400680e1153a0e640268165093a14a40f782bb05c20a7455041ef953e2a74555865d05c611e44fc8467059620ea0b2c257155d01360708a9d0732000c54f800d00be196c1f3804d14de034402183cd11ea144c0f78aae81c3000c0068d8903a201d432e805b0402038424e852902ca08bc1cc823105760b1c17082b705720a74374871f0d622b9415ec47f0fc90aee02180d700be340410b8070856f1974170829d159508be6c481d100ea2ad456080cf045d059628f805b1b1219741718479056e0e640b28ad314120b2c41f883d088e20ea0b2c05b03a201d423f816513fa033c05184430d5a27c4394839b1a11059623f839901ae017c0618467088620ec16582cd14722a2c0b2804700e10ade6c481d100ea2ad44fd8ac1018208be23f80a31b021ab44fb8abc81c3016c6c481d1045e0adc1cc823104ae2c6c23f80e084af08bc02180d700be095a070c0d700ea2b5c06780a30d561cb436286e305720b1c6808c93034e28ac0708196856f010c06b805f158a095e28982af02f201c2117c65d05c611e41178399056e095c5698b1b0596144c41e42b78cba0b8c4fe8a0b0a2620f4433829d055f196c1f184aa84af119c41d89130596144c56b422f93f62b14560851305d10806001800d00be362432d83e7009a034402180c503df127429485410337140c03840c581a2016c0e8807501420e64118818d0d561cb436286e305720b1c68080c5034e066c0cb80e5186506360a18ad314fe2c6c0658d5a828711fc05180cf019a29ca062c0d11855028632d853f156a29c45628ac100fb0f34289853112a1013632d800307ce197423c81bf009a1274034c5290a82136c03e404d8cba0b8c32d853f009a0e6417d85130ffe244c48e88f5107a01fc0fe89f4809b196c29f8ab513f629c45628ac108ce0f34298894c801b36240e880750002275c4f289d913b6016c067847f073208c405186ab0d5e1cb439286c50dc61bdc15c82c705960b244e589d5009a003464980d3139a022c07081a7032d00361cc81d10002196c4e982b7079a127429488750a820ddc26d89ce8007000c05981c5001a296c5308a5300f2016c17c80691ab229ac16a82d70582122c52889f3058e00e4050802d0186298a050c46714c501a652982f900b6298403c81c5016a02cc2f08a630ae211fc05082d7058a27cc115806881432984531847f016602d42f0857114a600044e881c5014e02b406280c3019a27cc527804302860282062c2f900b6315a006c00d0189050e1068070814302d405982d90bbd01a606185cc801b003400089e3053e2b8a006c0030166028416280290c26003403480b5015a186c2c7843c8143000c0508143001a171c0c641e98b4634fa0c6c61b0c26196c32e85f50b1e06341cc82af156629341bb8898831b2b2454e818d0aea2b1a050c143001a01a4216800303de07a415682d7085a186c309858f014107a6219839904ae07a20a1c00d00d210b400180a7016607740f582fd19fa050c00d8043058a08020a1c0a7015a050c038420188660e6410084a50cd21ffc15e8a848403144c4718a811416168c0d5880083d3228c44e85a311c5066628986690401003603480750006071405a80b30bc2177c2b885e3001a2aa402d82f90332290c0f486cf157d07a61bb80e505f2016c118822e83332c3c21681c503ba07ac53e8199162630b4430400d800602d405985df0d9e07a400180b3016a17842b885df00d201d40e28035001a078403e818d07320aec51a8aab14de0164072847f019a028c355872d0d8a065c0d382d9866e358a15dc1e100020aec1bb82d9139d0aee118805b016602d42f08571038a029c056860f0c36197406388a3113a0a1423b844b0dbe1b6c1fb804f0e3e1ca435886e501460ae40b782c71ac601c414d85810ad210a20c6c1e100ea07145608a71153a28dc23f80cd00b60ddc1da407d8cba11e40df807d0732031c0c68377155629bc15d89f8831b28c452282bb13e101f65608a71153a27ec51b846703560ddc3f9400d8c2607a4034842d0006000430e81ef001a01f42558be3008605ec274407d816a02cc2ef820f0672))) (q (q (ReplayFast.packedGroup 6 0x22da04ac5e915c90036001800b000e01040f080690002003405d89d6801b01d40e880031b12002c00380410cb619742fd806903c20384245800d0106039c307861f0c36184c0b280d702f20a7411082270b1e081c29b8651012a06e41b78392812b016c0e880750cba0b9c161809d04560c642e684430aea0254688416580b6122c0008c9913ca028c2f486ad0e521c140b289cf06ee0eac45241658002016c245818e81cf186c309858f040e258a041c0831595031e1d580c6801b000c00580070082078403480e1001a039c55b8139873207a2073c65b0cba17ec0f080e1017601ba070caeb000227b405dc0d700be05e4042c22119f601c2034c65b0cba17ec6c481d100ea186c30983e300d2020c2c782070109025626f8a4a810b02141db8c9d126502160b588ea8107196c32e85fb0002183c30d861313b62a7c569829d1516163c2b48ad90aea179449989bd0dfa0e5c332855b0a2a1832037c00113b227941cc85a312bd01a61e581e1000227b456d8ab3163e035c14e847f019e2a6c0348085141e0b1c1648d011592086c05d85288083002c141806f0016000c04180410cd22abc30d86130cb619742fb858f1646179c2ba8963075624ca041c083164901be32d800307c6001c005806f08a601bc020861b0c26196c32e85f70b1e19a459185e70aea34e4499407d859e0304621406f80820f2c6c481d100ea00044f68b2502f20a746b58069141e010c00082bb13d901a654d80c1059e0212020c0e715b5003e164883c800f002c0018d8903a201d432d83e7001e02cc0038aa915a22c5c53e805b079a032c0ca8b1303d6290c4368377112e0e642e785bf157e21e41924007801e029c059865b00060f9c005865d000e147c0f5804105820b14026806f14de2a14518837700d221ac1d585f70b7e2292037c2c7095614546c481d100ea01bc1e680cb10da112c04285a100fa28d41ba8068810b2acc03ec05b188501be2558515153e2b6c6aa806910d62f741d5889b0112172c09c808480d312ac28a818d10d9010632d83e71b1200340348a6f14e22a145188377008101a625581d100ea0f34065886d0896032402c80a30d5e1c9437b80690b46110c54e406983a22acc564837710e9001e32d800307ce001c03e80e0801f196c00183e7001636240e880750002003c4f18aa915a22c5c53e805b079a032c0348195162601bc04a852902ca1b4c39286af0de2028c2e48d7c812b11f40ce406f95a229f40658075140e06fc02681ab016e202c29485cf0a561d52034cad114fa0f3458b865b07ce197455f839911f616fc2fd88fc801f196c00183e7001636240e880750002186c309800f00d201f404a806f14de274c542805f0086034453a81990a52066c26f8a3100e20ddc0b981bd0b1e2a0c2ba8084833700044e980d10086066c02f86130c3a0804275419980b622bc05b82c114fe0b1c0678916831b16840eb889680df36240e8807500020f34065818d1566275c344806f0a52059436987250d5e028c02c8cdb09be28d2037cab30c36184c32d865d093217ec555859700dd063606583cd03a201d402d818d0916028c354872b0d9a06640ce81650a51067602d80b705820b1c621419983a201d4065805b0916028c35687290e0a000422189cf031f137c64b89e0831b016c06583cd03a201d400089ed017614a40b286d10da61ca439286bd0d5e028c2438dab01ca0cd20b2c52b01a2010c02f820b018b051c03840bb80b602dc35b82c1058e30ea04ac51f1b12074403a81bf009a02dc294852b012a29bc54288af13ea016c06080a308861ab4518872909be1c1464b8a7a812b074403a83cd019602544fc81ab0e7207ba04ac1d100ea016c0f781ab141e122c22180a313e21ab42548d0880fb196c00183e7001602ec03e809481772a143348a8080fb196c1f383cd00fa02ec4aa85bf1952255a05dc0cb0cb60f9c04185150916016c0e8807506e501f65928513086901a632d83e71b12074403a800113b62a7c539823915b6020c56b80690086034403e852903361502050c05b04fd01f602d8a73016e12641628ad3159e08ac0668d2480d3016c0e8807513fa02fc05186ad0e521c142218cc71471013632e8c770581003e32d800307ce002c6c481d100ea186c309865d06260034003804d00be01a406880b9093217ec66d859700fa0e6405082bd0d561cb436286e30176003c118819d046e2aca05dc2bf0b462a141e68cd311f901f65648a7115820f34037c5e912c501a6001800b0cb60f9c006865d05c606fc037822f0006002c32d83e7001a06fc03783990cba0b8c0b2800700d208c402d83991b12074403a849900fa1cb43558143014308d4583407d873201d4371823705720b2c507406f959229c44fd83cd0356201c3fc80bb1015013600089ed13b2274c2d183991b65001e001800b0cb60f9c050804d000e36240628199155d00360378d3d1a7d002e001865d001a0c2c16082c5004208f4173800b01a601f432e8003001a0c2c32d8cc880fb02e424d861b0c26196c32e85ff031d002e006830b05820b1c0018d8903a201d403e8aa915a229f402d83cd0196002c621407d8cb6000c32e800d0616332403e41398ae208ac010801b1b12074400089db153e28e46aa805b01ca0a1436f871f00e21b040a3813880fb197418582c1058a) (ReplayFast.packedGroup 6 0x310c35482c70e560d4468086cd034e0252004c009009a026c1e688671885026e4fe8a8b156a0b3401c802c812f31140078d8900fa069406e80ed012e29bc5368a1506ee08b401e827d0133005446f86de812f069407681a1034e07546c48c45001e021406583cd0146310c35482c70e560d443668095840a052464282c9143502160078a9f143a2a2c6aa822d189a00d203ecc45146228e451981cb01960f3462182c705920d4451b404180f2062c0858c450002196c4ef89db139e00dc177805903aa0f9c50689d300fa0f341a882c70082310a01bc07903b606840d981a718f6311400089db139e22544e589cd05de01640ea8037010a020434f872d0d560af44f2408580020b1c165835113b1001e121805d0ee6290400380c880fb01e4622800113b628344e789d300b207541e6807d139a037c0a4808503ce27a42448c68810b000462289cf00b230f40d0407d800227644ed865d1a5e03b44e582e3034a0b2c423884503ce20dc2d2809b13d101be03c814301462b4c0658a7e806b037c0a48134801700040058293052a2772008c03d0029002e00180010016076c0d28025194200d407481db034a009465080db18f6062c0858c450022019c042806f0cba11e403e4085988a062c08581db18f6069400881a10062006400f80db042a01c2008c3dd053e0042037c1a501ba007c0c5810b188a197418280b908f211f424e809700d22afc5218b0f140e01dc195406980d212aa033c067147500c600089dc802312ac000865d13ae278c4e78377088e11e4008400b800203a4001818b188a042c32d800b053e0f9401882d70cba11e403740318006002c14f80310536171c06c8085028e2b8c622800f0316042c06481d500ce2a8409e86bf0e4a1b74624812e8123184c0418c450c3a03b40d281e7056e05d42744085856e020e022883280fb2b8c25580c9088e00441bb8a9d0b462aca018c00300160364182829f00620cdc1a8865b07ca000c01a8ae30956017c622800f0316042c32e80790896111c55b8a3b03aa019c00884791a5e010c5508c490dbe1c7c06286b10d82028c09a80df142a0334514406f89562b8c2238a3b00ce0042034c4470021019e1bb8aa08023031c455400f80b2016c51a400b8316042c622800113ae278c4e989cf05f2072c1bb800b13da168c4ec82ff058a00940d281e70021002e03c805b00020c144f2816f08fe028c35687290db6002c142822b04620b144ec400b860a00042b885e1093627ac2bb89e080070004001800b13a20a5c52c400b8006000403480030486196c32e807d0106003c14b829107c60b84571806f00ce002a037c39915962ba4289883d05922a32007c083073201f40018243000201bc042800f051e2772007c00113b619744ea82e1001d0216000806717c501be00089db13c6196c32e89ed0bf601ba041c003048600044ec8297156d01f6001829500020a4c4ee406993be0a5c56f400b82722baa004c0cb017e27f2003c49b1631000e32d865d0006001c52d8a6114ae362403c800b0012298c23f80cf00d217ec52c8a6b14a6016c00089d10c36184c14e8a510b1e29a4116857501321732034ca5314b6362403481e10002274405d8a5880d3078424e85290a56295c53180cf08fe00044e880d700b601e452d865b07960f8c10d829d14a208b403e81d5145e137c0348a5e80fb00044e88c4300fa0b1c68089f28013002c0038a6100f2000c52d8a67001219a4535400994ce34b452d809714a6016c6c48a570002274432d865d14c6033c0048a5902f20a7452885ff045a1734041857101661772004ca5b012e295c02d8a6704ae1aa439586eb019e0f2c00483268017001c530800314b6362452b865b07ce293c52d8a530216002c020c44b0869002e03c800b0012298a005c0cb0396016c61f40098bd629a2003c0030cb6197403a800715e22a8c566800900162bec691804115e617ec0678091010a2b7a048cafb1546186c30981cf147a137c2cb8aef012215fc0c98932810b00044ef829d151e08b4176805b1b1a1732020c04100172a8c566800113be002c0f08af3010a2a3c14e8ade810b1274294852b019e11fc176805b00ea08b400681cf147a137c577806987e22434217400d845a033c23f82ed00b60af42e686a90ae21cac2ed85e10dd6178c1858cb30645002e551807503a62bdc2448adf159a00044ef829d151e08b4176805b0cb6197457980cf0b9a15c4005830b05b1002e56680cf151e2ae4164800b18810026003800315e229dc0048d2315f62b3406581c715460bb402d80750c36184c32d865d0bee163c57c800d0aea343428a85cd076a1684119863b0c19010657b8513001b2bec566861b0c26196c32e85f70b1e2be42f386fc80132a8c004849d159a29dc06581c70cb62a8c176805b00ea1974579847f02861aa43958715001600340598cbc801b2bcc6ce8528801717ac57c400994ee071c03a8acd0196016c1768af70912028c35787250e3a144c0048af2800f01d4001800103a2362400580070082078400689e315522b4458b8b0f00b6121406785e901461aa439586eb00d20b54041c0d700be0212034cc0915a1003600580030cb6197400380410bf607846c481d100ea01a4070848b01060034157809510d62a84572844700b6033c2f489270579025604a88fd076e)) (q (ReplayFast.packedGroup 6 0x1ba215c63d0a921832211c34f07ff0edc1b643f58cea0fce320806687d719d403343d78a022faa1e7c21d07d10f0e2d78660877f0cfc2ff43bd820a0d7a1ddc10906bd0ee631b864a876b0d1c1d0c10106bd0e7e1a3835e87370e2c1c18128872f13ec13e43958a8e15821bdc4f304150dd625884f5020a13120d6c34f06d906ae1a78374835306ac0d48b61035a2d2a0d5c1ab16f10de6317866086eb06441cf43738a4214621b8c34f06bd06be2798bd8808319042828675008106ae5ae81af169106a60d481ab168d0dbe2e58c2886db0ad41ce42498492092c313436b81b6078405c43698b3e268a1a8c6350c950cee2ce859b13390cd62ce864a864b0184192433189f6068625a81a08657151c2b1432786360f420e7c641039d0c9603284ec8643162405d41cf8a020c82040cd2b010105ae02c8c68827f073c0b586c7027d0c8633984b285b3124c16c421983ca086218cc07f08dd0b7616e80d5011d0c4e04481c2861315142b040c7871a031a181c11900e10bf6131806885f7047c1c2807085f319d433042f78b7e19b2177c62101350ba61d283e485b30ffc04f42d78ce2198216ac5af0bfd0b3e211801d08550b2e0278471057f0fe421242bd868e0d7215dc62301290ae6304855e85630eac1d042af84e202fa14bc08908f50a5620d807c852719e419f85f6851709ac037428589ee1932141c6770cc10a061a383b106fd09fe31080c5013601541fd842484fb12d405142578a3e3072123c4f10a7109062cf864a847316fc2d542378cf6086c1f242358a9e00aa119c07500f2148428d422f80ea01e40ce422b8c661932110c679067e0fa210cc3090789082e26286030c9908261018534840f048c03e40738a9e01ca102c4fb0a71080610c8211017107be278864c83d3049405f41d78236028a0e9c26b00d107463168660839701e403b81b8838f0ccc1f141c5894211aa0dcc5470b59068609280a2833b12c428e413986121efa02bc13906f6015a0cdc0ab0152177a0a3c6270482051a0c4c09d09b606220ccc089037d065e0b28424832b12d4041419383d602720c7c39903a204fa098c12b026203bc034413b87da04ea0c6c165085105ee014842682f30d3c1cf4047808e0ada0b9c0eb013905be0e780e5026905ae655813482cb0ff41fd862682bb19c45f5414784ee01ce2a6802a805b01cc016414580b617320a1c045056d017602e8cf080db139c274405780ae01b2035c05700d504fe03a8196810301cc040413d80f2114209dc05d085d04e602e8436826f016409f413580b204da097c079089d0056394801482171be439040e98df21bfa073c71f0e4d0056343801481c3190412340cd8c521962064c62917e1031e3148bf2818b18ac2b440c18c5e0db205fc62f06dd02ee031828a814718b4268409f80ca10f204ec0610289026e3158566813318ac2b740978c5615aa04ac62b0ad9024631684d6810b18b426940838c5a133a03ec62d09a901c6317836a80df18bc1b840698c5e0da2033c6290ca501363148656808318a432a4007887e001a01ec04902f500e60318bd2800300044f140378002276a01ac00113bd004600089ea801f0774030815d18c10036021805f01a201c2005c1e10a6e088a003c0031aa6000c18183c9016a0f0430d8613000e003419f85df1372163c00582b0801b001c006810a800f000c6388a5900060c0c1e480b50782186c309800d067e177c003400d80060c0c1e481ed18e2027a005c5c51369002637c8712800f163c15885bf0df9000e0068ae30006003456f4003800e000c0ed81a1036631ec03c818b188a0034085865b00160f8c01b84ab0896111c0048243027628ec02c81d5001e0a444338a8d143e27fc01e80c10059003e005800d15950026001818b188a0034085865b00160f8c00381db18f61974033847900d1001e0068adf0006002c006803100f2062c085865b07c612ac225800904860a4409d800702762b2c53a81d500b2032c1e68c911885001e03c8c45146228e403e83cd000d0026001818b188a0034085865b00160f8c255844b006201e400780671b12002400880b3014e071401c8acb008229d463a80cb079a310c05188970d5a0ad43948a1b0d7a00d2020c091000500e66228a311472032c4344011988a062c0858d8900ce003c255844b0106017c0d081a501ba03b40e180d100e2051c51d81d5026a329c037400d8016000c6228001001a278c5788ad114860a5c14e8d8900b22aa45498377045a09f436f871f0d4a00440ed8c7b0342281c0d3807301820b3c01c80808023000c005800d0002278c14b8aa9053a2a4c1168af11b123114521805906ee09f436b872b0dd62b440c5810b0cb60f9c53e80cb079a225c19082b5058e0d4455f400d8082017c14b829d001a076c06b8179034a0064038400d988a003c03c818b00121ad45518a77159a2be454781c905da032c116800d034a02cc05a81e715ee355c2e685710aea178457d400d845a0bb403c818b021603740768a21007a00342e6827f08920262006c0790aea15dc57d8aef0936003457940098cb60f9c622800f008201e40c5810b1b1212ac225844d088e01f40ea80970166029c0048a7314de29b41bb8c8b1ae21b7c38f86b10d1e028c0608d8f01be0042004c1d51b12311400780091a5e021406583cd0146) (q (ReplayFast.packedGroup 6 0x1c229ac203085d13d62508534891713d4082848a8e6f1414320839100991cd61c680e08e63151c2d4472f820a0e7a396c4e909d61264294472b89ee2f62104c4f504111ca61c383028e4f1024392c26b012d09d60908275017d1c8e1c480668e4312844a4471f8942260238ec0d30e37013c0e047198722019a38bc5bf08091c5618d85ee8e27197c1f44711850e164a387c5af09ad1c362d780988e17080c1ea470997b221c2353c5af0d4d034e0de81c101a6023a383c5bf0bd9180e326860309851c1613680988e031c043ef470389e613dc3ea470189ea265a0f5c88303d621fa37fc05f00c60aa237ec59d110d1be62c9858d0512177a37bc3e505320f9a32ccc0d08ba196427746f5837a0704069822686d3111c1b4469f888e1a7a378c5af05ad1a1e2a6868700f91bbe2a7854b08b11b9e25a86e68af703f42bd46ed8b26125c18785de8dd71414064446b894201fc23546e98a96025a373c4fd01051b961fc845e8dc713c426d46d388361b8431086d28dc3106c36fc5b501351b76290866e8a4b190c29246db8bc2075236cc8dd0762256236bc2b705550bbe20d82ee887b046c21e42ef8c660bbc36946d58a42261a369c1ef01051b4607e839e8d9f153c12e80c489b7136c32646cd8a9e097c06246c58c86189a361c053084d1afe24b81d48d7b0e7c5ec80fd09e2028a35dc05500a201f2125c5af04951ae618a8766877f19e41df40818b66020235bc5b105ad1ad610a81c28ab3156430646b389e62612105c10504151ac633b82468d271aac349460b8c32188c2c643618c160d82357c40d089108d604c80c5083e08d2356c33f07c51aae6a185fe8d5313cc40846a7849e0312352c2bd0fe11a8e08287a28d4316ec202446d84aa0af2166c40d037211b4166832a8d3f15242e585a685a301fc168469d80fe11b21aec34706b91a6e18a82e08d230cdc348469982120dea1aec24f06b91a5e33c85fe8d2b01ec17344c78212112622484c68d27125c2f0469184ce0b82347c3390bfd1a2e0fe81f70fc51a260c888128d0f045401546858b3e222a0fcc1f90a691a0e2908c1c8a3b14744044681931e19fe27c87d6840f1074103466789e219963c4866397b21d4232cc0b50139195e0128027058a02dc2304649816602d432441e583ca0f1229dc2170a75195625d802a8ca719dc29c4651820a1b62327c0fd06bd17f619b82e6880b18ec1d8866c849710142fe423d849608f40624649858a00a4230463d8a061392314c4f313250cd631a83348c1f13cc4ca4607874a19b22fec3f9013517e624b85de836307f40d845dd8a8a16642af45db8962131a2aec3330ab9175601c82a28b9b21ec1d888708b9316fc2e589a28b8f027427745c1866e17ea2d6c4bd0c4d16ae27784e5028214322d2c52108f910ce258843285af18a416b45a18cee14fa1b9c4b106e50be631482f88b2f02cc11345958b7e0a5a2c8c33305cd162629989a68aff04241cf44c5821213122bec60906bd020619c80808af7093c1b1457982120d8a2b7c3ab07a515b631a864c8ad7099c04c45699036167c40c456789e6267a2aec26705cd14760fc87ce89171314224c60b06bd07ae279888c81cf122c073418983d606221a8c59b06a10da62df8448827f166c1b440e581ca04fa28dc1e70a350c262cc830886430c3c190428b87060a2a011c0af015a008c05884610792000a254c1e70a390f5e27e84a8871f19cc1eb4041871e01022adc07500ee0e8a24ac49508b908e62a485ac80f301e403b823887d7167c327405d8c7e0faa002c00500b90cae206832a8a6f04243da45338b8a16fc4d0452d8fbe16743ec4485910a25ec0848812867716642cf89a480d7267c19d8998805f00bc03540c3808a03ac0af812a805b030c242802c8a4b189c0b285238aa600aa040c6790bf501ae05e808100d5147607c81a48a37125429444df8cee137a11dc23b017514662ed80b70bb9145e1a3860c826b072409a416b815e02941c58344826b032c0b540df8392037c09a451586360f52288c299018910f604d862100f90c1e2d7843c82170c1c08585228a1f0ad45ea45018b8a0ec461442318c4a1864277414584620512273c2f31a0d134e03184d289bf16cc33044dd800e000226dc60506bd135e2a580c489ab188430a84ea89a7017c15244d18b2a18542c84295896a0a5214bc6330cd508b62dc8296814308b405044cf82ee1334286412f8756307202bc3f1025d004e25884c2800b004c0028056891f018402f848e895b16dc33044ab8c820faa254c641094f019403084b509d512962ef8594893f2d0c0a88b34891f12342478b2d00c2017c249c1491669123e030848d00be2cea246c48d029e05545ab448d96be052c5b54483966e0524597447d8762305a226c14f02aa2d62225c44b08990aee2db8271057601a2233c54b0b250286176814480bb0174050445997fa027a22ac49b013d04f605580a90bc1039e09e85d501ce1c420eac5f90cbe17f209bc1d5026d114e0f883d288a307dc1e9444f892e101422d444d8e5e1cd408487308897112c39b81050e79112e08181010e89112621986070b4d110e319864887d70e341f5443d8a96026a21bc5450abd0afe062809b00aa0afa15cc2b906bd10d61ab8117017d10ce2908516886316e404482e2885f0ec41e9442d84c6) (ReplayFast.packedGroup 6 0x3ea0cec5af000a05f42b28417046a04343118621114a16bc002817d0aca105c11a854b0c2a18840cb818b01e6067418a81d510ea20fc277419d8456062435f83d0806730340194183859607020bec00503c616bc3678417005603140ce802b02fa11e40c18141097a043420481b5041a03ec30c872d09e2093c115883b002621e20c1c141021a093c0de81e5030905f6127829d08f2060c0a084bd021a06d4106817d01f618643964183828204340de818303cb062c278822b10760dcc43c8abb100106760a084bd021a093c0028417087e0b2c6068bfb038216ac1e2818b0c62193441d819d1319078e2d7841f0e09065e2d783be800b16bc00283370d2208f40ea408f81a2023a0b3c54d0832026a0a3c84705060a6c14684dc81a70264062854d084900162d7814709ae093c0b38307083206ec3678005116620ca002c147032e175c22d85d9060e059c26684cb0b5e001434b841903761b3c2a5862b01a6079400188a301ee1b120cbc00503a9051e00285af0a4a16bc367862b0b5e059c0028697032e17fc32d81bb17ae078c04c809b00fa188c30a8115028d078e2d78167000a1a5c0cb81bb083220cc00281670b5e1a5c0dd84cd0b02224c0e186db015222d20ddc5af08421c12002c5af000a135c14d829900620a342a5862b0cc217cc2c741978eda1e0c3ae836f0f010016457829b053200c42d7862b050622bc12e826d049e059c2d788b3000a026c3108686800b22bc127833f11660a64146829b04ba09b4160832f0682059c20c81e3000a13c441940059166023c0cb8115099a116444d8004832f22cc04781bb103a065a45ac08f01a6070c0ed8226915f0cbc1a0833f02ce16bc04c80c50842153c05d81e310430e4c15b82a683c716040b3c5af02ce0c1c04c882103c5224e230808e83c71a5c12781e30a4b19dc2ff41bb8376227429248218b5e059c04c833f0136186c12783070c560a0c0f1c8af1125059e0b386770b5e078c2ff47b98b0e189a3dbc21b03850afe28f853c83c7059c2d7862b03c6159414d828d057e13741414525837612340c5822b0f6d121e1d587b883c7059c05ec5af0c56031430d8282800b2efc5da8b9b169e2d0c5dc8b95090e15dc05e82f30009065e05c8cb10381059e60785af04fe18ac0b386970782065c127826d0aca097445982bf06b2000c45785250b5e059c0cb8697049e224a0cbc62b0b5e135c062861b0c4618542a7819700920a9405d830f03a9059e60785af04fe18ac19f8167049e09b412e829b053222cc45783590062149444941678682340c19f832f181e16bc31584d7018a186c31186150a9e065c05d804900a60a9c410839309e22094439847d0a3e2fd40b381e290430c54115894b10420f42449c22b112522ce3a182bd0ea122be0f582bd10e50e6621083988b2f02a42cb48ad83b6069236dc81d0db522ae25d8406914b050407d402f805e2d02451c1a5015a00aa016c03b0059146e16c851b09d922863bb84f30ef9124e15a82b0891b123459d8493165900de66f803685930b241e84895883212dc03e45ad8c8616b2449c94b122221e444983ab112921ae2d780c48d7f21ac1d5837288c304f40ea424b84961afc23042ff8232089a160c2ff0581116e125845a83c706ec0c181e3034922760f180f301391ede3e587e70f6e1ecc448c2b5074503b60aa87328047008c0df81c3112203b465780530006226e1fc802a912f241c279890282ab05545b28b31029e2d6a0aac897167205545b748978292052c59f489590b21484488866f0c0a18e41b689c49127224c55d8928912300a401281a518c602d4447c461000521e64488abb1249126624c809e850318ec14043c589e213b20f6c1ed0a5202dc1e241898312212243ac45503a919a65de8669178121ce45e88c109e6232a41dc91b1576223a1f8c8211075039e5e08bbf17362ed45dc83f10ae6168c073486d87ee20f20c4c8b911fe108c4b4418183120602435c94f0756246a1b7c3ab06dd21a6062862300d1219e06286230a9a153c05f8861822600aa42ec85109e6213241ec35506ae00aa1ccc419107903961cc80e490b7149c2d048478cee0a0c2fb8c210005211638187d109f225e241fc49d0a5202cc2f0483d824a20e2403c8070de920ee47f83b711711c063808982907310d405f8355005520de49c85cb12690c2e092806e847b16bc185823d058920ce5eb802b022a028a1b9c92906e62492414c08908f1209e08c806e904b252c49f84f312810f365d58b9f079a2e02410c3b10756229a40fc9590a422572077c0ef01e2189a40ec0ab016a089a405c63f0b25201e0f081bc9003223c1b988928fff0e341c747fd909a13dc3d6458f8c86163a3fcc67b04361fd627d85408fe719ec1a147ef87ee1f96275819309c91f8e10b85408fc3086c110c38304411f3e3b280688f9318ec17b47c78a3e14e22dec3b1064d0e562cc85bd0729196625a86bc892b125432c4763842a1d8a3dfc4390b191e6632186270a47154429147118aa61c423c8c4f103411e3e20a807c8d5b19e4356477383de028a3b2c25b04d200aa3b1c38b04411d7e25d85510d891d6e31d86dc8eab19343008560872b0e542f782c90e611d36206896c8e6b19d439a474b81fa1d023a2c51f0cdd1d0627e827c8e7b190427e84b2859b111c1664739824a))))) (q (q (q (ReplayFast.packedGroup 6 0x186c28c85930936303410080028d2316dc348440187ee100403e423b84760aa235fc051183111c602783f908e2109a300c123022a148a0b0c64b0c0218142af835f081203f404240e189fa058407046ad8b660742355c18b1a390f0e31583c28d37152c233858d061e1272285c50903ad12b62dc81d0819b142c1c880cc852f18ac25641d5852e075225ec4bd138e172c4e444bd8b7e17144e242d3897a2d020a7cb8516ee053c5a2422780fe0b4a02bc0570bfd036e06d822681d713ac07587e48b0f1414026430d85420c3405d4161896a09f40418053084e009c1fb84e502c213aa2c1c5870b0609141ac449d893a177a2e0c6710b811956032886c831b014c0c640f181e21952060c387023e028c31284b70972030234bc07304e2121a347c387104d1a1e03980968cd312842f646318b620a0a314c6790b661a3a313c0970c4602fa20ec41d00f917f6156839c8a6f15443df41598b720b9a0a9c5b30bfd00ce019815316ae056459a415382a6053459642f38b3217b20a2c2f30289064e0c98536890f16dc04a426f84de049c05f433b8b7220a209fc48707620edc3e1406b80d604fc19d89aa86030c0405d458b8b0a162c31345838b061ee22f9c6770a81175e12482c485eb01dc17a8cec828b01dc0a2416382c613ba2d5c8450e0115963f387cb035a1f0222dc5b3066e116a2aec55d11620edc47c455d87620eac44f423b84760aaa29bcb811676054c5b5415b82a605640ad8b54890f121c3dd452987621e5a292c2030add03063b280c08a3712d43624513874e0db2271c26b0e1d136e08084da89c316dc2ae44dd89f208aa267c65f05c9132e33883f2897b2dfc0a78b70893f052c5b344898c82013211ac5b50469120630c806888c700a4013835885af16cc16b445b84c60b821a6c34d01fe0d7a06bc0d7008d116627b87b488ab086c29e443d877222f220fc97902122042209cc730df50efe31d83b70cdd0a5e2dd829680af015c2fa43818c760edc3364377972e2dd41bb8bac86e70e0c35641c7871a071a1b7c3a717aa0f44156869a86d7151c28b417b81de00aa00dc01b02f50d9e12a8aba869716dc173434184ce0cbe2db80c480af127402b408f86960d7a021c043011d0c9644783f900050b2e1cb84fb00a6020a14ec3b7069e0e72072c5b701c90a4e2da809884972ea42bb8b90847b190c388819f005508463398507096508361b383e884030c442ef4193893e056c0a78b7282c305840c940198032009c21341658052009c1ac816483df2044290880e83bb1bd40ee81bc83db16bc149405b80b2016c1c041e587161ab20f1c4f117b107861c4826b00d2186431180670cbe0312087c387021d067e2a884390b2506762cf8754821f16bc13586cf17c2031406083fd00a6043c015418f8c4a186427440f985ee0e9407c418380aa226a09dc481027505f65ca83771755051e192851f08fa1d42096c0b1015a04b42948324826f0e2c0c3412d8c821e2431881ee82070d3c1d3837c81f7152c0328063101503e618a83e281bf052406f40f58b5e1c12079c5b70ad503b62db86cc81d3040c29b40e7866e098c15540e584ce135a06ec0530849015e182836a807f18a44bf403396d22d0c0a58b72801302cc05a85de800b18ac2d7800517c209ac43480c5070e188430d86230c2a15341418275017e133c08986ef0fc900162d780050012022413385fc801316bc0048677032e17d42dd80330eda1e243ae8633075619b2019c5af000a002433b85ff06821aac2fa862b032e078c36780dd0066175c01f805681bb16bc33b85ff0682140c33b85390a8208445fb403f8cee17fc1a086ab0bea00cc24b81468067080442d80b8801300140f185af0d9e002420d81670132026c127862100fa0454459802a801303ec002819703c61434004801f00be018405280ad025a089c3bb87890e0603b2004c0fb000a065c0f184630b5e1b3c0d3855700120c1c04d854d0586039430a86210a1a139426a802b0a3e03ac07980dd07260f040198bb117362ed45bd8b6917560fb40c7803f082603a436540e585b211da004c0fb000a065c0f185af0d9e00242a5856500af0e4c02b80a9065e1b5a02bc393017620841a082a28067209423e8872801316bc062824f01f606742d786cf058603e4062800503c6065c07d8417005614340d3862b001212f4321803301ea0e4c0be4033897a00cc274872d03da029c0f08003008e03bc0aa839316f62e6c5b980e5175500262d786cf058603e400281e3032e03ec20b802b01ba143423181a70c5612f407380eb01ea060c1c983c100062ee45bd8b9b1756189c0c784e109c61b2c5de8bb500121224289805681cf16bc06280dd0b5e1b3c16185e307260f045bd8b9b16e62eac17a818f0d8e32ac09b8377172a0a3405d824b10ea0c3c07340f98b5e031412780fb01f206760f587011576225a07cc5af0d9e0b0c00281e3032e03ec20b802b08c6178c07c417d95ce189a07cc0f901e6067c286872d0c860e4c1e0851b17362eac17a817d093220fc073417d89da115433440fb800a16bc07d841b087903ee07d8789021b228433140fb8b5e03ec04d854d0c461884367800503c600ac08688a50b5e026c079854d0c2a18842d7803308ed03ee0be8565000a105c2d78235033a043430a86230c4213c40a0872d033e) (ReplayFast.packedGroup 6 0x4b425c80c1094e02942c0841117b1030644280a5131e160433f8bd8814b0d3c327839680cf02941dc81611191019609484e7184a01ac03282fb0706019c25a864317b213c42088083072e0b2c08b80eb0caa10e402f40678252019417d84e70ab20edc11584f1081a19ec12b853880cb139c2ac8c25076e019c09481ab0ad2167c0328bd909e20f4c0fb80c10fb906ae03381ab1285019e094812503c604a40f480670f22110a0f4c1251186078e0f481e3014504a609489ab119624441c085bf13510f3e1a7863b133e142c4c141478cf60f3a094c1290ab2139c1db834f066a18cc612806b0b3e262c25884db028d139e19a806718490cd64618559133a0cd44cc83b7069e139a2acc899025a0ee2291c1190d5606f226ac4d51a39142e258860d0a8e26a2283c8bd09ee1ef227fc4f10fe621ca273c22b09b713c426944d58d12261a269c63b0cde147c1be837f0cda09e409984c38b761b1225cc0671185061610b81bd188a0612254c981127e16f4426448f8a5222a429483b711e51216443846d10a50d9e1b3883083cb0e940f241618b3e21c425a81608357242440989870356230a233c81b0f4613e4408440d8d02267a010c021038102460518091097212dc213840d009e0082225cc6307cd10f60b284268823167c3ee84f91329103636b842687db0a9c15183dd81b20ada0eec89d03b904b6096891086f7142c08d8509042e14f425481bc81d303a4351412992f604a44c04085931e12141bd400b801602121ebc00b0d7d07a600581e884b3002c12c43c78016180202bc00b00ad030600580c08733002c343438580161a5a078c00b01e10dde00585228613002c3cc41838016060a039c00b00e508f6005823c821f002c08742778016219a125c00b107908d600583988447002c41c41a380161d920cec00b046905ae00586108173002c05c402b801600aa0adc7630b55055644b8910829b1d8c3e241378ace263a096c9090b3e243a094c59f0879047e2dc808905c902b61a783a70c6e040c5ec837f09ee0472052c3b91185019e464859f119501964a4859f1295018e2d985c080c310342ee405f80161f3a019c40d127d008645681c2802f002c09088608017019c005838d00160fd4033400b8cca019c0058017003f086c33d84f10a81005e3c48021078e1df2005c78900421ccc03380630706018402f800b032613c40ce400b8042007c00b806300ce0e0c005812b096a092c19f80ad014a0194030822302c618643218c2700d21dfc127878506121e02005c0a500c2017c0388033091e002c0b540638f12018c010873280c71d0c00b801f004204a40318397034613c426d873a80c7092c0338017003e0084094806100be112c371803300c60f740a6410d87da1042031c06700c2017c01983dd02a900863c48067021a00841c2811f02b61df41eb819c804304b4125806700c6017c00b802106660e2c13b82a6825b0434125806700ca018c030805f067e0e2c09b815b07b604b423387850ea21e042ce8376894b09c42db8868833b092c033806300be0cfc1538785049e09ac0ce877e830f0e1433d821d07c90436281818702190f5e2798776873719e416a424b84960f5c1cb878907ae019c33d806300be198c278854104360aa4033801f002e0e6a1ebc77d0dfe1e24033838b078f1ccc27c8662872316c40e8424b8f121bfc033877707160e0c39987430ca21dea118c67b19e5061e27f81a282d70194030823082b7019c030805f043a061a0a6c15b09ce0532057c2110a0e185c0514067815e019c0b583890ccd05ae033816b04960e4a164c5b703a1092e3a183d70eee1d440b5872f0e650536030805f02b62ccc0a68b2a84830e9c1648bd482fb0414224416b80ce05ac1c8878882d7019c120875102fa019c3a8816b04960194030829910d62f6427884d484971dfc031805f057a093c12a82a5066e1cfa120c3870e8505ae3a886370f0a05ac120877e82d7019c3a883870e860d7403387510c6e192c3c2806300be1674152878101ca05aa0bec35d09a505660448158828f156426140fb82fa2dca058c12500fa1894038406780ce02be0a3876c80cf199c05780ad078e1db4033806500c61d443bf83b101f6092c36d406780ca018c05887510f0a0ec433886db00ce18fc125c24b0f0102c62f180b10ea21e042cc86da816302c4057806500c618fc25246db80c601841bb46d780a61c6a17dc4ff023f047c17d86cd8c4a028a2f2c5e50bd62e9a365c429084a04462da84d6810b044404246c7842e06f224fc49f16811b165fa858e8d8311942d3426584ca2fd20bdc05f008a05ea2f3cbcb0bce2e8a175c07705d633b21f5c65f0fc50c8e33b85ff08f2035419141e98c4a12dc25c876503d10c8e23c8a7908ed05861f584f102c10bb612482de81bf0e9c1a7863706fa0dfc1e983d10c96053406f80cb05da1b0437983230b3a0472342c1911a39162e19b82d488a7147c229853c83570e9c0d544e782a22ca2132c49909a9096612c82650055091612283590b1505e61d38178894f1a1444643bd86920ef21cec51f182d068e09684a682df1e8c4028203102104760bc839d02de30e427340f781ee068a088c111023a00aa28dc62d0a35115633d84548b270e4437545378c8614da0a1c1750285067e321819e859712d416542018c26)) (q (ReplayFast.packedGroup 6 0x13c422480fd0e3a062c1a1885d0c8a00fc448815484af191427f40e98026191c02a82450c8a03a444481eb08b2222c33d821d07160ba417b40e981d2093c105c5790d4903a627984f10dd2135c204865f0892131c074841f1032205c10e82bf0b29004e12b8055048a152c12e870917b223241058409002622fa105cbd90c66231c04d865f04161ef417b8215074a1bda12ec24f0e122f643f8810906c2131212bc245045709743744055848a1c3c1358643045613c4122870f04ae0c1c02a85af0c56099402b8425181e09fc1fb8537033e13942ec828d1a26160a132c4f10c8a21cc41281eb02ef0d1c0bb425d8812180a12bc679067e0b541224043870e18bc39481190c3e010a123c42312590916322806482ef0ec4269417182e205dc1f242218b3a215a10fc52d0fb9085e18282a883f7105c36f41f781de04aa0cec5b5033907ce2ce894483d31bf4445417984d605e20f2c26d04ba00aa0bcc0970c4e15342a7816081ab059c315809b0c42186c30a8178811b023406a846083c7264440a897d0d32221a005c167013618842a7800a81330264062842100e5067604c84170339075e2a6826483ab19dc0a9c33702a5060633b81810b621a4c19141ab81fa13220cac4b509dd06460518161824e05820c0c6770b6217d202bc6770b62194c02b85f282f30f5c03e4161822e00aa0adc4bb0611053610f8c1e826f021c213412f932612844b840818b7e19a2032c0650122232c48880df023a0e042dd8080823b26a4211885882370edc3ad40df8122037c4cb891111960edc31d86dd1319037e04888cb0236223406f881b076a1f7c032867712220d3c0978509023904be40d83bb1305037e04880650cee252c48888cb076e18ec06f80650122232c48883b70782046c33b812f06f60e4c27d8baa825f02444c1811b12962444465888d069e0d7c39780fd0fbe05e40c586c680870d5c02140df89e2037a08ec94b11960edc31d80de823702444a5891111961e1c3c5811b103614ac1db863b0d0a10bc1e883810cde07cc0fd82f10922042a08dc0911222232c19883cf1319029635989768123019404880a5023a08ac097811b026e0534342898509f21f4c17d888108da18a4427414d876e263c3418986826f241c27c87c5120a079431b86dc8267147c102412f80ca019c04880a5023a08ac40987fb025e119c17d87ed0c5211b43f4412f876e18dc33c8745040904b627d8194823b0294032809100ce04b4097813309aa04743428976823b13dc1a783b70c6e0dfc1be8351023904ce481815509ee1f1410e857f044221da097c4f110261fec1db834f06a2134c40a412d97b20296032809111862264052811b118208ac27c87bd05f621c4314836682370194048867904560cfc123851f03a9029605286330c9a13c4283821d0be502460338065091e046c096822b09e204bc1a781330122250a099c13307a607f468e8191130904ce31b881107a614bc337412f91e61fec2aa8906825b04cc08d40df81be0f4a08dc48f11321fc4454811b0aaa230208dc22b09e218cc33b856f01bf07c40f140c18d522032048cc250b36134c4a2406780ce019433c80c101be08ac2788129025a13e409781370236075c048861d072104de1db84f90c661b743e9412f8b021f12096c633120e263c1a783b706a209f44c8837d0cda0f1c13c85bb0b1d04a646084f90259037e060806500ce056c11540c180ce0194060821b0cf21fd2060c06700ca030406f83b70c6e08ac278874508a9037e481822b09ee0532060c06700ca22643b180c10fc221c2021c2170386137c318804303021682033c06701be04a409b812f1282160426e87cc825f2f642c084f104fa03f409281610faa04bc297856e82c314941b88882826f019c0328133891e19dc5ec84f1073a14e2094c06701be04a4483858117be1f12094c331072e1b4443b40df80ce123c09480df026e04cc4128bd8826718dc09989790cde14844bb4133982e2f6427984f10a3e0d3c31b810306fe0d4433682790266130c4c8413792f604dc5ec40df825201941e0848f00ce037c0b08677035607a410b8bd909e20e7429e41e990fe0e4c56e8adf09be11b442641ab8cee18dc0d5821717b213c40f1c7450a79058631b816103c61f34142893e83c72f642788c170cee114a0d5c34f17b213c427b8c250b36134c3ec40df92f6250c0d58885069e18dc55d864d06be090406f41ab8e561f5c0b0c2170a4504a6032848f00ce240c094815517b101b6276806d08720b62094c67717b213c427b87c5042e095c29e4067891e019444c88a900ce04a44608525025b16043de4129891e226403388a90cee13ec29c851f025d019e03380a4818322f41de87bc814b21cc11540678c6619bc326851f0d61019603288cb1222019c40d86851319019e032898d00ce04a4032891111960edc31d86dd0ff2265a033c06507820294035812900ce263448888cb076e18ec31686dd132e12d42c0839709f60b2c3218393022a03ac56f8309048a0d6411f83ec814b04a4032899f11960294446898d12220edc31d86dd132e0e5c27d819501fa102415c40a58252019448888cb076e263431d83310dba265a033c065025226344a588cb066216944cb4065814a019409684b9066a15a42cf8685131501960328067025102960328129184a) (ReplayFast.packedGroup 6 0x4c44388890d3e220202bc00b0026221c2cd88850b5e0bbc00f400b8c8a021400f801300160234122403f8d4e0af2005c00b068e007c08385af02ce004c01f8817074206ec3678bd90fb600ac2788141057a075c353403f80160d1c00f80d300ad002e01f801f020e16bc0b380570c6a18b446388310fe222ec0dd807f0126002c33b88bf08be111c5038660801716bc45d88c7003e230432684f109f21ef40058147117d00fe08380570c6a00fa083c0570b36007c4cd88c3068e034e21584af0d79015e00f8013118a26844298815068e015c2d780d312de041c278835f02021f644c4800b028f111c204869c820f004c5ec88c481a7004c02b88c50c6e00fa046c0d30b660cdc2b58267011a0b9a069c5b3083615aa01fc6d3003f004c322803f003e01940f480c10252099c083815501a60c5419981470b3a269c4a485c90809051e00980c10ece2512069c5b701a5041e009857f018102460a081d6803f007c3228085800a024200fc03f0b66004c322808512fa22f419b859b12f6162c1a082670cf2153434882e7127e007c43a803908fa2f6415182a50a3e05a41e24085807e075401f80130c8a078c2cd8337010a0d04133869100720a8c152839b072605fc0b481d681a70564173808701a5033e4d188530b7a251202bc8c5090a266201fc013007e041c27880cf111207a4443882f10ee015c15a887d0472111c44040cf89e2004c0a380c1025e0d1c09483bb02aa1fcc0ab859d0442269c067894882af268442980cf1289055640a859d1031051e3238645012200140a3884d120622f4211897e828f082c127870d10d610242a1844909820d6c306413397b20302097c90f0b3a242a060c8c50b3a232201fc0130c8a0244083885d03d621cc0aa85ab007e030406788250ec604a430784f30b3a2642067c3470a25030615a864503d621cc1a380c103c60db41dd859d0a920e9c4c085a9019e2092083cbd9020d04a64be859d1301041e009856d1189033e2dd81ec8027004c072824480f72aec44c401380f619140328157002501ee00980cf00f612d424781290d7a041c44485bf111504a641888c9064e22a203dc0130c8a019402a81290cf601ec31b812f0c9a13c41a1412980f6004c09784b50b021af43da8bdf110501ee09780130c8a033c0328147118e232445d8871026620c446388c10252226427a82b5074607c40c581bf117e01ec22381c4825f004c322806500aa04bc33d81770c6e193427880cf02f2222444587c70b2905e632c8012825f05dc0bc80130c8a033c0328147025e213c425885510a20da442b4179849e05e2097c0130c8a033c03281470dd210240d589a7102e25c409783188357108c487890712020da44824177802619140678065028e231c41888c90fe222ec0bb88c1026719ec099859482ef01fc0e28447117d033e122870f04d6004c12281470e1e093c18384090c8a00140bb8179019d041e35e840510f5033e46388310e9e1d4c45487f110e222ec31983190d3a0b4411380cf088a11042d182b30cda0d8c1a683b305ea041c00a41778c8a09140028013028e1c3c127817702f30af4444882f084621da0bbc8310fe222ec11383150735055e2a5826b02f2108420c822304960584143824d17b6163a0a3c54b0dc103fe135823502f102b6135868e80ab05e41458c27009f10641aa8160803f0e4c00682aa802709140728055002622f425482450026152c00f872504d6135c2da8c0f117a18dc322828b0706014c027868f043602962d5864c809f007c0098055070609142a5872504d6135c2da8c0f12d610244268147101a25e438f8318803f004c45e887f06ba004c426887f117a0d1c02a89810c6e25fc12286e909ae102432f85b5003e24fc02780a517b213c4426835f0a2a055c1f587d0814b0c6c4b583470ef21dd44068319044e0c9c34e835f08fe128c1288253075e0eb422280ff0d19013e45e863702ee193200fc40910fe213402780a5003e1932052c80d0c9a0d7c27881010a8208743e8404f92d619144bc871f0c9a0d7c18c846f018216ac07e807b0d69004e122801304d602940278013048a15c437484090c0613dc34785070f8a02b43e640a580260914135804f00aa004c12286e909ae10242da80a5035608c430184f7070e09b42834231848a1ba402a806900de120431280530262195434d863c8357215c40c822b12e502963228409014a180c1c385aa809f004c122826b0462004c12286e909ae10242da8c0f009e0e0c413806f0e0606aa118c013048a09ac00980550706091437484d70b6a303c0a380a5881201bc07e84c90bb60292115c9a70d3a111c4c5404f809e00741c1821b843608dc11882dd18c606fa0a3c6e90a9601a4037848100a604ac32a8187028e1634196811180120f22074c26b0221004e02a801301d2095a0bbc64510e600fc412885d0a1e0552074c0e909ee13c41228055002608ac2b8817704ba099415e824f09ae0fac136c7fd0b7a1f32132c4f1118e141c2ca851f0a7509763228873104a02b40aa417789e223240bb894881d303a4384422b8456095e417887b10e216f4445422b8416093c3748409098e201440c87e90b7a1fc2074c2450b86093c115404f8d96037402787b68027004c27882450c8a03a412b825d0fe607aa12ec35d0dd2135c32f85b50812))) (q (q (ReplayFast.packedGroup 6 0x3402280d90156066c098812b006e093c1b2829103ee06341f9854307de197c268847b09b2001c2478167028e04440a6856303fa0042003c3c1044a034c003855d01e22e2a0b9c0bf0002056c0ac83c1044a123c16981a30fba16fc3ed4159800205640b98365014e0aaa0b7c26b01bd05b63e587c1069e023409f87b30f960db43f340bf800202fc135816d0912037a0b6c0bf04d6000427e80de817f01a421a86250c320d5405f816d0fde020a0b6c06f099a10d40e3816282d702a405d416389fa01920afc7e50932063a030c943127a25144a48061127d051e1128146812f18bc023800d01b202a404b415b899614320a6c943127a00cc2b1414191520504460414783de05bc5c440a78166029c1a241418282082445e411196fa2e342f48b8681e32df42f58b8681d3075c1f640d7856a172c2d440c191aa237421988e080cf03c411e864300ce14da05cc86f139224ec21188f0812b1ea43d587b102361eba000c0010129011e02382b7008a01ba000c61f0cb600041c18c0b00e20a6c0b6820c812b0e0c04a40978bae0b7a04ac0950002004c0138097042a0464413829b01d20f8204bc013003a000406b82b70152029c19e83c907c1025605c80010c5e309c135828b02d61864311835502f602540ba815f09d6030404b409582da01140fb82b708320cf4389809481d3318c0de40dd804e190c0a340b987ea0192028c49f16e100463a68978800f218c4728247137d00061c180510c3e01a4135838301ba19ec028861f00d205fc0008051070603741c78007181a186c309832d0bf200442c6806a80a303741c1805104d60e3c032405181ba0e0c05c80690c321894037867b07d20604007805102c502e606e80b907b60cb433d853f0a4e0f2205cc32d070601bc03480dd029a1864312867b07ca003c1098163017210ec08840dd870600c406e40378cba000c1928186800f0cfc01b83728003000c0008037051a001a06ec38307ea0372028c62f055601441b2825b02b6161415440dd81ba07ac1c181e9065a044206ec0dd01d201920b8c51903e1050646481c5117503761c183f501b9027e24c809f032213a206ec0dd03da0cb40ef8383022209ac035824503aa2eea088c069054e0d5405d40dd8706044421c814103d60e0c03780dd03e505060bc851b06ae0d5405f411183be0e0c0fd806504d6190c03780690c4a0d5c305814109ae1a6c32f811102e213920fdc1ed070605e428d835706aa02fc00e81fb051a08f20fdc38302f2146c32182fb003e01bc26681f38dd201920f8c1bb178507b60f481eb84d601920f4c3830555077e255833f03bd0306060865483bf0e0c33c83e907c6077c1e483110bf616bc03241e3892a009c22f415b8b5a056c0154191816a05ca06bc0d70321053e0dd814e8127049404941d786020aaa0eac9ab12ea12844cb41c78c4e049c1cc41c5894223020b4c1690fb506ee2e48588835f06bc2ba8577176d06be5c98573173106ae5dd8bb308d22d420d1c7c507021ef20c8c16d00dd060603483550301061e23d845c8307060c1fc826108510446188811082cf059c4ca416982d21f720c0c30d07c505fe01b83e2829b19ec0a64093882a024a03fc07f179e2e942f48bc882f3188c2a8855302c201c20bbc8c50b32230a0b4c7d90f5a0e543eb4167921e232408d898a82b301a403880510451043e15d84cd021d014e029806e82af18fc391410f84e2043c15788950842092a049c09300e10556156829c828f10e40a0c50d0fc904ce07282670b6e1754170412f8c5e0a0a094c41b0525043e21a8385090e188c13740d381a61a2c28e895a8127189404941078cea071a07cc54d03f5038625b878e81ab190407040d390121e94101882280a7014c09840cf85120ca415040c585ce0b9419482c4818309a4029806e817f05840d1806e814b10e400f409386aa058420e824a812316fc07c85ee811b002c612408588ae1be202fc4b700bd01fe2f285e680cf0a2402bc009093a171a02ac5511155005e13a826b04ed004e00b826904b6004a00fc62506ae1f9200bc06900de04841254013802e092c038400b8c8a004c005805700d6007c2db80ed094a0d045f083870c461534204821f055e03f40b0812909ee132200fc01300ae002c322806b003e02b410f80ff025213dc099401f80ae004c0aa80550b3a088402b80130016007c4b989a70182019c4a4850f025d019e00580130c8a015c0358c270c461c9c115401f818218dc322806b04d616d4149819d083603140948bd9050a007a02ac01300ae055406086370c8a01ac00589a31342214c033896f00fe021410f828512fa0154299840503e50216060812f069e143c1b68945074a061a03fc99108d6111c4c4406780ae004c060800b0c8a01ac135819d06ae309c067405780ae002c322808500cd015e009800b00ae09142d786cf04d621ac310854d0c46043c03f863517c202340b08772811b153431180dd017d01fe46287d917b213dc278819112f9015e009800b00720604005824500fe004c322808d0c6a09ac435862300ad02364628991035e25f2042c5af04d609dc435862304e900e62d9845b04c60cdc01c82e7054a0a8c1c3800c80ff16c420d82950e1a045c06a4057821e029200fc21f09e20242005c01f0016004c060865903d1002e005805710fa) (ReplayFast.packedGroup 6 0x1d2c4c0405384e6097c015404f852e013630d8340808f070c02381c080972d8c59e814b16d9011e0ed80da808b096416f404382461b5c03e40398826043201bc0b3016a178201ac46d1085008615e88ba803f0f7c1ec8003059100761998132802f03641734013862a1a52008c44d090500262e28714800f001c008800909c600e2003c001000e0e24004801104d602341f8886b0c46150c2d784e3070e005c0098037003a007c228882d01ae20aa00fc4510fd5007645388370809004e046884912ca25a406b88fe80230004003801307120042009c04300020f040048007002616cc01a4013800e0e24046801d008600041e08009008a004c0d380350b62007c4698757114e1d64473883511de0f4c0fa81ff056a0f44398836d03720c5c2e78353088e1b24249401f8012001c1c4808d008a00742f1804700420f4c0fa81ff069e18ec1e8866d0cde0bc4248810300b60a7403b8145003e3102023c009000e00041e08043002600d42d88389011a011400e852b127224bc420891907a607d40ff80470ed21dac49c863b07a219b433783170b9e042a023c2cd0662246a01ac677025e00d414f85fe8027011400e80070712023400984510fed004e022801d000e0e240468001070e004c228882d035a1faa022c007070e0e24046800102d9007600480070712000404688b911fe0d3c00e85fd08b50076000800707120072021c0450002001c1c4808d07e2002402189bb125223840d6885f04c616cc1b74043808a00040038389011a0fc400483870086011c22d82ad182a2f543e04047808a00040038389011a0fc460a800707120e1c04680430fce1ecc21187c0808701140008007071202341f88387008501160008007071202340048969117223fc022884902aa116a022c3f1117206b447f401f8a8a18ec33681030482007a021cc150f95007e2ba8560803b02340c4401390061f2c22888fe801300040038389011a26ac4a588cb0e2e26a2003c00100120e3c0b780070012007433b80690c3e0f0c30c862f0c62189402181e300d218941aa862300de048418582cf003e014c21c801280532efc5c1815116e90076004838f003a1464000808d0782012a00fc05f07da05ac023401d800e0074034830300e2096c1348113002610e4033401d8012001c00e80070026190c31283570a6e10e40cf830f00ad007608c85030309002600380130002001c004801f1836007430c8738803b057460d802902b50026004801d008a06ec00083c1175d0116004853680531864181401d8002123a004c0070026001c004849b00520c8400e804502ba306c30c863f00e204f42f08143042d0116000801f800a037a00ec00908721462004c0010782001c00f80090006007435b801301f2037a010c04d10c900760038013003e002400e85190c7e055c32f8477004e0fec1fe86f9016e164c02b401d80020f040048003000e007c33e83790a32007423a8045060604641ab8020808b001c00f809300260fec06e401d800e01540094009803e002400e86b70c26306a00ec0070002004c04683f9016210fc2dd801d0181002600380010026009c24b85df0a32066c004830f008a013c31f8060809f000433e820106f101160d28473037e0bfc010401f808a132c02281e1003e001c027801300aa1462027cc13059d01160038045015a0c0c00f804f0c461894029c4070025013e2c082ce808b0004003804f03420112027c001000e143407f80de803f001c00f83030c32013c60d805301921462029c01f0a0a013e0008007003e02b406f401f800e004c00f806904d6000406f84030c82078a00fc619003e113c003801307f202c40ad85190c321bb200ec63b0cda19ac36c881f0a4210144704007809e0bf43118341000e013c17e86190b0e0072027c04f00a61222030c551181a021202fc2ab06020a9a029c04f0a0a001a027c08d11960474488404d88462702008c08d07e1001e003838f002207ac037401180220e3c0034011802200041e0801d04d604c402980f50dd21464046804b87e212f45d740118022012c3668070809700440038001022e012c041804d071e037a026c04f03a5012e312805e802313ec003c001011a001c17e861900fe004402680608023001c216826300fe04c402582fd0c3e189430c809701ce0004286808b0a320f04008408b85fa0d5413180cf02ae0b14267407f800e0bf430f82630c4a186404b8355085a049c0b0807f06aa03a430c80a480ff001c0878162803b000406f4007817e001c00e80710c3200040268045811a018200ec00107820234112801d008e011406180d902620a4403f815d0b560f3407d88b880ff02340cd84890b5601fc05c401d8002023400e815d00c316ac1e083f11755007600083c1011a08943178159032604fc01b803503c2032400e826902560fbc32080ee803b01a409886250c320d5c00e815e806f15943d94007817e0004286815b03c2001c037807104d20d5c1258037008e00340cd83f30a6e197c030847b030611e2030c169037605042028060806f09a4125835702b6000407b809501160b6c054819b006d02561128095014e123204ac3c1044a04fc04a81a90f4e1e84211879e814f056c04e80b30012029c01bc537047500460dd848f175d001e05f815b0a1a07840008641078208943178173008e)) (q (ReplayFast.packedGroup 6 0xe001801d000a003c0de820f001a190c0e080890b0212d403e8397012a0064200809d032a33ac29b4003800200343218005001e070404481bd096a01f4021862d18960394238800308790036002800f0382022425a807d037a0e5c00886e50036005c62583df003e000c356800c802f006c00e800f096a001400d85810146010c03e803d002200c404f8016803712d4007807d000a070404485810146010c01e8409037a0e5c008805b011a1bd42cb8031134a00dc02880950036100405d8060801f12d40118083002202ac25a800500860454011802b010600a40078199004d00a625a800500860454011802b010600b40368028805b12d40028043022a008c015808317f600a619d802781da006a011c011005a001425a8043022a0044011807300c9008e266801101360192008c0110cb61cf2008c6e70b021d0425a864109fa03ac1fb811518260014021862d00560f5c124811f00e2013402b40058b0212d4316889d000a048c08a81b70366004427e86410dce13ac01183f7015200ac1eb865f010900460028125036e04540918581096a18b401380110c860ddc01483dd0062146c1ac823f04920b94016c5b700c900a600281b70366009c0088029011a0f0401683f115bd00b60028123022a0ddc3218125036e12d4316851b06b208fc176402987c21c4c01d4011804e004400281b3036e048c2c0889d058e1464014802f07ba04cc0358bc316ea2d445d08b83176606ac5dd805903920bc4016402f804e004400281b30b02227428c814f007d00a60138011000a06cc2c0889d099a00bc0358029007d00be00281150b6e10640298098804f160402d87f90b02016c00281b709c20ccc0088115004e10c402282df051e067c00640278b02016c0028333036604e41f3865f000a160402d81b709c21644147811504b2067c0088027082a0032013c581000a045402d81b70b22096400884e1051e067c28c806b036608b401c4011866e00142d981b7022a029c1718047043200442c0867100b6196c10c8123022a00ac092818b0c5a0234156846307520fc43af806f175d00460e8805f000500160178005004e0044023c6790672029201ec03d056e03440e14011896a01f400283f7083203840138741072e00342c0889d0c8606540f381a4801b025c02a8245097a075417989a4800b00bc25a807d0e820e5c2c0804706660124213800504ce16dc44e834b011a00340da81d5007e00440254049805e0ccc25a807d010e1aec024808e808f00bc19984b5040e02242dc80a7005610c432b833a805f160444e80ad011a1d042c0805b072e0f041f88adf00a200bc2dc80890626011c2cb8c77086101463a083970592001433e402f87821d042c0805b096a01f40d382c7084e02540248b4d00a200ba056c741096a01f4055c41900c901860d78060815312b414b80d4814f352c17340a5915a112a04fc6790d59025609b807c807306ec5c7803916a501be4d28837074601ba00bc06b02e100360068017056d02462cc8054811f0b7c12182a48103001c441407f8ce2054a033c00710f5018621b89ad13661a7c4e04039897e04b45e2803f179a00e42348bc712ea25b429884f917a213645e7405b800e0e4a01fc7db000e1ed403087cd00ce155c00a803f0e2e015201fc03f00ce155c00387b5002a01843e6805b0ce216bc20285bb0b9617dc3ec82990e1d00fe0338557000e1ed400a80610f9a016c38b80551836185401f406780b6025c033807f0cea0e3402e86290fb2015431c8599012101fe3e6807f00aa1c5c3de407f8f9a019c02d80630d421ef2033c097000e1ed43d68255057a1ef2030c4ab00b702343ef404f87621d9c1e9831f012901362a5832e804b04143574013849e004a00ac097002a015402688c7004a2262026c04d011a232a012c83106920db40cb848e802b025c0128015009e22ec0308066809f025c012805b009e231a033c831118e16fc2f1889906920ad41b683a5091e017433a838d0a320f8c1608b9c80b7025c01288bd00b60d7c08287370f79016e1a48898802b1d4c3a787f1013e22ec1a688c70b7e019c45e81090776131c02d808f0c121814204840f08161b042d382f70cd603cc00a85f108820764418831d05d5019e01288c7013e22ec027c8bf0d3e0da4462807f11810096012800b119500960128c251195009601284ab1152019c46080810ce6013a040c8310e2a16fc46340678102231a012c8bb00ce30944658025013f1fc404f88bd052a15ec0944025804a16d40308831118e16fc44c82c30e2a0ad44548ac705f1027e08485790892093c2048292812f230c04b8943048a267c33a809f0a3e029436a8205131d029604b8943000222144bd8245133e010439787d6813f0efc4844097812e263c46186d508f9025e12281cf133d02561a3840508fa0af46088491039a0282049c3b70f91022e62c85ed08ca157a042c24905c901fe31f821080e30594361406f8b962222034c6770b5e17fc05e8299053600c41e1403b82720b8a01cc13b007611a401c406781f207940ce4061811216dc13380ed0189013602682d680bf19240d2401383fa0f5400981b080b715f42d4405580b6015400589aa80b7015461289aa80ab015439b87dc80ab232400380551115015e25a84fd0c821b9c0518419013e03aa02ac72f073e) (q (ReplayFast.packedGroup 5 0x25f40008887002e26444c4804106ea00fa004c009001618e42b880170c52041c0dd86068017006c004801700c616ec00a4009802e002400880550032155c0038501001d002604b80210012006441886390a8a145c202839f07620a041e9876701c6174c2e881490015008604b80090032095415e80210b96231a010c52918510076385803e80130064003882f003a01540488008803b001c1e58005002e19c42e68871185216ec35c85f68033006400e401f8e6a005a00ec843003a025c003801f10f5007600b8011003701542e280158c72123c3364005800a006c32e8017002a0b5c02a800710f6222438b8870802b006c002800710f621dc41783ab000e001444481ad10e1001600e80150cbe197400e8097052e006c0028843128e0d1c1ff88f2800b005c32e801d012e1bc402a80050029007600d80211152006c010801d00690086011801d0cba005c01280550d6e212c12a8020804b007401388550e2e20c2011c023004a009e12a82bd00f5009600d801d10aa20c442183470c760ec460b836b073e30441408405001a0f441e98c150922038c13d800a8047005c00e8023039e2142011c255002e0d8c07e846d118e230419580af1179007e23688a8803b006c32e801705ae015400e8947000a231a00ec0170cba0b5c02a85b9003a007c00288ba803f005c32e82d700aa16fc00f85470115007e00e865f002e155c32e82d700aa00140bb85930e7a007c01f401d802e197416b801b003a16e432f8941127a1c840118091128a22a431f8719096600fc27881f9100a000c397893e8047006c2dc893d002e197416b8055003a25043908706803b005c32e82d700aa16e400d801d117625c438b893c803b00740668016803b00fc00b865d05ae006c00e801f004a008c01940258036008c0be893e8047001402a401f804a22f200ec0170aae16e432f80d48037005c1c6865f07e6005a00cc4ab002f023400b40058a02001200bc9a91222005c02a80931195005e488898d11960194034811b132d00462d780110ce20fcc288861b0de1004633882d4801f0054438400d880a11f424883b1068e0f441e982bd1822032c0e6800c800b0014027400d800a0282005c135000b001400586330009002e005864b000b003c006800f00ea01dc002400f801e073c008877100ea01dc1588906802301d403b82330ede0ac43b0400f801e1ffc3cd800f03961e5403480790f39003e007800704661d1c2ad8760801f1e4c3c680c709fa08bc4bc400d800e1d22002c3a30ed5000e25a8581000a010c008800f072e028c03e81c1007a022400686430006016c0ee8807006213bc02883f70129) (ReplayFast.packedGroup 3 0x2073c00b4001802e000402e8001002e164c0048003100a22a401f83b500cd000e0048001000a001c43d8003012e135c1278abb11e5000e004800b127e001c43d88a9000600d2005c009000e21ec4548001002e1cbc2c9803e8013003c0058009001a0202007c00b002214d401f400b8022230401f800b117a122c007400b918200fc00580030fe2001c00288710202004c1b1400b80160154460883106360074008c0010b26005a005c00b001f001c438400b801620c400b8011012e095403d400b80fe005a000c009118a00044a28007001a221a000c01f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34224 : (runProg 6 (evenMask 217) (s34224,get4 s34224 0) p34224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h93 h94 h100 h104 h107 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s34224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4975 u93 93) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z776,Z6068,Z776,Z776⟩,(R u65 Z1700 65),(R u57 Z2939 57)⟩,⟨⟨Z268,(R (R (R Z5355 u36 36) u100 100) u109 109),Z268,Z268⟩,⟨(R Z941 u20 20),Z6340,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u7 Z1984 7),Z3318⟩,⟨⟨Z452,(R (R (R Z5521 u36 36) u93 93) u100 100),Z452,Z452⟩,⟨(R u71 Z1161 71),Z6620,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2274 107),Z3642⟩,⟨⟨Z593,(R (R Z5669 u36 36) u100 100),Z593,Z593⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z7449 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R Z2635 u179 179),(R (R Z4494 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5032 u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z805,Z6136,Z805,Z805⟩,Z1758,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5426 u91 91) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1017 84),(R Z6412 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2044,Z3375⟩,⟨⟨Z483,(R (R (R Z5562 u93 93) u109 109) u117 117),Z483,Z483⟩,⟨(R Z1203 u20 20),Z6700,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u63 Z2404 63),Z3757⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z5698 u36 36) u100 100) u117 117),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z7695 u28 28) u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2731,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5233 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z6208,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1874,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5447 u36 36) u91 91) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6476 u104 104),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2140,Z3428⟩,⟨⟨(R u107 Z523 107),(R (R Z5591 u36 36) u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1227 84),(R Z6839 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R Z2506 u104 104) u110 110),(R Z4221 u109 109)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5858 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z7765 u28 28),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,Z2828,(R Z4811 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z6272,Z899,Z899⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u1 Z392 1),(R Z5492 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1124 u94 94),(R Z6544 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u107 Z2234 107),Z3517⟩,⟨⟨Z575,(R Z5643 u117 117),Z575,Z575⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7073,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u71 Z740 71),Z6004,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1653 u94 94),(R (R Z2877 u117 117) u127 127),Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4985,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z782,(R Z6084 u104 104),Z782,Z782⟩,Z1712,(R u57 Z2946 57)⟩,⟨⟨Z293,(R (R (R Z5359 u36 36) u100 100) u117 117),Z293,Z293⟩,⟨(R u84 Z950 84),Z6356,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1992 7),Z3322⟩,⟨⟨Z459,(R (R (R Z5526 u36 36) u93 93) u100 100),Z459,Z459⟩,⟨(R u71 Z1169 71),Z6644,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2281,Z3649⟩,⟨⟨Z598,(R (R (R Z5682 u36 36) u100 100) u109 109),Z598,Z598⟩,⟨(R u84 Z1435 84),Z7458,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2658,(R (R Z4506 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5048,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,(R Z6152 u104 104),Z810,Z810⟩,(R Z1762 u100 100),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5431 u36 36) u91 91) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6428,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2054,Z3382⟩,⟨⟨Z487,(R Z5570 u93 93),Z487,Z487⟩,⟨(R u84 Z1209 84),Z6731,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2451 u109 109) u127 127),Z3854⟩,⟨⟨Z653,(R (R (R Z5703 u36 36) u100 100) u117 117),Z653,Z653⟩,⟨Z1555,(R Z7734 u28 28),Z1555,Z1555⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4769 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z6224,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1883,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5451 u36 36) u91 91) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z6492,Z1077,Z1077⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3446⟩,⟨⟨Z547,(R (R Z5595 u36 36) u100 100),Z547,Z547⟩,⟨(R u57 Z1242 57),Z6923,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2518 57),Z4307⟩,⟨⟨(R u7 Z710 7),(R Z5869 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R Z7844 u104 104) u116 116),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,(R u63 Z2833 63),(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5304,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R Z6288 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1937,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z405 1),(R (R Z5499 u91 91) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1129,(R Z6560 u28 28),Z1129,Z1129⟩,(R u107 Z2238 107),Z3524⟩,⟨⟨Z580,(R Z5648 u117 117),Z580,Z580⟩,⟨(R Z1336 u94 94),(R Z7133 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2608 u116 116),(R Z4413 u93 93)⟩,⟨⟨(R u71 Z748 71),Z6020,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1658 u94 94),Z2888,(R (R Z4925 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4995 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,Z6104,Z788,Z788⟩,(R Z1734 u36 36),(R u121 Z2952 121)⟩,⟨⟨(R Z297 u69 69),(R Z5395 u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z999 84),Z6376,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1997 7),Z3326⟩,⟨⟨Z470,(R (R (R Z5530 u36 36) u93 93) u100 100),Z470,Z470⟩,⟨(R u71 Z1175 71),Z6660,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2308,Z3668⟩,⟨⟨Z609,(R (R Z5688 u36 36) u100 100),Z609,Z609⟩,⟨(R u84 Z1440 84),(R Z7588 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2662 u116 116),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5210 u36 36) u91 91) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z6176,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1788 u36 36),Z3018⟩,⟨⟨(R u71 Z329 71),(R Z5437 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1027,(R Z6444 u116 116),Z1027,Z1027⟩,(R u57 Z2089 57),Z3388⟩,⟨⟨Z492,(R (R Z5577 u93 93) u117 117),Z492,Z492⟩,⟨Z1217,Z6744,Z1217,Z1217⟩,Z2463,Z3986⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5819 u109 109) u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),(R Z7744 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z2812 126),Z4777⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5251 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,Z6240,Z869,Z869⟩,Z1894,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z361 71),(R (R Z5460 u91 91) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6512,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R Z2185 u110 110),Z3471⟩,⟨⟨Z553,(R Z5625 u109 109),Z553,Z553⟩,⟨(R u57 Z1253 57),(R (R Z6999 u28 28) u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u121 Z2547 121),(R (R (R Z4322 u36 36) u91 91) u100 100)⟩,⟨⟨(R u7 Z719 7),Z5968,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7852 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 Z2842 63),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5315 u36 36) u91 91) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z908,Z6304,Z908,Z908⟩,Z1957,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z422 65),(R Z5506 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),Z6580,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2242,Z3548⟩,⟨⟨Z585,(R (R (R Z5659 u36 36) u100 100) u117 117),Z585,Z585⟩,⟨(R Z1340 u94 94),(R Z7248 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2613,Z4443⟩,⟨⟨Z758,Z6036,Z758,Z758⟩,(R u1 Z1672 1),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z4954 u36 36) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4999 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z6120,Z799,Z799⟩,Z1746,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z5419 u36 36) u91 91) u93 93) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1007 84),(R Z6396 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2021 71),Z3353⟩,⟨⟨Z478,(R Z5540 u93 93),Z478,Z478⟩,⟨Z1196,(R Z6676 u104 104),Z1196,Z1196⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3696⟩,⟨⟨Z621,(R (R Z5693 u36 36) u100 100),Z621,Z621⟩,⟨Z1461,(R Z7596 u28 28),Z1461,Z1461⟩,Z2667,(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z830 1),Z6192,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u107 Z1805 107),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5441 u91 91),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1044,Z6460,Z1044,Z1044⟩,(R u121 Z2119 121),Z3422⟩,⟨⟨(R Z516 u43 43),(R (R Z5582 u93 93) u117 117),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1223,Z6760,Z1223,Z1223⟩,(R (R Z2501 u104 104) u110 110),Z4069⟩,⟨⟨Z689,(R (R Z5832 u109 109) u117 117),Z689,Z689⟩,⟨(R u63 Z1568 63),(R Z7755 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u126 Z2818 126),(R (R Z4799 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5256 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),(R Z6256 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z1918 u109 109) u117 117),(R Z3123 u116 116)⟩,⟨⟨(R u71 Z366 71),(R (R Z5483 u91 91) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R Z6528 u116 116),Z1108,Z1108⟩,(R u107 Z2220 107),Z3500⟩,⟨⟨Z561,(R Z5630 u109 109),Z561,Z561⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z7048 u104 104),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,Z2563,(R Z4363 u91 91)⟩,⟨⟨(R u7 Z725 7),Z5984,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1638,Z2858,(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5336 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z6320,Z917,Z917⟩,(R (R Z1974 u104 104) u110 110),(R u126 Z3305 126)⟩,⟨⟨(R u65 Z431 65),(R Z5515 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R Z6596 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2261,Z3613⟩,⟨⟨Z589,(R (R Z5665 u36 36) u100 100),Z589,Z589⟩,⟨Z1359,Z7298,Z1359,Z1359⟩,Z2626,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨Z771,Z6052,Z771,Z771⟩,(R u65 Z1692 65),(R (R Z2927 u104 104) u116 116),(R Z4966 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4977 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z6072,Z777,Z777⟩,(R u65 Z1703 65),(R u57 Z2940 57)⟩,⟨⟨Z269,(R (R Z5356 u36 36) u100 100),Z269,Z269⟩,⟨(R Z942 u20 20),(R Z6344 u116 116),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1986 7),Z3319⟩,⟨⟨Z453,(R (R (R Z5522 u36 36) u93 93) u100 100),Z453,Z453⟩,⟨(R u71 Z1163 71),Z6628,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2275 107),Z3644⟩,⟨⟨Z594,(R (R Z5670 u36 36) u100 100),Z594,Z594⟩,⟨(R u84 Z1431 84),(R (R Z7451 u28 28) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2652,(R (R (R Z4498 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5036,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z806,Z6140,Z806,Z806⟩,(R Z1759 u100 100),(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6416,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2046,Z3376⟩,⟨⟨Z484,(R (R Z5563 u93 93) u109 109),Z484,Z484⟩,⟨(R Z1205 u20 20),(R Z6704 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2423 u43 43),Z3821⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5699 u36 36) u100 100),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7723 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2735,(R (R Z4739 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5235 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z6212,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1876,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5448 u36 36) u91 91) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6480,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3441⟩,⟨⟨(R u107 Z526 107),(R (R Z5592 u36 36) u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1228,(R Z6844 u28 28),Z1228,Z1228⟩,Z2507,(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5863 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R Z7768 u28 28) u116 116),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,Z2829,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5300,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),(R Z6276 u104 104),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1924,(R u63 Z3228 63)⟩,⟨⟨(R u1 Z396 1),(R (R Z5495 u91 91) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1126 u94 94),(R Z6548 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u107 Z2235 107),Z3519⟩,⟨⟨Z576,Z5644,Z576,Z576⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7077 u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u71 Z742 71),Z6008,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1654 u94 94),Z2878,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4987 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z6092,Z783,Z783⟩,Z1717,(R u57 Z2947 57)⟩,⟨⟨(R Z294 u69 69),(R (R Z5360 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z969 u91 91),Z6360,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u7 Z1993 7),Z3323⟩,⟨⟨Z461,(R (R (R Z5527 u36 36) u93 93) u100 100),Z461,Z461⟩,⟨(R u71 Z1171 71),(R Z6648 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2287,Z3651⟩,⟨⟨Z599,(R (R (R Z5684 u36 36) u100 100) u109 109),Z599,Z599⟩,⟨(R u84 Z1437 84),(R Z7459 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2659,(R (R Z4507 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z6160,Z811,Z811⟩,(R Z1764 u100 100),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z322 71),(R Z5432 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6432 u104 104),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z2055 u36 36),Z3384⟩,⟨⟨Z488,(R (R Z5573 u93 93) u117 117),Z488,Z488⟩,⟨Z1212,Z6733,Z1212,Z1212⟩,Z2454,Z3866⟩,⟨⟨Z654,(R (R Z5705 u36 36) u100 100),Z654,Z654⟩,⟨(R u63 Z1557 63),(R Z7737 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5247 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z6228 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1885,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5452 u36 36) u91 91) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,(R Z6496 u28 28),Z1079,Z1079⟩,Z2164,Z3449⟩,⟨⟨Z548,(R (R Z5596 u36 36) u100 100),Z548,Z548⟩,⟨(R u57 Z1244 57),Z6937,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2535 121),(R (R Z4313 u91 91) u93 93)⟩,⟨⟨(R u7 Z713 7),Z5956,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z7845 u104 104),Z1606,Z1606⟩,(R u63 Z2836 63),(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5307 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z905 84),Z6292,(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z415 65),(R Z5500 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z6568 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2239 107),Z3545⟩,⟨⟨Z581,(R (R Z5653 u36 36) u100 100),Z581,Z581⟩,⟨(R Z1337 u94 94),(R Z7192 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R Z2610 u116 116),(R Z4415 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z6024 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1659,Z2897,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4996 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,Z6108,Z794,Z794⟩,(R Z1735 u36 36),(R u121 Z2954 121)⟩,⟨⟨(R Z298 u69 69),Z5401,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1001 84),Z6380,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2016 71),Z3328⟩,⟨⟨Z472,(R (R Z5534 u93 93) u109 109),Z472,Z472⟩,⟨Z1177,Z6664,Z1177,Z1177⟩,Z2310,Z3670⟩,⟨⟨Z615,(R (R (R Z5689 u36 36) u100 100) u117 117),Z615,Z615⟩,⟨(R Z1443 u91 91),(R Z7590 u28 28),(R Z1443 u91 91),(R Z1443 u91 91)⟩,(R Z2663 u116 116),Z4667⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5218 u91 91) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),Z6180,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z1789 u36 36) u43 43),(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z330 71),(R Z5438 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1030,Z6448,Z1030,Z1030⟩,(R u57 Z2102 57),Z3390⟩,⟨⟨Z493,(R Z5578 u93 93),Z493,Z493⟩,⟨(R u84 Z1219 84),Z6749,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2472,(R (R Z4002 u36 36) u100 100)⟩,⟨⟨Z679,(R Z5826 u109 109),Z679,Z679⟩,⟨(R u63 Z1563 63),(R (R Z7746 u28 28) u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u126 Z2813 126),Z4782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5253 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z881,Z6244,Z881,Z881⟩,Z1895,(R Z3119 u116 116)⟩,⟨⟨(R u71 Z362 71),(R Z5462 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6516 u104 104),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2186,Z3472⟩,⟨⟨Z555,(R Z5627 u109 109),Z555,Z555⟩,⟨(R u57 Z1254 57),(R Z7036 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2548 121),(R (R (R Z4323 u36 36) u91 91) u100 100)⟩,⟨⟨(R u7 Z720 7),Z5972,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u63 Z2843 63),(R (R (R Z4841 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5323 u91 91) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z6308,Z909,Z909⟩,Z1960,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z6584 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2254,Z3550⟩,⟨⟨Z586,(R (R Z5660 u36 36) u100 100),Z586,Z586⟩,⟨Z1352,(R Z7253 u28 28),Z1352,Z1352⟩,Z2619,(R Z4453 u117 117)⟩,⟨⟨Z761,Z6040,Z761,Z761⟩,(R u1 Z1677 1),Z2913,(R Z4955 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5000 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,Z6124,Z800,Z800⟩,Z1755,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z5420 u91 91) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1008 84),Z6400,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2022 71),Z3357⟩,⟨⟨Z479,(R Z5549 u93 93),Z479,Z479⟩,⟨Z1197,(R Z6680 u104 104),Z1197,Z1197⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3752⟩,⟨⟨Z623,(R (R (R Z5694 u36 36) u100 100) u117 117),Z623,Z623⟩,⟨Z1464,(R Z7648 u28 28),Z1464,Z1464⟩,Z2668,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5224 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z6196 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 Z1808 107),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z334,(R (R (R Z5443 u36 36) u91 91) u100 100),Z334,Z334⟩,⟨Z1046,Z6464,Z1046,Z1046⟩,(R u121 (R u107 Z2123 107) 121),Z3424⟩,⟨⟨(R Z517 u43 43),(R Z5584 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1224,(R Z6783 u28 28),Z1224,Z1224⟩,(R (R Z2502 u104 104) u110 110),(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R Z699 u94 94),(R Z5848 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1569 63),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2825,(R Z4800 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5287 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z6260,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z3195 126)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,Z6532,Z1114,Z1114⟩,(R u107 Z2222 107),Z3501⟩,⟨⟨Z564,Z5632,Z564,Z564⟩,⟨Z1296,Z7049,Z1296,Z1296⟩,Z2564,(R Z4371 u93 93)⟩,⟨⟨(R u71 Z733 71),Z5988,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1640,(R (R Z2872 u117 117) u127 127),(R (R (R Z4845 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5340 u36 36) u100 100),Z247,Z247⟩,⟨Z935,Z6324,Z935,Z935⟩,(R (R Z1976 u104 104) u110 110),(R u126 Z3306 126)⟩,⟨⟨Z436,(R (R Z5517 u93 93) u117 117),Z436,Z436⟩,⟨(R u7 Z1148 7),Z6600,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2269 107),Z3632⟩,⟨⟨Z590,(R (R Z5666 u36 36) u100 100),Z590,Z590⟩,⟨Z1360,(R Z7358 u28 28),Z1360,Z1360⟩,Z2630,(R (R (R Z4482 u36 36) u100 100) u109 109)⟩,⟨⟨Z772,Z6056,Z772,Z772⟩,(R u65 Z1694 65),(R Z2928 u104 104),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4979 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,Z6076,Z779,Z779⟩,(R u65 Z1704 65),(R u57 Z2941 57)⟩,⟨⟨Z270,(R (R Z5357 u36 36) u100 100),Z270,Z270⟩,⟨Z943,Z6348,Z943,Z943⟩,(R u7 Z1987 7),Z3320⟩,⟨⟨Z456,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z456,Z456⟩,⟨(R u71 Z1165 71),Z6632,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2278 107),Z3645⟩,⟨⟨Z595,(R (R (R Z5680 u36 36) u100 100) u109 109),Z595,Z595⟩,⟨Z1432,(R Z7452 u28 28),Z1432,Z1432⟩,Z2655,(R (R Z4502 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5037,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,Z6144,Z807,Z807⟩,(R Z1760 u100 100),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z5428 u91 91) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6420,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2052 u36 36),Z3378⟩,⟨⟨Z485,(R (R Z5564 u93 93) u109 109),Z485,Z485⟩,⟨Z1206,Z6708,Z1206,Z1206⟩,(R u107 Z2432 107),Z3823⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R Z5700 u36 36) u100 100),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1553,(R Z7728 u116 116),Z1553,Z1553⟩,Z2738,Z4745⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5239 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z6216 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1877,Z3071⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5449 u36 36) u91 91) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6484,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3443⟩,⟨⟨(R Z540 u91 91),(R (R Z5593 u36 36) u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1232,(R Z6847 u28 28),Z1232,Z1232⟩,(R u57 Z2509 57),Z4274⟩,⟨⟨Z705,(R Z5864 u117 117),Z705,Z705⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7817 u116 116),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u63 Z2830 63),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5301,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z6280,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1925,(R u63 Z3229 63)⟩,⟨⟨(R u1 Z398 1),(R Z5496 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),(R (R Z6552 u28 28) u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2236 107),Z3521⟩,⟨⟨Z577,Z5645,Z577,Z577⟩,⟨Z1322,Z7078,Z1322,Z1322⟩,Z2596,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z6012 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1655 u94 94),Z2884,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4992 u36 36) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z785,(R Z6096 u116 116),Z785,Z785⟩,Z1729,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R Z295 u69 69),(R (R Z5361 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),(R Z6364 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1995 7),Z3324⟩,⟨⟨Z467,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z467,Z467⟩,⟨(R u71 Z1172 71),Z6652,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2294 u100 100),Z3663⟩,⟨⟨Z605,(R (R (R Z5685 u36 36) u100 100) u109 109),Z605,Z605⟩,⟨(R u84 Z1438 84),Z7460,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2660 u116 116),(R Z4623 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5052 u117 117),Z35,Z35⟩,⟨(R u1 Z814 1),Z6168,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1765,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z5435 u91 91) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z6436,Z1023,Z1023⟩,(R Z2056 u36 36),Z3385⟩,⟨⟨Z490,(R Z5574 u93 93),Z490,Z490⟩,⟨(R u84 Z1213 84),(R Z6738 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2459,Z3868⟩,⟨⟨Z657,Z5741,Z657,Z657⟩,⟨Z1558,(R (R Z7739 u28 28) u116 116),Z1558,Z1558⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5248 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z6232,Z859,Z859⟩,Z1888,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z343 7),(R (R Z5456 u91 91) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z6500,Z1082,Z1082⟩,Z2177,Z3469⟩,⟨⟨Z550,Z5601,Z550,Z550⟩,⟨(R u57 Z1245 57),(R Z6992 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2541 121),(R Z4319 u91 91)⟩,⟨⟨(R u7 Z714 7),Z5960,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R (R Z7848 u104 104) u116 116),Z1614,Z1614⟩,Z2837,(R (R Z4826 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5308 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z6296,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),(R (R Z5503 u91 91) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z6572,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2240 107),Z3546⟩,⟨⟨Z583,(R (R Z5656 u36 36) u100 100),Z583,Z583⟩,⟨Z1338,(R Z7197 u104 104),Z1338,Z1338⟩,Z2611,(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R u71 Z751 71),Z6028,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u1 Z1663 1),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4940 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4997 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z796,Z6112,Z796,Z796⟩,Z1743,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),Z5409,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R Z6384 u104 104),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2018 71),Z3351⟩,⟨⟨Z473,(R Z5537 u93 93),Z473,Z473⟩,⟨Z1182,(R Z6668 u116 116),Z1182,Z1182⟩,Z2313,Z3689⟩,⟨⟨Z618,(R (R Z5690 u36 36) u100 100),Z618,Z618⟩,⟨Z1458,(R Z7593 u28 28),Z1458,Z1458⟩,(R Z2664 u116 116),Z4687⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5220 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),Z6184,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z1790 u36 36) u43 43),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z5439 u91 91) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1032,Z6452,Z1032,Z1032⟩,(R u121 (R u107 Z2112 107) 121),Z3412⟩,⟨⟨Z514,(R Z5579 u93 93),Z514,Z514⟩,⟨(R u84 Z1220 84),(R Z6754 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4010⟩,⟨⟨Z680,(R (R Z5828 u109 109) u117 117),Z680,Z680⟩,⟨Z1564,(R Z7750 u28 28),Z1564,Z1564⟩,(R u126 Z2815 126),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z6248,Z882,Z882⟩,Z1897,Z3120⟩,⟨⟨(R u71 Z363 71),(R Z5471 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z6520,Z1103,Z1103⟩,(R Z2187 u110 110),Z3488⟩,⟨⟨Z557,(R (R Z5628 u109 109) u117 117),Z557,Z557⟩,⟨(R u121 Z1270 121),Z7038,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2556 u117 117),(R (R Z4355 u91 91) u117 117)⟩,⟨⟨(R u7 Z722 7),Z5976,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2848,(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5327 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z6312 u28 28),Z910,Z910⟩,Z1969,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5513 u93 93) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),Z6588,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2255,Z3609⟩,⟨⟨Z587,(R (R Z5661 u36 36) u100 100),Z587,Z587⟩,⟨Z1353,(R (R Z7255 u28 28) u116 116),Z1353,Z1353⟩,Z2620,(R (R Z4473 u36 36) u100 100)⟩,⟨⟨Z764,Z6044,Z764,Z764⟩,(R u1 Z1678 1),(R (R Z2925 u104 104) u116 116),(R Z4961 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5005,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,Z6128,Z803,Z803⟩,Z1756,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z313 7),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1010 84),Z6404,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2023 71),Z3372⟩,⟨⟨Z481,(R (R Z5559 u93 93) u109 109),Z481,Z481⟩,⟨Z1198,(R (R Z6684 u104 104) u116 116),Z1198,Z1198⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3754⟩,⟨⟨Z625,(R (R Z5695 u36 36) u100 100),Z625,Z625⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7651 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2671,Z4723⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5227 u93 93) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z6200,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1814 u100 100),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5444 u36 36) u91 91) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1047,Z6468,Z1047,Z1047⟩,(R u121 (R u107 Z2125 107) 121),Z3425⟩,⟨⟨(R Z518 u43 43),(R (R Z5587 u36 36) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1225 84),(R Z6788 u104 104),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2503 u110 110),Z4082⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5854,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 Z1571 63),(R Z7763 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2826,(R (R (R Z4801 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5288 u109 109) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),Z6264,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u126 Z3197 126)⟩,⟨⟨Z387,(R (R Z5486 u91 91) u109 109),Z387,Z387⟩,⟨Z1118,(R Z6534 u28 28),Z1118,Z1118⟩,(R u107 Z2224 107),Z3503⟩,⟨⟨Z573,Z5636,Z573,Z573⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7059,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2576,(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z5992 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1649,(R (R Z2873 u117 117) u127 127),(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨Z259,(R (R Z5352 u36 36) u100 100),Z259,Z259⟩,⟨(R Z938 u20 20),Z6328,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1977,(R Z3315 u127 127)⟩,⟨⟨Z440,(R Z5518 u93 93),Z440,Z440⟩,⟨(R u7 Z1149 7),Z6604,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2271 107),Z3633⟩,⟨⟨Z591,(R (R Z5667 u36 36) u100 100),Z591,Z591⟩,⟨(R (R Z1363 u28 28) u155 155),Z7435,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2631,(R (R Z4486 u36 36) u100 100)⟩,⟨⟨Z774,Z6060,Z774,Z774⟩,(R u65 Z1695 65),(R (R Z2929 u104 104) u116 116),(R Z4968 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4983 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z6080,Z780,Z780⟩,Z1706,(R u57 Z2945 57)⟩,⟨⟨Z290,(R (R Z5358 u36 36) u100 100),Z290,Z290⟩,⟨(R u84 Z947 84),Z6352,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1990 7),Z3321⟩,⟨⟨Z457,(R (R (R Z5525 u36 36) u93 93) u100 100),Z457,Z457⟩,⟨(R u71 Z1167 71),(R Z6636 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2280,Z3647⟩,⟨⟨Z597,(R (R (R Z5681 u36 36) u100 100) u109 109),Z597,Z597⟩,⟨(R u84 Z1434 84),(R Z7456 u104 104),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2657,(R (R Z4505 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5047 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,Z6148,Z809,Z809⟩,(R Z1761 u100 100),(R u121 Z2964 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5429 u91 91) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6424,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2053 u36 36),Z3380⟩,⟨⟨Z486,(R (R Z5568 u93 93) u117 117),Z486,Z486⟩,⟨(R Z1207 u20 20),(R Z6712 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u107 Z2434 107),Z3824⟩,⟨⟨Z652,(R (R (R Z5702 u36 36) u100 100) u117 117),Z652,Z652⟩,⟨Z1554,Z7729,Z1554,Z1554⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5243 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z6220,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1879,Z3079⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5450 u36 36) u91 91) u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,(R Z6488 u116 116),Z1076,Z1076⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3445⟩,⟨⟨Z546,(R (R (R Z5594 u36 36) u100 100) u117 117),Z546,Z546⟩,⟨(R u57 Z1239 57),Z6892,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2512 57),(R Z4283 u109 109)⟩,⟨⟨(R u7 Z707 7),Z5866,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7832 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,Z2831,(R (R Z4818 u93 93) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5303 u117 117),Z141,Z141⟩,⟨(R u84 Z903 84),Z6284,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1928,(R u63 Z3230 63)⟩,⟨⟨(R u1 Z404 1),(R Z5497 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1128 u94 94),(R Z6556 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2237 107),Z3522⟩,⟨⟨Z578,(R Z5647 u117 117),Z578,Z578⟩,⟨Z1328,(R Z7128 u28 28),Z1328,Z1328⟩,(R Z2607 u116 116),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u71 Z746 71),Z6016,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1656 u94 94),Z2885,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z6100,Z787,Z787⟩,Z1730,(R u121 Z2950 121)⟩,⟨⟨(R Z296 u69 69),Z5380,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z998 84),Z6368,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1996 7),Z3325⟩,⟨⟨Z469,(R (R (R Z5529 u36 36) u93 93) u100 100),Z469,Z469⟩,⟨(R u71 Z1174 71),(R Z6656 u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2306,Z3666⟩,⟨⟨Z606,(R (R Z5687 u36 36) u100 100),Z606,Z606⟩,⟨Z1439,(R Z7488 u116 116),Z1439,Z1439⟩,(R Z2661 u116 116),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5196 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z6172,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1787 u36 36) u43 43),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z328 71),(R Z5436 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1025,Z6440,Z1025,Z1025⟩,Z2083,Z3386⟩,⟨⟨Z491,(R Z5575 u93 93),Z491,Z491⟩,⟨(R u84 Z1215 84),(R Z6743 u104 104),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2461,Z3974⟩,⟨⟨Z663,Z5744,Z663,Z663⟩,⟨Z1559,(R Z7740 u28 28),Z1559,Z1559⟩,(R u126 Z2809 126),(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z6236,Z864,Z864⟩,Z1893,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z344 7),(R Z5459 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z6508,Z1088,Z1088⟩,(R Z2183 u110 110),Z3470⟩,⟨⟨Z551,Z5615,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z6997 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2542 121),(R (R (R Z4321 u36 36) u91 91) u100 100)⟩,⟨⟨(R u7 Z716 7),Z5964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z7851 u116 116),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R u63 Z2839 63),Z4832⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5310,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z907,Z6300,Z907,Z907⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z421 65),(R (R Z5504 u91 91) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),Z6576,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2241 107),Z3547⟩,⟨⟨Z584,(R (R Z5658 u36 36) u100 100),Z584,Z584⟩,⟨(R Z1339 u94 94),Z7198,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2612 u116 116),(R Z4439 u109 109)⟩,⟨⟨Z754,Z6032,Z754,Z754⟩,(R u1 Z1668 1),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4953 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4998 u36 36) u100 100) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z797,Z6116,Z797,Z797⟩,Z1744,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z5418 u91 91) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),Z6392,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2019 71),Z3352⟩,⟨⟨Z476,(R (R Z5538 u93 93) u117 117),Z476,Z476⟩,⟨Z1184,Z6672,Z1184,Z1184⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3691⟩,⟨⟨Z620,(R (R Z5691 u36 36) u100 100),Z620,Z620⟩,⟨Z1459,(R (R Z7595 u28 28) u116 116),Z1459,Z1459⟩,Z2665,Z4699⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5222 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z828 1),Z6188,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1791 u43 43),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z332 71),(R Z5440 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1038,(R Z6456 u28 28),Z1038,Z1038⟩,(R u121 Z2117 121),Z3413⟩,⟨⟨(R Z515 u43 43),(R (R Z5581 u93 93) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1221 84),(R Z6759 u104 104),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2487,Z4058⟩,⟨⟨Z683,(R Z5829 u109 109),Z683,Z683⟩,⟨(R u63 Z1566 63),(R Z7753 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2816 126),Z4797⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5255 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),Z6252,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1898,(R Z3121 u116 116)⟩,⟨⟨(R u71 Z365 71),(R (R Z5481 u91 91) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z6524,Z1105,Z1105⟩,(R Z2188 u110 110),Z3498⟩,⟨⟨Z559,(R Z5629 u109 109),Z559,Z559⟩,⟨(R u121 Z1271 121),(R Z7043 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2560,(R Z4361 u91 91)⟩,⟨⟨(R u7 Z723 7),Z5980,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1637,Z2857,(R (R Z4843 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z6316,Z915,Z915⟩,(R (R Z1971 u104 104) u110 110),(R u126 Z3304 126)⟩,⟨⟨(R u65 Z430 65),(R Z5514 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z6592,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2258,Z3610⟩,⟨⟨Z588,(R (R (R Z5664 u36 36) u100 100) u109 109),Z588,Z588⟩,⟨Z1358,(R Z7256 u28 28),Z1358,Z1358⟩,Z2623,(R (R Z4474 u36 36) u100 100)⟩,⟨⟨Z770,Z6048,Z770,Z770⟩,(R u65 Z1689 65),(R Z2926 u116 116),(R Z4964 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5007,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z6132 u28 28),Z804,Z804⟩,Z1757,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z5425 u91 91) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1013 84),Z6408,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R Z2024 u104 104),Z3373⟩,⟨⟨Z482,(R (R Z5561 u93 93) u109 109),Z482,Z482⟩,⟨Z1202,(R Z6688 u104 104),Z1202,Z1202⟩,Z2401,Z3756⟩,⟨⟨Z626,(R (R Z5696 u36 36) u100 100),Z626,Z626⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7693 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2677,(R Z4736 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5231 u93 93) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z6204,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z5446 u36 36) u91 91) u100 100) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,Z6472,Z1049,Z1049⟩,Z2136,Z3427⟩,⟨⟨(R Z519 u43 43),(R (R Z5588 u36 36) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1226 84),Z6789,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2504 u104 104) u110 110),(R (R Z4206 u36 36) u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5857 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1574,(R (R Z7764 u28 28) u116 116),Z1574,Z1574⟩,(R u63 Z2827 63),(R (R Z4809 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z6268,Z897,Z897⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u126 Z3201 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5490 u91 91) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1123 u94 94),(R Z6536 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 Z2233 107),Z3505⟩,⟨⟨Z574,(R Z5639 u117 117),Z574,Z574⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7072 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u71 Z739 71),Z5996,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1651,(R (R Z2875 u117 117) u127 127),(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5353 u36 36) u100 100),Z267,Z267⟩,⟨(R Z940 u20 20),(R Z6332 u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1981 7),Z3317⟩,⟨⟨Z446,(R Z5519 u93 93),Z446,Z446⟩,⟨(R u71 Z1158 71),(R Z6612 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2272 107),Z3641⟩,⟨⟨Z592,(R (R (R Z5668 u36 36) u100 100) u117 117),Z592,Z592⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7444 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2632,(R (R Z4490 u36 36) u100 100)⟩,⟨⟨Z775,(R Z6064 u28 28),Z775,Z775⟩,(R u65 Z1698 65),(R (R Z2930 u104 104) u116 116),(R (R Z4971 u93 93) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34224 ok34224)
